/*
 *  Licensed to the Apache Software Foundation (ASF) under one or more
 *  contributor license agreements.  See the NOTICE file distributed with
 *  this work for additional information regarding copyright ownership.
 *  The ASF licenses this file to You under the Apache License, Version 2.0
 *  (the "License"); you may not use this file except in compliance with
 *  the License.  You may obtain a copy of the License at
 *
 *      http://www.apache.org/licenses/LICENSE-2.0
 *
 *  Unless required by applicable law or agreed to in writing, software
 *  distributed under the License is distributed on an "AS IS" BASIS,
 *  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 *  See the License for the specific language governing permissions and
 *  limitations under the License.
 */
package org.apache.tomcat.util.net.openssl.panama;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.lang.invoke.MethodHandle;
import java.lang.reflect.Array;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.math.BigInteger;
import java.net.InetSocketAddress;
import java.net.ServerSocket;
import java.net.Socket;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.security.KeyPair;
import java.security.KeyPairGenerator;
import java.security.PublicKey;
import java.security.SecureRandom;
import java.security.Signature;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Date;
import java.util.List;
import java.util.Locale;
import java.util.TimeZone;
import java.util.concurrent.atomic.AtomicInteger;

import org.junit.After;
import org.junit.AfterClass;
import org.junit.Assert;
import org.junit.Assume;
import org.junit.BeforeClass;
import org.junit.Test;

import org.apache.catalina.core.OpenSSLLifecycleListener;
import org.apache.tomcat.util.compat.JreCompat;

/**
 * Checks the OCSP processing of the OpenSSL FFM engine when the OCSP responder does not provide a usable response.
 * <p>
 * OCSP soft-fail is always enabled in this version. Soft-fail must only apply when the revocation status could not
 * be obtained (responder unavailable, timeout, HTTP error, tryLater or internalError OCSP responses). Any other error
 * (malformed, oversized or unauthorized responses) must cause the certificate to be rejected. Certificates that are
 * themselves trust anchors are not subject to OCSP checks.
 * <p>
 * Each test performs the OCSP request directly and then verifies a certificate chain, issued by a test CA and with
 * an Authority Information Access extension pointing to a local responder, using the engine's verify callback.
 * <p>
 * The test sources are compiled for Java 8 so all access to the FFM API and to the FFM based classes is via
 * reflection.
 */
public class TestOpenSSLEngineOcspInternalError {

    // Constants from OpenSSL's x509_vfy.h and ocsp.h
    private static final int X509_V_OK = 0;
    private static final int X509_V_ERR_UNABLE_TO_GET_CRL = 3;
    private static final int X509_V_ERR_APPLICATION_VERIFICATION = 50;
    private static final int X509_V_ERR_OCSP_RESP_INVALID = 96;
    private static final int V_OCSP_CERTSTATUS_UNKNOWN = 2;
    private static final long X509_V_FLAG_PARTIAL_CHAIN = 0x80000;

    // OCSPResponseStatus values from RFC 6960
    private static final int OCSP_MALFORMED_REQUEST = 1;
    private static final int OCSP_INTERNAL_ERROR = 2;
    private static final int OCSP_TRY_LATER = 3;
    private static final int OCSP_SIG_REQUIRED = 5;
    private static final int OCSP_UNAUTHORIZED = 6;

    // Larger than the maximum OCSP response size accepted by the engine (64 KiB)
    private static final int OVERSIZED_RESPONSE_LENGTH = 128 * 1024;

    private static final String OPENSSL_PACKAGE = "org.apache.tomcat.util.openssl.";
    private static final String ENGINE = "org.apache.tomcat.util.net.openssl.panama.OpenSSLEngine";

    private static final String HOST = "127.0.0.1";
    private static final int OCSP_TIMEOUT = 2000;

    private static final String CA_NAME = "OCSP Test CA";
    private static final String LEAF_NAME = "OCSP Test Client";

    // DER encoded object identifiers
    private static final byte[] OID_COMMON_NAME = { 0x55, 0x04, 0x03 };
    private static final byte[] OID_BASIC_CONSTRAINTS = { 0x55, 0x1d, 0x13 };
    private static final byte[] OID_AUTHORITY_INFO_ACCESS = { 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x01, 0x01 };
    private static final byte[] OID_AD_OCSP = { 0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x30, 0x01 };
    private static final byte[] OID_SHA256_WITH_RSA =
            { 0x2a, (byte) 0x86, 0x48, (byte) 0x86, (byte) 0xf7, 0x0d, 0x01, 0x01, 0x0b };

    private static final SecureRandom RANDOM = new SecureRandom();

    private static Class<?> memorySegmentClass;
    private static Class<?> arenaClass;
    private static Class<?> opensslH;
    private static Class<?> engineStateClass;
    private static Object nullSegment;
    private static Object addressLayout;
    private static Object byteLayout;
    private static Object classArena;

    private static MethodHandle x509StoreCtxNew;
    private static MethodHandle x509StoreCtxFree;
    private static MethodHandle x509StoreCtxInit;
    private static MethodHandle x509StoreCtxSetExData;
    private static MethodHandle x509StoreCtxSetVerifyCb;
    private static MethodHandle x509StoreCtxSetFlags;
    private static MethodHandle x509StoreNew;
    private static MethodHandle x509StoreFree;
    private static MethodHandle x509StoreAddCert;
    private static MethodHandle x509VerifyCert;

    private static Object verifyCallbackStub;

    private static KeyPair caKeyPair;
    private static KeyPair leafKeyPair;
    private static Object caCert;
    private static Object caTrustStore;

    private static OcspResponder ocspResponder;

    private Object sslCtx;
    private Object ssl;
    private Object engineState;
    private Object leafCert;
    private Object leafTrustStore;
    private final List<Object> storeContexts = new ArrayList<>();


    @BeforeClass
    public static void setUp() throws Throwable {
        Assume.assumeTrue("FFM requires Java 22 or later", JreCompat.isJre22Available());
        @SuppressWarnings("unused")
        OpenSSLLifecycleListener listener = new OpenSSLLifecycleListener();
        Assume.assumeTrue("OpenSSL is not available", OpenSSLLifecycleListener.isAvailable());

        memorySegmentClass = Class.forName("java.lang.foreign.MemorySegment");
        arenaClass = Class.forName("java.lang.foreign.Arena");
        opensslH = Class.forName(OPENSSL_PACKAGE + "openssl_h");
        engineStateClass = Class.forName(ENGINE + "$EngineState");
        nullSegment = memorySegmentClass.getField("NULL").get(null);
        Class<?> valueLayoutClass = Class.forName("java.lang.foreign.ValueLayout");
        addressLayout = valueLayoutClass.getField("ADDRESS").get(null);
        byteLayout = valueLayoutClass.getField("JAVA_BYTE").get(null);
        Object intLayout = valueLayoutClass.getField("JAVA_INT").get(null);
        Object longLayout = valueLayoutClass.getField("JAVA_LONG").get(null);
        classArena = arenaClass.getMethod("ofAuto").invoke(null);

        // Functions not exposed by openssl_h
        x509StoreCtxNew = downcall("X509_STORE_CTX_new", addressLayout);
        x509StoreCtxFree = downcall("X509_STORE_CTX_free", null, addressLayout);
        x509StoreCtxInit = downcall("X509_STORE_CTX_init", intLayout,
                addressLayout, addressLayout, addressLayout, addressLayout);
        x509StoreCtxSetExData = downcall("X509_STORE_CTX_set_ex_data", intLayout,
                addressLayout, intLayout, addressLayout);
        x509StoreCtxSetVerifyCb = downcall("X509_STORE_CTX_set_verify_cb", null, addressLayout, addressLayout);
        x509StoreCtxSetFlags = downcall("X509_STORE_CTX_set_flags", null, addressLayout, longLayout);
        x509StoreNew = downcall("X509_STORE_new", addressLayout);
        x509StoreFree = downcall("X509_STORE_free", null, addressLayout);
        x509StoreAddCert = downcall("X509_STORE_add_cert", intLayout, addressLayout, addressLayout);
        x509VerifyCert = downcall("X509_verify_cert", intLayout, addressLayout);

        // The verify callback the engine registers with OpenSSL for client certificate verification
        Class<?> verifyCallbackClass = Class.forName(ENGINE + "$VerifyCallback");
        Constructor<?> verifyCallbackConstructor = verifyCallbackClass.getDeclaredConstructor();
        verifyCallbackConstructor.setAccessible(true);
        Class<?> callbackClass = Class.forName(OPENSSL_PACKAGE + "SSL_CTX_set_verify$callback");
        Class<?> functionClass = Class.forName(OPENSSL_PACKAGE + "SSL_CTX_set_verify$callback$Function");
        verifyCallbackStub = callbackClass.getMethod("allocate", functionClass, arenaClass)
                .invoke(null, verifyCallbackConstructor.newInstance(), classArena);

        // Test CA. Leaf certificates are created by each test so they can point to the required OCSP responder.
        KeyPairGenerator keyPairGenerator = KeyPairGenerator.getInstance("RSA");
        keyPairGenerator.initialize(2048);
        caKeyPair = keyPairGenerator.generateKeyPair();
        leafKeyPair = keyPairGenerator.generateKeyPair();
        byte[] basicConstraintsCa = der(0x30, der(0x01, new byte[] { (byte) 0xff }));
        caCert = toNativeX509(createCertificate(CA_NAME, CA_NAME, caKeyPair.getPublic(),
                extension(OID_BASIC_CONSTRAINTS, true, basicConstraintsCa)));
        caTrustStore = newTrustStore(caCert);

        ocspResponder = new OcspResponder();
        ocspResponder.start();
    }


    @AfterClass
    public static void tearDown() throws Throwable {
        if (ocspResponder != null) {
            ocspResponder.close();
            ocspResponder = null;
        }
        if (caTrustStore != null) {
            x509StoreFree.invokeWithArguments(caTrustStore);
            caTrustStore = null;
        }
        if (caCert != null) {
            call("X509_free", caCert);
            caCert = null;
        }
    }


    @After
    public void releaseVerificationContext() throws Throwable {
        for (Object x509ctx : storeContexts) {
            x509StoreCtxFree.invokeWithArguments(x509ctx);
        }
        storeContexts.clear();
        if (leafTrustStore != null) {
            x509StoreFree.invokeWithArguments(leafTrustStore);
            leafTrustStore = null;
        }
        if (leafCert != null) {
            call("X509_free", leafCert);
            leafCert = null;
        }
        if (engineState != null) {
            // Frees the SSL and the BIO
            ((Runnable) engineState).run();
            engineState = null;
            ssl = null;
        }
        if (sslCtx != null) {
            call("SSL_CTX_free", sslCtx);
            sslCtx = null;
        }
    }


    @Test
    public void testResponderHttpError() throws Throwable {
        doTestSoftFail(responderUrl("/httpError"));
    }


    @Test
    public void testResponderUnavailable() throws Throwable {
        int port;
        try (ServerSocket s = new ServerSocket()) {
            s.bind(new InetSocketAddress(HOST, 0));
            port = s.getLocalPort();
        }
        // Nothing is listening on the port anymore
        doTestSoftFail(new URL("http://" + HOST + ":" + port + "/"));
    }


    @Test
    public void testResponderTimeout() throws Throwable {
        try (ServerSocket s = new ServerSocket()) {
            // Connections are accepted via the backlog but there is never a response
            s.bind(new InetSocketAddress(HOST, 0));
            doTestSoftFail(new URL("http://" + HOST + ":" + s.getLocalPort() + "/"));
        }
    }


    @Test
    public void testResponseTryLater() throws Throwable {
        doTestSoftFail(responderUrl("/tryLater"));
    }


    @Test
    public void testResponseInternalError() throws Throwable {
        doTestSoftFail(responderUrl("/internalError"));
    }


    @Test
    public void testResponseTooLarge() throws Throwable {
        doTestHardFail(responderUrl("/tooLarge"), X509_V_ERR_OCSP_RESP_INVALID);
    }


    @Test
    public void testResponseMalformedRequest() throws Throwable {
        doTestHardFail(responderUrl("/malformedRequest"), X509_V_ERR_APPLICATION_VERIFICATION);
    }


    @Test
    public void testResponseSigRequired() throws Throwable {
        doTestHardFail(responderUrl("/sigRequired"), X509_V_ERR_APPLICATION_VERIFICATION);
    }


    @Test
    public void testResponseUnauthorized() throws Throwable {
        doTestHardFail(responderUrl("/unauthorized"), X509_V_ERR_APPLICATION_VERIFICATION);
    }


    @Test
    public void testResponseInvalid() throws Throwable {
        doTestHardFail(responderUrl("/invalid"), X509_V_ERR_APPLICATION_VERIFICATION);
    }


    @Test
    public void testTrustAnchorNotChecked() throws Throwable {
        /*
         * The leaf certificate is itself configured as a trust anchor. Trust anchors are trusted unconditionally so
         * no OCSP check is performed, even though the responder would return an error that is not soft-failable.
         */
        createEngineState(false);
        createLeafCertificate(responderUrl("/malformedRequest"));
        leafTrustStore = newTrustStore(leafCert);
        int requestCount = ocspResponder.getRequestCount();

        Object x509ctx = newStoreContext();
        int result = verify(x509ctx, leafTrustStore, true);
        Assert.assertEquals(X509_V_OK, getError(x509ctx));
        Assert.assertEquals("Trust anchor rejected", 1, result);
        Assert.assertEquals("OCSP request made for a trust anchor", requestCount, ocspResponder.getRequestCount());
    }


    @Test
    public void testNoOcspCheck() throws Throwable {
        // Control: no OCSP request is made, and the certificate is accepted, when OCSP is disabled
        createEngineState(true);
        createLeafCertificate(responderUrl("/malformedRequest"));
        int requestCount = ocspResponder.getRequestCount();

        Object x509ctx = newStoreContext();
        int result = verify(x509ctx, caTrustStore, false);
        Assert.assertEquals(X509_V_OK, getError(x509ctx));
        Assert.assertEquals(1, result);
        Assert.assertEquals(requestCount, ocspResponder.getRequestCount());
    }


    private void doTestSoftFail(URL url) throws Throwable {
        doTestOcspFailure(url, X509_V_ERR_UNABLE_TO_GET_CRL, true);
    }


    private void doTestHardFail(URL url, int expectedError) throws Throwable {
        doTestOcspFailure(url, expectedError, false);
    }


    private void doTestOcspFailure(URL url, int expectedError, boolean expectAccepted) throws Throwable {
        createEngineState(false);
        createLeafCertificate(url);

        // The OCSP request on its own
        Object x509ctx = newStoreContext();
        Assert.assertEquals(V_OCSP_CERTSTATUS_UNKNOWN, processOCSPRequest(url, x509ctx));
        Assert.assertEquals(expectedError, getError(x509ctx));

        // Verification of the certificate chain using the engine's verify callback
        x509ctx = newStoreContext();
        int result = verify(x509ctx, caTrustStore, false);
        Assert.assertEquals(expectedError, getError(x509ctx));
        if (expectAccepted) {
            Assert.assertEquals("Certificate rejected although OCSP soft-fail applies", 1, result);
        } else {
            Assert.assertEquals("Certificate accepted although the OCSP check failed", 0, result);
        }
    }


    private void createEngineState(boolean noOcspCheck) throws Exception {
        sslCtx = call("SSL_CTX_new", call("TLS_server_method"));
        ssl = call("SSL_new", sslCtx);
        Object networkBIO = call("BIO_new", call("BIO_s_mem"));

        Constructor<?> constructor = engineStateClass.getDeclaredConstructor(memorySegmentClass,
                memorySegmentClass, int.class, boolean.class, int.class, int.class);
        constructor.setAccessible(true);
        engineState = constructor.newInstance(ssl, networkBIO, Integer.valueOf(10), Boolean.valueOf(noOcspCheck),
                Integer.valueOf(OCSP_TIMEOUT), Integer.valueOf(0));

        // Equivalent of client certificate verification "required"
        Field certificateVerifyMode = engineStateClass.getDeclaredField("certificateVerifyMode");
        certificateVerifyMode.setAccessible(true);
        certificateVerifyMode.setInt(engineState, ((Integer) call("SSL_VERIFY_FAIL_IF_NO_PEER_CERT")).intValue());
    }


    private void createLeafCertificate(URL ocspUrl) throws Exception {
        byte[] authorityInfoAccess = der(0x30, der(0x30, der(0x06, OID_AD_OCSP),
                der(0x86, ocspUrl.toString().getBytes(StandardCharsets.US_ASCII))));
        leafCert = toNativeX509(createCertificate(CA_NAME, LEAF_NAME, leafKeyPair.getPublic(),
                extension(OID_AUTHORITY_INFO_ACCESS, false, authorityInfoAccess)));
    }


    private Object newStoreContext() throws Throwable {
        Object x509ctx = x509StoreCtxNew.invokeWithArguments();
        Assert.assertNotEquals(nullSegment, x509ctx);
        storeContexts.add(x509ctx);
        return x509ctx;
    }


    private int processOCSPRequest(URL url, Object x509ctx) throws Exception {
        Method processOCSPRequest = Class.forName(ENGINE).getDeclaredMethod("processOCSPRequest", engineStateClass,
                URL.class, memorySegmentClass, memorySegmentClass, memorySegmentClass, arenaClass);
        processOCSPRequest.setAccessible(true);
        Object localArena = arenaClass.getMethod("ofConfined").invoke(null);
        try {
            return ((Integer) processOCSPRequest.invoke(null, engineState, url, caCert, leafCert, x509ctx,
                    localArena)).intValue();
        } finally {
            ((AutoCloseable) localArena).close();
        }
    }


    private int verify(Object x509ctx, Object trustStore, boolean partialChain) throws Throwable {
        Assert.assertEquals(Integer.valueOf(1),
                x509StoreCtxInit.invokeWithArguments(x509ctx, trustStore, leafCert, nullSegment));
        if (partialChain) {
            x509StoreCtxSetFlags.invokeWithArguments(x509ctx, Long.valueOf(X509_V_FLAG_PARTIAL_CHAIN));
        }
        // Associate the verification context with the SSL instance, as OpenSSL does during a handshake
        Object idx = call("SSL_get_ex_data_X509_STORE_CTX_idx");
        Assert.assertEquals(Integer.valueOf(1), x509StoreCtxSetExData.invokeWithArguments(x509ctx, idx, ssl));
        x509StoreCtxSetVerifyCb.invokeWithArguments(x509ctx, verifyCallbackStub);
        return ((Integer) x509VerifyCert.invokeWithArguments(x509ctx)).intValue();
    }


    private static int getError(Object x509ctx) throws Exception {
        return ((Integer) call("X509_STORE_CTX_get_error", x509ctx)).intValue();
    }


    private static URL responderUrl(String path) throws IOException {
        return new URL("http://" + HOST + ":" + ocspResponder.getPort() + path);
    }


    private static Object newTrustStore(Object x509) throws Throwable {
        Object store = x509StoreNew.invokeWithArguments();
        Assert.assertNotEquals(nullSegment, store);
        Assert.assertEquals(Integer.valueOf(1), x509StoreAddCert.invokeWithArguments(store, x509));
        return store;
    }


    private static byte[] createCertificate(String issuer, String subject, PublicKey publicKey, byte[] extension)
            throws Exception {
        long now = System.currentTimeMillis();
        byte[] signatureAlgorithm = der(0x30, der(0x06, OID_SHA256_WITH_RSA), der(0x05));
        byte[] tbsCertificate = der(0x30,
                der(0xa0, der(0x02, new byte[] { 2 })),
                der(0x02, new BigInteger(62, RANDOM).add(BigInteger.ONE).toByteArray()),
                signatureAlgorithm,
                name(issuer),
                der(0x30, der(0x17, utcTime(now - 60 * 60 * 1000L)), der(0x17, utcTime(now + 24 * 60 * 60 * 1000L))),
                name(subject),
                publicKey.getEncoded(),
                der(0xa3, der(0x30, extension)));

        // Every certificate is signed by the test CA
        Signature signature = Signature.getInstance("SHA256withRSA");
        signature.initSign(caKeyPair.getPrivate());
        signature.update(tbsCertificate);
        byte[] signatureValue = signature.sign();
        byte[] signatureBits = new byte[signatureValue.length + 1];
        System.arraycopy(signatureValue, 0, signatureBits, 1, signatureValue.length);

        return der(0x30, tbsCertificate, signatureAlgorithm, der(0x03, signatureBits));
    }


    private static byte[] name(String commonName) {
        return der(0x30, der(0x31, der(0x30, der(0x06, OID_COMMON_NAME),
                der(0x0c, commonName.getBytes(StandardCharsets.UTF_8)))));
    }


    private static byte[] extension(byte[] oid, boolean critical, byte[] value) {
        if (critical) {
            return der(0x30, der(0x06, oid), der(0x01, new byte[] { (byte) 0xff }), der(0x04, value));
        } else {
            return der(0x30, der(0x06, oid), der(0x04, value));
        }
    }


    private static byte[] utcTime(long millis) {
        SimpleDateFormat format = new SimpleDateFormat("yyMMddHHmmss'Z'", Locale.ENGLISH);
        format.setTimeZone(TimeZone.getTimeZone("UTC"));
        return format.format(new Date(millis)).getBytes(StandardCharsets.US_ASCII);
    }


    private static byte[] der(int tag, byte[]... contents) {
        ByteArrayOutputStream value = new ByteArrayOutputStream();
        for (byte[] content : contents) {
            value.write(content, 0, content.length);
        }
        int length = value.size();
        ByteArrayOutputStream result = new ByteArrayOutputStream();
        result.write(tag);
        if (length < 0x80) {
            result.write(length);
        } else if (length < 0x100) {
            result.write(0x81);
            result.write(length);
        } else if (length < 0x10000) {
            result.write(0x82);
            result.write(length >> 8);
            result.write(length & 0xff);
        } else {
            result.write(0x83);
            result.write(length >> 16);
            result.write((length >> 8) & 0xff);
            result.write(length & 0xff);
        }
        result.write(value.toByteArray(), 0, length);
        return result.toByteArray();
    }


    private static byte[] ocspResponse(int responseStatus) {
        // OCSPResponse ::= SEQUENCE { responseStatus ENUMERATED } with no responseBytes
        return der(0x30, der(0x0a, new byte[] { (byte) responseStatus }));
    }


    private static Object toNativeX509(byte[] der) throws Exception {
        Object derSegment = arenaClass.getMethod("allocateFrom",
                Class.forName("java.lang.foreign.ValueLayout$OfByte"), byte[].class)
                .invoke(classArena, byteLayout, der);
        Object derPointer = arenaClass.getMethod("allocateFrom",
                Class.forName("java.lang.foreign.AddressLayout"), memorySegmentClass)
                .invoke(classArena, addressLayout, derSegment);
        Object x509 = call("d2i_X509", nullSegment, derPointer, Long.valueOf(der.length));
        Assert.assertNotEquals(nullSegment, x509);
        return x509;
    }


    private static Object call(String name, Object... args) throws Exception {
        for (Method method : opensslH.getMethods()) {
            if (method.getName().equals(name) && method.getParameterCount() == args.length) {
                return method.invoke(null, args);
            }
        }
        throw new NoSuchMethodException(name);
    }


    private static MethodHandle downcall(String symbol, Object returnLayout, Object... argumentLayouts)
            throws Exception {
        Class<?> memoryLayoutClass = Class.forName("java.lang.foreign.MemoryLayout");
        Class<?> functionDescriptorClass = Class.forName("java.lang.foreign.FunctionDescriptor");
        Class<?> linkerClass = Class.forName("java.lang.foreign.Linker");
        Class<?> linkerOptionClass = Class.forName("java.lang.foreign.Linker$Option");

        Object layouts = Array.newInstance(memoryLayoutClass, argumentLayouts.length);
        for (int i = 0; i < argumentLayouts.length; i++) {
            Array.set(layouts, i, argumentLayouts[i]);
        }
        Object descriptor;
        if (returnLayout == null) {
            descriptor = functionDescriptorClass.getMethod("ofVoid", layouts.getClass()).invoke(null, layouts);
        } else {
            descriptor = functionDescriptorClass.getMethod("of", memoryLayoutClass, layouts.getClass())
                    .invoke(null, returnLayout, layouts);
        }

        Method findOrThrow = opensslH.getDeclaredMethod("findOrThrow", String.class);
        findOrThrow.setAccessible(true);
        Object address = findOrThrow.invoke(null, symbol);

        Object linker = linkerClass.getMethod("nativeLinker").invoke(null);
        Object options = Array.newInstance(linkerOptionClass, 0);
        return (MethodHandle) linkerClass.getMethod("downcallHandle", memorySegmentClass, functionDescriptorClass,
                options.getClass()).invoke(linker, address, descriptor, options);
    }


    /**
     * Minimal HTTP server that returns, based on the request path, responses an OCSP responder may return when it is
     * not able, or not willing, to provide the status of a certificate.
     */
    private static class OcspResponder extends Thread {

        private final ServerSocket serverSocket;
        private final AtomicInteger requestCount = new AtomicInteger();

        OcspResponder() throws IOException {
            serverSocket = new ServerSocket();
            serverSocket.bind(new InetSocketAddress(HOST, 0));
            setName("OcspResponder");
            setDaemon(true);
        }

        int getPort() {
            return serverSocket.getLocalPort();
        }

        int getRequestCount() {
            return requestCount.get();
        }

        void close() throws IOException {
            serverSocket.close();
        }

        @Override
        public void run() {
            while (!serverSocket.isClosed()) {
                try (Socket socket = serverSocket.accept()) {
                    handle(socket);
                } catch (IOException ioe) {
                    // The server socket has been closed or the client stopped reading the response early
                }
            }
        }

        private void handle(Socket socket) throws IOException {
            socket.setSoTimeout(OCSP_TIMEOUT * 5);
            InputStream is = socket.getInputStream();
            String path = null;
            int contentLength = 0;
            String line;
            while ((line = readLine(is)) != null && line.length() > 0) {
                if (path == null) {
                    // Request line
                    String[] parts = line.split(" ");
                    path = parts.length > 1 ? parts[1] : "";
                } else if (line.toLowerCase(Locale.ENGLISH).startsWith("content-length:")) {
                    contentLength = Integer.parseInt(line.substring("content-length:".length()).trim());
                }
            }
            if (path == null) {
                return;
            }
            // Read and ignore the OCSP request
            for (int i = 0; i < contentLength; i++) {
                if (is.read() < 0) {
                    break;
                }
            }
            requestCount.incrementAndGet();

            String status = "200 OK";
            byte[] body;
            switch (path) {
                case "/httpError":
                    status = "500 Internal Server Error";
                    body = new byte[0];
                    break;
                case "/malformedRequest":
                    body = ocspResponse(OCSP_MALFORMED_REQUEST);
                    break;
                case "/internalError":
                    body = ocspResponse(OCSP_INTERNAL_ERROR);
                    break;
                case "/tryLater":
                    body = ocspResponse(OCSP_TRY_LATER);
                    break;
                case "/sigRequired":
                    body = ocspResponse(OCSP_SIG_REQUIRED);
                    break;
                case "/unauthorized":
                    body = ocspResponse(OCSP_UNAUTHORIZED);
                    break;
                case "/tooLarge":
                    body = new byte[OVERSIZED_RESPONSE_LENGTH];
                    break;
                case "/invalid":
                    body = "This is not an OCSP response".getBytes(StandardCharsets.ISO_8859_1);
                    break;
                default:
                    status = "404 Not Found";
                    body = new byte[0];
            }

            OutputStream os = socket.getOutputStream();
            os.write(("HTTP/1.1 " + status + "\r\n" +
                    "Content-Type: application/ocsp-response\r\n" +
                    "Content-Length: " + body.length + "\r\n" +
                    "Connection: close\r\n" +
                    "\r\n").getBytes(StandardCharsets.ISO_8859_1));
            os.write(body);
            os.flush();
        }

        private static String readLine(InputStream is) throws IOException {
            StringBuilder sb = new StringBuilder();
            int b;
            while ((b = is.read()) >= 0) {
                if (b == '\n') {
                    return sb.toString();
                }
                if (b != '\r') {
                    sb.append((char) b);
                }
            }
            return sb.length() == 0 ? null : sb.toString();
        }
    }
}
