package feat;

import java.io.BufferedReader;
import java.io.ByteArrayInputStream;
import java.io.IOException;
import java.io.InputStreamReader;
import java.io.PrintWriter;
import java.net.InetAddress;
import java.security.KeyStore;
import java.util.Base64;
import javax.net.ssl.KeyManagerFactory;
import javax.net.ssl.SSLContext;
import javax.net.ssl.SSLParameters;
import javax.net.ssl.SSLServerSocket;
import javax.net.ssl.SSLSession;
import javax.net.ssl.SSLSocket;
import javax.net.ssl.TrustManagerFactory;

/** TLS over the loopback interface, with the JDK's own implementation (SunJSSE and the
 *  providers of its algorithms: Java code, run as it is).  The methods take no arguments, so
 *  each is run once: a handshake is a long run in the model.  The key is an Ed25519 one and
 *  the two ends agree on a key with X25519 only: the JDK's code for the curve secp256r1 first
 *  computes a table of multiples of the generator, some 10^9 instructions when no compiler
 *  replaces it. */
public class Tls_ {
    /** A key store (PKCS #12, password "changeit") with one Ed25519 key and its self-signed
     *  certificate for localhost and 127.0.0.1, valid from 2026-11-29 for a hundred years;
     *  made by keytool with one iteration of the password-based functions. */
    static final String STORE =
        "MIIDnwIBAzCCA0oGCSqGSIb3DQEHAaCCAzsEggM3MIIDMzCCAQsGCSqGSIb3DQEHAaCB/QSB+jCB9zCB9AYLKoZIhvcNAQwKAQKg" +
        "gawwgakwZQYJKoZIhvcNAQUNMFgwNwYJKoZIhvcNAQUMMCoEFDlUnjLVqK2c5vZA6ldhgwinYwdMAgEBAgEgMAwGCCqGSIb3DQIJ" +
        "BQAwHQYJYIZIAWUDBAEqBBB9chRHQPCnP0M5slpijbOdBEBJxsCnWsbjKTAHQdZwH1QgAdjMco3KsqeCrfhpZ3BzSWlRpEnRRHgL" +
        "Sym/ZY+f/Ilab1pxAn9+IrSEjSfVH/13MTYwEQYJKoZIhvcNAQkUMQQeAgBrMCEGCSqGSIb3DQEJFTEUBBJUaW1lIDE3OTU5Mzk2" +
        "MjIzOTMwggIgBgkqhkiG9w0BBwagggIRMIICDQIBADCCAgYGCSqGSIb3DQEHATBlBgkqhkiG9w0BBQ0wWDA3BgkqhkiG9w0BBQww" +
        "KgQUh5cLf+S2r1LtUOorBJDNhNnfeSECAQECASAwDAYIKoZIhvcNAgkFADAdBglghkgBZQMEASoEEDGbtsTY7oqVCmJsUjEsjDWA" +
        "ggGQEuy0sq2cjnZdos0n3N+ZDVredDBdnDVQay9otQy8EICkATgg1jWWCDsUjxMm9td27jNP5tNH4w9m9wW3o9qyCoEStBMMGAvZ" +
        "Pt4jF/+PlR7H/B5ae1VmW56Pk1RhVBw3UJlauElAbSOwr2025UmwRcJ15Y7Yr97699h8OqXE7d5I7UfKqF46XgLaQ9dFaKMGTzdy" +
        "JhW4ZmZEtwMrovAyOEZ1YvIBBK+Knzo7zWVBClzwiu/tUpoCplzPJoWyTUfojBk3XeNfx2T5TUPpvZPyFuZsh4Mh9v8z0668DKvf" +
        "0gkFgmK2tQCknDJEwMV6eOZGsP+zCAbI8GdGOJHRF8Hc5UkRUqMZyJREvU6F8R9hcqA9OQutk9vjvhOREgmNh2C5FzlzTkZ4SkKu" +
        "ZRXoGxdyQ+OfJl7hhcCageRs05l9ItVuZKu6HABFvWAm9n7srPQHZd6Q2MQqx/OvwvrXP4EPb+FiZ2f2UuVtpZR45yJhTC86QAgz" +
        "lYCXNstnLYqmNor73tSv84TtPLhp8KpM9RxaMTBMMDEwDQYJYIZIAWUDBAIBBQAEIDz+rqIHsbz+C59NXjzOSKOtJGwPNzcTz6ra" +
        "HAl+ApuWBBT3Jsp5F7j8fbj9S5F1VQou+P1J/AIBAQ==";

    static SSLContext context() throws Exception {
        KeyStore ks = KeyStore.getInstance("PKCS12");
        ks.load(new ByteArrayInputStream(Base64.getDecoder().decode(STORE)), "changeit".toCharArray());
        KeyManagerFactory kmf = KeyManagerFactory.getInstance(KeyManagerFactory.getDefaultAlgorithm());
        kmf.init(ks, "changeit".toCharArray());
        TrustManagerFactory tmf = TrustManagerFactory.getInstance(TrustManagerFactory.getDefaultAlgorithm());
        tmf.init(ks);
        SSLContext ctx = SSLContext.getInstance("TLS");
        ctx.init(kmf.getKeyManagers(), tmf.getTrustManagers(), null);
        return ctx;
    }

    static SSLParameters x25519(SSLParameters p) {
        p.setNamedGroups(new String[] {"x25519"});
        return p;
    }

    /** The key store is read: its entry, the certificate's subject and algorithms. */
    public static String store() throws Exception {
        KeyStore ks = KeyStore.getInstance("PKCS12");
        ks.load(new ByteArrayInputStream(Base64.getDecoder().decode(STORE)), "changeit".toCharArray());
        java.security.cert.X509Certificate c = (java.security.cert.X509Certificate) ks.getCertificate("k");
        return ks.size() + " " + ks.isKeyEntry("k") + " " + c.getSubjectX500Principal().getName() + " " + c.getSigAlgName() + " "
            + c.getPublicKey().getAlgorithm() + " " + ks.getKey("k", "changeit".toCharArray()).getAlgorithm() + " " + c.getSubjectAlternativeNames();
    }

    /** A connection: the handshake, a line each way. */
    public static String echo() throws Exception {
        return echo(context(), context(), null);
    }

    /** The same with the protocol before: another handshake, another key schedule. */
    public static String tls12() throws Exception {
        return echo(context(), context(), "TLSv1.2");
    }

    /** A client that trusts nobody: the handshake fails at the server's certificate. */
    public static String untrusted() throws Exception {
        KeyStore empty = KeyStore.getInstance("PKCS12");
        empty.load(null, null);
        TrustManagerFactory tmf = TrustManagerFactory.getInstance(TrustManagerFactory.getDefaultAlgorithm());
        tmf.init(empty);
        SSLContext client = SSLContext.getInstance("TLS");
        client.init(null, tmf.getTrustManagers(), null);
        try {
            return echo(context(), client, null);
        } catch (javax.net.ssl.SSLException e) {
            return e.getClass().getSimpleName() + ": " + e.getMessage();
        }
    }

    static String echo(SSLContext ctx, SSLContext clientCtx, String protocol) throws Exception {
        try (SSLServerSocket server = (SSLServerSocket) ctx.getServerSocketFactory().createServerSocket(0, 1, InetAddress.getLoopbackAddress())) {
            Thread t = new Thread(() -> {
                try (SSLSocket s = (SSLSocket) server.accept()) {
                    BufferedReader in = new BufferedReader(new InputStreamReader(s.getInputStream()));
                    PrintWriter out = new PrintWriter(s.getOutputStream(), true);
                    out.println(in.readLine().toUpperCase());
                } catch (IOException e) {
                    // (the client broke the handshake off — it says why —: an alert arrives, or
                    // the connection is gone when the server writes)
                }
            });
            server.setSSLParameters(x25519(server.getSSLParameters()));
            t.start();
            try (SSLSocket c = (SSLSocket) clientCtx.getSocketFactory().createSocket(InetAddress.getLoopbackAddress(), server.getLocalPort())) {
                c.setSSLParameters(x25519(c.getSSLParameters()));
                if (protocol != null) c.setEnabledProtocols(new String[] {protocol});
                try {
                    c.startHandshake();
                } catch (IOException e) {
                    c.close();
                    t.join();
                    throw e;
                }
                SSLSession session = c.getSession();
                PrintWriter out = new PrintWriter(c.getOutputStream(), true);
                out.println("hello over tls");
                String back = new BufferedReader(new InputStreamReader(c.getInputStream())).readLine();
                t.join();
                return session.getProtocol() + " " + session.getCipherSuite() + " " + session.getPeerPrincipal().getName() + " " + back;
            }
        }
    }

    /** HTTPS: the JDK's server (TLS by SSLEngine, over channels) and HttpsURLConnection (the
     *  name in the certificate is checked against the address). */
    public static String https() throws Exception {
        SSLContext ctx = context();
        com.sun.net.httpserver.HttpsServer server = com.sun.net.httpserver.HttpsServer.create(
            new java.net.InetSocketAddress(InetAddress.getLoopbackAddress(), 0), 0);
        server.setHttpsConfigurator(new com.sun.net.httpserver.HttpsConfigurator(ctx) {
            @Override public void configure(com.sun.net.httpserver.HttpsParameters params) {
                params.setSSLParameters(x25519(ctx.getDefaultSSLParameters()));
            }
        });
        server.createContext("/secret", ex -> {
            byte[] body = ("over " + ex.getProtocol() + " to " + ex.getRequestURI()).getBytes();
            ex.sendResponseHeaders(200, body.length);
            try (var os = ex.getResponseBody()) { os.write(body); }
        });
        server.start();
        try {
            java.net.URL url = new java.net.URI("https://127.0.0.1:" + server.getAddress().getPort() + "/secret?q=1").toURL();
            javax.net.ssl.HttpsURLConnection c = (javax.net.ssl.HttpsURLConnection) url.openConnection(java.net.Proxy.NO_PROXY);
            javax.net.ssl.SSLSocketFactory f = ctx.getSocketFactory();
            c.setSSLSocketFactory(new javax.net.ssl.SSLSocketFactory() {
                SSLSocket only(java.net.Socket s) { SSLSocket x = (SSLSocket) s; x.setSSLParameters(x25519(x.getSSLParameters())); return x; }
                @Override public String[] getDefaultCipherSuites() { return f.getDefaultCipherSuites(); }
                @Override public String[] getSupportedCipherSuites() { return f.getSupportedCipherSuites(); }
                @Override public java.net.Socket createSocket(java.net.Socket s, String host, int port, boolean autoClose) throws IOException { return only(f.createSocket(s, host, port, autoClose)); }
                @Override public java.net.Socket createSocket() throws IOException { return only(f.createSocket()); }
                @Override public java.net.Socket createSocket(String host, int port) throws IOException { return only(f.createSocket(host, port)); }
                @Override public java.net.Socket createSocket(String host, int port, InetAddress local, int localPort) throws IOException { return only(f.createSocket(host, port, local, localPort)); }
                @Override public java.net.Socket createSocket(InetAddress host, int port) throws IOException { return only(f.createSocket(host, port)); }
                @Override public java.net.Socket createSocket(InetAddress host, int port, InetAddress local, int localPort) throws IOException { return only(f.createSocket(host, port, local, localPort)); }
            });
            int code = c.getResponseCode();
            String body = new String(c.getInputStream().readAllBytes());
            String suite = c.getCipherSuite();
            String peer = c.getPeerPrincipal().getName();
            c.disconnect();
            return code + " " + body + " " + suite + " " + peer;
        } finally {
            server.stop(0);
        }
    }
}
