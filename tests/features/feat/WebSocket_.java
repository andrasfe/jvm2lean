package feat;

import java.io.ByteArrayOutputStream;
import java.io.InputStream;
import java.io.OutputStream;
import java.net.InetAddress;
import java.net.ServerSocket;
import java.net.Socket;
import java.net.URI;
import java.net.http.HttpClient;
import java.net.http.WebSocket;
import java.nio.ByteBuffer;
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.util.Base64;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.CompletionStage;
import java.util.concurrent.TimeUnit;

/** The JDK's WebSocket client, against a server written here on a socket (the JDK has none):
 *  the opening handshake, messages in both directions, ping and pong, the closing one. */
public class WebSocket_ {
    static String line(InputStream in) throws Exception {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        for (int c; (c = in.read()) >= 0 && c != '\n'; ) {
            if (c != '\r') b.write(c);
        }
        return b.toString(StandardCharsets.ISO_8859_1);
    }

    /** One frame from a client: {opcode}, payload (unmasked here). */
    static Object[] frame(InputStream in) throws Exception {
        int b0 = in.read(), b1 = in.read();
        int len = b1 & 0x7F;
        if (len == 126) len = (in.read() << 8) | in.read();
        byte[] mask = in.readNBytes(4);
        byte[] data = in.readNBytes(len);
        for (int i = 0; i < data.length; i++) data[i] ^= mask[i & 3];
        return new Object[] {(b0 & 0x0F) | ((b1 & 0x80) << 1) | ((b0 & 0x80) << 2), data};
    }

    static void send(OutputStream out, int opcode, byte[] data) throws Exception {
        out.write(0x80 | opcode);
        out.write(data.length);
        out.write(data);
        out.flush();
    }

    /** The server: one connection; what it saw goes to `log`. */
    static void serve(ServerSocket server, StringBuffer log) {
        try (Socket s = server.accept()) {
            InputStream in = s.getInputStream();
            OutputStream out = s.getOutputStream();
            String request = line(in), key = null, protocols = null;
            for (String h; !(h = line(in)).isEmpty(); ) {
                String l = h.toLowerCase();
                if (l.startsWith("sec-websocket-key:")) key = h.substring(h.indexOf(':') + 1).trim();
                if (l.startsWith("sec-websocket-protocol:")) protocols = h.substring(h.indexOf(':') + 1).trim();
            }
            log.append(request).append(" [").append(protocols).append("] ");
            String accept = Base64.getEncoder().encodeToString(MessageDigest.getInstance("SHA-1")
                .digest((key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").getBytes(StandardCharsets.ISO_8859_1)));
            out.write(("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: " + accept
                + "\r\nSec-WebSocket-Protocol: chat\r\n\r\n").getBytes(StandardCharsets.ISO_8859_1));
            out.flush();
            for (;;) {
                Object[] f = frame(in);
                int op = (Integer) f[0] & 0x0F;
                byte[] data = (byte[]) f[1];
                log.append(Integer.toHexString((Integer) f[0])).append(':').append(data.length).append(' ');
                if (op == 1) {
                    send(out, 1, ("echo " + new String(data, StandardCharsets.UTF_8)).getBytes(StandardCharsets.UTF_8));
                } else if (op == 2) {
                    send(out, 2, data);
                    send(out, 9, new byte[] {7});
                } else if (op == 8) {
                    send(out, 8, data);
                    break;
                }
            }
        } catch (Exception e) {
            log.append("server: ").append(e);
        }
    }

    static class Listener implements WebSocket.Listener {
        final StringBuffer log = new StringBuffer();
        final CompletableFuture<String> closed = new CompletableFuture<>();
        final CompletableFuture<String> text = new CompletableFuture<>(), binary = new CompletableFuture<>(), ping = new CompletableFuture<>();
        @Override public void onOpen(WebSocket ws) {
            log.append("open ").append(ws.getSubprotocol()).append(' ');
            ws.request(1);
        }
        @Override public CompletionStage<?> onText(WebSocket ws, CharSequence data, boolean last) {
            text.complete(data + " " + last);
            ws.request(1);
            return null;
        }
        @Override public CompletionStage<?> onBinary(WebSocket ws, ByteBuffer data, boolean last) {
            binary.complete(data.remaining() + " " + data.get(0) + " " + last);
            ws.request(1);
            return null;
        }
        @Override public CompletionStage<?> onPing(WebSocket ws, ByteBuffer message) {
            ping.complete("ping " + message.remaining());
            ws.request(1);
            return null;
        }
        @Override public CompletionStage<?> onClose(WebSocket ws, int status, String reason) {
            closed.complete(status + " " + reason);
            return null;
        }
        @Override public void onError(WebSocket ws, Throwable error) {
            closed.complete("error " + error);
        }
    }

    public static String chat(int a) throws Exception {
        StringBuffer seen = new StringBuffer();
        try (ServerSocket server = new ServerSocket(0, 1, InetAddress.getLoopbackAddress())) {
            Thread t = new Thread(() -> serve(server, seen), "ws-server");
            t.setDaemon(true);
            t.start();
            Listener l = new Listener();
            try (HttpClient client = HttpClient.newHttpClient()) {
                WebSocket ws = client.newWebSocketBuilder().subprotocols("chat", "other")
                    .buildAsync(URI.create("ws://127.0.0.1:" + server.getLocalPort() + "/talk?x=" + (a & 3)), l).get(30, TimeUnit.SECONDS);
                ws.sendText("hello " + (a & 3), true).get(30, TimeUnit.SECONDS);
                String text = l.text.get(30, TimeUnit.SECONDS);
                ws.sendBinary(ByteBuffer.wrap(new byte[] {(byte) a, 2, 3}), true).get(30, TimeUnit.SECONDS);
                String binary = l.binary.get(30, TimeUnit.SECONDS);
                String ping = l.ping.get(30, TimeUnit.SECONDS);
                ws.sendClose(WebSocket.NORMAL_CLOSURE, "bye").get(30, TimeUnit.SECONDS);
                String closed = l.closed.get(30, TimeUnit.SECONDS);
                t.join(30000);
                // (the client answers the ping by itself, if it gets to it before it closes: the
                // server's account of the frames is given without that pong)
                String frames = seen.toString();
                return l.log + "| " + text + " | " + binary + " | " + ping + " | " + closed + " | " + ws.isOutputClosed() + " " + frames.replace("30a:1 ", "");
            }
        }
    }
}
