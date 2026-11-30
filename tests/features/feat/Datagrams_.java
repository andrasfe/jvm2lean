package feat;

import java.net.BindException;
import java.net.DatagramPacket;
import java.net.DatagramSocket;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.PortUnreachableException;
import java.net.SocketAddress;
import java.net.SocketException;
import java.net.SocketTimeoutException;
import java.net.StandardSocketOptions;
import java.nio.ByteBuffer;
import java.nio.channels.DatagramChannel;
import java.nio.channels.SelectionKey;
import java.nio.channels.Selector;
import java.nio.charset.StandardCharsets;

/** Datagram sockets on the loopback interface: java.net.DatagramSocket and
 *  java.nio.channels.DatagramChannel. */
public class Datagrams_ {
    static final InetAddress LOOP = InetAddress.getLoopbackAddress();

    static byte[] bytes(String s) { return s.getBytes(StandardCharsets.UTF_8); }

    static String text(DatagramPacket p) { return new String(p.getData(), p.getOffset(), p.getLength(), StandardCharsets.UTF_8); }

    /** One thread, two sockets: a datagram and its answer. */
    public static String pingPong(int a) throws Exception {
        try (DatagramSocket one = new DatagramSocket(0, LOOP); DatagramSocket two = new DatagramSocket(0, LOOP)) {
            byte[] out = bytes("ping " + a);
            one.send(new DatagramPacket(out, out.length, LOOP, two.getLocalPort()));
            DatagramPacket in = new DatagramPacket(new byte[64], 64);
            two.receive(in);
            String got = text(in);
            boolean from = in.getPort() == one.getLocalPort() && in.getAddress().equals(LOOP);
            byte[] back = bytes(got.toUpperCase() + "!");
            two.send(new DatagramPacket(back, back.length, in.getSocketAddress()));
            DatagramPacket in2 = new DatagramPacket(new byte[64], 64);
            one.receive(in2);
            return got + " " + from + " " + text(in2) + " " + in2.getLength() + " " + (in2.getPort() == two.getLocalPort())
                + " " + one.getLocalAddress() + " " + one.isBound() + " " + one.isConnected() + " " + (one.getLocalPort() != two.getLocalPort());
        }
    }

    /** What does not fit into the packet is dropped; the next datagram is whole; an empty datagram. */
    public static String truncate(int a) throws Exception {
        try (DatagramSocket one = new DatagramSocket(0, LOOP); DatagramSocket two = new DatagramSocket(0, LOOP)) {
            int n = 20 + Math.floorMod(a, 50);
            byte[] big = new byte[n];
            for (int i = 0; i < n; i++) big[i] = (byte) ('a' + i % 26);
            SocketAddress to = two.getLocalSocketAddress();
            one.send(new DatagramPacket(big, n, to));
            one.send(new DatagramPacket(bytes("next"), 4, to));
            one.send(new DatagramPacket(new byte[0], 0, to));
            one.send(new DatagramPacket(bytes("last"), 4, to));
            DatagramPacket p = new DatagramPacket(new byte[10], 10);
            two.receive(p);
            String first = text(p) + "/" + p.getLength();
            p = new DatagramPacket(new byte[10], 10);
            two.receive(p);
            String second = text(p) + "/" + p.getLength();
            two.receive(p);
            String third = text(p) + "/" + p.getLength();
            two.receive(p);
            return first + " " + second + " " + third + " " + text(p) + "/" + p.getLength();
        }
    }

    /** Nothing arrives: the time-out. */
    public static String timeout(int a) throws Exception {
        try (DatagramSocket s = new DatagramSocket(0, LOOP)) {
            s.setSoTimeout(20 + Math.floorMod(a, 10));
            try {
                s.receive(new DatagramPacket(new byte[8], 8));
                return "received";
            } catch (SocketTimeoutException e) {
                return e.getMessage() + " " + s.getSoTimeout() + " " + s.isClosed();
            }
        }
    }

    /** A thread that waits for datagrams and answers them. */
    public static String threads(int a) throws Exception {
        try (DatagramSocket server = new DatagramSocket(0, LOOP); DatagramSocket client = new DatagramSocket(0, LOOP)) {
            int rounds = 1 + Math.floorMod(a, 3);
            Thread t = new Thread(() -> {
                try {
                    for (int i = 0; i < rounds; i++) {
                        DatagramPacket p = new DatagramPacket(new byte[32], 32);
                        server.receive(p);
                        byte[] r = bytes("re:" + text(p));
                        server.send(new DatagramPacket(r, r.length, p.getSocketAddress()));
                    }
                } catch (Exception e) {
                    throw new RuntimeException(e);
                }
            });
            t.start();
            StringBuilder sb = new StringBuilder();
            for (int i = 0; i < rounds; i++) {
                byte[] m = bytes("m" + i + "." + a);
                client.send(new DatagramPacket(m, m.length, LOOP, server.getLocalPort()));
                DatagramPacket p = new DatagramPacket(new byte[32], 32);
                client.receive(p);
                sb.append(text(p)).append(' ');
            }
            t.join();
            return sb.toString().trim();
        }
    }

    /** A connected socket takes the datagrams of its peer only. */
    public static String connected(int a) throws Exception {
        try (DatagramSocket one = new DatagramSocket(0, LOOP); DatagramSocket two = new DatagramSocket(0, LOOP);
             DatagramSocket other = new DatagramSocket(0, LOOP)) {
            one.connect(LOOP, two.getLocalPort());
            byte[] x = bytes("stranger " + a), y = bytes("peer " + a);
            other.send(new DatagramPacket(x, x.length, LOOP, one.getLocalPort()));
            two.send(new DatagramPacket(y, y.length, LOOP, one.getLocalPort()));
            DatagramPacket p = new DatagramPacket(new byte[32], 32);
            one.receive(p);
            String got = text(p);
            one.setSoTimeout(30);
            String more;
            try {
                one.receive(p);
                more = "another: " + text(p);
            } catch (SocketTimeoutException e) {
                more = "nothing more";
            }
            String wrong;
            try {
                one.send(new DatagramPacket(x, x.length, LOOP, other.getLocalPort()));
                wrong = "sent";
            } catch (IllegalArgumentException e) {
                wrong = "refused";
            }
            byte[] z = bytes("to peer");
            one.send(new DatagramPacket(z, z.length));
            two.receive(p);
            boolean port = one.getPort() == two.getLocalPort();
            one.disconnect();
            return got + " | " + more + " | " + wrong + " | " + text(p) + " " + port + " " + one.isConnected() + " " + one.getPort()
                + " " + one.getInetAddress() + " " + one.getLocalAddress();
        }
    }

    /** A datagram to a port nobody has, from a connected socket: the system says so. */
    public static String unreachable(int a) throws Exception {
        int dead;
        try (DatagramSocket gone = new DatagramSocket(0, LOOP)) { dead = gone.getLocalPort(); }
        try (DatagramSocket s = new DatagramSocket(0, LOOP)) {
            s.connect(LOOP, dead);
            s.setSoTimeout(5000);
            byte[] m = bytes("anyone? " + a);
            s.send(new DatagramPacket(m, m.length));
            try {
                s.receive(new DatagramPacket(new byte[8], 8));
                return "received";
            } catch (PortUnreachableException e) {
                return "unreachable " + e.getMessage();
            } catch (SocketTimeoutException e) {
                return "silence";
            }
        }
    }

    /** Two sockets cannot have one port. */
    public static String conflict(int a) throws Exception {
        try (DatagramSocket one = new DatagramSocket(0, LOOP)) {
            try (DatagramSocket two = new DatagramSocket(one.getLocalPort(), LOOP)) {
                return "bound twice";
            } catch (BindException e) {
                // a stream socket may have the port of a datagram socket
                try (java.net.ServerSocket tcp = new java.net.ServerSocket()) {
                    String same;
                    try {
                        tcp.bind(new InetSocketAddress(LOOP, one.getLocalPort()));
                        same = "tcp " + (tcp.getLocalPort() == one.getLocalPort());
                    } catch (BindException e2) {
                        same = "tcp in use";
                    }
                    return e.getMessage() + " | " + same;
                }
            }
        }
    }

    /** A datagram of more bytes than the system sends in one. */
    public static String big(int a) throws Exception {
        try (DatagramSocket one = new DatagramSocket(0, LOOP); DatagramSocket two = new DatagramSocket(0, LOOP)) {
            byte[] m = new byte[1000 + Math.floorMod(a, 1000)];
            for (int i = 0; i < m.length; i++) m[i] = (byte) (i * 31 + a);
            one.send(new DatagramPacket(m, m.length, two.getLocalSocketAddress()));
            DatagramPacket p = new DatagramPacket(new byte[4000], 4000);
            two.receive(p);
            boolean same = p.getLength() == m.length && java.util.Arrays.equals(m, java.util.Arrays.copyOf(p.getData(), p.getLength()));
            String huge;
            try {
                one.send(new DatagramPacket(new byte[70000], 70000, two.getLocalSocketAddress()));
                huge = "sent";
            } catch (SocketException e) {
                huge = e.getClass().getSimpleName() + ": " + e.getMessage();
            } catch (IllegalArgumentException e) {
                huge = "illegal";
            }
            return p.getLength() + " " + same + " " + huge;
        }
    }

    /** DatagramChannel: without blocking, connected, and after a disconnect. */
    public static String channel(int a) throws Exception {
        try (DatagramChannel one = DatagramChannel.open(); DatagramChannel two = DatagramChannel.open()) {
            one.bind(new InetSocketAddress(LOOP, 0));
            two.bind(new InetSocketAddress(LOOP, 0));
            two.configureBlocking(false);
            ByteBuffer buf = ByteBuffer.allocate(32);
            String none = String.valueOf(two.receive(buf));
            int sent = one.send(ByteBuffer.wrap(bytes("ch " + a)), two.getLocalAddress());
            // (a datagram takes its time, even to the same machine; and it may never come)
            SocketAddress from;
            int looks = 0;
            do {
                from = two.receive(buf);
                if (from == null) Thread.sleep(1);
            } while (from == null && ++looks < 3000);
            if (from == null) return "lost";
            buf.flip();
            String got = StandardCharsets.UTF_8.decode(buf).toString();
            boolean sender = from.equals(one.getLocalAddress());
            two.configureBlocking(true);
            two.connect(one.getLocalAddress());
            one.connect(two.getLocalAddress());
            int w = one.write(ByteBuffer.wrap(bytes("written")));
            ByteBuffer direct = ByteBuffer.allocateDirect(4);
            int r = two.read(direct);
            direct.flip();
            String part = StandardCharsets.UTF_8.decode(direct).toString();
            SocketAddress before = one.getLocalAddress();
            one.disconnect();
            return none + " " + sent + " " + got + " " + sender + " " + w + " " + r + " " + part + " " + two.isConnected() + " "
                + one.isConnected() + " " + before.equals(one.getLocalAddress()) + " " + (one.getRemoteAddress() == null);
        }
    }

    /** A socket bound to the wildcard address has the loopback address while it is connected
     *  to it, and the wildcard address again after the disconnect (where the system does not
     *  give it back, the JDK makes a new socket in its place). */
    public static String rebound(int a) throws Exception {
        try (DatagramChannel one = DatagramChannel.open(); DatagramChannel two = DatagramChannel.open()) {
            one.bind(new InetSocketAddress(0));
            two.bind(new InetSocketAddress(LOOP, 0));
            one.setOption(StandardSocketOptions.SO_BROADCAST, true);
            InetSocketAddress before = (InetSocketAddress) one.getLocalAddress();
            one.connect(two.getLocalAddress());
            InetSocketAddress during = (InetSocketAddress) one.getLocalAddress();
            one.disconnect();
            InetSocketAddress after = (InetSocketAddress) one.getLocalAddress();
            one.send(ByteBuffer.wrap(bytes("after " + a)), two.getLocalAddress());
            ByteBuffer buf = ByteBuffer.allocate(32);
            InetSocketAddress from = (InetSocketAddress) two.receive(buf);
            buf.flip();
            return before.getAddress().isAnyLocalAddress() + " " + during.getAddress().isLoopbackAddress() + " "
                + (during.getPort() == before.getPort()) + " " + after.equals(before) + " " + one.getOption(StandardSocketOptions.SO_BROADCAST)
                + " " + StandardCharsets.UTF_8.decode(buf) + " " + (from.getPort() == before.getPort()) + " " + one.isOpen();
        }
    }

    /** A group: a datagram sent to it by the loopback interface comes to its members there,
     *  not to a socket that has left it. */
    public static String group(int a) throws Exception {
        java.net.NetworkInterface lo = java.net.NetworkInterface.getByInetAddress(LOOP);
        InetAddress g = InetAddress.getByName("239.7.7." + (1 + Math.floorMod(a, 200)));
        try (DatagramChannel rx = DatagramChannel.open(java.net.StandardProtocolFamily.INET);
             DatagramChannel other = DatagramChannel.open(java.net.StandardProtocolFamily.INET);
             DatagramChannel tx = DatagramChannel.open(java.net.StandardProtocolFamily.INET)) {
            rx.bind(new InetSocketAddress(0));
            other.bind(new InetSocketAddress(0));
            int port = ((InetSocketAddress) rx.getLocalAddress()).getPort();
            java.nio.channels.MembershipKey key = rx.join(g, lo);
            java.nio.channels.MembershipKey gone = other.join(g, lo);
            gone.drop();
            tx.setOption(StandardSocketOptions.IP_MULTICAST_IF, lo);
            tx.send(ByteBuffer.wrap(bytes("to all " + a)), new InetSocketAddress(g, port));
            DatagramSocket s = rx.socket();
            s.setSoTimeout(5000);
            DatagramPacket p = new DatagramPacket(new byte[32], 32);
            String got;
            try {
                s.receive(p);
                got = text(p) + " from " + p.getAddress();
            } catch (SocketTimeoutException e) {
                got = "silence";
            }
            boolean member = key.isValid() && key.group().equals(g) && key.networkInterface().equals(lo);
            key.drop();
            return lo.isLoopback() + " " + got + " " + member + " " + key.isValid() + " " + gone.isValid() + " "
                + (tx.getOption(StandardSocketOptions.IP_MULTICAST_IF) != null) + " " + lo.supportsMulticast();
        }
    }

    /** Several buffers in one datagram, and one datagram into several buffers. */
    public static String scatter(int a) throws Exception {
        try (DatagramChannel one = DatagramChannel.open(); DatagramChannel two = DatagramChannel.open()) {
            one.bind(new InetSocketAddress(LOOP, 0));
            two.bind(new InetSocketAddress(LOOP, 0));
            one.connect(two.getLocalAddress());
            two.connect(one.getLocalAddress());
            long w = one.write(new ByteBuffer[] {ByteBuffer.wrap(bytes("head-")), ByteBuffer.wrap(bytes("body" + a)), ByteBuffer.wrap(bytes("-tail"))});
            ByteBuffer x = ByteBuffer.allocate(3), y = ByteBuffer.allocate(4), z = ByteBuffer.allocate(40);
            long r = two.read(new ByteBuffer[] {x, y, z});
            x.flip(); y.flip(); z.flip();
            return w + " " + r + " " + StandardCharsets.UTF_8.decode(x) + "|" + StandardCharsets.UTF_8.decode(y) + "|" + StandardCharsets.UTF_8.decode(z);
        }
    }

    /** A selector waits for a datagram another thread sends. */
    public static String selector(int a) throws Exception {
        try (DatagramChannel in = DatagramChannel.open(); DatagramChannel out = DatagramChannel.open(); Selector sel = Selector.open()) {
            in.bind(new InetSocketAddress(LOOP, 0));
            in.configureBlocking(false);
            SelectionKey key = in.register(sel, SelectionKey.OP_READ);
            int idle = sel.selectNow();
            SocketAddress to = in.getLocalAddress();
            Thread t = new Thread(() -> {
                try {
                    out.send(ByteBuffer.wrap(bytes("selected " + a)), to);
                } catch (Exception e) {
                    throw new RuntimeException(e);
                }
            });
            t.start();
            int n = sel.select();
            boolean readable = key.isReadable() && sel.selectedKeys().contains(key);
            ByteBuffer buf = ByteBuffer.allocate(32);
            SocketAddress from = in.receive(buf);
            buf.flip();
            t.join();
            return idle + " " + n + " " + readable + " " + StandardCharsets.UTF_8.decode(buf) + " " + (from != null) + " "
                + sel.provider().getClass().getSimpleName();
        }
    }

    /** A member of a group that blocks a source does not get that source's datagrams, until it
     *  unblocks it. */
    public static String blocked(int a) throws Exception {
        java.net.NetworkInterface lo = java.net.NetworkInterface.getByInetAddress(LOOP);
        InetAddress g = InetAddress.getByName("239.7.8." + (1 + Math.floorMod(a, 200)));
        try (DatagramChannel rx = DatagramChannel.open(java.net.StandardProtocolFamily.INET);
             DatagramChannel tx = DatagramChannel.open(java.net.StandardProtocolFamily.INET)) {
            rx.bind(new InetSocketAddress(0));
            int port = ((InetSocketAddress) rx.getLocalAddress()).getPort();
            java.nio.channels.MembershipKey key = rx.join(g, lo);
            tx.setOption(StandardSocketOptions.IP_MULTICAST_IF, lo);
            DatagramSocket s = rx.socket();
            s.setSoTimeout(300);
            StringBuilder sb = new StringBuilder();
            for (int round = 0; round < 3; round++) {
                if (round == 1) key.block(LOOP);
                if (round == 2) key.unblock(LOOP);
                tx.send(ByteBuffer.wrap(bytes("round " + round + " " + a)), new InetSocketAddress(g, port));
                DatagramPacket p = new DatagramPacket(new byte[32], 32);
                try {
                    s.receive(p);
                    sb.append(text(p));
                } catch (SocketTimeoutException e) {
                    sb.append("silence");
                }
                sb.append(" | ");
            }
            String twice;
            try {
                key.block(LOOP);
                key.block(LOOP);
                key.unblock(LOOP);
                key.unblock(LOOP);
                twice = "unblocked twice";
            } catch (IllegalStateException e) {
                twice = e.getClass().getSimpleName();
            }
            return sb + twice + " " + key.isValid();
        }
    }

    /** A second socket at the address of a bound one: the address is in use unless both sockets
     *  allow its reuse (neither does, the first only, the second only; with both the two share
     *  the address the way the system has it, which the model does not answer). */
    public static String reuse(int a) throws Exception {
        StringBuilder sb = new StringBuilder();
        for (int c = 0; c < 3; c++) {
            try (DatagramSocket one = new DatagramSocket(null); DatagramSocket two = new DatagramSocket(null)) {
                one.setReuseAddress((c & 1) != 0);
                two.setReuseAddress((c & 2) != 0);
                one.bind(new InetSocketAddress(LOOP, 0));
                try {
                    two.bind(new InetSocketAddress(LOOP, one.getLocalPort()));
                    sb.append("both ");
                } catch (BindException e) {
                    sb.append("in use (").append(e.getMessage()).append(") ");
                }
            }
        }
        return sb.append(a).toString();
    }

    /** Options: what the program sets is there (for those that are switches). */
    public static String options(int a) throws Exception {
        try (DatagramSocket s = new DatagramSocket(null)) {
            boolean b0 = s.getBroadcast();
            s.setBroadcast(a % 2 == 0);
            s.setReuseAddress(a % 3 == 0);
            boolean bound0 = s.isBound();
            s.bind(new InetSocketAddress(LOOP, 0));
            try (DatagramChannel c = DatagramChannel.open()) {
                c.setOption(StandardSocketOptions.SO_BROADCAST, a % 2 != 0);
                return b0 + " " + s.getBroadcast() + " " + s.getReuseAddress() + " " + bound0 + " " + s.isBound() + " "
                    + c.getOption(StandardSocketOptions.SO_BROADCAST) + " " + (c.getLocalAddress() == null) + " " + c.supportedOptions().contains(StandardSocketOptions.SO_SNDBUF);
            }
        }
    }
}
