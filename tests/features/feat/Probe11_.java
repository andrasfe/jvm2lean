package feat;

import java.io.IOException;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.StandardProtocolFamily;
import java.net.UnixDomainSocketAddress;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.channels.Pipe;
import java.nio.channels.SelectionKey;
import java.nio.channels.Selector;
import java.nio.channels.ServerSocketChannel;
import java.nio.channels.SocketChannel;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;

/**
 * Channels beside files and TCP: pipes, bytes moved from one channel to another, sockets of
 * the Unix domain, selectors in the states a program seldom leaves them in.
 */
public class Probe11_ {
    private static String of(Throwable e) {
        return e.getClass().getSimpleName() + ":" + e.getMessage();
    }

    /** A pipe: what is written is read, in order; its end; an end that does not wait. */
    public static String pipes(int a) throws IOException {
        Pipe pipe = Pipe.open();
        StringBuilder sb = new StringBuilder();
        Pipe.SinkChannel sink = pipe.sink();
        Pipe.SourceChannel source = pipe.source();
        sb.append(sink.write(ByteBuffer.wrap(("pipe" + (a & 7)).getBytes()))).append(sink.write(new ByteBuffer[] {ByteBuffer.wrap("ab".getBytes()), ByteBuffer.wrap("c".getBytes())}));
        ByteBuffer in = ByteBuffer.allocate(6);
        sb.append(' ').append(source.read(in)).append(new String(in.array(), 0, in.position()));
        in.clear();
        source.configureBlocking(false);
        sb.append(' ').append(source.read(in)).append(source.read(in)).append(source.isBlocking()).append(sink.isBlocking());
        try (Selector selector = Selector.open()) {
            SelectionKey key = source.register(selector, SelectionKey.OP_READ);
            sb.append(' ').append(selector.selectNow()).append(key.isReadable());
            sink.write(ByteBuffer.wrap(new byte[] {1}));
            sb.append(selector.select(1000)).append(key.isReadable()).append(key.readyOps()).append(selector.selectedKeys().size());
            try {
                source.register(selector, SelectionKey.OP_WRITE);
            } catch (IllegalArgumentException e) {
                sb.append(" notWritable");
            }
            sb.append(source.validOps()).append(sink.validOps());
        }
        sink.close();
        in.clear();
        source.configureBlocking(true);
        sb.append(' ').append(source.read(in)).append(source.read(in)).append(sink.isOpen()).append(source.isOpen());
        try {
            sink.write(ByteBuffer.allocate(1));
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        source.close();
        Pipe second = Pipe.open();
        second.source().close();
        try {
            sb.append(' ').append(second.sink().write(ByteBuffer.allocate(1)));
        } catch (IOException e) {
            sb.append(' ').append(of(e));
        }
        second.sink().close();
        return sb.toString();
    }

    /** Bytes moved between channels: from a place in a file, more than there are, to a pipe,
     *  from a pipe, into the middle of a file. */
    public static String moved(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("moved" + (a & 7)));
        Path from = Files.writeString(base.resolve("from"), "0123456789" + (a & 7));
        StringBuilder sb = new StringBuilder();
        try (FileChannel src = FileChannel.open(from, StandardOpenOption.READ);
             FileChannel dst = FileChannel.open(base.resolve("to"), StandardOpenOption.CREATE, StandardOpenOption.WRITE, StandardOpenOption.READ)) {
            sb.append(src.transferTo(2, 4, dst)).append(src.position()).append(dst.position()).append(dst.size());
            sb.append(' ').append(src.transferTo(8, 100, dst)).append(dst.size()).append(src.transferTo(50, 5, dst)).append(src.transferTo(0, 0, dst));
            src.position(1);
            sb.append(' ').append(dst.transferFrom(src, 20, 3)).append(dst.size()).append(src.position()).append(dst.position());
            sb.append(' ').append(dst.transferFrom(src, 2, 3)).append(dst.size()).append(src.position());
            sb.append(' ').append(dst.transferFrom(src, 0, 100)).append(src.position()).append(dst.transferFrom(src, 0, 100));
            try {
                src.transferTo(-1, 1, dst);
            } catch (IllegalArgumentException e) {
                sb.append(" negative");
            }
            try {
                dst.transferTo(0, 1, src);
            } catch (RuntimeException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
            Pipe pipe = Pipe.open();
            sb.append(' ').append(src.transferTo(3, 5, pipe.sink()));
            pipe.sink().close();
            sb.append(dst.transferFrom(pipe.source(), 1, 3)).append(dst.transferFrom(pipe.source(), 40, 10)).append(dst.transferFrom(pipe.source(), 0, 10));
            pipe.source().close();
            sb.append(dst.size());
        }
        return sb.append(' ').append(Files.readString(base.resolve("to")).replace('\0', '.')).toString();
    }

    /** Sockets named by a file: the file is there while the socket is bound, and after; a name
     *  that is taken; nobody who listens. */
    public static String unixSockets(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("us" + (a & 7)));
        Path name = base.resolve("sock");
        UnixDomainSocketAddress at = UnixDomainSocketAddress.of(name);
        StringBuilder sb = new StringBuilder();
        try (SocketChannel nobody = SocketChannel.open(StandardProtocolFamily.UNIX)) {
            nobody.connect(at);
            sb.append("connected");
        } catch (IOException e) {
            sb.append(e.getClass().getSimpleName());
        }
        try (ServerSocketChannel server = ServerSocketChannel.open(StandardProtocolFamily.UNIX)) {
            sb.append(' ').append(server.getLocalAddress() == null);
            server.bind(at);
            sb.append(Files.exists(name)).append(Files.isRegularFile(name)).append(Files.isDirectory(name)).append(server.getLocalAddress());
            try (ServerSocketChannel other = ServerSocketChannel.open(StandardProtocolFamily.UNIX)) {
                other.bind(at);
                sb.append(" bound twice");
            } catch (IOException e) {
                sb.append(' ').append(of(e));
            }
            try (SocketChannel client = SocketChannel.open(StandardProtocolFamily.UNIX)) {
                sb.append(' ').append(client.connect(at));
                try (SocketChannel peer = server.accept()) {
                    client.write(ByteBuffer.wrap(("unix" + (a & 7)).getBytes()));
                    ByteBuffer in = ByteBuffer.allocate(8);
                    sb.append(peer.read(in)).append(new String(in.array(), 0, in.position()));
                    sb.append(' ').append(client.getRemoteAddress()).append('|').append(client.getLocalAddress()).append('|')
                      .append(peer.getRemoteAddress()).append('|').append(peer.getLocalAddress());
                    client.shutdownOutput();
                    in.clear();
                    sb.append(' ').append(peer.read(in));
                    try {
                        client.setOption(java.net.StandardSocketOptions.TCP_NODELAY, true);
                    } catch (UnsupportedOperationException e) {
                        sb.append(" noOption");
                    }
                    sb.append(client.supportedOptions().contains(java.net.StandardSocketOptions.SO_RCVBUF));
                }
            }
            try (SocketChannel wrong = SocketChannel.open(StandardProtocolFamily.UNIX)) {
                wrong.connect(new InetSocketAddress(InetAddress.getLoopbackAddress(), 9));
            } catch (RuntimeException | IOException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
        }
        sb.append(' ').append(Files.exists(name));
        try (ServerSocketChannel again = ServerSocketChannel.open(StandardProtocolFamily.UNIX)) {
            again.bind(at);
            sb.append(" bound again");
        } catch (IOException e) {
            sb.append(' ').append(of(e));
        }
        Files.delete(name);
        // (a name of more bytes than the address of the system takes: nothing is asked of the system)
        for (int n : new int[] {101, 102, 103, 104 + (a & 7)}) {
            Path longName = Path.of("z".repeat(n));
            try (ServerSocketChannel s = ServerSocketChannel.open(StandardProtocolFamily.UNIX)) {
                s.bind(UnixDomainSocketAddress.of(longName));
                sb.append(' ').append(n).append("bound");
            } catch (IOException e) {
                sb.append(' ').append(n).append(of(e));
            }
            try (SocketChannel s = SocketChannel.open(StandardProtocolFamily.UNIX)) {
                s.connect(UnixDomainSocketAddress.of(Path.of("q".repeat(n))));
            } catch (IOException e) {
                sb.append('/').append(e.getMessage());
            }
            Files.deleteIfExists(longName);
        }
        return sb.toString();
    }

    /** Selectors: a channel that waits, keys that are cancelled, a selector that is closed. */
    public static String selectors(int a) throws IOException {
        StringBuilder sb = new StringBuilder();
        Selector selector = Selector.open();
        try (ServerSocketChannel server = ServerSocketChannel.open()) {
            server.bind(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0));
            try {
                server.register(selector, SelectionKey.OP_ACCEPT);
            } catch (RuntimeException e) {
                sb.append(e.getClass().getSimpleName());
            }
            server.configureBlocking(false);
            try {
                server.register(selector, SelectionKey.OP_READ);
            } catch (IllegalArgumentException e) {
                sb.append(" notReadable");
            }
            SelectionKey key = server.register(selector, SelectionKey.OP_ACCEPT, "attached" + (a & 3));
            sb.append(' ').append(key == server.register(selector, SelectionKey.OP_ACCEPT)).append(key.attachment()).append(key.interestOps())
              .append(selector.keys().size()).append(selector.selectNow()).append(server.keyFor(selector) == key).append(server.isRegistered());
            try {
                server.configureBlocking(true);
            } catch (RuntimeException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
            try (SocketChannel client = SocketChannel.open(server.getLocalAddress())) {
                sb.append(' ').append(selector.select(2000)).append(key.isAcceptable()).append(selector.selectNow()).append(selector.selectedKeys().size());
                selector.selectedKeys().clear();
                sb.append(selector.selectNow());
                try (SocketChannel peer = server.accept()) {
                    sb.append(server.accept() == null).append(selector.selectNow());
                    peer.configureBlocking(false);
                    SelectionKey both = peer.register(selector, SelectionKey.OP_READ | SelectionKey.OP_WRITE);
                    sb.append(' ').append(selector.selectNow()).append(both.isWritable()).append(both.isReadable()).append(both.readyOps());
                    client.write(ByteBuffer.wrap(new byte[] {5}));
                    // (the byte is on its way: the key is ready for reading once it has come)
                    int rounds = 0;
                    do {
                        selector.selectedKeys().clear();
                        selector.select(2000);
                    } while (!both.isReadable() && ++rounds < 1000);
                    sb.append(rounds < 1000).append(both.readyOps());
                    both.interestOps(0);
                    selector.selectedKeys().clear();
                    sb.append(selector.selectNow()).append(both.interestOps());
                    both.cancel();
                    sb.append(' ').append(both.isValid()).append(selector.keys().size()).append(selector.selectNow()).append(selector.keys().size()).append(peer.isRegistered());
                    try {
                        both.interestOps(1);
                    } catch (RuntimeException e) {
                        sb.append(' ').append(e.getClass().getSimpleName());
                    }
                }
            }
            selector.wakeup();
            sb.append(' ').append(selector.select()).append(selector.selectNow());
            selector.close();
            selector.close();
            sb.append(' ').append(selector.isOpen()).append(key.isValid()).append(server.isRegistered());
            try {
                selector.selectNow();
            } catch (RuntimeException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
            try {
                server.register(selector, SelectionKey.OP_ACCEPT);
            } catch (RuntimeException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
        }
        return sb.toString();
    }
}
