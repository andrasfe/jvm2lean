package java.net;

import java.io.FileDescriptor;
import java.io.IOException;

/**
 * The parts of the JDK's native networking code that make Java objects, as Java code of the
 * model.  This class is part of a translated program that uses sockets or looks up host
 * names; it is compiled into the package {@code java.net} of the JDK the program is
 * translated with (scripts/build_tools.sh) and exists only in the model.
 *
 * <p>The JDK's native code (libnet, libnio) turns a socket address into an {@code InetAddress}
 * with {@code NET_SockaddrToInetAddress}: an {@code Inet4Address} or {@code Inet6Address} made
 * by its constructor without parameters, with the address filled in and no host name — the
 * state {@code InetAddress.getByAddress(bytes)} gives (an IPv4-mapped IPv6 address becomes an
 * {@code Inet4Address} in both).  The addresses of a name that was looked up carry the name
 * as {@code hostName} but not as {@code originalHostName}.
 *
 * <p>The sockets themselves, and what the environment's resolver answers, are in
 * JVM/Native.lean (the natives of this class and of {@code sun.nio.ch.Net}).
 */
final class ModelNet {
    private ModelNet() { }

    // (a class with static state has a moment of initialisation: the machine with threads takes
    // over the natives of an initialised class)
    private static final int MODEL = 1;

    /**
     * The environment's resolver: the addresses of the host, 4 or 16 bytes each, in the order
     * the lookup policy asks for; UnknownHostException if it has none.
     */
    private static native byte[][] addressesOf(String host, int characteristics) throws UnknownHostException;

    /** The local (false) or the remote (true) address of the socket: 4 or 16 bytes. */
    private static native byte[] addressOf(FileDescriptor fd, boolean remote) throws IOException;

    /** The remote port of the socket. */
    private static native int remotePortOf(FileDescriptor fd) throws IOException;

    /**
     * accept(2): 1, and newfd is the socket of a connection that was waiting; -2
     * (IOStatus.UNAVAILABLE) if none is waiting and the socket does not block.
     */
    private static native int accept0(FileDescriptor fd, FileDescriptor newfd) throws IOException;

    private static InetAddress inetAddress(byte[] address) throws IOException {
        return InetAddress.getByAddress(address);
    }

    /** Inet6AddressImpl.lookupAllHostAddr(host, characteristics) and Inet4AddressImpl.lookupAllHostAddr(host). */
    static InetAddress[] lookup(String host, int characteristics) throws UnknownHostException {
        byte[][] found = addressesOf(host, characteristics);
        InetAddress[] out = new InetAddress[found.length];
        for (int i = 0; i < found.length; i++) {
            out[i] = InetAddress.getByAddress(host, found[i]);
            out[i].holder().originalHostName = null;
        }
        return out;
    }

    /** Net.localInetAddress(fd). */
    static InetAddress localInetAddress(FileDescriptor fd) throws IOException {
        return inetAddress(addressOf(fd, false));
    }

    /** Net.remoteInetAddress(fd). */
    static InetAddress remoteInetAddress(FileDescriptor fd) throws IOException {
        return inetAddress(addressOf(fd, true));
    }

    /**
     * UnixDomainSockets.accept0(fd, newfd, array): as accept(2) for a socket with the name of a
     * file; array[0] becomes the bytes of the name the other end is bound to (it has none: the
     * bytes of no name).
     */
    static int unixAccept(FileDescriptor fd, FileDescriptor newfd, Object[] array) throws IOException {
        int n = accept0(fd, newfd);
        if (n > 0) array[0] = unixPathOf(newfd, true);
        return n;
    }

    private static native byte[] unixPathOf(FileDescriptor fd, boolean remote) throws IOException;

    /** Net.accept(fd, newfd, isaa). */
    static int accept(FileDescriptor fd, FileDescriptor newfd, InetSocketAddress[] isaa) throws IOException {
        int n = accept0(fd, newfd);
        if (n == 1) isaa[0] = new InetSocketAddress(inetAddress(addressOf(newfd, true)), remotePortOf(newfd));
        return n;
    }

    // ---- network interfaces ------------------------------------------------------------

    // The JDK's native code reads and writes the fields of the objects it makes through JNI,
    // whatever their access; the model's code does it with these.
    private static native Object get(Object target, String field);

    private static native void set(Object target, String field, Object value);

    /** For fields of type int, short and boolean (1 or 0). */
    private static native void setInt(Object target, String field, int value);

    /** A new object of the class, its fields zero (for a class whose constructor does nothing else and is private). */
    private static native Object allocate(Class<?> c);

    /**
     * The network interfaces of the machine as the environment describes them, in numbers:
     * the count; then for each one the length of its name and its characters, its index,
     * whether it is virtual (0 or 1), the count of its addresses, and for each address its
     * length (4 or 16), its bytes, its scope (0: none), the length of its network prefix,
     * and the length (0 or 4) and the bytes of its broadcast address.
     */
    private static native int[] interfaces();

    private static int address4(int[] d, int at) {
        return (d[at] & 255) << 24 | (d[at + 1] & 255) << 16 | (d[at + 2] & 255) << 8 | (d[at + 3] & 255);
    }

    /** NetworkInterface.getAll(): libnet's createNetworkInterface for each interface. */
    static NetworkInterface[] allInterfaces() throws SocketException {
        int[] d = interfaces();
        int p = 0;
        NetworkInterface[] out = new NetworkInterface[d[p++]];
        for (int i = 0; i < out.length; i++) {
            NetworkInterface ni = new NetworkInterface();
            char[] chars = new char[d[p++]];
            for (int k = 0; k < chars.length; k++) chars[k] = (char) d[p++];
            String name = new String(chars);
            set(ni, "name", name);
            set(ni, "displayName", name);
            setInt(ni, "index", d[p++]);
            setInt(ni, "virtual", d[p++]);
            InetAddress[] addrs = new InetAddress[d[p++]];
            InterfaceAddress[] bindings = new InterfaceAddress[addrs.length];
            for (int a = 0; a < addrs.length; a++) {
                int length = d[p++];
                int at = p;
                p += length;
                int scope = d[p++];
                int prefix = d[p++];
                int broadcast = d[p++];
                InterfaceAddress binding = (InterfaceAddress) allocate(InterfaceAddress.class);
                if (length == 4) {
                    Inet4Address ia = new Inet4Address();
                    ia.holder().address = address4(d, at);
                    addrs[a] = ia;
                    if (broadcast == 4) {
                        Inet4Address b = new Inet4Address();
                        b.holder().address = address4(d, p);
                        set(binding, "broadcast", b);
                    }
                } else {
                    Inet6Address ia = new Inet6Address();
                    Object holder6 = get(ia, "holder6");
                    byte[] bytes = (byte[]) get(holder6, "ipaddress");
                    for (int k = 0; k < 16; k++) bytes[k] = (byte) d[at + k];
                    if (scope != 0) {
                        setInt(holder6, "scope_id", scope);
                        setInt(holder6, "scope_id_set", 1);
                        set(holder6, "scope_ifname", ni);
                        setInt(holder6, "scope_ifname_set", 1);
                    }
                    addrs[a] = ia;
                }
                p += broadcast;
                set(binding, "address", addrs[a]);
                setInt(binding, "maskLength", prefix);
                bindings[a] = binding;
            }
            set(ni, "addrs", addrs);
            set(ni, "bindings", bindings);
            set(ni, "childs", new NetworkInterface[0]);
            out[i] = ni;
        }
        return out;
    }

    /** NetworkInterface.getByName0(name): the interface of that name, or null. */
    static NetworkInterface byName(String name) throws SocketException {
        for (NetworkInterface ni : allInterfaces()) {
            if (name.equals(get(ni, "name"))) return ni;
        }
        return null;
    }

    /** NetworkInterface.getByIndex0(index): the interface with that index, or null. */
    static NetworkInterface byIndex(int index) throws SocketException {
        if (index <= 0) return null;
        for (NetworkInterface ni : allInterfaces()) {
            if (ni.getIndex() == index) return ni;
        }
        return null;
    }

    /** NetworkInterface.getByInetAddress0(addr): the first interface that has the address, or null. */
    static NetworkInterface byAddress(InetAddress addr) throws SocketException {
        byte[] wanted = addr.getAddress();
        for (NetworkInterface ni : allInterfaces()) {
            for (InetAddress a : (InetAddress[]) get(ni, "addrs")) {
                if (java.util.Arrays.equals(a.getAddress(), wanted)) return ni;
            }
        }
        return null;
    }

    // what the natives of the model throw (libnet's handleSocketError: the class by the error, the
    // message the system's text for it)
    static void bindException(String message) throws IOException {
        throw new BindException(message);
    }

    static void connectException(String message) throws IOException {
        throw new ConnectException(message);
    }

    static void socketException(String message) throws IOException {
        throw new SocketException(message);
    }

    /** What libnio throws when a connected datagram socket hears that nobody took a datagram (no message). */
    static void portUnreachable(String message) throws IOException {
        throw new PortUnreachableException();
    }

    /** What libnio throws for a read on a connection that was reset. */
    static void connectionReset(String message) throws IOException {
        throw new sun.net.ConnectionResetException(message);
    }

    /** UnknownHostException with the resolver's message (which the model does not know: any use of it is outside the model). */
    static void unknownHost(String message) throws UnknownHostException {
        throw new UnknownHostException(message);
    }

    static void unknownHostBare(String unused) throws UnknownHostException {
        throw new UnknownHostException();
    }
}
