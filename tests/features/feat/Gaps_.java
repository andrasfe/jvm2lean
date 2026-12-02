package feat;

import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.nio.file.attribute.BasicFileAttributeView;
import java.nio.file.attribute.BasicFileAttributes;
import java.nio.file.attribute.FileTime;
import java.nio.file.attribute.PosixFilePermissions;

/**
 * Parts of the model that no program of the suite came by before the mutants of the model
 * were counted ({@code scripts/schemata.py}; what is still not caught:
 * {@code scripts/mutation_gaps.json}): what the JVM's own methods say of {@code null} and of
 * ranges outside an array, the permissions {@code java.io.File} sets, files that are not
 * there, what is neither a file nor a directory, the times of a link.
 */
public class Gaps_ {
    record Pair(int first, String second) { }

    private static String of(Throwable e) {
        return e.getClass().getName() + ":" + e.getMessage();
    }

    /** What a method of the JVM's own says of {@code null}, of a monitor the thread does not
     *  have, of a range that is not in the array, of an element that does not fit. */
    public static String refusals(int a) throws Exception {
        Object lock = new Object();
        int[] ints = {1, 2, 3};
        long[] longs = {1, 2, 3};
        double[] doubles = {1, 2, 3};
        try {
            switch (Math.floorMod(a, 16)) {
                case 0 -> { return "" + String.class.isAssignableFrom(null); }
                case 1 -> { return System.mapLibraryName(null); }
                case 2 -> { return "" + Thread.holdsLock(null); }
                case 3 -> System.arraycopy(null, 0, ints, 0, 1);
                case 4 -> System.arraycopy(ints, 0, null, 0, 1);
                case 5 -> lock.notifyAll();
                case 6 -> lock.notify();
                case 7 -> lock.wait(1);
                case 8 -> { return "" + Class.forName(null); }
                case 9 -> { return "" + Object.class.getMethod("toString").invoke(null); }
                case 10 -> System.arraycopy(ints, 2, new int[2], 1, 2);
                case 11 -> System.arraycopy(longs, -1, new long[4], 0, 2);
                case 12 -> System.arraycopy(doubles, 1, new double[2], 1, 2);
                case 13 -> System.arraycopy(ints, 0, longs, 0, 1);
                case 14 -> System.arraycopy(longs, 0, doubles, 0, 1);
                default -> System.arraycopy(new Object[] {"a", 1}, 0, new String[2], 0, 2);
            }
            return "done";
        } catch (RuntimeException | ReflectiveOperationException | InterruptedException e) {
            return of(e instanceof java.lang.reflect.InvocationTargetException t ? t.getCause() : e);
        }
    }

    /** Is a class a record class?  (An array of records, a primitive type and an interface are not.) */
    public static String records(int a) {
        Class<?>[] cs = {Pair.class, Pair[].class, int.class, Runnable.class, String.class, Record.class, Gaps_.class, Enum.class};
        Class<?> c = cs[a & 7];
        return c.getSimpleName() + " " + c.isRecord() + " " + (c.getRecordComponents() == null ? "none" : c.getRecordComponents().length);
    }

    /** The permissions {@code java.io.File} gives and takes: for the owner alone, or for all. */
    public static String filePermissions(int a) throws IOException {
        File f = new File("perm" + (a & 3) + ".txt");
        Files.writeString(f.toPath(), "x");
        Files.setPosixFilePermissions(f.toPath(), PosixFilePermissions.fromString((a & 4) == 0 ? "rw-r--r--" : "rwxrwxrwx"));
        StringBuilder sb = new StringBuilder();
        boolean ownerOnly = (a & 8) != 0;
        sb.append(f.setExecutable(true, ownerOnly)).append(PosixFilePermissions.toString(Files.getPosixFilePermissions(f.toPath())));
        sb.append(' ').append(f.setWritable(false, ownerOnly)).append(PosixFilePermissions.toString(Files.getPosixFilePermissions(f.toPath())));
        sb.append(' ').append(f.setReadable(false, !ownerOnly)).append(PosixFilePermissions.toString(Files.getPosixFilePermissions(f.toPath())));
        sb.append(' ').append(f.setReadable(true)).append(f.setWritable(true)).append(f.setExecutable(false))
          .append(PosixFilePermissions.toString(Files.getPosixFilePermissions(f.toPath())));
        sb.append(' ').append(f.setReadOnly()).append(PosixFilePermissions.toString(Files.getPosixFilePermissions(f.toPath())));
        sb.append(' ').append(new File("absent" + a).setWritable(true)).append(new File("absent" + a).setReadOnly());
        f.setWritable(true);
        return sb.toString();
    }

    /** A file that is not there, and something that is neither a file nor a directory. */
    public static String notFiles(int a) throws IOException {
        File none = new File("none" + (a & 15));
        File device = new File((a & 1) == 0 ? "/dev/urandom" : "/dev/random");
        return none.length() + " " + none.lastModified() + " " + none.exists() + none.isFile() + none.isDirectory() + none.isHidden()
            + " " + none.delete() + " " + (none.list() == null) + " " + none.canRead() + none.canWrite() + none.canExecute()
            + " | " + device.exists() + device.isFile() + device.isDirectory() + " " + Files.isRegularFile(device.toPath())
            + Files.isDirectory(device.toPath()) + Files.exists(device.toPath());
    }

    /** Names of hosts: this machine's own, one nobody knows, and the name of an address. */
    public static String names(int a) throws Exception {
        java.net.InetAddress local = java.net.InetAddress.getByName("localhost");
        String unknown;
        try {
            unknown = java.net.InetAddress.getByName("no-such-host-" + (a & 7) + ".invalid").toString();
        } catch (java.net.UnknownHostException e) {
            unknown = "unknown";
        }
        java.net.InetAddress loop = java.net.InetAddress.getByAddress(new byte[] {127, 0, 0, 1});
        return local + " " + local.isLoopbackAddress() + " " + unknown + " " + loop.getCanonicalHostName() + " "
            + (java.net.InetAddress.getLocalHost() != null) + " " + java.net.InetAddress.getAllByName("localhost")[0].getHostAddress();
    }

    /** A datagram socket connected to an address of another machine: it has an address of this
     *  machine from then on (which one is the system's), and only that peer. */
    public static String towards(int a) throws Exception {
        try (java.net.DatagramSocket s = new java.net.DatagramSocket()) {
            java.net.InetAddress far = java.net.InetAddress.getByAddress(new byte[] {10, 1, 2, (byte) (1 + (a & 63))});
            s.connect(far, 9000 + (a & 255));
            boolean wild = s.getLocalAddress().isAnyLocalAddress();
            String peer = s.getInetAddress().getHostAddress() + ":" + s.getPort();
            s.disconnect();
            return s.isBound() + " " + wild + " " + peer + " " + s.isConnected() + " " + (s.getInetAddress() == null);
        }
    }

    /** A group of IPv6 on the loopback interface: joined, left; a source cannot be kept out
     *  on this system. */
    public static String group6(int a) throws Exception {
        java.net.NetworkInterface lo = java.net.NetworkInterface.getByInetAddress(java.net.InetAddress.getByName("::1"));
        java.net.InetAddress g = java.net.InetAddress.getByName("ff01::" + Integer.toHexString(0x100 + (a & 255)));
        try (java.nio.channels.DatagramChannel ch = java.nio.channels.DatagramChannel.open(java.net.StandardProtocolFamily.INET6)) {
            ch.bind(new java.net.InetSocketAddress(0));
            java.nio.channels.MembershipKey key = ch.join(g, lo);
            String blocked;
            try {
                key.block(java.net.InetAddress.getByName("::1"));
                blocked = "blocked";
            } catch (UnsupportedOperationException | java.io.IOException e) {
                blocked = e.getClass().getSimpleName();
            }
            boolean valid = key.isValid();
            key.drop();
            return (lo != null) + " " + valid + " " + key.group().isMulticastAddress() + " " + blocked + " " + key.isValid();
        }
    }

    /** No terminal: the tests do not run on one. */
    public static String console() {
        return String.valueOf(System.console() == null);
    }

    /** The times of a symbolic link itself, set by a view that does not follow it; what it
     *  points to keeps its own. */
    public static String linkTimes(int a) throws IOException {
        Path target = Files.writeString(Path.of("target" + (a & 3)), "t");
        Path link = Files.createSymbolicLink(Path.of("link" + (a & 3)), target.getFileName());
        Files.setLastModifiedTime(target, FileTime.fromMillis(1_100_000_000_000L));
        BasicFileAttributeView v = Files.getFileAttributeView(link, BasicFileAttributeView.class, LinkOption.NOFOLLOW_LINKS);
        long t = 1_200_000_000_000L + 1000L * (a & 255);
        v.setTimes(FileTime.fromMillis(t), FileTime.fromMillis(t + 5000), null);
        BasicFileAttributes own = Files.readAttributes(link, BasicFileAttributes.class, LinkOption.NOFOLLOW_LINKS);
        return own.isSymbolicLink() + " " + own.lastModifiedTime().toMillis() + " " + own.lastAccessTime().toMillis()
            + " " + Files.getLastModifiedTime(target).toMillis() + " " + Files.getLastModifiedTime(link).toMillis();
    }
}
