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

    private static sun.misc.Unsafe unsafe() throws Exception {
        java.lang.reflect.Field f = sun.misc.Unsafe.class.getDeclaredField("theUnsafe");
        f.setAccessible(true);
        return (sun.misc.Unsafe) f.get(null);
    }

    /** The bytes of arrays of every primitive kind, read and written through accessors of
     *  other kinds, as the JDK's own classes do (a byte of an {@code int}, an {@code int}
     *  across elements of a {@code byte[]}). */
    public static String rawArrays(int a) throws Exception {
        sun.misc.Unsafe u = unsafe();
        int[] ints = {0x01020304 + a, -2};
        long[] longs = {0x0102030405060708L * (1 + (a & 3)), -1L};
        double[] doubles = {1.5 + a, -0.0};
        short[] shorts = {(short) (0x1234 + a), (short) 0xFEDC};
        char[] chars = {(char) (0x4142 + (a & 15)), '\uFFFE'};
        boolean[] bools = {true, false, true};
        float[] floats = {1.25f, a};
        byte[] bytes = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 2};
        long ib = u.arrayBaseOffset(int[].class), lb = u.arrayBaseOffset(long[].class), db = u.arrayBaseOffset(double[].class);
        long hb = u.arrayBaseOffset(short[].class), cb = u.arrayBaseOffset(char[].class), zb = u.arrayBaseOffset(boolean[].class);
        long fb = u.arrayBaseOffset(float[].class), yb = u.arrayBaseOffset(byte[].class);
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < 8; i++) sb.append(u.getByte(ints, ib + i)).append(',');
        for (int i = 0; i < 16; i++) sb.append(u.getByte(longs, lb + i)).append(',');
        for (int i = 0; i < 16; i++) sb.append(u.getByte(doubles, db + i)).append(',');
        for (int i = 0; i < 4; i++) sb.append(u.getByte(shorts, hb + i)).append(',').append(u.getByte(chars, cb + i)).append(',');
        for (int i = 0; i < 8; i++) sb.append(u.getByte(floats, fb + i)).append(',');
        for (int i = 0; i < 3; i++) sb.append(u.getByte(bools, zb + i)).append(',');
        // a byte written into each
        u.putByte(ints, ib + (a & 3), (byte) (0x80 + a));
        u.putByte(ints, ib + 4 + ((a >> 2) & 3), (byte) 7);
        u.putByte(longs, lb + (a & 7), (byte) (0xF0 + a));
        u.putByte(longs, lb + 8 + ((a >> 3) & 7), (byte) 0);
        u.putByte(doubles, db + 15, (byte) 0x40);
        u.putByte(doubles, db + (a & 7), (byte) 1);
        u.putByte(shorts, hb + (a & 1), (byte) 0xAB);
        u.putByte(shorts, hb + 2 + ((a >> 1) & 1), (byte) 0);
        u.putByte(chars, cb + 2 + (a & 1), (byte) 0x30);
        u.putByte(bools, zb + 1, (byte) 1);
        u.putByte(bools, zb + 2, (byte) 0);
        u.putByte(floats, fb + 3, (byte) 0xC0);
        sb.append(' ').append(Integer.toHexString(ints[0])).append(',').append(Integer.toHexString(ints[1]))
          .append(',').append(Long.toHexString(longs[0])).append(',').append(Long.toHexString(longs[1]))
          .append(',').append(doubles[0]).append(',').append(doubles[1])
          .append(',').append(Integer.toHexString(shorts[0] & 0xFFFF)).append(',').append(Integer.toHexString(shorts[1] & 0xFFFF))
          .append(',').append(Integer.toHexString(chars[0])).append(',').append(Integer.toHexString(chars[1]))
          .append(',').append(bools[0]).append(bools[1]).append(bools[2]).append(',').append(floats[0]).append(',').append(floats[1]);
        // wider accessors, at any position
        u.putShort(bytes, yb + 1, (short) 0xBEEF);
        u.putInt(bytes, yb + 5, 0x11223344 + a);
        u.putChar(bytes, yb + 10, (char) (0xFF00 + (a & 255)));
        sb.append(' ').append(java.util.Arrays.toString(bytes))
          .append(',').append(Integer.toHexString(u.getInt(bytes, yb + 2))).append(',').append(Long.toHexString(u.getLong(bytes, yb + 3)))
          .append(',').append(u.getShort(bytes, yb + 1)).append(',').append((int) u.getChar(bytes, yb + 1))
          .append(',').append(u.getBoolean(bytes, yb)).append(u.getBoolean(bytes, yb + 14)).append(u.getBoolean(bytes, yb + 15))
          .append(',').append(u.getShort(ints, ib + 1)).append(',').append(Integer.toHexString(u.getInt(longs, lb + 2)))
          .append(',').append(Long.toHexString(u.getLong(ints, ib))).append(',').append(Integer.toHexString(u.getInt(shorts, hb)))
          .append(',').append(Long.toHexString(u.getLong(doubles, db))).append(',').append(Integer.toHexString(u.getInt(floats, fb + 4)))
          .append(',').append(u.getDouble(longs, lb + 8) == 0 ? "zero" : "other").append(',').append(u.getFloat(ints, ib + 4) != 0);
        u.putLong(doubles, db, Double.doubleToRawLongBits(2.5));
        u.putInt(floats, fb + 4, Float.floatToRawIntBits(-0.5f));
        u.putLong(ints, ib, 0x0A0B0C0D01020304L);
        u.putInt(longs, lb + 12, 0x7FFFFFFF);
        u.putInt(shorts, hb, 0x00010002);
        return sb.append(' ').append(doubles[0]).append(',').append(floats[1]).append(',').append(Integer.toHexString(ints[0]))
          .append(',').append(Integer.toHexString(ints[1])).append(',').append(Long.toHexString(longs[1]))
          .append(',').append(shorts[0]).append(',').append(shorts[1]).toString();
    }

    /** Memory outside the Java heap: bytes as numbers of every kind, a block set to one byte,
     *  copied, grown. */
    public static String rawMemory(int a) throws Exception {
        sun.misc.Unsafe u = unsafe();
        long p = u.allocateMemory(24);
        u.setMemory(p, 24, (byte) (0xA5 + (a & 7)));
        byte filled = u.getByte(p + 23);
        u.putByte(p, (byte) 200);
        u.putByte(p + 1, (byte) (a & 1));
        u.putByte(p + 2, (byte) 2);
        u.putShort(p + 4, (short) (0xFFEE - a));
        u.putInt(p + 8, 0x80000001 + a);
        u.putLong(p + 16, Long.MIN_VALUE + a);
        StringBuilder sb = new StringBuilder();
        sb.append(filled).append(',').append(u.getByte(p)).append(',').append(u.getBoolean(null, p)).append(u.getBoolean(null, p + 1))
          .append(u.getBoolean(null, p + 2)).append(',').append(u.getShort(p + 4)).append(',').append((int) u.getChar(p + 4))
          .append(',').append(u.getInt(p + 8)).append(',').append(u.getLong(p + 16)).append(',').append(u.getShort(p))
          .append(',').append(Integer.toHexString(u.getInt(p + 3))).append(',').append(Long.toHexString(u.getLong(p + 5)));
        u.copyMemory(p + 16, p, 8);
        u.copyMemory(null, p + 8, new byte[0], 0, 0);
        long q = u.reallocateMemory(p, 40);
        u.setMemory(q + 24, 16, (byte) 0);
        u.putDouble(q + 32, 0.5 + a);
        u.putFloat(q + 24, -1.5f * a);
        sb.append(' ').append(u.getLong(q)).append(',').append(u.getInt(q + 8)).append(',').append(u.getDouble(q + 32))
          .append(',').append(u.getFloat(q + 24)).append(',').append(u.getInt(q + 28)).append(',').append(u.getByte(q + 23));
        u.freeMemory(q);
        return sb.toString();
    }

    /** Numbers in the other byte order, many at once, through a buffer outside the heap. */
    public static String swapped(int a) {
        java.nio.ByteOrder other = java.nio.ByteOrder.nativeOrder() == java.nio.ByteOrder.BIG_ENDIAN
            ? java.nio.ByteOrder.LITTLE_ENDIAN : java.nio.ByteOrder.BIG_ENDIAN;
        java.nio.ByteBuffer direct = java.nio.ByteBuffer.allocateDirect(128).order(other);
        int[] ints = new int[9];
        long[] longs = new long[7];
        char[] chars = new char[11];
        for (int i = 0; i < ints.length; i++) ints[i] = 0x01020304 * (i + 1) + a;
        for (int i = 0; i < longs.length; i++) longs[i] = 0x0102030405060708L * (i + 1) - a;
        for (int i = 0; i < chars.length; i++) chars[i] = (char) (0x4100 + i + (a & 15));
        direct.asIntBuffer().put(ints);
        int first = direct.getInt(0), last = direct.getInt(32);
        byte raw = direct.get(3);
        int[] back = new int[9];
        direct.asIntBuffer().get(back);
        direct.clear();
        direct.asLongBuffer().put(longs);
        long[] backL = new long[7];
        direct.asLongBuffer().get(backL);
        byte rawL = direct.get(7);
        direct.clear();
        direct.asCharBuffer().put(chars);
        char[] backC = new char[11];
        direct.asCharBuffer().get(backC);
        return first + "," + last + "," + raw + "," + java.util.Arrays.equals(ints, back) + "," + java.util.Arrays.equals(longs, backL)
            + "," + rawL + "," + direct.get(1) + "," + new String(backC);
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
