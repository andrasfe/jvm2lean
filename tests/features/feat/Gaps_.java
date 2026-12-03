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

    /** Parts of an array written to a file and read from one: the parts there are, and those
     *  there are not. */
    public static String streamBounds(int a) throws IOException {
        int[][] parts = {{0, 4}, {-1, 2}, {1, -1}, {3, 2}, {4, 0}, {5, 0}, {2, 2}, {0, 5}, {Integer.MAX_VALUE, 1}, {1, Integer.MAX_VALUE},
                         {0, 0}, {3, 1}, {-1, 0}, {0, -1}, {4, 1}, {1, 3}};
        int[] part = parts[a & 15];
        byte[] four = {(byte) (65 + (a & 7)), 66, 67, 68};
        StringBuilder sb = new StringBuilder();
        File f = new File("bounds" + (a & 15));
        try (java.io.FileOutputStream out = new java.io.FileOutputStream(f)) {
            out.write(four, part[0], part[1]);
            sb.append("written");
        } catch (RuntimeException e) {
            sb.append(of(e));
        }
        sb.append(' ').append(f.length());
        try (java.io.RandomAccessFile raf = new java.io.RandomAccessFile(f, "rw")) {
            raf.seek(1);
            try {
                raf.write(four, part[0], part[1]);
                sb.append(" written");
            } catch (RuntimeException e) {
                sb.append(' ').append(of(e));
            }
            sb.append(' ').append(raf.length()).append(' ').append(raf.getFilePointer());
            raf.seek(0);
            byte[] back = new byte[4];
            try {
                sb.append(' ').append(raf.read(back, part[0], part[1]));
            } catch (RuntimeException e) {
                sb.append(' ').append(of(e));
            }
            sb.append(java.util.Arrays.toString(back));
        }
        Files.write(f.toPath(), new byte[] {1, 2, 3, 4, 5, 6});
        try (java.io.FileInputStream in = new java.io.FileInputStream(f)) {
            byte[] back = new byte[4];
            try {
                sb.append(' ').append(in.read(back, part[0], part[1]));
            } catch (RuntimeException e) {
                sb.append(' ').append(of(e));
            }
            sb.append(java.util.Arrays.toString(back)).append(in.available());
        }
        return sb.toString();
    }

    /** Skipping in a file: forwards past its end, backwards to its beginning and before it. */
    public static String skips(int a) throws IOException {
        File f = new File("skips" + (a & 7));
        Files.write(f.toPath(), new byte[] {10, 11, 12, 13, 14, 15, 16, 17});
        long[] steps = {-3, -2, -4, 5, 6, 100, 0, -1, 1, Long.MIN_VALUE, -5, 3, 2, -6, 7, 4};
        StringBuilder sb = new StringBuilder();
        try (java.io.FileInputStream in = new java.io.FileInputStream(f)) {
            sb.append(in.read()).append(in.read()).append(in.read()).append(' ').append(in.available());
            try {
                sb.append(' ').append(in.skip(steps[a & 15]));
            } catch (IOException e) {
                sb.append(' ').append(of(e));
            }
            sb.append(' ').append(in.available()).append(' ').append(in.read());
            try {
                sb.append(' ').append(in.skip(steps[(a >> 4) & 15]));
            } catch (IOException e) {
                sb.append(' ').append(of(e));
            }
            sb.append(' ').append(in.available()).append(' ').append(in.read());
        }
        return sb.toString();
    }

    /** Copies between arrays that do not fit, each for one reason: where the copy begins,
     *  where it ends, or its length. */
    public static String copies(int a) {
        int[][] how = {{0, 2, 0, 5}, {0, 2, 0, 3}, {4, 2, 0, 0}, {3, 2, 0, 0}, {0, 2, 3, 0}, {2, 5, 0, 2}, {0, 5, 4, 2}, {0, 2, 0, -1},
                       {-1, 2, 0, 1}, {0, 2, -1, 1}, {0, 2, 2, 0}, {1, 2, 0, 2}, {3, 2, 2, 0}, {0, 3, 0, 3}, {-1, 2, -1, -1}, {0, 2, 0, Integer.MIN_VALUE}};
        int[] h = how[a & 15];
        StringBuilder sb = new StringBuilder();
        int[] ints = {1 + a, 2, 3};
        long[] longs = {1L + a, 2, 3};
        Object[] objects = {"a", "b", "c"};
        char[] chars = {'x', 'y', 'z'};
        try {
            int[] to = new int[h[1]];
            System.arraycopy(ints, h[0], to, h[2], h[3]);
            sb.append(java.util.Arrays.toString(to));
        } catch (RuntimeException e) {
            sb.append(of(e));
        }
        try {
            long[] to = new long[h[1]];
            System.arraycopy(longs, h[0], to, h[2], h[3]);
            sb.append(' ').append(java.util.Arrays.toString(to));
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        try {
            Object[] to = new Object[h[1]];
            System.arraycopy(objects, h[0], to, h[2], h[3]);
            sb.append(' ').append(java.util.Arrays.toString(to));
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        try {
            char[] to = new char[h[1]];
            System.arraycopy(chars, h[0], to, h[2], h[3]);
            sb.append(' ').append(new String(to).replace('\0', '.'));
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        return sb.toString();
    }

    /** Arrays made by reflection: of no element, of a negative number of them, of as many
     *  dimensions as an array can have, and of one more. */
    public static String arraysNew(int a) {
        int[] sizes = {0, -1, 1, 3, Integer.MIN_VALUE, -2, 2, 0};
        int n = sizes[a & 7];
        StringBuilder sb = new StringBuilder();
        for (Class<?> c : new Class<?>[] {int.class, String.class, long.class, boolean[].class}) {
            try {
                Object made = java.lang.reflect.Array.newInstance(c, n);
                sb.append(made.getClass().getSimpleName()).append(java.lang.reflect.Array.getLength(made)).append(' ');
            } catch (RuntimeException e) {
                sb.append(of(e)).append(' ');
            }
        }
        Class<?> deep = int.class;
        for (int i = 0; i < 253 + (a & 3); i++) {
            try {
                deep = deep.arrayType();
            } catch (RuntimeException e) {
                sb.append("at ").append(i).append(' ').append(e.getClass().getSimpleName()).append(' ');
                break;
            }
        }
        try {
            Object made = java.lang.reflect.Array.newInstance(deep, 0);
            sb.append(made.getClass().getName().lastIndexOf('[') + 1);
        } catch (RuntimeException e) {
            sb.append(of(e));
        }
        try {
            sb.append(' ').append(java.lang.reflect.Array.newInstance(void.class, 1));
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        return sb.toString();
    }

    /** The time of a file's last change, set through {@code java.io.File}: to the beginning
     *  of 1970, to a later moment; of a file, of a directory, of what is not there. */
    public static String modified(int a) throws IOException {
        File f = new File("modified" + (a & 3));
        Files.writeString(f.toPath(), "m");
        File d = new File("modifiedDir" + (a & 3));
        d.mkdir();
        long t = (a & 4) == 0 ? 0 : 1_000L * (a & 0xFFFF) + (a & 8) * 100;
        return f.setLastModified(t) + " " + f.lastModified() + " " + d.setLastModified(t + 2000) + " " + d.lastModified()
            + " " + new File("modifiedNone").setLastModified(t) + " " + Files.getLastModifiedTime(f.toPath()).toMillis();
    }

    /** The keep-alive options of a connection socket: the system's own values, and those the
     *  program sets. */
    public static String keepAlive(int a) throws IOException {
        int[] values = {1, 5, 60, 127, 128, 600, 7200, 32767};
        int v = values[a & 7], w = values[(a >> 3) & 7], x = values[(a >> 6) & 7];
        try (java.net.Socket s = new java.net.Socket(); java.net.ServerSocket server = new java.net.ServerSocket()) {
            StringBuilder sb = new StringBuilder();
            sb.append(s.supportedOptions().contains(jdk.net.ExtendedSocketOptions.TCP_KEEPIDLE))
              .append(server.supportedOptions().contains(jdk.net.ExtendedSocketOptions.TCP_KEEPCOUNT))
              .append(' ').append(s.getOption(jdk.net.ExtendedSocketOptions.TCP_KEEPIDLE))
              .append(',').append(s.getOption(jdk.net.ExtendedSocketOptions.TCP_KEEPINTERVAL))
              .append(',').append(s.getOption(jdk.net.ExtendedSocketOptions.TCP_KEEPCOUNT));
            s.setOption(jdk.net.ExtendedSocketOptions.TCP_KEEPIDLE, v);
            s.setOption(jdk.net.ExtendedSocketOptions.TCP_KEEPINTERVAL, w);
            s.setOption(jdk.net.ExtendedSocketOptions.TCP_KEEPCOUNT, x);
            server.setOption(jdk.net.ExtendedSocketOptions.TCP_KEEPIDLE, w);
            sb.append(' ').append(s.getOption(jdk.net.ExtendedSocketOptions.TCP_KEEPIDLE))
              .append(',').append(s.getOption(jdk.net.ExtendedSocketOptions.TCP_KEEPINTERVAL))
              .append(',').append(s.getOption(jdk.net.ExtendedSocketOptions.TCP_KEEPCOUNT))
              .append(',').append(server.getOption(jdk.net.ExtendedSocketOptions.TCP_KEEPIDLE))
              .append(',').append(server.getOption(jdk.net.ExtendedSocketOptions.TCP_KEEPINTERVAL))
              .append(' ').append(s.getOption(java.net.StandardSocketOptions.SO_KEEPALIVE));
            return sb.toString();
        }
    }

    /** The loopback interface: no hardware address, the largest packet it carries; and the
     *  ports the system gives out, as a permission for "a port of the system's choice" has them. */
    @SuppressWarnings("removal")
    public static String loopback(int a) throws Exception {
        java.net.NetworkInterface lo = java.net.NetworkInterface.getByInetAddress(java.net.InetAddress.getByName("127.0.0.1"));
        java.net.SocketPermission any = new java.net.SocketPermission("localhost:0", "listen");
        int port = 40000 + (a & 0x7FFF);
        java.net.SocketPermission one = new java.net.SocketPermission("localhost:" + port, "listen");
        java.net.SocketPermission range = new java.net.SocketPermission("localhost:" + port + "-", "listen");
        return lo.getName() + " " + (lo.getHardwareAddress() == null) + " " + lo.getMTU() + " " + lo.isLoopback() + lo.isUp() + lo.isPointToPoint()
            + lo.isVirtual() + " " + port + any.implies(one) + one.implies(any) + range.implies(any) + any.implies(range);
    }

    /** Names of files with letters of Latin-1, ideographs and Hangul: found again under
     *  the same name and — on the volume of the tests — under another case of the letters. */
    public static String accents(int a) throws IOException {
        String[] names = {"caf\u00e9", "\u00c5ngstr\u00f6m", "\u65e5\u672c\u8a9e", "\ud55c\uae00", "\u00c0\u00c9\u00ce", "na\u00efve",
                          "\u00fcber", "gar\u00e7on"};
        String name = names[a & 7];
        Path dir = Files.createDirectory(Path.of("accents" + (a & 7)));
        Path p = dir.resolve(name + ".txt");
        Files.writeString(p, "x");
        Files.writeString(dir.resolve("plain.txt"), "y");
        StringBuilder sb = new StringBuilder();
        for (char c : p.getFileName().toString().toCharArray()) sb.append(Integer.toHexString(c)).append(' ');
        sb.append('|');
        java.util.TreeSet<String> listed = new java.util.TreeSet<>();
        try (java.util.stream.Stream<Path> in = Files.list(dir)) {
            for (Path q : (Iterable<Path>) in::iterator) listed.add(q.getFileName().toString());
        }
        String[] byFile = dir.toFile().list();
        java.util.Arrays.sort(byFile);
        Path upper = dir.resolve(name.toUpperCase(java.util.Locale.ROOT) + ".TXT"), lower = dir.resolve(name.toLowerCase(java.util.Locale.ROOT) + ".txt");
        sb.append(' ').append(listed).append(' ').append(java.util.Arrays.toString(byFile))
          .append(' ').append(Files.exists(upper)).append(Files.exists(lower)).append(upper.toFile().exists())
          .append(' ').append(Files.readString(p)).append(new File(dir.toFile(), name + ".txt").length())
          .append(' ').append(p.toRealPath().getFileName()).append(' ').append(p.toFile().getCanonicalFile().getName());
        Files.delete(lower);
        return sb.append(' ').append(Files.exists(p)).append(java.util.Arrays.toString(dir.toFile().list())).toString();
    }

    /** A letter and its mark as two characters, and as one: whether the two names are one
     *  file is the volume's, by its own tables (outside the model). */
    public static String forms(int a) throws IOException {
        String[] names = {"cafe\u0301", "\u212b", "\uf900", "\ufb01n"};
        String name = names[a & 3];
        Path dir = Files.createDirectory(Path.of("forms" + (a & 3)));
        Files.writeString(dir.resolve(name), "x");
        return Files.exists(dir.resolve(java.text.Normalizer.normalize(name, java.text.Normalizer.Form.NFC)))
            + " " + Files.exists(dir.resolve(java.text.Normalizer.normalize(name, java.text.Normalizer.Form.NFD)))
            + " " + java.util.Arrays.toString(dir.toFile().list());
    }

    /** Names that differ in the case of their letters: whether they are one file is the
     *  volume's to say. */
    public static String cases(int a) throws IOException {
        Path dir = Files.createDirectory(Path.of("cases" + (a & 7)));
        Path lower = dir.resolve("abc" + (a & 7) + ".txt");
        Path upper = dir.resolve("ABC" + (a & 7) + ".TXT");
        Files.writeString(lower, "lower");
        StringBuilder sb = new StringBuilder();
        sb.append(Files.exists(upper)).append(upper.toFile().exists()).append(Files.isSameFile(lower, lower));
        try {
            sb.append(Files.isSameFile(lower, upper));
        } catch (IOException e) {
            sb.append(e.getClass().getSimpleName());
        }
        try {
            sb.append(' ').append(Files.readString(upper));
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        try {
            Files.createFile(upper);
            sb.append(" created");
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        Files.writeString(upper, "upper");
        String[] names = dir.toFile().list();
        java.util.Arrays.sort(names);
        sb.append(' ').append(Files.readString(lower)).append(' ').append(java.util.Arrays.toString(names))
          .append(' ').append(upper.toRealPath().getFileName()).append(' ').append(lower.equals(upper));
        return sb.toString();
    }

    /** {@code java.io.File} on a name that is a symbolic link the program made: to a file, to
     *  a directory, to nothing. */
    public static String throughLinks(int a) throws IOException {
        Path dir = Files.createDirectory(Path.of("through" + (a & 7)));
        Path file = Files.writeString(dir.resolve("file"), "content" + (a & 7));
        Path sub = Files.createDirectory(dir.resolve("sub"));
        Files.writeString(sub.resolve("inner"), "in");
        Path toFile = Files.createSymbolicLink(dir.resolve("toFile"), Path.of("file"));
        Path toDir = Files.createSymbolicLink(dir.resolve("toDir"), Path.of("sub"));
        Path toNothing = Files.createSymbolicLink(dir.resolve("toNothing"), Path.of("nothing"));
        File f = toFile.toFile(), d = toDir.toFile(), n = toNothing.toFile();
        StringBuilder sb = new StringBuilder();
        sb.append(f.exists()).append(f.isFile()).append(f.isDirectory()).append(' ').append(f.length()).append(' ').append(f.canRead())
          .append(' ').append(d.exists()).append(d.isFile()).append(d.isDirectory()).append(' ').append(java.util.Arrays.toString(d.list()))
          .append(' ').append(new File(d, "inner").length())
          .append(' ').append(n.exists()).append(n.isFile()).append(n.isDirectory()).append(' ').append(n.length()).append(' ').append(n.list() == null);
        try (java.io.FileInputStream in = new java.io.FileInputStream(f)) {
            sb.append(' ').append(new String(in.readAllBytes()));
        }
        try (java.io.FileOutputStream out = new java.io.FileOutputStream(f, true)) {
            out.write('!');
        }
        sb.append(' ').append(Files.readString(file)).append(' ').append(f.getCanonicalFile().getName()).append(' ').append(d.getCanonicalFile().getName())
          .append(' ').append(f.setReadOnly()).append(Files.isWritable(file))
          .append(' ').append(f.delete()).append(Files.exists(file)).append(Files.exists(toFile, LinkOption.NOFOLLOW_LINKS))
          .append(' ').append(n.delete()).append(d.delete()).append(Files.exists(sub));
        return sb.toString();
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
