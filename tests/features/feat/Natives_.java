package feat;

import java.io.FileOutputStream;
import java.lang.foreign.Arena;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.ValueLayout;
import java.lang.invoke.MethodHandle;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
import java.lang.invoke.MutableCallSite;
import java.lang.invoke.VolatileCallSite;
import java.net.InetAddress;
import java.nio.ByteBuffer;
import java.nio.MappedByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.Arrays;
import java.util.zip.Adler32;
import java.util.zip.CRC32;
import java.util.zip.CRC32C;
import java.util.zip.Deflater;
import java.util.zip.Inflater;

/**
 * Ways into native methods that the other programs of the suite do not take
 * ({@code scripts/nativecov.py}: every native method the model has must be one that a test
 * program can call): compression and checksums of bytes outside the heap, forcing a file to
 * its device, call sites whose target changes, whether a host answers.
 */
public class Natives_ {
    private static byte[] text(int a, int n) {
        byte[] data = new byte[n];
        for (int i = 0; i < n; i++) data[i] = (byte) ("abcab the quick ".charAt(i % 16) + (i % 23 == 0 ? (a & 7) : 0));
        return data;
    }

    private static byte[] bytesOf(ByteBuffer b) {
        byte[] r = new byte[b.remaining()];
        b.get(r);
        return r;
    }

    /** Compression with the bytes outside the heap, on either side. */
    public static String zipDirect(int a) throws Exception {
        byte[] data = text(a, 300 + (a & 63));
        ByteBuffer in = ByteBuffer.allocateDirect(data.length);
        in.put(data).flip();
        // from a buffer into a buffer
        Deflater d = new Deflater(1 + (a & 7));
        d.setInput(in);
        d.finish();
        ByteBuffer comp = ByteBuffer.allocateDirect(1024);
        d.deflate(comp);
        boolean done = d.finished();
        int adler = d.getAdler();
        d.end();
        comp.flip();
        Inflater inf = new Inflater();
        inf.setInput(comp);
        ByteBuffer out = ByteBuffer.allocateDirect(data.length + 16);
        int n = inf.inflate(out);
        boolean infDone = inf.finished();
        inf.end();
        out.flip();
        byte[] back = bytesOf(out);
        // from an array into a buffer
        Deflater d2 = new Deflater(Deflater.BEST_SPEED, true);
        d2.setInput(data);
        d2.finish();
        ByteBuffer comp2 = ByteBuffer.allocateDirect(1024);
        d2.deflate(comp2);
        d2.end();
        comp2.flip();
        Inflater inf2 = new Inflater(true);
        inf2.setInput(bytesOf(comp2));
        ByteBuffer out2 = ByteBuffer.allocateDirect(data.length + 16);
        int n2 = inf2.inflate(out2);
        inf2.end();
        out2.flip();
        return done + " " + Integer.toHexString(adler) + " " + n + " " + infDone + " " + Arrays.equals(data, back)
            + " " + n2 + " " + Arrays.equals(data, bytesOf(out2)) + " " + in.remaining() + " " + comp.remaining();
    }

    /** A dictionary that is outside the heap. */
    public static String dictDirect(int a) throws Exception {
        byte[] data = text(a, 200 + (a & 15));
        byte[] dict = "abcab the quick ".getBytes(java.nio.charset.StandardCharsets.US_ASCII);
        ByteBuffer db = ByteBuffer.allocateDirect(dict.length);
        db.put(dict).flip();
        Deflater d = new Deflater();
        ByteBuffer forDeflater = db.duplicate();
        d.setDictionary(forDeflater);
        d.setInput(data);
        d.finish();
        byte[] comp = new byte[600];
        int n = d.deflate(comp);
        d.end();
        Inflater inf = new Inflater();
        inf.setInput(comp, 0, n);
        byte[] back = new byte[data.length];
        int got = inf.inflate(back);
        boolean needs = inf.needsDictionary();
        if (needs) {
            inf.setDictionary(db.duplicate());
            got = inf.inflate(back);
        }
        inf.end();
        return needs + " " + got + " " + Arrays.equals(data, back) + " " + forDeflater.remaining();
    }

    /** Checksums of bytes outside the heap. */
    public static String sumsDirect(int a) {
        byte[] data = text(a, 100 + (a & 31));
        ByteBuffer b = ByteBuffer.allocateDirect(data.length);
        b.put(data).flip();
        CRC32 c = new CRC32();
        c.update(b.duplicate());
        Adler32 ad = new Adler32();
        ad.update(b.duplicate());
        CRC32C cc = new CRC32C();
        cc.update(b.duplicate());
        b.position(3 + (a & 3));
        CRC32 c2 = new CRC32();
        c2.update(b);
        CRC32 heap = new CRC32();
        heap.update(data);
        return Long.toHexString(c.getValue()) + " " + Long.toHexString(ad.getValue()) + " " + Long.toHexString(cc.getValue())
            + " " + Long.toHexString(c2.getValue()) + " " + b.remaining() + " " + (heap.getValue() == c.getValue());
    }

    /** What is written is forced to the device: of the contents nothing changes. */
    public static String forced(int a) throws Exception {
        Path f = Path.of("forced.bin");
        byte first;
        try (FileChannel ch = FileChannel.open(f, StandardOpenOption.CREATE, StandardOpenOption.WRITE, StandardOpenOption.READ)) {
            ch.write(ByteBuffer.wrap(text(a, 40)));
            ch.force(true);
            ch.force(false);
            MappedByteBuffer mb = ch.map(FileChannel.MapMode.READ_WRITE, 0, 40);
            mb.put(1, (byte) ('A' + (a & 15)));
            mb.force();
            mb.isLoaded();
            mb.load();
            first = mb.get(0);
        }
        boolean valid;
        try (FileOutputStream out = new FileOutputStream("synced.bin")) {
            out.write(a);
            out.getFD().sync();
            valid = out.getFD().valid();
        }
        byte second;
        try (Arena arena = Arena.ofConfined();
             FileChannel ch = FileChannel.open(f, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            MemorySegment seg = ch.map(FileChannel.MapMode.READ_WRITE, 0, 40, arena);
            seg.load();
            seg.isLoaded();
            seg.unload();
            second = seg.get(ValueLayout.JAVA_BYTE, 1);
            seg.force();
        }
        return first + " " + valid + " " + second + " " + Files.readAllBytes(f)[1] + " " + Files.size(Path.of("synced.bin"));
    }

    static int inc(int x) {
        return x + 1;
    }

    static int dbl(int x) {
        return 2 * x;
    }

    /** Call sites whose target the program changes. */
    public static String callSites(int a) throws Throwable {
        MethodHandles.Lookup l = MethodHandles.lookup();
        MethodType t = MethodType.methodType(int.class, int.class);
        MethodHandle inc = l.findStatic(Natives_.class, "inc", t);
        MethodHandle dbl = l.findStatic(Natives_.class, "dbl", t);
        MutableCallSite m = new MutableCallSite(inc);
        VolatileCallSite v = new VolatileCallSite(t);
        MethodHandle mi = m.dynamicInvoker();
        MethodHandle vi = v.dynamicInvoker();
        StringBuilder sb = new StringBuilder();
        sb.append((int) mi.invokeExact(a));
        m.setTarget(dbl);
        MutableCallSite.syncAll(new MutableCallSite[] {m});
        sb.append(' ').append((int) mi.invokeExact(a));
        try {
            sb.append(' ').append((int) vi.invokeExact(a));
        } catch (IllegalStateException e) {
            sb.append(" unbound");
        }
        v.setTarget(inc);
        sb.append(' ').append((int) vi.invokeExact(a));
        v.setTarget(dbl);
        sb.append(' ').append((int) vi.invokeExact(a)).append(' ').append(v.getTarget() == dbl).append(m.getTarget() == dbl);
        try {
            v.setTarget(l.findStatic(Natives_.class, "text", MethodType.methodType(byte[].class, int.class, int.class)));
        } catch (java.lang.invoke.WrongMethodTypeException e) {
            sb.append(" type");
        }
        return sb.toString();
    }

    /** Does a host answer?  This machine does. */
    public static String reachable(int a) throws Exception {
        InetAddress v4 = InetAddress.getByAddress(new byte[] {127, 0, 0, 1});
        InetAddress v6 = InetAddress.getByAddress(new byte[] {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1});
        return v4.isReachable(500 + (a & 7)) + " " + v6.isReachable(500);
    }

    /** Memory outside the heap that is made larger and smaller; the fences of a VarHandle. */
    @SuppressWarnings("removal")
    public static String memory(int a) throws Exception {
        java.lang.reflect.Field f = sun.misc.Unsafe.class.getDeclaredField("theUnsafe");
        f.setAccessible(true);
        sun.misc.Unsafe u = (sun.misc.Unsafe) f.get(null);
        long p = u.allocateMemory(8);
        u.putLong(p, 0x0102030405060708L + a);
        long q = u.reallocateMemory(p, 32);
        long kept = u.getLong(q);
        u.putLong(q + 24, kept ^ 0x55);
        long more = u.getLong(q + 24);
        long r = u.reallocateMemory(q, 4);
        int low = u.getInt(r);
        u.freeMemory(r);
        long z = u.reallocateMemory(0, 16);
        u.putByte(z + 15, (byte) a);
        byte last = u.getByte(z + 15);
        u.freeMemory(z);
        java.lang.invoke.VarHandle.fullFence();
        java.lang.invoke.VarHandle.acquireFence();
        java.lang.invoke.VarHandle.releaseFence();
        java.lang.invoke.VarHandle.loadLoadFence();
        java.lang.invoke.VarHandle.storeStoreFence();
        return Long.toHexString(kept) + " " + Long.toHexString(more) + " " + Integer.toHexString(low) + " " + last;
    }

    /** A thread that parks alone: for a time, until a time that has passed, or with the permit
     *  it gave itself. */
    public static String parkedAlone(int a) {
        java.util.concurrent.locks.LockSupport.parkNanos(1000 + (a & 255));
        java.util.concurrent.locks.LockSupport.parkNanos("blocker", 1);
        java.util.concurrent.locks.LockSupport.unpark(Thread.currentThread());
        java.util.concurrent.locks.LockSupport.park();
        java.util.concurrent.locks.LockSupport.parkUntil(System.currentTimeMillis() - 1);
        return "awake " + (java.util.concurrent.locks.LockSupport.getBlocker(Thread.currentThread()) == null) + " "
            + Thread.currentThread().isInterrupted() + " " + (a & 255);
    }

    /** Locks on two files are not in each other's way, locks on one file through two channels
     *  are: which file a channel is on is the system's word (its device and number). */
    public static String twoLocks(int a) throws Exception {
        int n = 10 + (a & 7);
        try (FileChannel x = FileChannel.open(Path.of("x.lock"), StandardOpenOption.CREATE, StandardOpenOption.WRITE);
             FileChannel y = FileChannel.open(Path.of("y.lock"), StandardOpenOption.CREATE, StandardOpenOption.WRITE);
             FileChannel again = FileChannel.open(Path.of("x.lock"), StandardOpenOption.WRITE)) {
            java.nio.channels.FileLock first = x.lock(0, n, false);
            java.nio.channels.FileLock other = y.tryLock(0, n, false);
            String same;
            try {
                same = String.valueOf(again.tryLock(5, n, false) != null);
            } catch (java.nio.channels.OverlappingFileLockException e) {
                same = "overlap";
            }
            java.nio.channels.FileLock beside = again.tryLock(n, 5, false);
            return first.isValid() + " " + (other != null && other.isValid()) + " " + same + " " + (beside != null && beside.isValid())
                + " " + first.overlaps(n - 1, 1) + first.overlaps(n, 1);
        }
    }

    /** The bytecode index of the instruction a frame is at (the model numbers its instructions
     *  its own way: the converter's table gives the bytecode index of each).  (The harness
     *  compares a run with one of instrumented bytecode, whose indices are others: what the
     *  two have in common is compared.) */
    public static boolean bytecodeIndex() {
        return StackWalker.getInstance().walk(s -> s.findFirst().get().getByteCodeIndex()) >= 0;
    }

    /** ... in a synchronized method (to whose body the model adds instructions of its own), at
     *  two places: the later one has the larger index. */
    public static synchronized String bytecodeIndices(int a) {
        int first = StackWalker.getInstance().walk(s -> s.findFirst().get().getByteCodeIndex());
        long x = a;
        for (int i = 0; i < (a & 3); i++) x = x * 31 + i;
        int second = StackWalker.getInstance().walk(s -> s.findFirst().get().getByteCodeIndex());
        return (first >= 0) + " " + (second > first) + " " + x;
    }
}
