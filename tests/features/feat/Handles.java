package feat;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;
import java.util.concurrent.ConcurrentLinkedDeque;
import java.util.concurrent.ConcurrentLinkedQueue;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicIntegerArray;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicLongArray;
import java.util.concurrent.atomic.AtomicReference;
import java.util.concurrent.atomic.AtomicReferenceArray;
import java.util.concurrent.atomic.AtomicIntegerFieldUpdater;
import java.util.concurrent.atomic.LongAdder;

/** Variable handles (java.lang.invoke.VarHandle) and the library classes built on them. */
public class Handles {
    static int counter;
    static String label = "L";
    int value;
    volatile long big;
    String name = "n";
    byte small;
    boolean flag;
    double ratio;
    volatile int updated;

    static final VarHandle VALUE, BIG, NAME, SMALL, FLAG, RATIO, COUNTER, LABEL;
    static final VarHandle INTS = MethodHandles.arrayElementVarHandle(int[].class);
    static final VarHandle LONGS = MethodHandles.arrayElementVarHandle(long[].class);
    static final VarHandle STRS = MethodHandles.arrayElementVarHandle(String[].class);
    static final VarHandle AS_INT = MethodHandles.byteArrayViewVarHandle(int[].class, java.nio.ByteOrder.LITTLE_ENDIAN);
    static final VarHandle AS_LONG_BE = MethodHandles.byteArrayViewVarHandle(long[].class, java.nio.ByteOrder.BIG_ENDIAN);

    static {
        try {
            MethodHandles.Lookup l = MethodHandles.lookup();
            VALUE = l.findVarHandle(Handles.class, "value", int.class);
            BIG = l.findVarHandle(Handles.class, "big", long.class);
            NAME = l.findVarHandle(Handles.class, "name", String.class);
            SMALL = l.findVarHandle(Handles.class, "small", byte.class);
            FLAG = l.findVarHandle(Handles.class, "flag", boolean.class);
            RATIO = l.findVarHandle(Handles.class, "ratio", double.class);
            COUNTER = l.findStaticVarHandle(Handles.class, "counter", int.class);
            LABEL = l.findStaticVarHandle(Handles.class, "label", String.class);
        } catch (ReflectiveOperationException e) {
            throw new ExceptionInInitializerError(e);
        }
    }

    public static int fieldGetSet(int a) {
        Handles h = new Handles();
        VALUE.set(h, a);
        int got = (int) VALUE.get(h);
        int before = (int) VALUE.getAndAdd(h, 3);
        VALUE.setVolatile(h, h.value * 2);
        return got + before + h.value + (int) VALUE.getVolatile(h);
    }

    public static String compareAndSet(int a, int b) {
        Handles h = new Handles();
        h.value = a;
        boolean first = VALUE.compareAndSet(h, a, b);
        boolean second = VALUE.compareAndSet(h, a, b + 1);
        int witness = (int) VALUE.compareAndExchange(h, b, 7);
        return first + "/" + second + "/" + witness + "/" + h.value;
    }

    public static long longField(int a) {
        Handles h = new Handles();
        BIG.set(h, a * 1000000007L);
        long old = (long) BIG.getAndSet(h, 5L);
        long sum = (long) BIG.getAndAdd(h, (long) a);
        return old ^ sum ^ h.big ^ (long) BIG.getAndBitwiseOr(h, 0xF0L);
    }

    public static String refField(String s) {
        Handles h = new Handles();
        String old = (String) NAME.getAndSet(h, s);
        boolean swapped = NAME.compareAndSet(h, s, s + "!");
        boolean again = NAME.compareAndSet(h, "other", "x");
        return old + h.name + swapped + again + (String) NAME.get(h);
    }

    public static String narrowFields(int a) {
        Handles h = new Handles();
        SMALL.set(h, (byte) a);
        FLAG.set(h, (a & 1) == 0);
        RATIO.set(h, a / 4.0);
        byte s = (byte) SMALL.get(h);
        boolean f = (boolean) FLAG.get(h);
        double r = (double) RATIO.get(h);
        return s + "/" + f + "/" + r + "/" + (byte) SMALL.getAndAdd(h, (byte) 100) + "/" + h.small;
    }

    public static String staticFields(int a) {
        COUNTER.set(a);
        int before = (int) COUNTER.getAndAdd(2);
        LABEL.set("v" + a);
        return before + "/" + counter + "/" + (String) LABEL.get() + "/" + label;
    }

    public static int arrayElements(int a, int i) {
        int[] xs = {1, 2, 3, 4};
        try {
            INTS.set(xs, i, a);
            return (int) INTS.get(xs, i) + xs[0] + (int) INTS.getAndAdd(xs, i, 10) + xs[3];
        } catch (ArrayIndexOutOfBoundsException e) {
            return -1;
        }
    }

    public static String arrayOfRefs(String s, int i) {
        String[] xs = {"a", "b", "c"};
        try {
            STRS.set(xs, i, s);
            long[] ls = new long[2];
            LONGS.set(ls, i & 1, 42L);
            return (String) STRS.get(xs, i) + xs[0] + STRS.compareAndSet(xs, i, s, "z") + xs[i] + ls[0] + ls[1];
        } catch (ArrayIndexOutOfBoundsException e) {
            return "out";
        }
    }

    public static String nullReceiver(int a) {
        try {
            VALUE.set((Handles) null, a);
            return "set";
        } catch (NullPointerException e) {
            return "npe";
        }
    }

    public static String byteViews(int a, int at) {
        byte[] bytes = new byte[12];
        try {
            AS_INT.set(bytes, at, a);
            AS_LONG_BE.set(bytes, 4, (long) a * 3);
            return java.util.Arrays.toString(bytes) + (int) AS_INT.get(bytes, at) + "/" + (long) AS_LONG_BE.get(bytes, 4);
        } catch (IndexOutOfBoundsException e) {
            return "out";
        }
    }

    public static String describe(int a) {
        return VALUE.varType().getName() + VALUE.coordinateTypes() + INTS.varType() + INTS.coordinateTypes().size()
            + VALUE.isAccessModeSupported(VarHandle.AccessMode.GET_AND_ADD) + NAME.isAccessModeSupported(VarHandle.AccessMode.GET_AND_ADD);
    }

    public static String atomics(int a) {
        AtomicInteger i = new AtomicInteger(a);
        AtomicLong l = new AtomicLong(a);
        AtomicBoolean b = new AtomicBoolean();
        AtomicReference<String> r = new AtomicReference<>("r");
        int x = i.incrementAndGet() + i.getAndAdd(5) + i.updateAndGet(v -> v * 2) + i.accumulateAndGet(3, Integer::sum);
        long y = l.addAndGet(10) + l.getAndIncrement();
        boolean z = b.compareAndSet(false, true) & b.getAndSet(false) & !b.get();
        return x + "/" + y + "/" + z + "/" + r.getAndSet("s") + r.updateAndGet(s -> s + a) + i + l + b + r;
    }

    public static String atomicArrays(int a, int i) {
        AtomicIntegerArray xs = new AtomicIntegerArray(4);
        AtomicLongArray ls = new AtomicLongArray(new long[] {1, 2, 3});
        AtomicReferenceArray<String> rs = new AtomicReferenceArray<>(new String[] {"p", "q"});
        try {
            xs.set(i, a);
            int v = xs.incrementAndGet(i) + xs.getAndAdd(i, 4) + xs.length();
            boolean c = xs.compareAndSet(i, a + 5, 0) | rs.compareAndSet(i & 1, "p", "P");
            return v + "/" + c + "/" + xs + ls.addAndGet(i % 3, a) + rs + rs.getAndSet(1, "Q");
        } catch (IndexOutOfBoundsException e) {
            return "out";
        }
    }

    public static String fieldUpdater(int a) {
        AtomicIntegerFieldUpdater<Handles> u = AtomicIntegerFieldUpdater.newUpdater(Handles.class, "updated");
        Handles h = new Handles();
        return u.addAndGet(h, a) + "/" + u.getAndIncrement(h) + "/" + u.compareAndSet(h, a + 1, 9) + "/" + h.updated;
    }

    public static String adder(int a) {
        LongAdder s = new LongAdder();
        for (int i = 0; i < (a & 7); i++) s.add(i * a);
        s.increment();
        return s.sum() + "/" + s.intValue() + "/" + s;
    }

    public static String concurrentQueues(int a) {
        ConcurrentLinkedQueue<Integer> q = new ConcurrentLinkedQueue<>();
        ConcurrentLinkedDeque<String> d = new ConcurrentLinkedDeque<>();
        for (int i = 0; i < 4; i++) {
            q.add(a + i);
            d.addFirst("e" + i);
        }
        return q.poll() + "/" + q.peek() + "/" + q.size() + q + d.pollLast() + d.peekFirst() + d + q.contains(a + 2);
    }
}
