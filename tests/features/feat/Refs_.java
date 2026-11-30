package feat;

import java.lang.ref.PhantomReference;
import java.lang.ref.Reference;
import java.lang.ref.ReferenceQueue;
import java.lang.ref.SoftReference;
import java.lang.ref.WeakReference;
import java.util.WeakHashMap;

/** References that a collector may clear: what holds while their objects are in use, and
 *  what a program does to them itself. */
public class Refs_ {
    /** While the object is reachable the reference has it; cleared by the program it has none
     *  and is not enqueued, enqueued by the program it is in its queue. */
    public static String held(int a) throws Exception {
        Object o = new int[] {a};
        ReferenceQueue<Object> q = new ReferenceQueue<>();
        WeakReference<Object> w = new WeakReference<>(o, q);
        SoftReference<Object> s = new SoftReference<>(o);
        PhantomReference<Object> p = new PhantomReference<>(o, q);
        System.gc();
        String before = (w.get() == o) + " " + (s.get() == o) + " " + (p.get() == null) + " " + w.refersTo(o) + " " + p.refersTo(o) + " " + (q.poll() == null);
        w.clear();
        boolean enq = s.enqueue();
        boolean enq2 = p.enqueue();
        Reference<?> r = q.remove(1000);
        Reference.reachabilityFence(o);
        return before + " " + (w.get() == null) + " " + w.refersTo(null) + " " + enq + " " + enq2 + " " + (r == p) + " " + (q.poll() == null) + " " + p.refersTo(o);
    }

    /** A map with weak keys, while the keys are in use. */
    public static String weakMap(int a) {
        WeakHashMap<Object, String> m = new WeakHashMap<>();
        Object[] keys = new Object[3];
        for (int i = 0; i < 3; i++) m.put(keys[i] = "k" + (a + i), "v" + i);
        System.gc();
        String r = m.size() + " " + m.get("k" + a) + " " + m.containsKey(keys[2]) + " " + m.remove(keys[1]);
        Reference.reachabilityFence(keys);
        return r + " " + m.size();
    }

    /** An object nothing refers to any more, after a collection was asked for: gone, on the
     *  JVMs there are; the JVM may keep it. */
    public static String collected(int a) throws Exception {
        ReferenceQueue<Object> q = new ReferenceQueue<>();
        WeakReference<Object> w = new WeakReference<>(new int[] {a}, q);
        Reference<?> r = null;
        for (int i = 0; i < 20 && r == null; i++) {
            System.gc();
            r = q.remove(100);
        }
        return (w.get() == null) + " " + (r == w);
    }

    private static void register(java.lang.ref.Cleaner cleaner, int a, int[] seen, java.util.concurrent.CountDownLatch done) {
        Object o = new Object();
        cleaner.register(o, () -> { seen[0] = a + 1; done.countDown(); });
    }

    /** A cleaner's action runs once its object is gone; a soft reference keeps its object while
     *  memory is not short; an object with a weak and a phantom reference loses both. */
    public static String cleaned(int a) throws Exception {
        java.lang.ref.Cleaner cleaner = java.lang.ref.Cleaner.create();
        java.util.concurrent.CountDownLatch done = new java.util.concurrent.CountDownLatch(1);
        int[] seen = new int[1];
        register(cleaner, a, seen, done);
        SoftReference<Object> soft = new SoftReference<>(new int[] {a, 2});
        ReferenceQueue<Object> q = new ReferenceQueue<>();
        Object both = new int[] {a, 3};
        WeakReference<Object> w = new WeakReference<>(both);
        PhantomReference<Object> p = new PhantomReference<>(both, q);
        both = null;
        boolean ran = false;
        Reference<?> r = null;
        for (int i = 0; i < 20 && !(ran && r != null); i++) {
            System.gc();
            ran = done.await(100, java.util.concurrent.TimeUnit.MILLISECONDS);
            if (r == null) r = q.remove(100);
        }
        return ran + " " + seen[0] + " " + (soft.get() != null) + " " + (w.get() == null) + " " + (r == p) + " " + p.refersTo(null);
    }

    private static void fill(WeakHashMap<Object, String> m, int a) {
        for (int i = 0; i < 3; i++) m.put(new int[] {a, i}, "v" + i);
    }

    /** A map with weak keys loses the entries whose keys nothing else holds. */
    public static String weakMapDrops(int a) throws Exception {
        WeakHashMap<Object, String> m = new WeakHashMap<>();
        Object kept = new int[] {a};
        m.put(kept, "kept");
        fill(m, a);
        int before = m.size();
        for (int i = 0; i < 20 && m.size() > 1; i++) {
            System.gc();
            Thread.sleep(20);
        }
        String r = before + " " + m.size() + " " + m.get(kept);
        Reference.reachabilityFence(kept);
        return r;
    }

    enum Colour { RED, GREEN }

    /** After a collection the JDK's own tables, which hold much of what they have weakly, are
     *  what they were for the program: formats, lambdas, method handles, reflection, enums,
     *  thread-local variables. */
    public static String afterCollection(int a) throws Throwable {
        ThreadLocal<Integer> local = ThreadLocal.withInitial(() -> a);
        java.lang.invoke.MethodHandle h = java.lang.invoke.MethodHandles.lookup().findVirtual(String.class, "concat",
            java.lang.invoke.MethodType.methodType(String.class, String.class));
        String before = String.format("%05d|%s", a, Colour.valueOf("GREEN")) + local.get() + (String) h.invokeExact("x", "y");
        System.gc();
        System.gc();
        java.util.function.IntUnaryOperator twice = x -> 2 * x;
        java.lang.invoke.MethodHandle h2 = java.lang.invoke.MethodHandles.lookup().findVirtual(String.class, "concat",
            java.lang.invoke.MethodType.methodType(String.class, String.class));
        String after = String.format("%05d|%s", a, Colour.valueOf("GREEN")) + local.get() + (String) h2.invokeExact("x", "y");
        return before.equals(after) + " " + twice.applyAsInt(a) + " " + (h.type() == h2.type()) + " " + Colour.class.getMethod("values").getName()
            + " " + java.util.List.of(1, 2, 3).stream().mapToInt(Integer::intValue).sum() + " " + ("s" + a + 'c' + 1.5) + " " + Integer.valueOf(a).hashCode();
    }
}
