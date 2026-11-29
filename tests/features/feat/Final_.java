package feat;

import java.lang.ref.PhantomReference;
import java.lang.ref.Reference;
import java.lang.ref.ReferenceQueue;
import java.lang.ref.WeakReference;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.concurrent.CopyOnWriteArrayList;

/** Finalizers: the method finalize() of an object that nothing holds any more, which the
 *  JVM calls once — after a collection has found the object, on the JDK's finalizer thread. */
@SuppressWarnings("removal")
public class Final_ {
    static class F implements Cloneable {
        final String name;
        final CopyOnWriteArrayList<String> log;
        F(String name, CopyOnWriteArrayList<String> log) {
            this.name = name;
            this.log = log;
        }
        @Override protected void finalize() {
            log.add(name);
        }
        @Override public F clone() throws CloneNotSupportedException {
            return (F) super.clone();
        }
    }

    /** (A type the test harness makes no object of: so it makes none of the classes here, whose
     *  finalizers would run whenever the JVM it runs in sees fit.) */
    static CopyOnWriteArrayList<String> newLog() {
        return new CopyOnWriteArrayList<>();
    }

    /** Collections, until the log has n entries (or it seems that none will come). */
    static void await(CopyOnWriteArrayList<String> log, int n) throws InterruptedException {
        for (int i = 0; i < 300 && log.size() < n; i++) {
            System.gc();
            Thread.sleep(5);
        }
    }

    /** A few collections more: for what must not happen. */
    static void more() throws InterruptedException {
        for (int i = 0; i < 3; i++) {
            System.gc();
            Thread.sleep(10);
        }
    }

    static String sorted(List<String> log) {
        List<String> l = new ArrayList<>(log);
        Collections.sort(l);
        return l.toString();
    }

    static void make(String name, CopyOnWriteArrayList<String> log) {
        new F(name, log);
    }

    /** The finalizer of an object that is dropped runs, once. */
    public static String once() throws Exception {
        CopyOnWriteArrayList<String> log = newLog();
        make("a", log);
        await(log, 1);
        more();
        return log.toString();
    }

    static class Who {
        final CopyOnWriteArrayList<String> log;
        Who(CopyOnWriteArrayList<String> log) {
            this.log = log;
        }
        @Override protected void finalize() {
            Thread t = Thread.currentThread();
            StringBuilder sb = new StringBuilder();
            for (StackTraceElement e : new Throwable().getStackTrace()) {
                sb.append(' ').append(e.getClassName()).append('.').append(e.getMethodName());
            }
            log.add(t.getName() + " " + t.isDaemon() + " " + t.getPriority() + " " + t.getThreadGroup().getName() + " "
                + (t.getContextClassLoader() == null) + " " + t.isVirtual() + " " + (t.getThreadGroup().getParent() == null) + sb);
        }
    }

    static void makeWho(CopyOnWriteArrayList<String> log) {
        new Who(log);
    }

    /** The thread a finalizer runs on, and what has called it. */
    public static String thread() throws Exception {
        CopyOnWriteArrayList<String> log = newLog();
        makeWho(log);
        await(log, 1);
        return log.toString();
    }

    static class Back {
        final CopyOnWriteArrayList<String> log;
        final java.util.concurrent.atomic.AtomicReference<Object> saved;
        Back(CopyOnWriteArrayList<String> log, java.util.concurrent.atomic.AtomicReference<Object> saved) {
            this.log = log;
            this.saved = saved;
        }
        @Override protected void finalize() {
            log.add("fin");
            saved.set(this);
        }
    }

    static void makeBack(CopyOnWriteArrayList<String> log, java.util.concurrent.atomic.AtomicReference<Object> saved) {
        new Back(log, saved);
    }

    /** A finalizer that makes its object reachable again: it does not run a second time when
     *  the object is dropped again. */
    public static String again() throws Exception {
        CopyOnWriteArrayList<String> log = newLog();
        java.util.concurrent.atomic.AtomicReference<Object> saved = new java.util.concurrent.atomic.AtomicReference<>();
        makeBack(log, saved);
        await(log, 1);
        for (int i = 0; i < 300 && saved.get() == null; i++) Thread.sleep(5);
        boolean back = saved.get() != null;
        saved.set(null);
        more();
        return log + " " + back;
    }

    static class Sub extends F {
        Sub(String name, CopyOnWriteArrayList<String> log) {
            super(name, log);
        }
    }

    static class Quiet extends F {
        Quiet(String name, CopyOnWriteArrayList<String> log) {
            super(name, log);
        }
        @Override protected void finalize() { }
    }

    static class Loud extends Quiet {
        Loud(String name, CopyOnWriteArrayList<String> log) {
            super(name, log);
        }
        @Override protected void finalize() {
            log.add("loud " + name);
        }
    }

    static class Up extends Quiet {
        Up(String name, CopyOnWriteArrayList<String> log) {
            super(name, log);
        }
    }

    static void makeKinds(CopyOnWriteArrayList<String> log) {
        new Sub("s", log);
        new Quiet("q", log);
        new Loud("l", log);
        new Up("u", log);
    }

    /** A class has the finalizer of its superclass; one with an empty finalize() has none, nor
     *  have its subclasses, until one declares another. */
    public static String inherited() throws Exception {
        CopyOnWriteArrayList<String> log = newLog();
        makeKinds(log);
        await(log, 2);
        more();
        return sorted(log);
    }

    static class Early {
        final CopyOnWriteArrayList<String> log;
        Early(String n, CopyOnWriteArrayList<String> log) {
            this.log = log;
            if (n.isEmpty()) throw new IllegalArgumentException("early");
            super();
        }
        @Override protected void finalize() {
            log.add("early");
        }
    }

    static class Late {
        final CopyOnWriteArrayList<String> log;
        Late(CopyOnWriteArrayList<String> log) {
            super();
            this.log = log;
            log.add("made");
            throw new IllegalStateException("late");
        }
        @Override protected void finalize() {
            log.add("late");
        }
    }

    /** An object waits for its finalizer from the end of Object's constructor on: not one
     *  whose constructor throws before it calls that of the superclass, but one whose
     *  constructor throws after. */
    public static String construction() throws Exception {
        CopyOnWriteArrayList<String> built = newLog();
        try {
            new Early("", built);
        } catch (IllegalArgumentException e) {
            built.add("refused");
        }
        try {
            new Late(built);
        } catch (IllegalStateException e) {
            built.add("thrown");
        }
        await(built, 4);
        more();
        return built.toString();
    }

    static void makeTwo(CopyOnWriteArrayList<String> log) throws Exception {
        F f = new F("c", log);
        f.clone();
    }

    /** A copy of such an object has its finalizer run too. */
    public static String copied() throws Exception {
        CopyOnWriteArrayList<String> log = newLog();
        makeTwo(log);
        await(log, 2);
        more();
        return log.toString();
    }

    static class Bad extends F {
        Bad(String name, CopyOnWriteArrayList<String> log) {
            super(name, log);
        }
        @Override protected void finalize() {
            log.add("bad " + name);
            throw new IllegalStateException("ignored");
        }
    }

    static void makeBad(CopyOnWriteArrayList<String> log) {
        new Bad("1", log);
    }

    /** What a finalizer throws is ignored; the next finalizer runs. */
    public static String thrown() throws Exception {
        CopyOnWriteArrayList<String> log = newLog();
        makeBad(log);
        await(log, 1);
        make("2", log);
        await(log, 2);
        return log.toString();
    }

    static class Seen {
        final CopyOnWriteArrayList<String> log;
        WeakReference<Seen> self;
        final WeakReference<Object> inner;
        Seen(CopyOnWriteArrayList<String> log, Object referent) {
            this.log = log;
            this.inner = new WeakReference<>(referent);
        }
        @Override protected void finalize() {
            log.add("fin " + (self.get() == null) + " " + (inner.get() != null));
        }
    }

    static Reference<?>[] makeSeen(CopyOnWriteArrayList<String> log, ReferenceQueue<Object> q, Object referent) {
        Seen s = new Seen(log, referent);
        s.self = new WeakReference<>(s, q);
        return new Reference<?>[] {s.self, new PhantomReference<>(s, q)};
    }

    /** The weak references to an object are cleared before its finalizer runs, and go to
     *  their queues; a phantom reference only after the finalizer has run and the object is
     *  dropped for good.  What the object refers to weakly, by a reference only it holds, is
     *  there for the finalizer, if no other collection comes first. */
    public static String order() throws Exception {
        CopyOnWriteArrayList<String> log = newLog();
        ReferenceQueue<Object> q = new ReferenceQueue<>();
        // (held until the collection that is asked for: one the JVM makes by itself while the
        // object is in use would clear the reference to it)
        Object held = new int[1];
        Reference<?>[] refs = makeSeen(log, q, held);
        StringBuilder seq = new StringBuilder();
        int got = 0;
        held = null;
        // (one collection, and no other before the finalizer has run: at another the object
        // would be held again, and what it refers to weakly be cleared)
        System.gc();
        for (int i = 0; i < 2000 && log.isEmpty(); i++) Thread.sleep(1);
        // (the weak reference is from that collection; a queue gives its newest first, so
        // it is taken before the collection that brings the phantom one)
        Reference<?> first = q.remove(5000);
        seq.append(first == refs[0] ? " weak" : first == refs[1] ? " phantom" : " other");
        for (int i = 0; i < 300 && got < 1; i++) {
            System.gc();
            Reference<?> r = q.remove(10);
            if (r != null) {
                got++;
                seq.append(r == refs[0] ? " weak" : r == refs[1] ? " phantom" + log.size() : " other");
            }
        }
        return log + seq.toString();
    }

    static void makeDropped(ReferenceQueue<Object> q) {
        new WeakReference<>(new int[2], q);
    }

    /** A reference that is dropped itself is never put in its queue. */
    public static String dropped() throws Exception {
        ReferenceQueue<Object> q = new ReferenceQueue<>();
        makeDropped(q);
        WeakReference<Object> kept = new WeakReference<>(new int[3], q);
        int n = 0;
        for (int i = 0; i < 300 && n == 0; i++) {
            System.gc();
            if (q.remove(10) != null) n++;
        }
        System.gc();
        Reference<?> r = q.remove(50);
        return n + " " + (r == null) + " " + (kept.get() == null);
    }

    /** Runtime.runFinalization: the finalizers of what collections have found, now. */
    public static String asked() throws Exception {
        CopyOnWriteArrayList<String> log = newLog();
        make("r", log);
        for (int i = 0; i < 300 && log.isEmpty(); i++) {
            System.gc();
            System.runFinalization();
            Thread.sleep(2);
        }
        return log.toString();
    }

    static class Pair extends F {
        final Object other;
        Pair(String name, CopyOnWriteArrayList<String> log, Object other) {
            super(name, log);
            this.other = other;
        }
    }

    static void makePair(CopyOnWriteArrayList<String> log) {
        new Pair("outer", log, new Pair("inner", log, null));
    }

    /** An object that only an object with a finalizer holds has its own run all the same. */
    public static String pair() throws Exception {
        CopyOnWriteArrayList<String> log = newLog();
        makePair(log);
        await(log, 2);
        more();
        return sorted(log);
    }
}
