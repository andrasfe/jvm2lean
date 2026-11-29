package java.lang.ref;

/**
 * What a JVM does for {@code java.lang.ref} besides collecting.  This class exists only in
 * the model (tools/rt).
 *
 * <p>The references a collection has cleared go to the queues they were made with (HotSpot
 * hands them to the "Reference Handler" thread, which calls
 * {@code Reference.enqueueFromPending}: {@link #collected} is its body; the public
 * {@code enqueue} is not for every reference — a cleaner's refuses it).  The model's
 * collection (JVM/Threads.lean: {@code Runtime.gc}) calls it on the thread that asked.
 *
 * <p>An object of a class with a finalizer is made known to {@code Finalizer} when
 * {@code Object}'s constructor returns for it, and when it is made as a copy of another
 * (HotSpot: {@code register_finalizer}; JVM/Native.lean: {@code created}, {@code Object.clone}).
 * The thread that runs the finalizers, which a JVM starts before the program, is started
 * here when a collection first finds an object for it: until then it would only wait.
 */
public final class ModelRefs {
    private ModelRefs() { }

    private static boolean finalizing;

    @SuppressWarnings({"unchecked", "rawtypes"})
    static void collected(Object[] cleared) {
        for (Object o : cleared) {
            Reference r = (Reference) o;
            ReferenceQueue q = r.queue;
            if (q != ReferenceQueue.NULL_QUEUE) q.enqueue(r);
        }
    }

    /** {@link #collected}, when some of the references are of objects that wait for a finalizer. */
    static void found(Object[] cleared) {
        synchronized (ModelRefs.class) {
            if (!finalizing) {
                finalizing = true;
                // (Reference's own startThreads, and Finalizer.startFinalizerThread)
                ThreadGroup tg = Thread.currentThread().getThreadGroup();
                for (ThreadGroup tgn = tg; tgn != null; tg = tgn, tgn = tg.getParent());
                Thread finalizer = finalizerThread(tg);
                finalizer.setPriority(Thread.MAX_PRIORITY - 2);
                finalizer.setDaemon(true);
                // (a JVM makes this thread before there is a class loader for it to have)
                finalizer.setContextClassLoader(null);
                finalizer.start();
            }
        }
        collected(cleared);
    }

    /** {@code new Finalizer.FinalizerThread(tg)} (tools: Boot.java has the body). */
    private static native Thread finalizerThread(ThreadGroup tg);

    /** An object of a class with a finalizer, at the end of {@code Object}'s constructor. */
    static void created(Object o) {
        Finalizer.register(o);
    }

    /** A copy ({@code Object.clone}) of an object of a class with a finalizer. */
    static Object cloned(Object o) {
        Finalizer.register(o);
        return o;
    }
}
