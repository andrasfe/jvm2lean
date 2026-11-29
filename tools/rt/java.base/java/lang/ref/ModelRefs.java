package java.lang.ref;

/**
 * What a JVM does with the references a collection has cleared: it puts each in the queue it
 * was made with (HotSpot hands them to the "Reference Handler" thread, which calls
 * {@code Reference.enqueueFromPending}: this is its body; the public {@code enqueue} is not
 * for every reference — a cleaner's refuses it).  The model's collection (JVM/Threads.lean: {@code Runtime.gc})
 * calls this on the thread that asked for it.  This class exists only in the model (tools/rt).
 */
public final class ModelRefs {
    private ModelRefs() { }

    @SuppressWarnings({"unchecked", "rawtypes"})
    static void collected(Object[] cleared) {
        for (Object o : cleared) {
            Reference r = (Reference) o;
            ReferenceQueue q = r.queue;
            if (q != ReferenceQueue.NULL_QUEUE) q.enqueue(r);
        }
    }
}
