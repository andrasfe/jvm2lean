package feat;

import java.lang.management.LockInfo;
import java.lang.management.ManagementFactory;
import java.lang.management.MonitorInfo;
import java.lang.management.ThreadInfo;
import java.lang.management.ThreadMXBean;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.locks.ReentrantLock;
import java.util.concurrent.locks.ReentrantReadWriteLock;

/** The JVM's account of its threads (ThreadMXBean): which wait for one another without end,
 *  what each has locked and where, how much processor time each has had. */
public class Manage_ {
    /** The names of those of the threads `mine` that are among `ids` (null: none), sorted. */
    static String names(long[] ids, Thread... mine) {
        // (none: null — or, once some threads of the JVM are deadlocked, none of these)
        if (ids == null) return "[]";
        List<String> out = new ArrayList<>();
        for (Thread t : mine) {
            for (long id : ids) {
                if (id == t.threadId()) out.add(t.getName());
            }
        }
        Collections.sort(out);
        return out.toString();
    }

    static Thread daemon(String name, Runnable r) {
        Thread t = new Thread(r, name);
        t.setDaemon(true);
        return t;
    }

    static void until(Thread t, Thread.State s) throws InterruptedException {
        while (t.getState() != s) Thread.sleep(1);
    }

    /** Two threads, each with a monitor the other wants: found by both searches.  A third
     *  that wants one of the monitors is in no cycle. */
    public static String monitors(int a) throws Exception {
        ThreadMXBean bean = ManagementFactory.getThreadMXBean();
        Object x = new Object(), y = new Object();
        CountDownLatch both = new CountDownLatch(2), go = new CountDownLatch(1);
        Thread p = daemon("p" + (a & 1), () -> {
            synchronized (x) {
                both.countDown();
                try { go.await(); } catch (InterruptedException e) { }
                synchronized (y) { }
            }
        });
        Thread q = daemon("q", () -> {
            synchronized (y) {
                both.countDown();
                try { go.await(); } catch (InterruptedException e) { }
                synchronized (x) { }
            }
        });
        String before = names(bean.findMonitorDeadlockedThreads(), p, q);
        p.start();
        q.start();
        both.await();
        go.countDown();
        until(p, Thread.State.BLOCKED);
        until(q, Thread.State.BLOCKED);
        Thread r = daemon("r", () -> { synchronized (x) { } });
        r.start();
        until(r, Thread.State.BLOCKED);
        ThreadInfo pi = bean.getThreadInfo(p.threadId());
        return before + " " + names(bean.findMonitorDeadlockedThreads(), p, q, r) + " " + names(bean.findDeadlockedThreads(), p, q, r) + " "
            + (pi.getLockOwnerId() == q.threadId()) + " " + pi.getLockOwnerName() + " " + pi.getLockInfo().getClassName();
    }

    /** The same with locks of java.util.concurrent: only the search that knows them finds it.
     *  And a cycle through a monitor and a lock. */
    public static String locks(int a) throws Exception {
        ThreadMXBean bean = ManagementFactory.getThreadMXBean();
        ReentrantLock x = new ReentrantLock(), y = new ReentrantLock();
        CountDownLatch both = new CountDownLatch(2), go = new CountDownLatch(1);
        Thread p = daemon("lp", () -> {
            x.lock();
            both.countDown();
            try { go.await(); } catch (InterruptedException e) { }
            y.lock();
        });
        Thread q = daemon("lq" + (a & 1), () -> {
            y.lock();
            both.countDown();
            try { go.await(); } catch (InterruptedException e) { }
            x.lock();
        });
        p.start();
        q.start();
        both.await();
        go.countDown();
        until(p, Thread.State.WAITING);
        until(q, Thread.State.WAITING);
        while (!x.hasQueuedThread(q) || !y.hasQueuedThread(p)) Thread.sleep(1);
        String first = names(bean.findMonitorDeadlockedThreads(), p, q) + " " + names(bean.findDeadlockedThreads(), p, q);
        // a monitor and a lock
        Object m = new Object();
        ReentrantLock l = new ReentrantLock();
        CountDownLatch both2 = new CountDownLatch(2), go2 = new CountDownLatch(1);
        Thread s = daemon("ms", () -> {
            synchronized (m) {
                both2.countDown();
                try { go2.await(); } catch (InterruptedException e) { }
                l.lock();
            }
        });
        Thread t = daemon("mt", () -> {
            l.lock();
            both2.countDown();
            try { go2.await(); } catch (InterruptedException e) { }
            synchronized (m) { }
        });
        s.start();
        t.start();
        both2.await();
        go2.countDown();
        until(t, Thread.State.BLOCKED);
        until(s, Thread.State.WAITING);
        while (!l.hasQueuedThread(s)) Thread.sleep(1);
        ThreadInfo si = bean.getThreadInfo(s.threadId());
        return first + " " + names(bean.findMonitorDeadlockedThreads(), s, t) + " " + names(bean.findDeadlockedThreads(), s, t) + " "
            + si.getThreadState() + " " + si.getLockInfo().getClassName() + " " + (si.getLockOwnerId() == t.threadId());
    }

    static String monitorsOf(ThreadInfo i) {
        StringBuilder sb = new StringBuilder();
        for (MonitorInfo m : i.getLockedMonitors()) {
            sb.append(m.getClassName()).append('@').append(m.getLockedStackDepth()).append(':')
                .append(m.getLockedStackFrame() == null ? "-" : m.getLockedStackFrame().getMethodName()).append(' ');
        }
        sb.append("| ");
        List<String> ls = new ArrayList<>();
        for (LockInfo l : i.getLockedSynchronizers()) ls.add(l.getClassName());
        Collections.sort(ls);
        return sb.append(ls).toString();
    }

    static void inner(Object b, CountDownLatch held, CountDownLatch release) {
        synchronized (b) {
            held.countDown();
            try { release.await(); } catch (InterruptedException e) { }
        }
    }

    /** The locks of java.util.concurrent a thread has. */
    public static String synchronizers(int a) throws Exception {
        ThreadMXBean bean = ManagementFactory.getThreadMXBean();
        ReentrantLock l = new ReentrantLock();
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock();
        ReentrantLock free = new ReentrantLock();
        CountDownLatch held = new CountDownLatch(1), release = new CountDownLatch(1);
        Thread t = daemon("owner" + (a & 1), () -> {
            l.lock();
            rw.writeLock().lock();
            held.countDown();
            try { release.await(); } catch (InterruptedException e) { }
            rw.writeLock().unlock();
            l.unlock();
        });
        t.start();
        held.await();
        until(t, Thread.State.WAITING);
        ThreadInfo one = bean.getThreadInfo(new long[] {t.threadId()}, true, true)[0];
        ThreadInfo plain = bean.getThreadInfo(new long[] {t.threadId()}, false, false)[0];
        ThreadInfo[] two = bean.getThreadInfo(new long[] {987654321L, t.threadId()}, false, true, 2);
        String r = monitorsOf(one) + " / " + monitorsOf(plain) + " / " + (two[0] == null) + " " + two[1].getStackTrace().length + " " + monitorsOf(two[1])
            + " / " + one.getThreadState() + " " + one.getLockInfo().getClassName() + " " + (one.getStackTrace().length > 3) + " " + one.getLockOwnerId()
            + " " + bean.isObjectMonitorUsageSupported() + " " + bean.isSynchronizerUsageSupported() + " " + free.isLocked();
        release.countDown();
        t.join();
        return r + " " + monitorsOf(bean.getThreadInfo(new long[] {Thread.currentThread().threadId(), t.threadId()}, true, true)[0]);
    }

    /** The monitors a thread has, with the frames that locked them. */
    public static String held(int a) throws Exception {
        ThreadMXBean bean = ManagementFactory.getThreadMXBean();
        Object m1 = new int[0], m2 = "text" + a;
        CountDownLatch held = new CountDownLatch(1), release = new CountDownLatch(1);
        Thread t = daemon("holder" + (a & 1), () -> {
            synchronized (m1) {
                inner(m2, held, release);
            }
        });
        t.start();
        held.await();
        until(t, Thread.State.WAITING);
        String r = monitorsOf(bean.getThreadInfo(new long[] {t.threadId()}, true, false)[0]);
        release.countDown();
        t.join();
        return r;
    }

    /** The monitors of synchronized methods (of the class, of the object), one of them entered
     *  twice; with {@code a % 3 == 0} the thread waits on it, in the frame that entered it last. */
    public static String heldBySync(int a) throws Exception {
        ThreadMXBean bean = ManagementFactory.getThreadMXBean();
        Holder o = new Holder();
        CountDownLatch held = new CountDownLatch(1), release = new CountDownLatch(1);
        Thread t = daemon("sync" + (a & 1), () -> {
            synchronized (o) {
                if (a % 3 == 0) o.waitHere(held); else o.enter(held, release);
            }
        });
        t.start();
        held.await();
        until(t, Thread.State.WAITING);
        String r = monitorsOf(bean.getThreadInfo(new long[] {t.threadId()}, true, false)[0]);
        release.countDown();
        synchronized (o) { o.done = true; o.notifyAll(); }
        t.join();
        return r;
    }

    static final class Holder {
        boolean done;
        synchronized void enter(CountDownLatch held, CountDownLatch release) { inStatic(held, release); }
        static synchronized void inStatic(CountDownLatch held, CountDownLatch release) {
            held.countDown();
            try { release.await(); } catch (InterruptedException e) { }
        }
        synchronized void waitHere(CountDownLatch held) {
            held.countDown();
            while (!done) try { wait(); } catch (InterruptedException e) { }
        }
    }

    /** All threads at once. */
    public static String everyone(int a) throws Exception {
        ThreadMXBean bean = ManagementFactory.getThreadMXBean();
        CountDownLatch release = new CountDownLatch(1);
        Thread t = daemon("one" + (a & 1), () -> { try { release.await(); } catch (InterruptedException e) { } });
        t.start();
        until(t, Thread.State.WAITING);
        String r = "";
        for (ThreadInfo i : bean.dumpAllThreads(false, true, 3)) {
            if (i.getThreadId() == t.threadId()) r += i.getThreadName() + " " + i.getThreadState() + " " + i.getStackTrace().length + " " + monitorsOf(i);
        }
        release.countDown();
        t.join();
        return r;
    }

    /** Processor time and memory by thread: numbers of the JVM's, or -1 for a thread that is
     *  not alive, or when the JVM is told not to measure. */
    public static String times(int a) throws Exception {
        ThreadMXBean bean = ManagementFactory.getThreadMXBean();
        com.sun.management.ThreadMXBean more = (com.sun.management.ThreadMXBean) bean;
        Thread done = new Thread(() -> { }, "done");
        done.start();
        done.join();
        long me = Thread.currentThread().threadId();
        StringBuilder sb = new StringBuilder();
        sb.append(bean.isThreadCpuTimeSupported()).append(' ').append(bean.isCurrentThreadCpuTimeSupported()).append(' ').append(bean.isThreadCpuTimeEnabled()).append(' ')
            .append(bean.getCurrentThreadCpuTime() >= 0).append(' ').append(bean.getCurrentThreadUserTime() >= 0).append(' ')
            .append(bean.getThreadCpuTime(me) >= 0).append(' ').append(bean.getThreadUserTime(me) >= 0).append(' ')
            .append(bean.getThreadCpuTime(done.threadId())).append(' ').append(bean.getThreadUserTime(done.threadId())).append(' ')
            .append(Arrays.toString(more.getThreadCpuTime(new long[] {done.threadId(), 987654321L}))).append(' ')
            .append(more.isThreadAllocatedMemorySupported()).append(' ').append(more.isThreadAllocatedMemoryEnabled()).append(' ')
            .append(more.getThreadAllocatedBytes(me) >= 0).append(' ').append(more.getCurrentThreadAllocatedBytes() >= 0).append(' ')
            .append(more.getThreadAllocatedBytes(done.threadId())).append(' ').append(more.getTotalThreadAllocatedBytes() >= 0);
        bean.setThreadCpuTimeEnabled(false);
        more.setThreadAllocatedMemoryEnabled(false);
        sb.append(" | ").append(bean.isThreadCpuTimeEnabled()).append(' ');
        try {
            sb.append(bean.getCurrentThreadCpuTime());
        } catch (UnsupportedOperationException e) {
            sb.append(e.getMessage());
        }
        sb.append(' ');
        try {
            sb.append(more.getThreadAllocatedBytes(me));
        } catch (UnsupportedOperationException e) {
            sb.append(e.getMessage());
        }
        bean.setThreadCpuTimeEnabled(true);
        more.setThreadAllocatedMemoryEnabled(true);
        try {
            bean.getThreadCpuTime(0);
        } catch (IllegalArgumentException e) {
            sb.append(" | ").append(e.getMessage());
        }
        bean.setThreadContentionMonitoringEnabled(true);
        sb.append(' ').append(bean.isThreadContentionMonitoringEnabled());
        bean.setThreadContentionMonitoringEnabled(false);
        bean.resetPeakThreadCount();
        return sb.append(' ').append(bean.getPeakThreadCount() >= 1).toString();
    }

    /** All threads the JVM knows: among them the one that asks, and one that was started. */
    public static String all(int a) throws Exception {
        ThreadMXBean bean = ManagementFactory.getThreadMXBean();
        CountDownLatch release = new CountDownLatch(1);
        Thread t = daemon("sitting", () -> { try { release.await(); } catch (InterruptedException e) { } });
        t.start();
        until(t, Thread.State.WAITING);
        long[] ids = bean.getAllThreadIds();
        String r = names(ids, Thread.currentThread()).equals("[" + Thread.currentThread().getName() + "]") + " " + names(ids, t);
        release.countDown();
        t.join();
        return r + " " + names(bean.getAllThreadIds(), t);
    }
}
