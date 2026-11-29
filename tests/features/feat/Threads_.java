package feat;

import java.util.concurrent.CompletableFuture;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.LinkedBlockingQueue;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.locks.ReentrantLock;

/** Threads.  Every test waits for the threads it starts, and its result does not depend on how they are scheduled. */
public class Threads_ {
    public static int startJoin(int a) throws InterruptedException {
        int[] box = new int[1];
        Thread t = new Thread(() -> box[0] = a * 2, "worker");
        t.start();
        t.join();
        return box[0] + (t.isAlive() ? 1 : 0);
    }

    public static String states(int a) throws InterruptedException {
        Thread t = new Thread(() -> { }, "w");
        // (a new thread is a daemon if the thread that creates it is one: set it)
        t.setDaemon((a & 1) == 0);
        String s = t.getState() + "/" + t.isAlive();
        t.start();
        t.join();
        return s + "/" + t.getState() + "/" + t.isAlive() + "/" + t.getName() + "/" + t.isDaemon() + "/" + Thread.currentThread().getName();
    }

    public static String startTwice(int a) throws InterruptedException {
        Thread t = new Thread(() -> { }, "w");
        t.start();
        try {
            t.start();
            return "started twice";
        } catch (IllegalThreadStateException e) {
            return "ITSE";
        } finally {
            t.join();
        }
    }

    public static int subclass(int a) throws InterruptedException {
        class Worker extends Thread {
            int result;

            @Override
            public void run() {
                result = a + 7;
            }
        }
        Worker w = new Worker();
        w.setName("sub");
        w.start();
        w.join();
        return w.result;
    }

    public static int synchronizedCounter(int a) throws InterruptedException {
        int[] c = new int[1];
        Object lock = new Object();
        Runnable r = () -> {
            for (int i = 0; i < 20; i++) {
                synchronized (lock) {
                    c[0]++;
                }
            }
        };
        Thread t1 = new Thread(r, "t1");
        Thread t2 = new Thread(r, "t2");
        t1.start();
        t2.start();
        t1.join();
        t2.join();
        return c[0] + (a & 1);
    }

    private static int total;

    private static synchronized void add(int n) {
        total += n;
    }

    public static int synchronizedMethod(int a) throws InterruptedException {
        total = 0;
        Thread[] ts = new Thread[3];
        for (int k = 0; k < ts.length; k++) {
            int n = k + 1;
            ts[k] = new Thread(() -> {
                for (int i = 0; i < 10; i++) add(n);
            }, "t" + k);
            ts[k].start();
        }
        for (Thread t : ts) t.join();
        return total + a;
    }

    public static int atomicCounter(int a) throws InterruptedException {
        AtomicInteger n = new AtomicInteger(a);
        Thread[] ts = new Thread[3];
        for (int k = 0; k < ts.length; k++) {
            ts[k] = new Thread(() -> {
                for (int i = 0; i < 15; i++) n.incrementAndGet();
            }, "t" + k);
            ts[k].start();
        }
        for (Thread t : ts) t.join();
        return n.get();
    }

    public static String waitNotify(int a) throws InterruptedException {
        Object lock = new Object();
        int[] slot = {-1};
        StringBuilder log = new StringBuilder();
        Thread consumer = new Thread(() -> {
            synchronized (lock) {
                while (slot[0] < 0) {
                    try {
                        lock.wait();
                    } catch (InterruptedException e) {
                        return;
                    }
                }
                log.append("got ").append(slot[0]);
            }
        }, "consumer");
        consumer.start();
        synchronized (lock) {
            slot[0] = a & 255;
            lock.notifyAll();
        }
        consumer.join();
        return log.toString();
    }

    public static String notOwner(int a) {
        Object o = new Object();
        StringBuilder sb = new StringBuilder();
        try {
            o.notify();
        } catch (IllegalMonitorStateException e) {
            sb.append("notify:").append(e.getMessage());
        }
        try {
            o.wait(1);
        } catch (IllegalMonitorStateException | InterruptedException e) {
            sb.append(" wait:").append(e.getMessage());
        }
        return sb.toString();
    }

    public static String interruptSleep(int a) throws InterruptedException {
        String[] out = new String[1];
        Thread t = new Thread(() -> {
            try {
                Thread.sleep(600_000);
                out[0] = "slept";
            } catch (InterruptedException e) {
                out[0] = "interrupted:" + e.getMessage() + ":" + Thread.currentThread().isInterrupted();
            }
        }, "sleeper");
        t.start();
        t.interrupt();
        t.join();
        return out[0];
    }

    public static String selfInterrupt(int a) {
        Thread.currentThread().interrupt();
        boolean was = Thread.currentThread().isInterrupted();
        try {
            Thread.sleep(1);
            return "slept";
        } catch (InterruptedException e) {
            return was + "/" + e.getMessage() + "/" + Thread.interrupted();
        }
    }

    public static String sleepAndYield(int a) throws InterruptedException {
        Thread.sleep(a & 3);
        Thread.yield();
        return "awake";
    }

    public static String handler(int a) throws InterruptedException {
        String[] seen = new String[1];
        Thread t = new Thread(() -> {
            throw new IllegalStateException("boom" + a);
        }, "thrower");
        t.setUncaughtExceptionHandler((th, e) -> seen[0] = th.getName() + ":" + e.getMessage());
        t.start();
        t.join();
        return seen[0] + "/" + t.getState();
    }

    public static String threadLocal(int a) throws InterruptedException {
        ThreadLocal<Integer> tl = ThreadLocal.withInitial(() -> 5);
        tl.set(a);
        int[] other = new int[1];
        Thread t = new Thread(() -> {
            other[0] = tl.get();
            tl.set(99);
        }, "tl");
        t.start();
        t.join();
        return tl.get() + "/" + other[0];
    }

    public static int latch(int a) throws InterruptedException {
        CountDownLatch done = new CountDownLatch(3);
        AtomicInteger sum = new AtomicInteger();
        for (int k = 0; k < 3; k++) {
            int n = k;
            new Thread(() -> {
                sum.addAndGet(n + a);
                done.countDown();
            }, "l" + k).start();
        }
        done.await();
        return sum.get();
    }

    public static int reentrantLock(int a) throws InterruptedException {
        ReentrantLock lock = new ReentrantLock();
        int[] c = new int[1];
        Runnable r = () -> {
            for (int i = 0; i < 10; i++) {
                lock.lock();
                try {
                    c[0] += 2;
                } finally {
                    lock.unlock();
                }
            }
        };
        Thread t1 = new Thread(r, "a");
        Thread t2 = new Thread(r, "b");
        t1.start();
        t2.start();
        t1.join();
        t2.join();
        return c[0] + a;
    }

    public static String blockingQueue(int a) throws InterruptedException {
        LinkedBlockingQueue<Integer> q = new LinkedBlockingQueue<>();
        StringBuilder sb = new StringBuilder();
        Thread consumer = new Thread(() -> {
            try {
                for (int i = 0; i < 3; i++) sb.append(q.take()).append(',');
            } catch (InterruptedException e) {
                sb.append("interrupted");
            }
        }, "consumer");
        consumer.start();
        for (int i = 0; i < 3; i++) q.put(a + i);
        consumer.join();
        return sb.toString();
    }

    public static int executor(int a) throws Exception {
        ExecutorService es = Executors.newFixedThreadPool(2);
        try {
            Future<Integer> f = es.submit(() -> a * 3);
            Future<Integer> g = es.submit(() -> a + 1);
            return f.get() + g.get();
        } finally {
            es.shutdown();
            es.awaitTermination(1, TimeUnit.MINUTES);
        }
    }

    public static int completableFuture(int a) throws Exception {
        return CompletableFuture.supplyAsync(() -> a + 1).thenApply(x -> x * 2).get();
    }

    public static int concurrentMap(int a) throws InterruptedException {
        ConcurrentHashMap<Integer, Integer> m = new ConcurrentHashMap<>();
        Thread[] ts = new Thread[2];
        for (int k = 0; k < 2; k++) {
            int base = k * 100;
            ts[k] = new Thread(() -> {
                for (int i = 0; i < 20; i++) m.merge(i % 5, base + i, Integer::sum);
            }, "m" + k);
            ts[k].start();
        }
        for (Thread t : ts) t.join();
        int s = 0;
        for (int v : m.values()) s += v;
        return s + m.size() + a;
    }

    /** A monitor entered several times is free when it has been left as often (and only then). */
    static String frames(StackTraceElement[] st) {
        StringBuilder sb = new StringBuilder();
        for (StackTraceElement e : st)
            sb.append(e.getClassName()).append('.').append(e.getMethodName()).append(':').append(e.getLineNumber()).append(e.isNativeMethod() ? "n " : " ");
        return sb.toString().trim();
    }

    /** The stack of another thread: while it waits for a notification, is parked, sleeps,
     *  wants a monitor; none before it is started and after it has ended. */
    public static String otherStack(int a) throws InterruptedException {
        Object lock = new Object();
        int kind = Math.floorMod(a, 4);
        Thread t = new Thread(() -> {
            try {
                switch (kind) {
                    case 0 -> { synchronized (lock) { lock.wait(); } }
                    case 1 -> java.util.concurrent.locks.LockSupport.park(lock);
                    case 2 -> Thread.sleep(3_600_000);
                    default -> { synchronized (lock) { lock.hashCode(); } }
                }
            } catch (InterruptedException e) {
                // (the way out of the wait and of the sleep)
            }
        }, "observed");
        int before = t.getStackTrace().length;
        Thread.State want = kind == 2 ? Thread.State.TIMED_WAITING : kind == 3 ? Thread.State.BLOCKED : Thread.State.WAITING;
        String seen;
        if (kind == 3) {
            synchronized (lock) {
                t.start();
                while (t.getState() != want && t.isAlive()) Thread.sleep(1);
                seen = frames(t.getStackTrace());
            }
        } else {
            t.start();
            // (a wait or a park may end without a reason, and a sleep when the time is up: then
            // the thread is gone)
            while (t.getState() != want && t.isAlive()) Thread.sleep(1);
            seen = frames(t.getStackTrace());
            if (kind == 1) java.util.concurrent.locks.LockSupport.unpark(t); else t.interrupt();
        }
        t.join();
        return kind + " " + before + " " + t.getStackTrace().length + " " + seen;
    }

    public static String reentrantMonitor(int depth) throws InterruptedException {
        Object o = new Object();
        int d = 1 + Math.floorMod(depth, 4);
        StringBuilder sb = new StringBuilder();
        sb.append(Thread.holdsLock(o));
        nest(o, d, sb);
        sb.append(Thread.holdsLock(o));
        // another thread can take the monitor now
        boolean[] got = new boolean[1];
        Thread t = new Thread(() -> {
            synchronized (o) {
                got[0] = Thread.holdsLock(o);
            }
        });
        t.start();
        t.join();
        try {
            o.notify();
            sb.append(" notified");
        } catch (IllegalMonitorStateException e) {
            sb.append(" not owner");
        }
        return sb.append(' ').append(got[0]).toString();
    }

    private static void nest(Object o, int depth, StringBuilder sb) {
        synchronized (o) {
            if (depth > 1) nest(o, depth - 1, sb);
            sb.append(Thread.holdsLock(o) ? 'h' : '-');
        }
    }
}
