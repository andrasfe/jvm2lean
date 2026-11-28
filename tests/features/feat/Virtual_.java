package feat;

import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.locks.ReentrantLock;

/** Virtual threads (java.lang.Thread.ofVirtual, the thread-per-task executor). */
public class Virtual_ {
    public static String basics(int a) throws Exception {
        String[] r = new String[2];
        Thread t = Thread.ofVirtual().name("worker-" + a).start(() -> {
            Thread me = Thread.currentThread();
            r[0] = me.getName() + " " + me.isVirtual() + " " + me.isDaemon() + " " + me.getPriority() + " " + me.getThreadGroup().getName()
                + " " + me.isAlive();
        });
        t.join();
        Thread u = Thread.startVirtualThread(() -> r[1] = "started " + Thread.currentThread().getName().isEmpty());
        u.join();
        return r[0] + " | " + r[1] + " | " + t.isAlive() + " " + t.getState() + " " + Thread.currentThread().isVirtual();
    }

    public static String unstarted(int a) throws Exception {
        AtomicInteger n = new AtomicInteger(a);
        Thread t = Thread.ofVirtual().unstarted(n::incrementAndGet);
        String before = t.getState() + " " + t.isAlive() + " " + n.get();
        t.start();
        t.join();
        Thread.Builder.OfVirtual b = Thread.ofVirtual().name("v-", 3);
        Thread x = b.unstarted(() -> { });
        Thread y = b.unstarted(() -> { });
        return before + " " + t.getState() + " " + n.get() + " " + x.getName() + " " + y.getName();
    }

    public static String executor(int tasks, int base) throws Exception {
        int k = 1 + Math.floorMod(tasks, 5);
        List<Future<Integer>> fs = new ArrayList<>();
        try (ExecutorService ex = Executors.newVirtualThreadPerTaskExecutor()) {
            for (int i = 0; i < k; i++) {
                int id = i;
                fs.add(ex.submit(() -> base * id + (Thread.currentThread().isVirtual() ? 1 : 0)));
            }
            int sum = 0;
            for (Future<Integer> f : fs) sum += f.get();
            return k + " " + sum + " " + ex.isShutdown();
        }
    }

    public static String sharedState(int n) throws Exception {
        int k = 2 + Math.floorMod(n, 3);
        int[] counter = new int[1];
        ReentrantLock lock = new ReentrantLock();
        Object monitor = new Object();
        int[] other = new int[1];
        List<Thread> ts = new ArrayList<>();
        for (int i = 0; i < k; i++) {
            ts.add(Thread.ofVirtual().start(() -> {
                for (int j = 0; j < 3; j++) {
                    lock.lock();
                    try {
                        counter[0]++;
                    } finally {
                        lock.unlock();
                    }
                    synchronized (monitor) {
                        other[0] += 2;
                    }
                }
            }));
        }
        for (Thread t : ts) t.join();
        return counter[0] + " " + other[0];
    }

    public static String failing(int which) throws Exception {
        Throwable[] seen = new Throwable[1];
        Thread t = Thread.ofVirtual().uncaughtExceptionHandler((th, e) -> seen[0] = e).start(() -> {
            if ((which & 1) == 0) throw new IllegalStateException("boom " + which);
        });
        t.join();
        return seen[0] == null ? "none" : seen[0].getMessage();
    }

    public static String interruptAndSleep(int ms) throws Exception {
        String[] r = new String[1];
        Thread t = Thread.ofVirtual().start(() -> {
            try {
                Thread.sleep(1 + Math.floorMod(ms, 3));
                r[0] = "slept";
                Thread.currentThread().interrupt();
                Thread.sleep(1000);
                r[0] = "not interrupted";
            } catch (InterruptedException e) {
                r[0] += " then interrupted " + Thread.currentThread().isInterrupted();
            }
        });
        t.join();
        return r[0];
    }
}
