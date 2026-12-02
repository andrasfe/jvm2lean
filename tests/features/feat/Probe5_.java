package feat;

import java.util.concurrent.atomic.AtomicReference;

/**
 * What threads say when they are used in ways that are not allowed, or seldom: started
 * twice, changed while they run, interrupted before they start, waited for without their
 * monitor; what a thread inherits; who hears of an exception nobody caught.
 */
public class Probe5_ {
    private static String of(Throwable e) {
        return e.getClass().getSimpleName() + ":" + e.getMessage();
    }

    /** A thread used wrongly: the exception and its message. */
    public static String refusals(int a) throws Exception {
        Thread t = new Thread(() -> { });
        Object lock = new Object();
        try {
            switch (Math.floorMod(a, 20)) {
                case 0 -> { t.start(); t.join(); t.start(); }
                case 1 -> { t.start(); t.setDaemon(true); t.join(); }
                case 2 -> Thread.sleep(-1);
                case 3 -> Thread.sleep(1, 1_000_000);
                case 4 -> t.join(-1);
                case 5 -> { synchronized (lock) { lock.wait(-1); } }
                case 6 -> { synchronized (lock) { lock.wait(1, -1); } }
                case 7 -> t.setName(null);
                case 8 -> t.setPriority(11);
                case 9 -> t.setPriority(0);
                case 10 -> t.stop();
                case 11 -> { Thread v = Thread.ofVirtual().unstarted(() -> { }); v.start(); v.join(); v.start(); }
                case 12 -> { t.setDaemon(true); t.start(); t.join(); t.setDaemon(false); }
                case 13 -> lock.wait();
                case 14 -> Thread.ofVirtual().unstarted(() -> { }).setDaemon(false);
                case 15 -> new Thread((ThreadGroup) null, null, "named", -1).start();
                case 16 -> Thread.sleep(java.time.Duration.ofNanos(-5));
                case 17 -> t.join(1, 1_000_000);
                case 18 -> new ThreadGroup("g").setMaxPriority(0);
                default -> Thread.ofPlatform().priority(0);
            }
            return "allowed";
        } catch (RuntimeException | InterruptedException e) {
            return of(e);
        }
    }

    /** The flag of an interruption: set before a thread starts, read with and without
     *  clearing it, cleared by the exception it leads to. */
    public static String flags(int a) throws Exception {
        StringBuilder sb = new StringBuilder();
        AtomicReference<String> seen = new AtomicReference<>("");
        Thread early = new Thread(() -> {
            String s = Thread.currentThread().isInterrupted() + "" + Thread.interrupted() + Thread.interrupted();
            try {
                Thread.currentThread().interrupt();
                Thread.sleep(1000);
                s += " slept";
            } catch (InterruptedException e) {
                s += " " + e.getMessage() + Thread.currentThread().isInterrupted();
            }
            Thread.currentThread().interrupt();
            Object lock = new Object();
            synchronized (lock) {
                try {
                    lock.wait(50);
                    s += " waited";
                } catch (InterruptedException e) {
                    s += " " + (e.getMessage() == null) + Thread.currentThread().isInterrupted() + Thread.holdsLock(lock);
                }
            }
            Thread.currentThread().interrupt();
            seen.set(s);
        });
        if ((a & 1) == 0) early.interrupt();
        sb.append(early.isInterrupted()).append(early.getState());
        early.start();
        early.join();
        sb.append(' ').append(seen.get()).append(' ').append(early.isInterrupted()).append(early.getState()).append(early.isAlive());
        Thread.currentThread().interrupt();
        try {
            early.join();
            sb.append(" joined");
        } catch (InterruptedException e) {
            sb.append(' ').append(Thread.currentThread().isInterrupted());
        }
        return sb.toString();
    }

    /** What a new thread has from the thread that makes it: its group, whether it is a
     *  daemon, its priority (not above its group's), the values that are inherited. */
    public static String inherited(int a) throws Exception {
        InheritableThreadLocal<String> passed = new InheritableThreadLocal<>() {
            @Override
            protected String childValue(String parent) {
                return parent + "'";
            }
        };
        ThreadLocal<String> own = ThreadLocal.withInitial(() -> "initial");
        passed.set("p" + (a & 7));
        own.set("mine");
        ThreadGroup group = new ThreadGroup("group" + (a & 3));
        group.setMaxPriority(3 + (a & 3));
        group.setDaemon((a & 4) != 0);
        StringBuilder sb = new StringBuilder();
        Thread outer = new Thread(group, () -> {
            Thread inner = new Thread(() -> sb.append(' ').append(passed.get()).append(own.get()));
            sb.append(inner.getThreadGroup().getName()).append(inner.isDaemon()).append(inner.getPriority());
            inner.setPriority(9);
            sb.append(inner.getPriority());
            inner.start();
            try {
                inner.join();
            } catch (InterruptedException e) {
                sb.append("interrupted");
            }
            own.remove();
            sb.append(' ').append(own.get()).append(passed.get());
        });
        outer.setDaemon((a & 8) != 0);
        outer.setPriority(8);
        sb.append(outer.getPriority()).append(group.getMaxPriority()).append(' ');
        outer.start();
        outer.join();
        return sb.append(' ').append(group.activeCount()).append(group.isDaemon()).append(group.getParent().getName())
            .append(' ').append(Thread.currentThread().getThreadGroup().parentOf(group)).toString();
    }

    /** An exception nobody catches: the thread's own handler hears of it, or its group's, or
     *  the one for all threads. */
    public static String uncaught(int a) throws Exception {
        StringBuilder sb = new StringBuilder();
        Thread.UncaughtExceptionHandler before = Thread.getDefaultUncaughtExceptionHandler();
        ThreadGroup group = new ThreadGroup("hears") {
            @Override
            public void uncaughtException(Thread t, Throwable e) {
                sb.append("group:").append(e.getMessage()).append(' ');
                if ((a & 4) != 0) super.uncaughtException(t, e);
            }
        };
        try {
            Thread.setDefaultUncaughtExceptionHandler((t, e) -> sb.append("all:").append(e.getMessage()).append(' '));
            Thread t = new Thread(group, () -> { throw new IllegalStateException("thrown" + (a & 3)); }, "thrower");
            if ((a & 1) != 0) t.setUncaughtExceptionHandler((th, e) -> sb.append("own:").append(e.getMessage()).append(th.getName()).append(' '));
            sb.append(t.getUncaughtExceptionHandler() == group).append(' ');
            t.start();
            t.join();
            sb.append(t.getUncaughtExceptionHandler() == null).append(t.getState());
            Thread dying = new Thread(group, () -> { throw new ThreadDeath(); });
            dying.start();
            dying.join();
        } finally {
            Thread.setDefaultUncaughtExceptionHandler(before);
        }
        return sb.toString();
    }
}
