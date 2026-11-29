package feat;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.concurrent.Callable;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ConcurrentLinkedQueue;
import java.util.concurrent.ConcurrentSkipListMap;
import java.util.concurrent.CopyOnWriteArrayList;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.CyclicBarrier;
import java.util.concurrent.Exchanger;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.ForkJoinPool;
import java.util.concurrent.Future;
import java.util.concurrent.LinkedBlockingQueue;
import java.util.concurrent.Phaser;
import java.util.concurrent.RecursiveTask;
import java.util.concurrent.ScheduledExecutorService;
import java.util.concurrent.ScheduledFuture;
import java.util.concurrent.Semaphore;
import java.util.concurrent.SubmissionPublisher;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.LongAdder;
import java.util.concurrent.Flow;
import java.util.concurrent.locks.ReentrantReadWriteLock;
import java.util.concurrent.locks.StampedLock;
import java.util.stream.Collectors;
import java.util.stream.IntStream;

/** java.util.concurrent beyond a thread and a lock: pools, tasks that fork, schedules,
 *  barriers, publishers.  Every result is the same under every schedule. */
public class Concurrent_ {
    static class Fib extends RecursiveTask<Long> {
        final int n;
        Fib(int n) { this.n = n; }
        @Override protected Long compute() {
            if (n < 2) return (long) n;
            Fib a = new Fib(n - 1);
            a.fork();
            return new Fib(n - 2).compute() + a.join();
        }
    }

    /** Tasks that fork and join, in a pool of the program's and in the common pool. */
    public static String forkJoin(int k) throws Exception {
        int n = 5 + Math.floorMod(k, 8);
        ForkJoinPool pool = new ForkJoinPool(1 + Math.floorMod(k, 3));
        try {
            long a = pool.invoke(new Fib(n));
            long b = ForkJoinPool.commonPool().submit(new Fib(n - 1)).get();
            return n + " " + a + " " + b + " " + pool.getParallelism();
        } finally {
            pool.shutdown();
        }
    }

    /** Streams over several threads. */
    public static String parallel(int k) {
        int n = 50 + Math.floorMod(k, 200);
        long sum = IntStream.range(0, n).parallel().mapToLong(i -> (long) i * i + k).sum();
        List<Integer> sorted = IntStream.range(0, n).parallel().map(i -> (i * 7919 + k) % 101).boxed().sorted().collect(Collectors.toList());
        int[] a = IntStream.range(0, n).map(i -> (i * 31 + k) % 57).toArray();
        Arrays.parallelSort(a);
        Arrays.parallelPrefix(a, Integer::sum);
        return sum + " " + sorted.get(n / 2) + " " + a[n - 1] + " " + IntStream.range(0, n).parallel().filter(i -> i % 3 == 0).count()
            + " " + IntStream.range(0, n).parallel().boxed().collect(Collectors.groupingByConcurrent(i -> i % 4, Collectors.counting()));
    }

    /** A pool of threads: every task, any task, a task that fails, a task that takes too long. */
    public static String executor(int k) throws Exception {
        ExecutorService pool = Executors.newFixedThreadPool(2 + Math.floorMod(k, 3));
        try {
            List<Callable<Integer>> tasks = new ArrayList<>();
            for (int i = 0; i < 6; i++) { int j = i; tasks.add(() -> j * j + k); }
            int sum = 0;
            for (Future<Integer> f : pool.invokeAll(tasks)) sum += f.get();
            int any = pool.invokeAny(List.of(() -> 7, () -> 7, () -> 7));
            String failed;
            try { pool.submit(() -> { throw new IllegalStateException("task " + k); }).get(); failed = "-"; }
            catch (ExecutionException e) { failed = e.getCause().toString(); }
            CountDownLatch never = new CountDownLatch(1);
            Future<?> slow = pool.submit(() -> { never.await(); return 1; });
            String late;
            try { slow.get(1, TimeUnit.MILLISECONDS); late = "-"; } catch (TimeoutException e) { late = "timeout"; }
            boolean cancelled = slow.cancel(true);
            return sum + " " + any + " " + failed + " " + late + " " + cancelled + " " + slow.isCancelled() + " " + slow.isDone();
        } finally {
            pool.shutdownNow();
            pool.awaitTermination(10, TimeUnit.SECONDS);
        }
    }

    /** Tasks at a later time, and at a rate. */
    public static String scheduled(int k) throws Exception {
        ScheduledExecutorService s = Executors.newScheduledThreadPool(1);
        try {
            ScheduledFuture<Integer> later = s.schedule(() -> k * 2, 2, TimeUnit.MILLISECONDS);
            AtomicInteger ticks = new AtomicInteger();
            CountDownLatch three = new CountDownLatch(3);
            ScheduledFuture<?> rate = s.scheduleAtFixedRate(() -> { ticks.incrementAndGet(); three.countDown(); }, 0, 1, TimeUnit.MILLISECONDS);
            three.await();
            rate.cancel(false);
            return later.get() + " " + (ticks.get() >= 3) + " " + rate.isCancelled() + " " + later.isDone();
        } finally {
            s.shutdownNow();
        }
    }

    /** java.util.Timer. */
    public static String timer(int k) throws Exception {
        java.util.Timer t = new java.util.Timer("timer-" + k, true);
        CountDownLatch done = new CountDownLatch(2);
        List<String> order = new CopyOnWriteArrayList<>();
        // (the first is due first whatever time passes between the two calls)
        t.schedule(new java.util.TimerTask() { @Override public void run() { order.add("a"); done.countDown(); } }, 0);
        t.schedule(new java.util.TimerTask() { @Override public void run() { order.add("b"); done.countDown(); } }, 2);
        done.await();
        t.cancel();
        return order.toString();
    }

    /** Stages that complete one another. */
    public static String futures(int k) throws Exception {
        ExecutorService pool = Executors.newFixedThreadPool(2);
        try {
            CompletableFuture<Integer> a = CompletableFuture.supplyAsync(() -> k + 1, pool);
            CompletableFuture<Integer> b = CompletableFuture.supplyAsync(() -> k * 3, pool);
            CompletableFuture<String> c = a.thenCombine(b, (x, y) -> x + ":" + y).thenApplyAsync(s -> "<" + s + ">", pool);
            CompletableFuture<Integer> bad = a.thenApply(x -> x / (k % 2)).exceptionally(e -> -1);
            CompletableFuture<Object> first = CompletableFuture.anyOf(a, a);
            CompletableFuture<Void> all = CompletableFuture.allOf(a, b, c, bad);
            all.get();
            CompletableFuture<String> never = new CompletableFuture<>();
            String t = never.completeOnTimeout("late", 1, TimeUnit.MILLISECONDS).get();
            CompletableFuture<Integer> handled = CompletableFuture.<Integer>failedFuture(new ArithmeticException("x")).handle((v, e) -> e == null ? v : e.getMessage().length());
            return c.get() + " " + bad.get() + " " + first.get() + " " + t + " " + handled.join() + " " + a.thenCompose(x -> CompletableFuture.completedFuture(x * 10)).get();
        } finally {
            pool.shutdown();
        }
    }

    /** Threads that wait for one another: a latch, a barrier, a phaser, an exchanger, a semaphore. */
    public static String meeting(int k) throws Exception {
        int n = 2 + Math.floorMod(k, 3);
        AtomicInteger rounds = new AtomicInteger();
        CyclicBarrier barrier = new CyclicBarrier(n, rounds::incrementAndGet);
        Phaser phaser = new Phaser(1);
        Semaphore permits = new Semaphore(2);
        AtomicInteger most = new AtomicInteger(), inside = new AtomicInteger();
        LongAdder work = new LongAdder();
        CountDownLatch done = new CountDownLatch(n);
        for (int i = 0; i < n; i++) {
            int id = i;
            phaser.register();
            new Thread(() -> {
                try {
                    for (int r = 0; r < 3; r++) {
                        permits.acquire();
                        most.accumulateAndGet(inside.incrementAndGet(), Math::max);
                        work.add(id + r);
                        inside.decrementAndGet();
                        permits.release();
                        barrier.await();
                    }
                    phaser.arriveAndDeregister();
                } catch (Exception e) {
                    throw new RuntimeException(e);
                } finally {
                    done.countDown();
                }
            }).start();
        }
        phaser.arriveAndAwaitAdvance();
        done.await();
        Exchanger<String> ex = new Exchanger<>();
        String[] got = new String[1];
        Thread t = new Thread(() -> { try { got[0] = ex.exchange("from-thread"); } catch (InterruptedException e) { got[0] = "interrupted"; } });
        t.start();
        String mine = ex.exchange("from-main");
        t.join();
        return n + " " + rounds.get() + " " + work.sum() + " " + (most.get() <= 2) + " " + phaser.getRegisteredParties() + " " + mine + " " + got[0];
    }

    /** Locks for readers and writers, and the optimistic kind. */
    public static String locks(int k) throws Exception {
        ReentrantReadWriteLock rw = new ReentrantReadWriteLock(true);
        StampedLock st = new StampedLock();
        long[] cell = {0, 0}, other = {0, 0};
        int n = 2 + Math.floorMod(k, 3);
        Thread[] ts = new Thread[n];
        AtomicLong torn = new AtomicLong();
        for (int i = 0; i < n; i++) {
            ts[i] = new Thread(() -> {
                for (int r = 0; r < 20; r++) {
                    rw.writeLock().lock();
                    try { cell[0]++; cell[1]++; } finally { rw.writeLock().unlock(); }
                    rw.readLock().lock();
                    try { if (cell[0] != cell[1]) torn.incrementAndGet(); } finally { rw.readLock().unlock(); }
                    long s = st.writeLock();
                    try { other[0] += 2; other[1] += 2; } finally { st.unlockWrite(s); }
                    long o = st.tryOptimisticRead();
                    long x = other[0], y = other[1];
                    if (st.validate(o) && x != y) torn.incrementAndGet();
                    long rd = st.readLock();
                    try { if (other[0] != other[1]) torn.incrementAndGet(); } finally { st.unlockRead(rd); }
                }
            });
            ts[i].start();
        }
        for (Thread t : ts) t.join();
        return n + " " + cell[0] + " " + cell[1] + " " + other[0] + " " + other[1] + " " + torn.get() + " " + rw.getReadLockCount() + " " + st.isWriteLocked();
    }

    /** Collections that several threads change. */
    public static String collections(int k) throws Exception {
        ConcurrentHashMap<Integer, Integer> map = new ConcurrentHashMap<>();
        ConcurrentSkipListMap<Integer, String> skip = new ConcurrentSkipListMap<>();
        ConcurrentLinkedQueue<Integer> queue = new ConcurrentLinkedQueue<>();
        LinkedBlockingQueue<Integer> blocking = new LinkedBlockingQueue<>(3);
        int n = 2 + Math.floorMod(k, 3);
        Thread[] ts = new Thread[n];
        for (int i = 0; i < n; i++) {
            int id = i;
            ts[i] = new Thread(() -> {
                for (int r = 0; r < 30; r++) {
                    map.merge(r % 7, 1, Integer::sum);
                    skip.put(id * 100 + r, "v" + r);
                    queue.add(r);
                    try { blocking.put(id * 100 + r); } catch (InterruptedException e) { return; }
                }
            });
            ts[i].start();
        }
        long taken = 0;
        for (int i = 0; i < n * 30; i++) taken += blocking.take() % 100;
        for (Thread t : ts) t.join();
        return new java.util.TreeMap<>(map) + " " + skip.size() + " " + skip.firstKey() + " " + skip.ceilingKey(150) + " " + queue.size() + " " + taken
            + " " + map.reduceValuesToInt(1, v -> v, 0, Integer::sum) + " " + map.search(1, (key, v) -> v > 0 && key == 3 ? "found" : null);
    }

    /** A publisher and its subscribers (java.util.concurrent.Flow). */
    public static String flow(int k) throws Exception {
        List<String> seen = new CopyOnWriteArrayList<>();
        CountDownLatch done = new CountDownLatch(1);
        ExecutorService pool = Executors.newSingleThreadExecutor();
        try (SubmissionPublisher<Integer> p = new SubmissionPublisher<>(pool, 4)) {
            p.subscribe(new Flow.Subscriber<>() {
                Flow.Subscription s;
                @Override public void onSubscribe(Flow.Subscription s) { this.s = s; s.request(1); }
                @Override public void onNext(Integer item) { seen.add("n" + item); s.request(1); }
                @Override public void onError(Throwable t) { seen.add("e" + t); done.countDown(); }
                @Override public void onComplete() { seen.add("done"); done.countDown(); }
            });
            for (int i = 0; i < 5 + Math.floorMod(k, 4); i++) p.submit(i * k);
        }
        done.await();
        pool.shutdown();
        return seen.toString();
    }
}
