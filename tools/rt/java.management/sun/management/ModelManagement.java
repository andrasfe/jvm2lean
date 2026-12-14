package sun.management;

import java.lang.management.MemoryManagerMXBean;
import java.lang.management.MemoryPoolMXBean;
import java.lang.management.MemoryUsage;
import java.util.ArrayList;
import java.util.Arrays;
import jdk.internal.misc.ModelEnv;

/**
 * The objects a JVM makes for its memory pools, its memory managers and its collectors
 * (HotSpot: MemoryService, which calls ManagementFactoryHelper.createMemoryPool,
 * createMemoryManager and — with the module jdk.management —
 * GarbageCollectorExtImpl.createGarbageCollector): which there are is the JVM's own and so
 * the environment's, and so are their numbers.  This class is part of a translated program
 * that asks for them; it is compiled into the package {@code sun.management} of the JDK the
 * program is translated with (scripts/build_tools.sh) and exists only in the model.  The
 * native methods of MemoryImpl, MemoryPoolImpl, MemoryManagerImpl and GarbageCollectorImpl
 * are replaced by calls of its methods (tools/.../Boot.java: PATCHES).
 */
final class ModelManagement {
    private ModelManagement() { }

    private static MemoryPoolMXBean[] pools;
    private static MemoryManagerMXBean[] managers;
    /** For each manager, the names of the pools it manages; for each pool, the names of its managers: in the JVM's order. */
    private static String[][] managed;
    private static String[][] managing;

    /**
     * The environment's description, read once (a JVM makes each of the objects once).  A
     * pool: its name, "heap" or nothing, "threshold" or nothing (can a threshold be set on its
     * usage?), "threshold" or nothing (on its usage after a collection?), and the names of its
     * managers, separated by U+0001.  A manager: its name, "collector" or nothing, and the
     * names of its pools.
     */
    private static synchronized void describe() {
        if (pools != null) return;
        String[] ps = ModelEnv.list("memory pools of the JVM", "");
        MemoryPoolMXBean[] p = new MemoryPoolMXBean[ps.length];
        String[][] by = new String[ps.length][];
        for (int i = 0; i < ps.length; i++) {
            String[] f = ps[i].split("\u0001", -1);
            if (f.length < 4 || f[0].isEmpty()) ModelEnv.outside("a description of the JVM's memory pools that the model cannot read");
            p[i] = new MemoryPoolImpl(f[0], f[1].equals("heap"), f[2].isEmpty() ? -1 : 0, f[3].isEmpty() ? -1 : 0);
            by[i] = Arrays.copyOfRange(f, 4, f.length);
        }
        String[] ms = ModelEnv.list("memory managers of the JVM", "");
        MemoryManagerMXBean[] m = new MemoryManagerMXBean[ms.length];
        String[][] of = new String[ms.length][];
        for (int i = 0; i < ms.length; i++) {
            String[] f = ms[i].split("\u0001", -1);
            if (f.length < 2 || f[0].isEmpty()) ModelEnv.outside("a description of the JVM's memory managers that the model cannot read");
            m[i] = f[1].equals("collector") ? new com.sun.management.internal.GarbageCollectorExtImpl(f[0]) : new MemoryManagerImpl(f[0]);
            of[i] = Arrays.copyOfRange(f, 2, f.length);
        }
        pools = p;
        managers = m;
        managed = of;
        managing = by;
    }

    /** {@code MemoryImpl.getMemoryPools0()}. */
    static MemoryPoolMXBean[] pools() {
        describe();
        return pools.clone();
    }

    /** {@code MemoryImpl.getMemoryManagers0()}. */
    static MemoryManagerMXBean[] managers() {
        describe();
        return managers.clone();
    }

    /** {@code MemoryPoolImpl.getMemoryManagers0()}: its managers, in the order the pool has them. */
    static MemoryManagerMXBean[] managersOf(MemoryPoolMXBean pool) {
        describe();
        ArrayList<MemoryManagerMXBean> out = new ArrayList<>();
        for (int i = 0; i < pools.length; i++) {
            if (pools[i] != pool) continue;
            for (String name : managing[i]) {
                for (MemoryManagerMXBean m : managers) if (m.getName().equals(name)) out.add(m);
            }
        }
        return out.toArray(new MemoryManagerMXBean[0]);
    }

    /** {@code MemoryManagerImpl.getMemoryPools0()}: its pools, in the order the manager has them. */
    static MemoryPoolMXBean[] poolsOf(MemoryManagerMXBean manager) {
        describe();
        ArrayList<MemoryPoolMXBean> out = new ArrayList<>();
        for (int i = 0; i < managers.length; i++) {
            if (managers[i] != manager) continue;
            for (String name : managed[i]) {
                for (MemoryPoolMXBean p : pools) if (p.getName().equals(name)) out.add(p);
            }
        }
        return out.toArray(new MemoryPoolMXBean[0]);
    }

    /**
     * {@code MemoryPoolImpl.getUsage0()}, {@code getPeakUsage0()}, {@code getCollectionUsage0()}
     * (which: 0, 1, 2): the JVM's numbers — and none after a collection for a pool no
     * collector looks after.
     */
    static MemoryUsage usage(MemoryPoolMXBean pool, int which) {
        if (which == 2 && !pool.isCollectionUsageThresholdSupported()) return null;
        long[] u = ModelEnv.usage("memory pool " + pool.getName() + (which == 0 ? "" : which == 1 ? " at its peak" : " after a collection"));
        return new MemoryUsage(u[0], u[1], u[2], u[3]);
    }

    /**
     * {@code MemoryPoolImpl.setUsageThreshold0}, {@code setCollectionThreshold0}: the JVM is
     * told the threshold above which it counts and notifies.  Its counting is not modelled:
     * no threshold (0) is the only one.
     */
    static void threshold(long now) {
        if (now != 0) ModelEnv.outside("a threshold on the usage of a memory pool (the JVM's count of crossings and its notifications)");
    }

    /**
     * {@code ThreadImpl.getThreadInfo1}: the model's native method (JVM/Threads.lean) has what
     * the JVM knows of each thread; here the {@code ThreadInfo} objects are made of it, by
     * the constructor the JVM calls (HotSpot: Management::create_thread_info_instance).  The
     * times a thread was blocked and has waited are not measured (-1) unless the program
     * turns that on, which the model does not have.
     */
    static void threadInfos(Object[] threads, int[] states, Object[] locks, Object[] owners, long[] blocked, long[] waited,
                            Object[] frames, java.lang.management.ThreadInfo[] result) throws ReflectiveOperationException {
        java.lang.reflect.Constructor<java.lang.management.ThreadInfo> make = java.lang.management.ThreadInfo.class.getDeclaredConstructor(
            Thread.class, int.class, Object.class, Thread.class, long.class, long.class, long.class, long.class, StackTraceElement[].class);
        make.setAccessible(true);
        for (int i = 0; i < threads.length; i++) {
            result[i] = threads[i] == null ? null
                : make.newInstance(threads[i], states[i], locks[i], owners[i], blocked[i], -1L, waited[i], -1L, frames[i]);
        }
    }

    /**
     * {@code ThreadImpl.dumpThreads0}: the same, with the locks of java.util.concurrent each
     * thread has ({@code synchronizers}: an array for each), by the constructor the JVM calls
     * for this (HotSpot: Management::create_thread_info_instance with monitors), and the
     * monitors each has ({@code monitors}: an array for each) with the depths of the frames
     * that entered them ({@code depths}: an {@code int[]} for each).
     */
    static java.lang.management.ThreadInfo[] threadDump(Object[] threads, int[] states, Object[] locks, Object[] owners, long[] blocked,
                                                        long[] waited, Object[] frames, Object[] synchronizers,
                                                        Object[] monitors, Object[] depths)
            throws ReflectiveOperationException {
        java.lang.reflect.Constructor<java.lang.management.ThreadInfo> make = java.lang.management.ThreadInfo.class.getDeclaredConstructor(
            Thread.class, int.class, Object.class, Thread.class, long.class, long.class, long.class, long.class, StackTraceElement[].class,
            Object[].class, int[].class, Object[].class);
        make.setAccessible(true);
        java.lang.management.ThreadInfo[] result = new java.lang.management.ThreadInfo[threads.length];
        for (int i = 0; i < threads.length; i++) {
            result[i] = threads[i] == null ? null
                : make.newInstance(threads[i], states[i], locks[i], owners[i], blocked[i], -1L, waited[i], -1L, frames[i],
                    (Object[]) monitors[i], (int[]) depths[i], synchronizers[i]);
        }
        return result;
    }

    /** {@code GarbageCollectorImpl.getCollectionCount()}, {@code getCollectionTime()} (in milliseconds). */
    static long collections(MemoryManagerMXBean collector, boolean time) {
        return ModelEnv.ask("collector " + collector.getName() + (time ? ": time of its collections" : ": collections"), 0) & (Long.MAX_VALUE >>> 2);
    }
}
