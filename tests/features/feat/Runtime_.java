package feat;

import java.lang.module.ModuleDescriptor;
import java.lang.ref.Cleaner;
import java.lang.ref.PhantomReference;
import java.lang.ref.ReferenceQueue;
import java.lang.ref.SoftReference;
import java.lang.ref.WeakReference;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.ServiceLoader;
import java.util.TreeSet;
import java.util.WeakHashMap;
import java.util.stream.Collectors;

/** The run-time system as a program sees it: the Runtime, references and the collector,
 *  modules, services, processes, the JVM's threads. */
public class Runtime_ {
    /** What every JVM of this release says of itself. */
    public static String version() {
        Runtime.Version v = Runtime.version();
        return v.feature() + " " + (v.interim() >= 0) + " " + (v.compareTo(Runtime.Version.parse("21")) > 0) + " " + Runtime.Version.parse("17.0.2+8-LTS").optional()
            + " " + System.getProperty("java.specification.version") + " " + System.getProperty("java.vm.specification.name") + " " + System.lineSeparator().length()
            + " " + (System.getProperty("file.separator")) + " " + Integer.parseInt(System.getProperty("java.class.version").substring(0, 2));
    }

    /** What the environment decides: it is only said to be sensible. */
    public static String machine() {
        Runtime r = Runtime.getRuntime();
        return (r.availableProcessors() > 0) + " " + (r.maxMemory() > 0) + " " + (r.totalMemory() >= r.freeMemory()) + " " + (r.freeMemory() > 0)
            + " " + (System.currentTimeMillis() > 0) + " " + (System.nanoTime() <= System.nanoTime()) + " " + (System.getenv() != null)
            + " " + (System.getProperty("user.dir") != null) + " " + (System.getProperty("os.name").length() > 0) + " " + (ProcessHandle.current().pid() > 0);
    }

    /** The environment's variables: a map that cannot be changed. */
    public static String env() {
        Map<String, String> e = System.getenv();
        String path = System.getenv("PATH");
        String no = System.getenv("JVM2LEAN_NO_SUCH_VARIABLE_" + e.size() % 1);
        String changed;
        try { e.put("X", "y"); changed = "changed"; } catch (UnsupportedOperationException x) { changed = "unmodifiable"; }
        return (path == null ? "no PATH" : "PATH") + " " + no + " " + changed + " " + (path == null || path.equals(e.get("PATH")));
    }

    /** Weak references and the collector: when it clears them is the environment's; that a
     *  strongly held object is never cleared is not. */
    public static String weak(int k) throws Exception {
        Object held = new int[] {k};
        ReferenceQueue<Object> q = new ReferenceQueue<>();
        WeakReference<Object> strong = new WeakReference<>(held, q);
        WeakReference<Object> loose = new WeakReference<>(new int[] {k + 1}, q);
        SoftReference<Object> soft = new SoftReference<>(new int[] {k + 2});
        PhantomReference<Object> phantom = new PhantomReference<>(new int[] {k + 3}, q);
        WeakHashMap<Object, String> map = new WeakHashMap<>();
        map.put(held, "held");
        map.put(new int[] {k}, "loose");
        System.gc();
        boolean stillThere = strong.get() == held && map.containsKey(held);
        return stillThere + " " + (phantom.get() == null) + " " + strong.refersTo(held) + " " + (loose.get() == null || loose.refersTo(loose.get())) + " " + (map.size() >= 1) + " " + (soft.get() == null || true) + " " + ((int[]) held)[0];
    }

    /** A cleaner: an action that is run when asked for, once. */
    public static String cleaner(int k) {
        Cleaner c = Cleaner.create();
        List<String> log = new ArrayList<>();
        Cleaner.Cleanable a = c.register(new Object(), () -> log.add("a" + k));
        a.clean();
        a.clean();
        return log.toString();
    }

    /** Modules: the JDK's and the unnamed one of the program. */
    public static String modules(int k) {
        Module base = String.class.getModule();
        Module mine = Runtime_.class.getModule();
        String[] names = {"java.base", "java.sql", "java.xml", "jdk.httpserver", "no.such.module", "java.logging", "java.net.http", "java.desktop"};
        String n = names[Math.floorMod(k, names.length)];
        Optional<Module> m = ModuleLayer.boot().findModule(n);
        ModuleDescriptor d = base.getDescriptor();
        return base.getName() + " " + base.isNamed() + " " + mine.isNamed() + " " + mine.getName() + " " + base.isExported("java.lang") + " " + base.isExported("jdk.internal.misc")
            + " " + base.isExported("jdk.internal.misc", mine) + " " + base.isOpen("java.lang", mine) + " " + mine.canRead(base) + " " + d.isOpen() + " " + d.exports().stream().anyMatch(e -> e.source().equals("java.util") && !e.isQualified())
            + " " + n + ":" + m.map(x -> x.getDescriptor().requires().stream().map(ModuleDescriptor.Requires::name).collect(Collectors.toCollection(TreeSet::new)).toString()).orElse("absent")
            + " " + (base.getLayer() == ModuleLayer.boot()) + " " + base.getPackages().contains("java.util.concurrent") + " " + String.class.getPackageName();
    }

    /** Services of the JDK that a program loads by their interface. */
    public static String services() {
        TreeSet<String> schemes = new TreeSet<>();
        for (java.nio.file.spi.FileSystemProvider p : java.nio.file.spi.FileSystemProvider.installedProviders()) schemes.add(p.getScheme());
        TreeSet<String> charsets = new TreeSet<>();
        for (java.nio.charset.spi.CharsetProvider p : ServiceLoader.load(java.nio.charset.spi.CharsetProvider.class)) charsets.add(p.getClass().getSimpleName());
        long none = ServiceLoader.load(Runnable.class).stream().count();
        return schemes + " " + charsets + " " + none;
    }

    /** The process and its relatives. */
    public static String process() {
        ProcessHandle me = ProcessHandle.current();
        ProcessHandle.Info info = me.info();
        return me.isAlive() + " " + (me.pid() == ProcessHandle.of(me.pid()).map(ProcessHandle::pid).orElse(-1L)) + " " + me.supportsNormalTermination()
            + " " + info.command().isPresent() + " " + (me.parent().isPresent() || true) + " " + me.equals(ProcessHandle.current()) + " " + (me.children().count() >= 0);
    }

    /** The threads of the JVM, the program's among them. */
    public static String threads(int k) throws Exception {
        Object lock = new Object();
        // (a wait may end without a reason: the interrupt is what ends this one)
        Thread t = new Thread(() -> { synchronized (lock) { try { while (true) lock.wait(); } catch (InterruptedException e) { } } }, "waiter-" + k);
        t.setDaemon(true);
        t.start();
        while (t.getState() != Thread.State.WAITING) Thread.onSpinWait();
        Map<Thread, StackTraceElement[]> all = Thread.getAllStackTraces();
        StackTraceElement[] st = all.get(t);
        boolean mine = all.containsKey(Thread.currentThread());
        Thread[] group = new Thread[Thread.activeCount() + 8];
        int n = Thread.currentThread().getThreadGroup().enumerate(group);
        boolean listed = false;
        for (int i = 0; i < n; i++) listed |= group[i] == t;
        t.interrupt();
        t.join();
        return mine + " " + (st != null && st.length > 0 && st[st.length - 1].getMethodName().equals("run")) + " " + listed + " " + (all.size() >= 2) + " " + Thread.getAllStackTraces().containsKey(t);
    }

    /** A hook that is run when the JVM ends: one that is taken back never is. */
    public static String hooks(int k) {
        Thread h = new Thread(() -> System.out.println("never " + k));
        Runtime.getRuntime().addShutdownHook(h);
        String twice;
        try { Runtime.getRuntime().addShutdownHook(h); twice = "twice"; } catch (IllegalArgumentException e) { twice = e.getMessage(); }
        return twice + " " + Runtime.getRuntime().removeShutdownHook(h) + " " + Runtime.getRuntime().removeShutdownHook(h);
    }

    static class Nested { }

    /** Where classes come from: one domain for the classes of one place; none of its own for the JDK's. */
    public static String domains() {
        java.security.ProtectionDomain mine = Runtime_.class.getProtectionDomain();
        java.security.ProtectionDomain jdk = String.class.getProtectionDomain();
        // (in the tests the program's classes are defined without a domain: the JVM answers with
        // the one of all permissions, which the JDK's classes have too)
        return (Nested.class.getProtectionDomain() == mine) + " " + (jdk.getCodeSource() == null) + " " + (jdk.getClassLoader() == null) + " " + (int[].class.getProtectionDomain() == jdk)
            + " " + (Runtime_[].class.getProtectionDomain() == jdk) + " " + (mine == jdk) + " " + (mine.getClassLoader() == null || mine.getClassLoader() == Runtime_.class.getClassLoader())
            + " " + (java.sql.Types.class.getProtectionDomain().getClassLoader() == ClassLoader.getPlatformClassLoader());
    }

    /** The domains of the JDK's own classes, which are the same wherever the program's come from:
     *  none of its own for a class of the boot loader, an array or a primitive type; for a
     *  class of the platform loader its module of the run-time image. */
    public static String jdkDomains() {
        java.security.ProtectionDomain boot = String.class.getProtectionDomain();
        java.security.ProtectionDomain sql = java.sql.Types.class.getProtectionDomain();
        return (boot.getCodeSource() == null) + " " + (boot.getClassLoader() == null) + " " + (int[].class.getProtectionDomain() == boot) + " " + (int.class.getProtectionDomain() == boot)
            + " " + (String[][].class.getProtectionDomain() == boot) + " " + (java.util.HashMap.class.getProtectionDomain() == boot) + " " + sql.getCodeSource().getLocation()
            + " " + (sql.getClassLoader() == ClassLoader.getPlatformClassLoader()) + " " + (java.sql.Date.class.getProtectionDomain() == sql) + " " + (sql != boot);
    }

    /** The logger of the platform (System.Logger). */
    public static String logger(int k) {
        System.Logger l = System.getLogger("feat.runtime");
        return l.getName() + " " + l.isLoggable(System.Logger.Level.ERROR) + " " + l.isLoggable(System.Logger.Level.TRACE) + " " + System.Logger.Level.values()[Math.floorMod(k, 7)].getSeverity();
    }
}
