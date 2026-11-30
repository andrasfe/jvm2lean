package feat;

import java.lang.management.ManagementFactory;
import java.lang.management.MemoryMXBean;
import java.lang.management.RuntimeMXBean;
import java.lang.management.ThreadMXBean;
import java.util.logging.Handler;
import java.util.logging.Level;
import java.util.logging.LogRecord;
import java.util.logging.Logger;
import java.util.logging.SimpleFormatter;
import java.util.prefs.Preferences;
import javax.naming.CompositeName;
import javax.naming.InitialContext;
import javax.naming.NamingException;
import javax.naming.ldap.LdapName;

/** Libraries of the platform beyond java.base: management, logging, preferences, naming, SQL's
 *  types. */
public class Platform_ {
    /** The JVM's own account of itself (java.lang.management): the environment's, said to be sensible. */
    public static String management() {
        RuntimeMXBean r = ManagementFactory.getRuntimeMXBean();
        MemoryMXBean m = ManagementFactory.getMemoryMXBean();
        ThreadMXBean t = ManagementFactory.getThreadMXBean();
        return (r.getName().indexOf('@') > 0) + " " + (r.getUptime() >= 0) + " " + (r.getStartTime() >= 0) + " " + r.getSpecVersion() + " " + (r.getVmName().length() > 0) + " " + (r.getInputArguments() != null)
            + " " + (m.getHeapMemoryUsage().getUsed() >= 0) + " " + (m.getHeapMemoryUsage().getCommitted() >= m.getHeapMemoryUsage().getUsed())
            + " " + (m.getNonHeapMemoryUsage().getInit() >= -1) + " " + (t.getThreadCount() >= 0) + " " + (t.getTotalStartedThreadCount() >= 0)
            + " " + (ManagementFactory.getOperatingSystemMXBean().getAvailableProcessors() > 0) + " " + (ManagementFactory.getOperatingSystemMXBean().getName().length() > 0)
            + " " + (ManagementFactory.getClassLoadingMXBean().getTotalLoadedClassCount() >= 0) + " " + (ManagementFactory.getCompilationMXBean() == null || ManagementFactory.getCompilationMXBean().getName() != null);
    }

    /** The JVM's account of its threads and its collectors: objects the JVM itself makes. */
    public static String threadInfo() {
        ThreadMXBean t = ManagementFactory.getThreadMXBean();
        return t.getThreadInfo(Thread.currentThread().threadId()).getThreadName().equals(Thread.currentThread().getName())
            + " " + (ManagementFactory.getGarbageCollectorMXBeans().size() >= 0) + " " + (ManagementFactory.getMemoryPoolMXBeans().size() >= 0);
    }

    /** The memory pools, memory managers and collectors of the JVM the program runs in. */
    public static String memoryBeans() {
        StringBuilder sb = new StringBuilder();
        for (java.lang.management.MemoryPoolMXBean p : ManagementFactory.getMemoryPoolMXBeans()) {
            java.lang.management.MemoryUsage u = p.getUsage();
            sb.append(p.getName()).append('/').append(p.getType()).append('/').append(p.isUsageThresholdSupported()).append('/')
                .append(p.isCollectionUsageThresholdSupported()).append('/').append(java.util.Arrays.toString(p.getMemoryManagerNames())).append('/')
                .append(p.isValid()).append('/').append(p.getCollectionUsage() != null).append('/').append(u.getUsed() <= u.getCommitted()).append('/')
                .append(p.getPeakUsage().getUsed() >= 0).append(';');
        }
        for (java.lang.management.MemoryManagerMXBean m : ManagementFactory.getMemoryManagerMXBeans()) {
            sb.append(m.getName()).append(java.util.Arrays.toString(m.getMemoryPoolNames())).append(m.getObjectName()).append(m.isValid()).append(';');
        }
        for (java.lang.management.GarbageCollectorMXBean g : ManagementFactory.getGarbageCollectorMXBeans()) {
            sb.append(g.getName()).append('/').append(g.getCollectionCount() >= 0).append('/').append(g.getCollectionTime() >= 0).append('/')
                .append(g instanceof com.sun.management.GarbageCollectorMXBean).append('/').append(g.getMemoryPoolNames().length).append(';');
        }
        return sb.toString();
    }

    /** The JVM's account of threads: the one that asks, one that wants a monitor another has, one
     *  that waits on an object, one that is parked; of a thread that has ended, and of none. */
    public static String threadInfos(int a) throws Exception {
        ThreadMXBean bean = ManagementFactory.getThreadMXBean();
        Object lock = new Object(), waitOn = new Object();
        java.util.concurrent.CountDownLatch holding = new java.util.concurrent.CountDownLatch(1), release = new java.util.concurrent.CountDownLatch(1);
        Thread holder = new Thread(() -> {
            synchronized (lock) {
                holding.countDown();
                try { release.await(); } catch (InterruptedException e) { }
            }
        }, "holder" + (a & 3));
        holder.start();
        holding.await();
        Thread blocked = new Thread(() -> { synchronized (lock) { } }, "blocked");
        blocked.start();
        Thread waiter = new Thread(() -> {
            synchronized (waitOn) {
                // (a wait may end without a reason: the interrupt is what ends this one)
                try { while (true) waitOn.wait(); } catch (InterruptedException e) { }
            }
        }, "waiter");
        waiter.start();
        while (blocked.getState() != Thread.State.BLOCKED || waiter.getState() != Thread.State.WAITING || holder.getState() != Thread.State.WAITING) Thread.sleep(1);
        java.lang.management.ThreadInfo me = bean.getThreadInfo(Thread.currentThread().threadId(), 2);
        java.lang.management.ThreadInfo b = bean.getThreadInfo(blocked.threadId());
        java.lang.management.ThreadInfo w = bean.getThreadInfo(waiter.threadId(), 1);
        java.lang.management.ThreadInfo h = bean.getThreadInfo(holder.threadId(), Integer.MAX_VALUE);
        java.lang.management.ThreadInfo[] two = bean.getThreadInfo(new long[] {waiter.threadId(), 987654321L});
        StringBuilder sb = new StringBuilder();
        sb.append(me.getThreadName().equals(Thread.currentThread().getName())).append(' ').append(me.getThreadState()).append(' ').append(me.getLockName()).append(' ')
            .append(me.getLockOwnerId()).append(' ').append(me.isInNative()).append(' ').append(me.isSuspended()).append(' ').append(me.getStackTrace().length).append(' ')
            .append(me.getStackTrace()[0].getClassName()).append('.').append(me.getStackTrace()[0].getMethodName()).append(' ').append(me.getStackTrace()[0].isNativeMethod())
            .append(' ').append(me.getBlockedTime()).append(' ').append(me.getWaitedTime()).append(" | ");
        sb.append(b.getThreadName()).append(' ').append(b.getThreadState()).append(' ').append(b.getLockInfo().getClassName()).append(' ')
            .append(b.getLockOwnerName()).append(' ').append(b.getLockOwnerId() == holder.threadId()).append(' ').append(b.getBlockedCount()).append(' ')
            .append(b.getStackTrace().length).append(' ').append(b.isDaemon()).append(' ').append(b.getPriority()).append(" | ");
        sb.append(w.getThreadState()).append(' ').append(w.getLockInfo().getClassName()).append(' ').append(w.getLockOwnerId()).append(' ').append(w.getWaitedCount()).append(' ')
            .append(w.getStackTrace().length).append(' ').append(w.getStackTrace()[0].getMethodName()).append(' ').append(w.getLockName().startsWith("java.lang.Object@")).append(" | ");
        sb.append(h.getThreadName()).append(' ').append(h.getThreadState()).append(' ').append(h.getLockInfo().getClassName()).append(' ').append(h.getLockOwnerId()).append(' ')
            .append(h.getStackTrace()[h.getStackTrace().length - 1].getMethodName()).append(" | ");
        sb.append(two.length).append(' ').append(two[0].getThreadName()).append(' ').append(two[1]).append(' ').append(two[0].getStackTrace().length);
        release.countDown();
        waiter.interrupt();
        holder.join();
        blocked.join();
        waiter.join();
        String bad;
        try {
            bean.getThreadInfo(0L);
            bad = "found";
        } catch (IllegalArgumentException e) {
            bad = e.getMessage();
        }
        return sb.append(" | ").append(bean.getThreadInfo(blocked.threadId())).append(' ').append(bad).toString();
    }

    public interface CounterMBean {
        int getCount();
        void setCount(int n);
        String getName();
        int add(int n);
    }

    public static class Counter extends javax.management.NotificationBroadcasterSupport implements CounterMBean {
        private int count;
        private long sequence;
        public int getCount() { return count; }
        public void setCount(int n) {
            int old = count;
            count = n;
            sendNotification(new javax.management.AttributeChangeNotification(this, ++sequence, 0L, "count changed", "Count", "int", old, n));
        }
        public String getName() { return "counter"; }
        public int add(int n) { return count += n; }
    }

    /** A bean of the program's in the platform's server: its attributes, an operation, a
     *  notification, a query, and its removal. */
    public static String ownBean(int a) throws Exception {
        javax.management.MBeanServer s = ManagementFactory.getPlatformMBeanServer();
        javax.management.ObjectName n = new javax.management.ObjectName("feat:type=Counter,id=" + (a & 7));
        if (s.isRegistered(n)) s.unregisterMBean(n);
        Counter c = new Counter();
        s.registerMBean(c, n);
        StringBuilder heard = new StringBuilder();
        s.addNotificationListener(n, (note, back) -> {
            javax.management.AttributeChangeNotification acn = (javax.management.AttributeChangeNotification) note;
            heard.append(acn.getAttributeName()).append(':').append(acn.getOldValue()).append('>').append(acn.getNewValue()).append('@').append(back);
        }, null, "hb");
        s.setAttribute(n, new javax.management.Attribute("Count", a));
        Object added = s.invoke(n, "add", new Object[] {5}, new String[] {"int"});
        javax.management.MBeanInfo info = s.getMBeanInfo(n);
        java.util.TreeSet<String> attrs = new java.util.TreeSet<>();
        for (javax.management.MBeanAttributeInfo ai : info.getAttributes()) attrs.add(ai.getName() + ":" + ai.getType() + ":" + ai.isWritable());
        String missing;
        try {
            s.getAttribute(n, "Nothing");
            missing = "found";
        } catch (javax.management.AttributeNotFoundException e) {
            missing = e.getClass().getSimpleName();
        }
        String r = s.getAttribute(n, "Count") + " " + added + " " + s.getAttribute(n, "Name") + " " + attrs + " " + info.getOperations().length + " " + info.getClassName()
            + " " + heard + " " + missing + " " + s.queryNames(new javax.management.ObjectName("feat:type=Counter,*"), null).size() + " " + s.isInstanceOf(n, CounterMBean.class.getName());
        s.unregisterMBean(n);
        return r + " " + s.isRegistered(n) + " " + c.getCount();
    }

    /** The beans of the platform through its server: attributes read by name. */
    public static String platformBeans() throws Exception {
        javax.management.MBeanServer s = ManagementFactory.getPlatformMBeanServer();
        javax.management.ObjectName runtime = new javax.management.ObjectName("java.lang:type=Runtime"), memory = new javax.management.ObjectName("java.lang:type=Memory");
        javax.management.openmbean.CompositeData heap = (javax.management.openmbean.CompositeData) s.getAttribute(memory, "HeapMemoryUsage");
        return s.getAttribute(runtime, "SpecVersion") + " " + s.getAttribute(memory, "Verbose") + " " + heap.containsKey("used") + " " + heap.getCompositeType().getTypeName()
            + " " + s.queryNames(new javax.management.ObjectName("java.lang:type=MemoryPool,*"), null).size() + " " + s.isRegistered(new javax.management.ObjectName("java.lang:type=Threading"))
            + " " + s.getMBeanInfo(runtime).getClassName() + " " + s.getAttribute(new javax.management.ObjectName("java.lang:type=Threading"), "ThreadContentionMonitoringEnabled")
            + " " + java.util.Arrays.asList(s.getDomains()).contains("java.lang") + " " + s.getAttribute(new javax.management.ObjectName("JMImplementation:type=MBeanServerDelegate"), "SpecificationName");
    }

    /** The server of managed beans. */
    public static String mbeans() throws Exception {
        javax.management.MBeanServer s = ManagementFactory.getPlatformMBeanServer();
        javax.management.ObjectName n = new javax.management.ObjectName("java.lang:type=Runtime");
        return s.isRegistered(n) + " " + s.getAttribute(n, "SpecVersion") + " " + (s.getMBeanCount() > 5) + " " + s.getDefaultDomain() + " " + n.getKeyProperty("type");
    }

    /** java.util.logging with a handler of the program's. */
    public static String logging(int k) {
        Logger log = Logger.getLogger("feat.platform." + (k & 3));
        log.setUseParentHandlers(false);
        StringBuilder sb = new StringBuilder();
        Handler h = new Handler() {
            @Override public void publish(LogRecord r) { if (isLoggable(r)) sb.append(r.getLevel()).append(':').append(new SimpleFormatter().formatMessage(r)).append('@').append(r.getLoggerName()).append(';'); }
            @Override public void flush() { }
            @Override public void close() { }
        };
        h.setLevel(Level.ALL);
        log.addHandler(h);
        log.setLevel(Level.parse(new String[] {"INFO", "FINE", "WARNING", "ALL", "OFF", "800"}[Math.floorMod(k, 6)]));
        log.severe("s" + k);
        log.warning("w");
        log.info("i");
        log.log(Level.FINE, "f {0} and {1}", new Object[] {k, "x"});
        log.finest("t");
        log.log(Level.WARNING, "thrown", new IllegalStateException("e" + k));
        log.removeHandler(h);
        return sb + " " + log.getLevel() + " " + log.getParent().getName().isEmpty() + " " + log.isLoggable(Level.CONFIG);
    }

    /** Preferences: what the user's store keeps is the environment's; a default is the program's. */
    public static String preferences(int k) throws Exception {
        Preferences p = Preferences.userRoot().node("jvm2lean/feat/none" + (k & 7));
        return p.name() + " " + p.absolutePath() + " " + p.get("absent-key", "default" + k) + " " + p.getInt("absent-int", k) + " " + p.isUserNode() + " " + p.parent().name();
    }

    /** Naming without a provider, and names. */
    public static String naming(int k) throws Exception {
        String lookup;
        try { lookup = String.valueOf(new InitialContext().lookup("java:comp/env/x" + k)); } catch (NamingException e) { lookup = e.getClass().getSimpleName(); }
        LdapName dn = new LdapName("CN=Steve Kille+SN=K" + k + ",O=Isode Limited,C=GB");
        CompositeName c = new CompositeName("a/b" + k + "/c");
        return lookup + " " + dn.size() + " " + dn.getRdn(dn.size() - 1) + " " + dn.getRdn(0).getValue() + " " + dn.getPrefix(2) + " " + c.size() + " " + c.get(1) + " " + c.getSuffix(1) + " " + c.add("d").size();
    }

    /** java.sql's values, and no driver. */
    public static String sql(long millis, int k) {
        java.sql.Timestamp t = java.sql.Timestamp.valueOf("2024-02-29 13:14:15.123456789");
        t.setNanos(Math.floorMod(k, 1_000_000_000));
        java.sql.Date d = java.sql.Date.valueOf(java.time.LocalDate.ofEpochDay(Math.floorMod(millis, 40000L)));
        java.sql.Time time = java.sql.Time.valueOf("23:59:" + String.format("%02d", Math.floorMod(k, 60)));
        String driver;
        try { java.sql.DriverManager.getConnection("jdbc:nosuch:" + k); driver = "connected"; } catch (java.sql.SQLException e) { driver = e.getMessage() + "/" + e.getSQLState(); }
        java.sql.SQLException chain = new java.sql.SQLException("first", "08001", k);
        chain.setNextException(new java.sql.SQLTransientException("second"));
        return t + " " + t.toLocalDateTime() + " " + d + " " + d.toLocalDate().getDayOfWeek() + " " + time + " " + driver + " " + chain.getErrorCode() + chain.getNextException().getMessage()
            + " " + java.sql.Types.VARCHAR + " " + java.sql.JDBCType.valueOf(java.sql.Types.DECIMAL);
    }
}
