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
