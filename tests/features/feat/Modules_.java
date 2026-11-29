package feat;

import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.HashMap;
import java.util.Map;
import java.util.TreeSet;
import javax.security.auth.callback.Callback;
import javax.security.auth.callback.CallbackHandler;
import javax.security.auth.callback.NameCallback;
import javax.security.auth.callback.PasswordCallback;
import javax.security.sasl.AuthorizeCallback;
import javax.security.sasl.RealmCallback;
import javax.security.sasl.Sasl;
import javax.security.sasl.SaslClient;
import javax.security.sasl.SaslException;
import javax.security.sasl.SaslServer;

/** Modules of the JDK besides java.base that are code of the JDK's own all the way:
 *  authentication by challenge and response (SASL), rows of a database kept in memory,
 *  dynamic linking of operations on objects, the JVM's management over RMI. */
public class Modules_ {
    static CallbackHandler handler(String user, String password) {
        return callbacks -> {
            for (Callback c : callbacks) {
                if (c instanceof NameCallback n) n.setName(user);
                else if (c instanceof PasswordCallback p) p.setPassword(password.toCharArray());
                else if (c instanceof RealmCallback r) r.setText(r.getDefaultText());
                else if (c instanceof AuthorizeCallback a) a.setAuthorized(a.getAuthenticationID().equals(a.getAuthorizationID()));
            }
        };
    }

    static String exchange(String mechanism, String user, String right, String given) throws Exception {
        Map<String, String> props = new HashMap<>();
        SaslServer server = Sasl.createSaslServer(mechanism, "test", "localhost", props, handler(user, right));
        SaslClient client = Sasl.createSaslClient(new String[] {mechanism}, null, "test", "localhost", props, handler(user, given));
        if (server == null || client == null) return mechanism + " none";
        int rounds = 0;
        try {
            byte[] challenge = server.isComplete() ? new byte[0] : server.evaluateResponse(new byte[0]);
            while (!client.isComplete() || !server.isComplete()) {
                byte[] response = client.evaluateChallenge(challenge == null ? new byte[0] : challenge);
                rounds++;
                if (server.isComplete()) break;
                challenge = server.evaluateResponse(response == null ? new byte[0] : response);
                if (rounds > 5) break;
            }
            return mechanism + " " + client.isComplete() + " " + server.isComplete() + " " + server.getAuthorizationID() + " " + rounds + " "
                + client.getNegotiatedProperty(Sasl.QOP);
        } catch (SaslException e) {
            return mechanism + " refused after " + rounds;
        }
    }

    /** Challenge and response with a shared password: accepted with the right one, refused with another. */
    public static String sasl(int a) throws Exception {
        TreeSet<String> clients = new TreeSet<>(), servers = new TreeSet<>();
        for (var f = Sasl.getSaslClientFactories(); f.hasMoreElements(); ) clients.addAll(Arrays.asList(f.nextElement().getMechanismNames(null)));
        for (var f = Sasl.getSaslServerFactories(); f.hasMoreElements(); ) servers.addAll(Arrays.asList(f.nextElement().getMechanismNames(null)));
        return exchange("CRAM-MD5", "user" + (a & 3), "secret", "secret") + " | " + exchange("CRAM-MD5", "user", "secret", "wrong") + " | "
            + exchange("DIGEST-MD5", "user" + (a & 3), "secret", "secret") + " | " + exchange("DIGEST-MD5", "user", "secret", "wrong") + " | "
            + clients + " " + servers;
    }

    /** Rows in memory: filled by hand, moved through, changed, written as XML and read back. */
    public static String rows(int a) throws Exception {
        javax.sql.rowset.RowSetFactory factory = javax.sql.rowset.RowSetProvider.newFactory();
        javax.sql.rowset.CachedRowSet rs = factory.createCachedRowSet();
        javax.sql.rowset.RowSetMetaDataImpl md = new javax.sql.rowset.RowSetMetaDataImpl();
        md.setColumnCount(2);
        md.setColumnName(1, "id");
        md.setColumnType(1, java.sql.Types.INTEGER);
        md.setColumnName(2, "name");
        md.setColumnType(2, java.sql.Types.VARCHAR);
        rs.setMetaData(md);
        for (int i = 0; i < 3; i++) {
            rs.moveToInsertRow();
            rs.updateInt(1, a + i);
            rs.updateString(2, "n" + i);
            rs.insertRow();
            rs.moveToCurrentRow();
        }
        rs.beforeFirst();
        StringBuilder sb = new StringBuilder();
        while (rs.next()) sb.append(rs.getInt("id")).append('=').append(rs.getString(2)).append(' ');
        rs.absolute(2);
        rs.updateString("name", "changed");
        rs.updateRow();
        rs.last();
        int last = rs.getRow();
        rs.first();
        java.io.StringWriter w = new java.io.StringWriter();
        javax.sql.rowset.WebRowSet web = factory.createWebRowSet();
        web.populate(rs);
        web.writeXml(w);
        javax.sql.rowset.WebRowSet back = factory.createWebRowSet();
        back.readXml(new java.io.StringReader(w.toString()));
        back.absolute(2);
        String refused;
        try {
            java.sql.DriverManager.getConnection("jdbc:nothing:x");
            refused = "connected";
        } catch (java.sql.SQLException e) {
            refused = e.getMessage() + " " + e.getSQLState();
        }
        return sb + "" + rs.size() + " " + last + " " + rs.getMetaData().getColumnCount() + " " + w.toString().contains("<columnValue>changed</columnValue>") + " "
            + back.size() + " " + back.getString(2) + " " + back.getInt(1) + " | " + refused + " " + new java.sql.Date(86400000L * a).toLocalDate().getYear() + " "
            + java.sql.Timestamp.valueOf("2024-02-29 12:30:45.5").toInstant().getNano() + " " + java.sql.JDBCType.valueOf(java.sql.Types.VARCHAR);
    }

    public static class Point {
        public int x = 3;
        private String name = "p";
        public String getName() {
            return name;
        }
        public void setName(String name) {
            this.name = name;
        }
        public int plus(int a) {
            return x + a;
        }
        public String plus(String s) {
            return name + s;
        }
    }

    /** Operations on objects linked at run time by what the objects are (Dynalink): a
     *  property by its getter, a method by the best overload. */
    public static String dynalink(int a) throws Throwable {
        jdk.dynalink.DynamicLinker linker = new jdk.dynalink.DynamicLinkerFactory().createLinker();
        java.util.function.BiFunction<jdk.dynalink.Operation, MethodType, java.lang.invoke.MethodHandle> site = (op, type) ->
            linker.link(new jdk.dynalink.support.SimpleRelinkableCallSite(new jdk.dynalink.CallSiteDescriptor(MethodHandles.publicLookup(), op, type)))
                .dynamicInvoker();
        jdk.dynalink.Operation getName = jdk.dynalink.StandardOperation.GET.withNamespace(jdk.dynalink.StandardNamespace.PROPERTY).named("name");
        jdk.dynalink.Operation setName = jdk.dynalink.StandardOperation.SET.withNamespace(jdk.dynalink.StandardNamespace.PROPERTY).named("name");
        jdk.dynalink.Operation getX = jdk.dynalink.StandardOperation.GET.withNamespace(jdk.dynalink.StandardNamespace.PROPERTY).named("x");
        jdk.dynalink.Operation getPlus = jdk.dynalink.StandardOperation.GET.withNamespace(jdk.dynalink.StandardNamespace.METHOD).named("plus");
        jdk.dynalink.Operation length = jdk.dynalink.StandardOperation.GET.withNamespace(jdk.dynalink.StandardNamespace.PROPERTY).named("length");
        jdk.dynalink.Operation element = jdk.dynalink.StandardOperation.GET.withNamespace(jdk.dynalink.StandardNamespace.ELEMENT);
        Point p = new Point();
        site.apply(setName, MethodType.methodType(void.class, Object.class, Object.class)).invoke((Object) p, (Object) ("q" + a));
        Object name = site.apply(getName, MethodType.methodType(Object.class, Object.class)).invoke((Object) p);
        Object x = site.apply(getX, MethodType.methodType(Object.class, Object.class)).invoke((Object) p);
        Object plus = site.apply(getPlus, MethodType.methodType(Object.class, Object.class)).invoke((Object) p);
        java.lang.invoke.MethodHandle call = site.apply(jdk.dynalink.StandardOperation.CALL, MethodType.methodType(Object.class, Object.class, Object.class, Object.class));
        Object byInt = call.invoke(plus, (Object) p, (Object) 4), byString = call.invoke(plus, (Object) p, (Object) "!");
        Object len = site.apply(length, MethodType.methodType(Object.class, Object.class)).invoke((Object) new int[] {1, 2, a});
        Object third = site.apply(element, MethodType.methodType(Object.class, Object.class, Object.class)).invoke((Object) java.util.List.of("a", "b", "c"), (Object) 2);
        Object mapped = site.apply(element, MethodType.methodType(Object.class, Object.class, Object.class)).invoke((Object) Map.of("k", a), (Object) "k");
        String missing;
        try {
            site.apply(jdk.dynalink.StandardOperation.GET.withNamespace(jdk.dynalink.StandardNamespace.PROPERTY).named("nothing"),
                MethodType.methodType(Object.class, Object.class)).invoke((Object) p);
            missing = "found";
        } catch (jdk.dynalink.NoSuchDynamicMethodException e) {
            missing = "no such";
        }
        return name + " " + x + " " + byInt + " " + byString + " " + len + " " + third + " " + mapped + " " + missing + " " + jdk.dynalink.beans.BeansLinker.isDynamicMethod(plus);
    }

    /** The JVM's management from another place: a connector server over RMI on the loopback
     *  interface, a client that reads an attribute through it and calls an operation. */
    public static String remote(int a) throws Exception {
        javax.management.MBeanServer mbs = javax.management.MBeanServerFactory.newMBeanServer();
        javax.management.ObjectName name = new javax.management.ObjectName("feat:type=Counter,n=" + (a & 3));
        mbs.registerMBean(new Counter(a), name);
        javax.management.remote.JMXServiceURL url = new javax.management.remote.JMXServiceURL("service:jmx:rmi://127.0.0.1");
        javax.management.remote.JMXConnectorServer server = javax.management.remote.JMXConnectorServerFactory.newJMXConnectorServer(url, null, mbs);
        server.start();
        try (javax.management.remote.JMXConnector connector = javax.management.remote.JMXConnectorFactory.connect(server.getAddress())) {
            javax.management.MBeanServerConnection c = connector.getMBeanServerConnection();
            Object before = c.getAttribute(name, "Count");
            Object result = c.invoke(name, "add", new Object[] {5}, new String[] {"int"});
            c.setAttribute(name, new javax.management.Attribute("Label", "set" + a));
            CounterMBean proxy = javax.management.JMX.newMBeanProxy(c, name, CounterMBean.class);
            String missing;
            try {
                c.getAttribute(new javax.management.ObjectName("feat:type=None"), "Count");
                missing = "found";
            } catch (javax.management.InstanceNotFoundException e) {
                missing = "no such bean";
            }
            return before + " " + result + " " + c.getAttribute(name, "Count") + " " + proxy.getLabel() + " " + c.isRegistered(name) + " " + c.getMBeanCount() + " "
                + c.queryNames(new javax.management.ObjectName("feat:*"), null).size() + " " + missing + " " + c.getDefaultDomain().isEmpty() + " "
                + server.isActive() + " " + (connector.getConnectionId() != null);
        } finally {
            server.stop();
        }
    }

    public interface CounterMBean {
        int getCount();
        String getLabel();
        void setLabel(String label);
        int add(int n);
    }

    public static class Counter implements CounterMBean {
        private int count;
        private String label = "none";
        public Counter(int count) {
            this.count = count;
        }
        @Override public int getCount() {
            return count;
        }
        @Override public String getLabel() {
            return label;
        }
        @Override public void setLabel(String label) {
            this.label = label;
        }
        @Override public int add(int n) {
            count += n;
            return count;
        }
    }
}
