package feat;

import java.lang.reflect.InvocationHandler;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.lang.reflect.Proxy;
import java.lang.reflect.UndeclaredThrowableException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/** Dynamic proxies (java.lang.reflect.Proxy): classes the program defines at run time. */
public class Proxies_ {
    public interface Greeter {
        String greet(String name);
        int twice(int x);
        default String both(String a, String b) { return greet(a) + "&" + greet(b); }
    }

    public interface Counter {
        long add(long by) throws java.io.IOException;
        void reset();
        double ratio(float f, double d, char c, boolean b, byte y, short s);
        int[] spread(int n, String... rest);
    }

    interface Hidden_ { Object self(); }

    static final class English implements Greeter {
        public String greet(String name) { return "Hello, " + name; }
        public int twice(int x) { return 2 * x; }
    }

    /** Records each call and answers by the kind of the return type. */
    static final class Recorder implements InvocationHandler {
        final List<String> log = new ArrayList<>();
        public Object invoke(Object proxy, Method m, Object[] args) {
            log.add(m.getDeclaringClass().getSimpleName() + "." + m.getName() + (args == null ? "()" : Arrays.deepToString(args)));
            Class<?> r = m.getReturnType();
            if (m.getName().equals("hashCode")) return 42;
            if (m.getName().equals("equals")) return proxy == args[0];
            if (m.getName().equals("toString")) return "proxy!";
            if (r == String.class) return "s" + log.size();
            if (r == int.class) return log.size();
            if (r == long.class) return (long) log.size() << 33;
            if (r == double.class) return log.size() / 4.0;
            if (r == int[].class) return new int[] {log.size()};
            if (r == Object.class) return proxy;
            return null;
        }
    }

    public static String record(int x, String name) throws Exception {
        Recorder h = new Recorder();
        Greeter g = (Greeter) Proxy.newProxyInstance(Proxies_.class.getClassLoader(), new Class<?>[] {Greeter.class}, h);
        String out = g.greet(name) + " " + g.twice(x) + " " + g.hashCode() + " " + g.equals(g) + " " + g.equals(name) + " " + g;
        return out + " " + h.log;
    }

    public static String forward(int x, String name) {
        English target = new English();
        Greeter g = (Greeter) Proxy.newProxyInstance(Greeter.class.getClassLoader(), new Class<?>[] {Greeter.class},
            (proxy, m, args) -> {
                Object r = m.invoke(target, args);
                return r instanceof String s ? s.toUpperCase() : r;
            });
        return g.greet(name) + " " + g.twice(x);
    }

    public static String two(long by, int n) throws Exception {
        Recorder h = new Recorder();
        Object p = Proxy.newProxyInstance(Proxies_.class.getClassLoader(), new Class<?>[] {Counter.class, Greeter.class}, h);
        Counter c = (Counter) p;
        Greeter g = (Greeter) p;
        long a = c.add(by);
        c.reset();
        double r = c.ratio(1.5f, by, 'q', true, (byte) n, (short) (n * 300));
        int[] s = c.spread(n, "a", "b");
        return a + " " + r + " " + Arrays.toString(s) + " " + g.twice(n) + " " + h.log + " " + (p instanceof Counter) + (p instanceof Runnable);
    }

    public static String failures(int which) {
        InvocationHandler h = (proxy, m, args) -> {
            switch (which & 3) {
                case 0: throw new IllegalStateException("unchecked " + m.getName());
                case 1: throw new java.io.IOException("declared " + m.getName());
                case 2: throw new Exception("undeclared " + m.getName());
                default: return "not a long";
            }
        };
        Counter c = (Counter) Proxy.newProxyInstance(Counter.class.getClassLoader(), new Class<?>[] {Counter.class}, h);
        try {
            return "ok " + c.add(1);
        } catch (UndeclaredThrowableException e) {
            return "undeclared: " + e.getCause().getMessage() + " " + (e.getUndeclaredThrowable() == e.getCause());
        } catch (Exception e) {
            return e.getClass().getName() + ": " + e.getMessage();
        }
    }

    public static String nullResult(int which) {
        InvocationHandler h = (proxy, m, args) -> null;
        Object p = Proxy.newProxyInstance(Counter.class.getClassLoader(), new Class<?>[] {Counter.class, Greeter.class}, h);
        try {
            switch (which % 3) {
                case 0: ((Counter) p).reset(); return "void ok";
                case 1: return "string " + ((Greeter) p).greet("x");
                default: return "int " + ((Greeter) p).twice(3);
            }
        } catch (RuntimeException e) {
            return e.getClass().getName();
        }
    }

    public static String facts(int x) {
        Recorder h = new Recorder();
        Object p = Proxy.newProxyInstance(Proxies_.class.getClassLoader(), new Class<?>[] {Greeter.class}, h);
        Object q = Proxy.newProxyInstance(Proxies_.class.getClassLoader(), new Class<?>[] {Greeter.class}, new Recorder());
        Class<?> c = p.getClass();
        return Proxy.isProxyClass(c) + " " + Proxy.isProxyClass(String.class) + " " + (Proxy.getInvocationHandler(p) == h) + " "
            + (c == q.getClass()) + " " + (c.getSuperclass() == Proxy.class) + " " + Arrays.toString(c.getInterfaces()) + " "
            + java.lang.reflect.Modifier.toString(c.getModifiers()) + " " + c.isHidden() + c.isSynthetic() + " "
            + c.getDeclaredConstructors().length + " " + (c.getClassLoader() == Proxies_.class.getClassLoader()) + " "
            + c.getModule().isNamed() + " " + (c.getPackageName().startsWith("jdk.proxy") || c.getPackageName().startsWith("com.sun.proxy"));
    }

    public static String packagePrivate(int x) {
        Object p = Proxy.newProxyInstance(Proxies_.class.getClassLoader(), new Class<?>[] {Hidden_.class}, new Recorder());
        Class<?> c = p.getClass();
        return (((Hidden_) p).self() == p) + " " + c.getPackageName() + " " + java.lang.reflect.Modifier.toString(c.getModifiers()) + " "
            + c.getModule().isNamed();
    }

    public static String defaults(String a, String b) {
        InvocationHandler h = (proxy, m, args) -> {
            if (m.isDefault()) return InvocationHandler.invokeDefault(proxy, m, args);
            return m.getName().equals("greet") ? "<" + args[0] + ">" : 0;
        };
        Greeter g = (Greeter) Proxy.newProxyInstance(Proxies_.class.getClassLoader(), new Class<?>[] {Greeter.class}, h);
        return g.both(a, b);
    }

    public static String refused(int which) {
        Class<?>[][] lists = {{String.class}, {Greeter.class, Greeter.class}, {int.class}, {}, {Runnable.class, Comparable.class}, null};
        try {
            Object p = Proxy.newProxyInstance(Proxies_.class.getClassLoader(), lists[Math.floorMod(which, lists.length)], new Recorder());
            return "made " + p.getClass().getInterfaces().length;
        } catch (RuntimeException e) {
            return e.getClass().getName() + ": " + e.getMessage();
        }
    }
}
