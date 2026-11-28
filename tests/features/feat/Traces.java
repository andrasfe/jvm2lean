package feat;

import java.io.PrintWriter;
import java.io.StringWriter;
import java.util.function.IntFunction;

/** Stack traces: what the JVM records when a throwable is created, and what the JDK makes of it. */
public class Traces {
    static void thrower(int a) {
        throw new IllegalStateException("x" + a);
    }

    static void middle(int a) {
        thrower(a);
    }

    private static String show(StackTraceElement s) {
        return s.getClassName() + "." + s.getMethodName() + ":" + s.getLineNumber() + "/" + s.getFileName();
    }

    public static String top(int a) {
        try {
            middle(a);
            return "none";
        } catch (IllegalStateException e) {
            StackTraceElement[] st = e.getStackTrace();
            return show(st[0]) + " " + show(st[1]) + " " + show(st[2]);
        }
    }

    /** The number of frames between this method and the place of the throw. */
    public static int depth(int a) {
        int here = new Throwable().getStackTrace().length;
        try {
            middle(a);
            return -1;
        } catch (IllegalStateException e) {
            return e.getStackTrace().length - here;
        }
    }

    public static String element(int a) {
        try {
            middle(a);
            return "";
        } catch (IllegalStateException e) {
            StackTraceElement s = e.getStackTrace()[0];
            // (not its class loader's name: the test harness loads this class with a loader of its own)
            return s + "|" + s.getModuleName() + "|" + s.getModuleVersion() + "|" + s.isNativeMethod();
        }
    }

    public static String insideJdk(int a) {
        try {
            Integer.parseInt("x" + a);
            return "";
        } catch (NumberFormatException e) {
            StackTraceElement[] st = e.getStackTrace();
            return st[0] + " | " + st[1] + " | " + st[2] + " | " + st[0].getModuleName() + " " + st[0].getClassLoaderName();
        }
    }

    public static String raisedByJvm(int a) {
        int[] arr = new int[2];
        String s = (a & 1) == 0 ? null : "x";
        StringBuilder sb = new StringBuilder();
        try {
            sb.append(arr[(a & 7) + 2]);
        } catch (ArrayIndexOutOfBoundsException e) {
            sb.append(show(e.getStackTrace()[0]));
        }
        try {
            sb.append(s.length());
        } catch (NullPointerException e) {
            sb.append(' ').append(show(e.getStackTrace()[0]));
        }
        try {
            sb.append(a / (a & 0));
        } catch (ArithmeticException e) {
            sb.append(' ').append(show(e.getStackTrace()[0]));
        }
        return sb.toString();
    }

    public static String printed(int a) {
        StringWriter sw = new StringWriter();
        try {
            middle(a);
        } catch (IllegalStateException e) {
            e.printStackTrace(new PrintWriter(sw));
        }
        String[] lines = sw.toString().split("\n");
        return lines[0] + "|" + lines[1] + "|" + lines[2] + "|" + lines[3];
    }

    public static String cause(int a) {
        StringWriter sw = new StringWriter();
        try {
            try {
                middle(a);
            } catch (IllegalStateException e) {
                throw new RuntimeException("outer", e);
            }
        } catch (RuntimeException e) {
            e.printStackTrace(new PrintWriter(sw));
        }
        StringBuilder sb = new StringBuilder();
        for (String l : sw.toString().split("\n")) {
            if (l.startsWith("Caused by") || l.contains("Traces.") || l.contains("RuntimeException")) sb.append(l.trim()).append('|');
        }
        return sb.toString();
    }

    public static String lambda(int a) {
        IntFunction<String> f = x -> {
            StackTraceElement[] st = new Throwable().getStackTrace();
            return st[0].getMethodName() + " " + st[1].getMethodName() + " " + st[1].getLineNumber();
        };
        return f.apply(a);
    }

    static class Checked extends Exception {
        final int code;

        Checked(int code) {
            super(describe(code));
            this.code = code;
        }

        static String describe(int code) {
            return "code " + code;
        }
    }

    static Checked make(int a) {
        return new Checked(a);
    }

    public static String constructors(int a) {
        Checked c = make(a);
        StackTraceElement[] st = c.getStackTrace();
        return show(st[0]) + " " + show(st[1]) + " " + c.getMessage();
    }

    public static String refill(int a) {
        Checked c = make(a);
        String before = c.getStackTrace()[0].getMethodName();
        c.fillInStackTrace();
        return before + " " + c.getStackTrace()[0].getMethodName() + ":" + c.getStackTrace()[0].getLineNumber();
    }

    public static String setTrace(int a) {
        Exception e = new Exception("s");
        e.setStackTrace(new StackTraceElement[] {new StackTraceElement("some.Cls", "meth", "Cls.java", a & 1023)});
        StackTraceElement s = e.getStackTrace()[0];
        return s + "|" + e.getStackTrace().length + "|" + s.equals(new StackTraceElement("some.Cls", "meth", "Cls.java", a & 1023));
    }

    public static int withoutTrace(int a) {
        class Quiet extends RuntimeException {
            Quiet() {
                super("q", null, false, false);
            }
        }
        return new Quiet().getStackTrace().length + a;
    }

    public static String currentThread(int a) {
        StackTraceElement[] st = Thread.currentThread().getStackTrace();
        return st[0].getMethodName() + " " + st[1].getMethodName() + " " + st[1].getLineNumber();
    }

    static int recurse(int n) {
        if (n == 0) return new Throwable().getStackTrace().length;
        return recurse(n - 1);
    }

    public static int recursion(int a) {
        return recurse((a & 31) + 1) - recurse(0);
    }

    public static String otherThread(int a) throws InterruptedException {
        String[] out = new String[1];
        Thread t = new Thread(() -> {
            StackTraceElement[] st = new Throwable().getStackTrace();
            StringBuilder sb = new StringBuilder();
            for (StackTraceElement s : st) sb.append(s).append('|');
            out[0] = sb.toString();
        }, "tracer");
        t.start();
        t.join();
        return out[0];
    }

    public static String reflective(int a) throws Exception {
        try {
            Traces.class.getDeclaredMethod("middle", int.class).invoke(null, a);
            return "";
        } catch (java.lang.reflect.InvocationTargetException e) {
            StringBuilder sb = new StringBuilder();
            StackTraceElement[] st = e.getCause().getStackTrace();
            for (int i = 0; i < 6; i++) sb.append(st[i]).append('|');
            return sb + " " + e.getStackTrace()[0] + " " + e.getStackTrace()[1];
        }
    }

    static int initialised = Holder.VALUE;

    static class Holder {
        static final int VALUE;
        static String where;

        static {
            StackTraceElement[] st = new Throwable().getStackTrace();
            where = st[0].getMethodName() + "/" + st[1].getMethodName();
            VALUE = 7;
        }
    }

    public static String staticInitialiser(int a) {
        return Holder.where + Holder.VALUE;
    }

    interface Shape {
        default String name() {
            return new Throwable().getStackTrace()[0].toString();
        }
    }

    record Circle(int r) implements Shape {
        Circle {
            if (r < 0) throw new IllegalArgumentException("negative");
        }
    }

    public static String members(int a) {
        String s = new Circle(a & 7).name();
        try {
            new Circle(-1 - (a & 7));
            return s;
        } catch (IllegalArgumentException e) {
            return s + " " + e.getStackTrace()[0] + " " + e.getStackTrace()[1].getMethodName();
        }
    }

    public static String streams(int a) {
        return java.util.stream.IntStream.range(0, 2).mapToObj(i -> {
            StackTraceElement[] st = new Throwable().getStackTrace();
            return st[0].getMethodName() + ":" + st[1].getClassName() + "." + st[1].getMethodName() + ":" + st.length;
        }).reduce("", String::concat);
    }

    /** The whole trace, with the frames of whoever called this method. */
    public static String whole(int a) {
        try {
            middle(a);
            return "";
        } catch (IllegalStateException e) {
            StringBuilder sb = new StringBuilder();
            for (StackTraceElement s : e.getStackTrace()) sb.append(s).append('|');
            return sb.toString();
        }
    }

    public static void toStandardError(int a) {
        try {
            middle(a);
        } catch (IllegalStateException e) {
            e.printStackTrace();
        }
    }
}
