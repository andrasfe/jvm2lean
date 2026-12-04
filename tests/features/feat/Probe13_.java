package feat;

import java.io.PrintWriter;
import java.io.StringWriter;
import java.lang.invoke.MethodHandle;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
import java.lang.reflect.InvocationTargetException;
import java.util.List;
import java.util.function.Function;
import java.util.function.Supplier;
import java.util.stream.Collectors;

/**
 * Where an exception says it came from: the frames of its stack trace when the way to the
 * throw leads through lambdas, reflection, method handles, constructors, initializers and
 * the JVM's own code; traces that are cut, set, or left out; the printed form.
 */
public class Probe13_ {
    /** The frames from the throw down to the last one of this class, as `Class.method:line`. */
    private static String trace(Throwable t) {
        StackTraceElement[] st = t.getStackTrace();
        int last = -1;
        for (int i = 0; i < st.length; i++) if (st[i].getClassName().startsWith("feat.Probe13_")) last = i;
        StringBuilder sb = new StringBuilder(t.getClass().getSimpleName()).append('[');
        for (int i = 0; i <= last; i++) {
            String c = st[i].getClassName();
            sb.append(c.substring(c.lastIndexOf('.') + 1)).append('.').append(st[i].getMethodName()).append(':').append(st[i].getLineNumber())
              .append(st[i].isNativeMethod() ? "n" : "").append(st[i].getFileName() == null ? "?" : "").append(' ');
        }
        return sb.append(']').toString();
    }

    static class Thrower {
        final int field;
        static int made;
        Thrower(int x) { field = 10 / x; }
        Thrower() { this(0); }
        static int divide(int x) { return 10 / x; }
        int index(int[] xs) { return xs[field]; }
        static Object cast(Object o) { return (String) o; }
        int deep(int n) { return n == 0 ? divide(0) : 1 + deep(n - 1); }
    }

    static class Broken {
        static final int VALUE = Thrower.divide(0);
    }

    interface Shape {
        default int sides() { return Thrower.divide(0); }
    }

    /** The JVM's own exceptions, thrown in methods, constructors, initializers and defaults. */
    public static String thrown(int a) {
        StringBuilder sb = new StringBuilder();
        Runnable[] ways = {
            () -> Thrower.divide(0), () -> new Thrower(), () -> new Thrower(1).index(new int[1]), () -> Thrower.cast(1),
            () -> new Shape() { }.sides(), () -> new Thrower(1).deep(3), () -> { Object o = null; o.hashCode(); },
            () -> { int[] xs = new int[-1]; }, () -> { Object[] os = new String[1]; os[0] = 1; },
            () -> System.arraycopy(new int[1], 0, new int[1], 0, 2), () -> { synchronized (ways()) { ways().notify(); } ways().notify(); },
            () -> List.of(1).get(1), () -> "abc".substring(5), () -> Integer.parseInt("x"), () -> { throw new IllegalStateException("own"); },
            // (raised by the JVM in a native method: the method has a frame of its own — but not `Array.newArray`'s, which compiled code replaces by an intrinsic: the frames of that one are not asked)
            () -> { try { java.lang.reflect.Array.newInstance(int.class, -1); } catch (NegativeArraySizeException e) { throw new IllegalStateException(e.getMessage()); } }, () -> java.lang.reflect.Array.get(new int[1], 5),
            () -> java.lang.reflect.Array.getInt("s", 0), () -> System.arraycopy(null, 0, new int[1], 0, 1), () -> System.arraycopy("s", 0, new int[1], 0, 1),
            () -> { try { ways().wait(1); } catch (InterruptedException e) { throw new IllegalStateException(e); } },
            () -> ways().notifyAll(), () -> java.lang.reflect.Array.setInt(new long[1], 3, 1), () -> java.lang.reflect.Array.getLength(null),
            () -> { Thread.currentThread().interrupt(); try { Thread.sleep(5); } catch (InterruptedException e) { throw new IllegalStateException(trace(e)); } },
            () -> { Thread.currentThread().interrupt(); try { synchronized (ways()) { ways().wait(); } } catch (InterruptedException e) { throw new IllegalStateException(trace(e)); } },
            // (which frames a class that is not found has above `Class.forName0` is the loader's business: not asked)
            () -> { try { Class.forName("no.Such"); } catch (ClassNotFoundException e) { throw new IllegalStateException(e.getMessage()); } },
            () -> { try { new Object() { Object copy() throws CloneNotSupportedException { return clone(); } }.copy(); } catch (CloneNotSupportedException e) { throw new IllegalStateException(trace(e)); } }};
        for (Runnable way : ways) {
            try {
                way.run();
                sb.append("nothing ");
            } catch (RuntimeException e) {
                sb.append(trace(e)).append(e instanceof IllegalStateException && e.getMessage() != null && e.getMessage().contains("[") ? e.getMessage() : "").append(' ');
            }
        }
        try {
            sb.append(Broken.VALUE);
        } catch (ExceptionInInitializerError e) {
            sb.append(trace(e)).append(trace(e.getCause()));
        }
        try {
            sb.append(Broken.VALUE);
        } catch (NoClassDefFoundError e) {
            sb.append(' ').append(trace(e)).append(e.getCause().getClass().getSimpleName()).append(e.getCause().getStackTrace().length > 0);
        }
        return sb.toString();
    }

    private static Object ways() { return Probe13_.class; }

    /** Through reflection, method handles, lambdas and streams. */
    public static String through(int a) throws Throwable {
        StringBuilder sb = new StringBuilder();
        try {
            Thrower.class.getDeclaredMethod("divide", int.class).invoke(null, 0);
        } catch (InvocationTargetException e) {
            sb.append(trace(e)).append(trace(e.getCause()));
        }
        try {
            Thrower.class.getDeclaredConstructor().newInstance();
        } catch (InvocationTargetException e) {
            sb.append(' ').append(trace(e.getCause()));
        }
        MethodHandle divide = MethodHandles.lookup().findStatic(Thrower.class, "divide", MethodType.methodType(int.class, int.class));
        try {
            int r = (int) divide.invokeExact(0);
        } catch (ArithmeticException e) {
            sb.append(' ').append(trace(e));
        }
        try {
            Object r = MethodHandles.filterReturnValue(divide, MethodHandles.identity(int.class)).invoke(0);
        } catch (ArithmeticException e) {
            sb.append(' ').append(trace(e));
        }
        Function<Integer, Integer> f = Thrower::divide;
        Supplier<Thrower> made = Thrower::new;
        try {
            f.andThen(x -> x + 1).apply(0);
        } catch (ArithmeticException e) {
            sb.append(' ').append(trace(e));
        }
        try {
            made.get();
        } catch (ArithmeticException e) {
            sb.append(' ').append(trace(e));
        }
        try {
            List.of(1, 0, 2).stream().map(Thrower::divide).collect(Collectors.toList());
        } catch (ArithmeticException e) {
            StackTraceElement[] st = e.getStackTrace();
            sb.append(' ').append(st[0].getMethodName()).append(st[0].getLineNumber()).append(st.length > 5);
        }
        try {
            new Thread(() -> Thrower.divide(0)).run();
        } catch (ArithmeticException e) {
            sb.append(' ').append(trace(e));
        }
        return sb.toString();
    }

    static class Quiet extends Exception {
        Quiet(String m, Throwable cause, boolean suppression, boolean writable) { super(m, cause, suppression, writable); }
    }

    /** Traces that are cut, set, filled in again, or not kept; the printed form. */
    public static String kept(int a) {
        StringBuilder sb = new StringBuilder();
        try {
            new Thrower(1).deep(1500 + (a & 3));
        } catch (ArithmeticException e) {
            StackTraceElement[] st = e.getStackTrace();
            sb.append(st.length).append(st[0].getMethodName()).append(st[1].getMethodName()).append(st[st.length - 1].getMethodName());
        }
        Throwable t = new Throwable("made here");
        int line = t.getStackTrace()[0].getLineNumber();
        Throwable same = refill(t);
        sb.append(' ').append(same == t).append(t.getStackTrace()[0].getMethodName()).append(t.getStackTrace()[0].getLineNumber() == line)
          .append(t.getStackTrace()[1].getMethodName());
        StackTraceElement own = new StackTraceElement("some.Where", "method", "File.java", 42);
        t.setStackTrace(new StackTraceElement[] {own, new StackTraceElement("loader", "mod", "1.0", "a.B", "m", null, -2)});
        sb.append(' ').append(t.getStackTrace().length).append(t.getStackTrace()[0]).append('|').append(t.getStackTrace()[1])
          .append(t.getStackTrace() == t.getStackTrace()).append(t.getStackTrace()[0].equals(own)).append(t.getStackTrace()[1].isNativeMethod());
        try {
            t.setStackTrace(new StackTraceElement[] {null});
        } catch (NullPointerException e) {
            sb.append(" null");
        }
        Quiet quiet = new Quiet("quiet", null, false, false);
        quiet.addSuppressed(new RuntimeException("dropped"));
        quiet.setStackTrace(new StackTraceElement[] {own});
        sb.append(' ').append(quiet.getStackTrace().length).append(quiet.getSuppressed().length).append(quiet.fillInStackTrace() == quiet)
          .append(quiet.getStackTrace().length);
        Exception outer = new Exception("outer", new IllegalStateException("inner", new Quiet("root", null, true, true)));
        outer.addSuppressed(new RuntimeException("also"));
        try {
            outer.addSuppressed(outer);
        } catch (IllegalArgumentException e) {
            sb.append(' ').append(e.getMessage());
        }
        try {
            outer.initCause(new Error());
        } catch (IllegalStateException e) {
            sb.append(' ').append(e.getMessage().startsWith("Can't overwrite cause"));
        }
        StringWriter printed = new StringWriter();
        outer.printStackTrace(new PrintWriter(printed));
        String[] lines = printed.toString().split("\n");
        int more = 0, caused = 0, suppressed = 0, at = 0;
        for (String l : lines) {
            if (l.trim().startsWith("... ") && l.trim().endsWith(" more")) more++;
            if (l.startsWith("Caused by: ")) caused++;
            if (l.trim().startsWith("Suppressed: ")) suppressed++;
            if (l.trim().startsWith("at feat.Probe13_.kept(Probe13_.java:")) at++;
        }
        sb.append(' ').append(lines[0]).append(more).append(caused).append(suppressed).append(at);
        Throwable loop = new Throwable("a");
        Throwable other = new Throwable("b", loop);
        loop.initCause(other);
        printed = new StringWriter();
        loop.printStackTrace(new PrintWriter(printed));
        sb.append(' ').append(printed.toString().contains("[CIRCULAR REFERENCE: java.lang.Throwable: a]"));
        return sb.toString();
    }

    private static Throwable refill(Throwable t) {
        return t.fillInStackTrace();
    }

    /** The frames a program walks itself. */
    public static String walked(int a) {
        StringBuilder sb = new StringBuilder();
        Supplier<String> inLambda = () -> StackWalker.getInstance().walk(s -> s.limit(2).map(f -> f.getMethodName().startsWith("lambda$") ? "lambda" : f.getMethodName())
            .collect(Collectors.joining(",")));
        sb.append(inLambda.get());
        // (a walk that keeps the classes of the frames reaches the frames of whoever called the
        // program: `caller` does that, by itself)
        sb.append(' ').append(notRetained());
        StackWalker.StackFrame top = StackWalker.getInstance().walk(s -> s.findFirst().get());
        sb.append(' ').append(top.getClassName()).append(top.getMethodName()).append(top.getLineNumber() > 0)
          .append(top.getFileName()).append(top.isNativeMethod()).append(top.getDescriptor())
          .append(top.toStackTraceElement().getMethodName());
        try {
            top.getMethodType();
        } catch (UnsupportedOperationException e) {
            sb.append(" noType");
        }
        try {
            StackWalker.getInstance().walk(s -> s.findFirst().get()).getDeclaringClass();
        } catch (UnsupportedOperationException e) {
            sb.append(" noClass");
        }
        long ownFrames = StackWalker.getInstance().walk(s -> s.filter(f -> f.getClassName().equals("feat.Probe13_")).count());
        long withHidden = StackWalker.getInstance(StackWalker.Option.SHOW_HIDDEN_FRAMES).walk(s -> s.takeWhile(f -> !f.getMethodName().equals("walked")).count());
        long without = StackWalker.getInstance().walk(s -> s.takeWhile(f -> !f.getMethodName().equals("walked")).count());
        sb.append(' ').append(ownFrames).append(withHidden >= without).append(without);
        StackTraceElement[] mine = Thread.currentThread().getStackTrace();
        sb.append(' ').append(mine[0].getMethodName()).append(mine[1].getMethodName()).append(mine[1].getClassName());
        try {
            StackWalker.getInstance().forEach(f -> { throw new IllegalStateException(f.getMethodName().startsWith("lambda$") ? "in lambda" : f.getMethodName()); });
        } catch (IllegalStateException e) {
            sb.append(' ').append(e.getMessage());
        }
        return sb.toString();
    }

    private static String notRetained() {
        try {
            return StackWalker.getInstance().getCallerClass().getSimpleName();
        } catch (UnsupportedOperationException e) {
            return "notRetained";
        }
    }

    private static Class<?> caller() {
        return StackWalker.getInstance(StackWalker.Option.RETAIN_CLASS_REFERENCE).getCallerClass();
    }
}
