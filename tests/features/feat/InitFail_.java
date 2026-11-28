package feat;

/** Class initialisation that fails (JVMS 5.5): ExceptionInInitializerError, NoClassDefFoundError. */
public class InitFail_ {
    static class Boom {
        static int v = compute();

        static int compute() {
            throw new IllegalStateException("boom " + 7);
        }

        static int get() {
            return v;
        }
    }

    static class Err {
        static final Object O = fail();

        static Object fail() {
            throw new AssertionError("an error");
        }
    }

    static class Sub extends Boom {
        static int w = 5;
    }

    /** No static state of its own. */
    static class Plain extends Boom {
        int f = 1;
    }

    static class NoMessage {
        static int x;

        static {
            if (x == 0) throw new RuntimeException();
        }
    }

    interface WithDefault {
        int K = Boom.get();

        default int k() {
            return K;
        }
    }

    static class Impl implements WithDefault {
        static int i = 9;
    }

    static class Deep {
        static int d = Sub.w + 1;
    }

    static class Fine {
        static int n = 3;
    }

    static class Checked {
        static final int C;

        static {
            try {
                if (Fine.n > 0) throw new java.io.IOException("io");
                C = 1;
            } catch (java.io.IOException e) {
                throw new java.io.UncheckedIOException("wrapped", e);
            }
        }
    }

    static class Later {
        static int count;
        static final int L = count / (count - count);
    }

    static String describe(Throwable t) {
        StringBuilder sb = new StringBuilder();
        for (Throwable x = t; x != null; x = x.getCause()) {
            sb.append(x.getClass().getName()).append(": ").append(x.getMessage()).append(" | ");
        }
        return sb.toString();
    }

    public static String first(int a) {
        try {
            return "v" + Boom.get();
        } catch (Throwable t) {
            return describe(t);
        }
    }

    public static String again(int a) {
        StringBuilder r = new StringBuilder();
        for (int i = 0; i < 3; i++) {
            try {
                r.append(Boom.v);
            } catch (Throwable t) {
                r.append(describe(t)).append('\n');
            }
        }
        return r.toString();
    }

    public static String errors(int a) {
        StringBuilder r = new StringBuilder();
        for (int i = 0; i < 2; i++) {
            try {
                r.append(Err.O);
            } catch (Throwable t) {
                r.append(describe(t)).append('\n');
            }
        }
        return r.toString();
    }

    public static String subclasses(int a) {
        StringBuilder r = new StringBuilder();
        for (int i = 0; i < 6; i++) {
            try {
                switch (Math.floorMod(a + i, 3)) {
                    case 0: r.append(Sub.w); break;
                    case 1: r.append(new Plain().f); break;
                    default: r.append(Deep.d);
                }
            } catch (Throwable t) {
                r.append(i).append(' ').append(describe(t)).append('\n');
            }
        }
        return r.toString();
    }

    public static String interfaces(int a) {
        StringBuilder r = new StringBuilder();
        for (int i = 0; i < 3; i++) {
            try {
                r.append(a % 2 == 0 ? new Impl().k() : Impl.i);
            } catch (Throwable t) {
                r.append(describe(t)).append('\n');
            }
        }
        return r.toString();
    }

    public static String others(int a) {
        StringBuilder r = new StringBuilder();
        for (int i = 0; i < 2; i++) {
            try {
                switch (Math.floorMod(a, 4)) {
                    case 0: r.append(NoMessage.x); break;
                    case 1: r.append(Checked.C); break;
                    case 2: r.append(Later.L); break;
                    default: r.append(Fine.n);
                }
            } catch (Throwable t) {
                r.append(describe(t)).append('\n');
            }
        }
        return r.toString();
    }

    /** The exception of a failed initialisation is thrown at the instruction: handlers and finally blocks see it. */
    public static String handlers(int a) {
        String r = "";
        try {
            try {
                r += Boom.get();
            } finally {
                r += "finally;";
            }
        } catch (ExceptionInInitializerError e) {
            r += "eiie " + e.getCause().getMessage() + " " + (e.getException() == e.getCause());
        } catch (NoClassDefFoundError e) {
            r += "ncdfe " + e.getMessage();
        }
        try {
            Object o = new Sub();
            r += o;
        } catch (LinkageError e) {
            r += " / " + e.getClass().getSimpleName() + " " + e.getMessage();
        }
        return r + " " + a;
    }

    /** Uncaught: the outcome of the method is the error. */
    public static int uncaught(int a) {
        return a + Boom.v;
    }

    public static String traces(int a) {
        try {
            return "v" + Boom.get();
        } catch (ExceptionInInitializerError e) {
            StackTraceElement top = e.getStackTrace()[0];
            StackTraceElement inner = e.getCause().getStackTrace()[0];
            String second;
            try {
                second = "v" + Boom.v;
            } catch (NoClassDefFoundError n) {
                StackTraceElement[] saved = n.getCause().getStackTrace();
                second = n.getStackTrace()[0].getMethodName() + " " + saved[0].getMethodName() + " " + saved[1].getMethodName() + " " + saved.length
                    + " " + (saved.length == e.getCause().getStackTrace().length);
            }
            return top.getClassName() + "." + top.getMethodName() + " " + inner.getClassName() + "." + inner.getMethodName() + " " + second;
        }
    }
}
