package feat;

/** Ending the JVM: System.exit, Runtime.halt, shutdown hooks.  (Compared in JVMs of their own: scripts/direct.sh.) */
public class Exit_ {
    public static String status(int a) {
        System.out.print("before " + a);
        if (a > 0) System.exit(a);
        return "returned";
    }

    public static String halt(int a) {
        System.err.println("halting " + a);
        System.out.println("out");
        Runtime.getRuntime().halt(a);
        return "unreachable";
    }

    /** No finally block, no handler runs after exit. */
    public static String notCaught(int a) {
        try {
            try {
                System.exit(a);
            } finally {
                System.out.println("finally");
            }
        } catch (Throwable t) {
            return "caught";
        }
        return "after";
    }

    public static String hooks(int a) {
        Runtime.getRuntime().addShutdownHook(new Thread(() -> System.out.println("hook " + a)));
        System.out.println("exiting");
        System.exit(a);
        return "unreachable";
    }

    public static String inInitialiser(int a) {
        return "v" + Leaves.V + a;
    }

    static class Leaves {
        static final int V = leave();

        static int leave() {
            System.out.println("in <clinit>");
            Runtime.getRuntime().exit(7);
            return 1;
        }
    }

    public static String nested(int a) {
        return "r" + helper(a) + status(a);
    }

    private static int helper(int a) {
        if (a % 2 == 1) Runtime.getRuntime().halt(40 + a);
        return a;
    }
}
