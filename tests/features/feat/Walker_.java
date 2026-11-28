package feat;

import java.lang.StackWalker.Option;
import java.lang.StackWalker.StackFrame;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

/** java.lang.StackWalker: the frames of the current thread. */
public class Walker_ {
    static String show(StackFrame f) {
        return f.getClassName().replace("feat.", "") + "." + f.getMethodName() + ":" + f.getLineNumber();
    }

    static String top(int n, StackWalker w) {
        return w.walk(s -> s.limit(n).map(Walker_::show).collect(Collectors.joining(" ")));
    }

    static String deeper(int depth, int n, StackWalker w) {
        return depth <= 0 ? top(n, w) : deeper(depth - 1, n, w);
    }

    public static String frames(int depth, int n) {
        return deeper(Math.floorMod(depth, 12), 1 + Math.floorMod(n, 4), StackWalker.getInstance());
    }

    public static String manyFrames(int depth) {
        // more frames than one batch of the walker holds
        int d = 20 + Math.floorMod(depth, 30);
        String all = deeper(d, d + 2, StackWalker.getInstance());
        return all.split(" ").length + " " + all.substring(0, 40) + " " + all.contains("Walker_.manyFrames");
    }

    static Class<?> callerOf() {
        return StackWalker.getInstance(Option.RETAIN_CLASS_REFERENCE).getCallerClass();
    }

    static class Other {
        static String ask() { return callerOf().getSimpleName(); }
    }

    public static String callerClass(int a) {
        return callerOf().getSimpleName() + " " + Other.ask();
    }

    public static String details(int a) {
        StackWalker w = StackWalker.getInstance(Set.of(Option.RETAIN_CLASS_REFERENCE));
        return w.walk(s -> {
            StackFrame f = s.findFirst().get();
            return f.getDeclaringClass().getSimpleName() + " " + f.getMethodName() + " " + f.getMethodType() + " " + f.getDescriptor() + " "
                + f.isNativeMethod() + " " + f.getFileName() + " " + (f.getLineNumber() > 0) + " " + f.toStackTraceElement().getMethodName();
        });
    }

    public static String skipping(int skip) {
        int k = Math.floorMod(skip, 4);
        return deeper(5, 3, StackWalker.getInstance()) + " | "
            + StackWalker.getInstance().walk(s -> s.skip(k).findFirst().map(Walker_::show).orElse("none"));
    }

    public static String throughLambda(int a) {
        java.util.function.Supplier<String> s = () -> top(3, StackWalker.getInstance());
        Runnable[] r = new Runnable[1];
        String[] out = new String[1];
        r[0] = () -> out[0] = s.get();
        r[0].run();
        return out[0].replaceAll("\\$\\d+", "\\$N").replaceAll("lambda\\$throughLambda\\$N", "lambda");
    }

    public static String refused(int a) {
        try {
            return StackWalker.getInstance().walk(s -> s.findFirst().get().getDeclaringClass().getName());
        } catch (UnsupportedOperationException e) {
            return "no class reference: " + e.getMessage();
        }
    }

    public static String forEach(int a) {
        List<String> names = new java.util.ArrayList<>();
        int[] count = new int[1];
        StackWalker.getInstance().forEach(f -> {
            if (count[0]++ < 2) names.add(f.getMethodName());
        });
        return names + " " + (count[0] >= 2);
    }
}
