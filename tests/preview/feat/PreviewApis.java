package feat;

import java.util.List;
import java.util.concurrent.StructuredTaskScope;
import java.util.function.Supplier;

/** Preview APIs of Java 25: structured concurrency (JEP 505), stable values (JEP 502). */
public class PreviewApis {
    /** Two subtasks in a scope; the scope waits for both. */
    public static String scope(int a) throws Exception {
        try (var scope = StructuredTaskScope.open()) {
            StructuredTaskScope.Subtask<Integer> x = scope.fork(() -> a * 2);
            StructuredTaskScope.Subtask<String> y = scope.fork(() -> "s" + a);
            scope.join();
            return x.get() + " " + y.get() + " " + x.state() + " " + y.state();
        }
    }

    /** A subtask that fails: join throws, with the failure as the cause. */
    public static String scopeFails(int a) throws Exception {
        try (var scope = StructuredTaskScope.open()) {
            scope.fork(() -> a);
            scope.fork(() -> { throw new IllegalStateException("no " + a); });
            try {
                scope.join();
                return "joined";
            } catch (StructuredTaskScope.FailedException e) {
                return e.getCause().getClass().getSimpleName() + ": " + e.getCause().getMessage();
            }
        }
    }

    /** The first result wins. */
    public static String anySuccess(int a) throws Exception {
        try (var scope = StructuredTaskScope.open(StructuredTaskScope.Joiner.<Integer>anySuccessfulResultOrThrow())) {
            scope.fork(() -> a + 1);
            Integer r = scope.join();
            return "got " + r;
        }
    }

    /** A stable value is set once; suppliers and lists compute their content on demand, once. */
    public static String stable(int a) {
        StableValue<String> v = StableValue.of();
        boolean before = v.isSet();
        String first = v.orElseSet(() -> "first" + a);
        String second = v.orElseSet(() -> "second" + a);
        boolean again = v.trySet("third");
        int[] calls = new int[1];
        Supplier<Integer> s = StableValue.supplier(() -> { calls[0]++; return a * a; });
        int sum = s.get() + s.get();
        List<String> names = StableValue.list(3, i -> "n" + (i + a));
        return before + " " + first + " " + second + " " + again + " " + v.isSet() + " " + sum + " " + calls[0] + " " + names;
    }
}
