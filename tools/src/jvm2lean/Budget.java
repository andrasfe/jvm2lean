package jvm2lean;

/**
 * Deterministic execution budget for the pre-flight run of the differential tester.
 * Instrumented copies of the subject classes call {@link #tick()} at every method entry
 * and before every backward branch, so a run is cut off after a fixed amount of work
 * instead of after a wall-clock timeout.
 */
public final class Budget {
    private Budget() {}

    /** Thrown when the budget is used up. An Error, so that subject code does not catch it. */
    public static final class Exceeded extends Error {
        private static final long serialVersionUID = 1L;

        public Exceeded() {
            super("budget exceeded", null, false, false);
        }
    }

    private static long remaining;

    public static void reset(long ticks) {
        remaining = ticks;
    }

    public static void tick() {
        if (--remaining < 0) throw new Exceeded();
    }
}
