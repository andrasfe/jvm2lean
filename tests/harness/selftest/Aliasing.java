package selftest;

/** For the harness's self-test (scripts/harness_selftest.sh): an outcome that depends on two
 *  arguments being one object. */
public class Aliasing {
    /** Copies {@code a} into {@code b}, one place further on: when they are one array, the copy
     *  overlaps itself, and System.arraycopy copies as if through a temporary array. */
    public static int[] shiftInto(int[] a, int[] b) {
        System.arraycopy(a, 0, b, 1, Math.min(a.length, b.length - 1));
        return b;
    }
}
