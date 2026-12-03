package selftest;

/** For the harness's self-test: an argument reachable from another (the array a holder keeps). */
public class Holder {
    final int[] data;

    public Holder(int[] data) {
        this.data = data;
    }

    /** Writes through the holder and returns the array: the same array, if the holder keeps it. */
    public static int[] spill(int[] a, Holder h) {
        if (h.data.length > 0) h.data[0] = -1;
        return a;
    }
}
