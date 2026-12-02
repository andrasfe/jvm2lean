package compare;

/** A counter that keeps its total. */
public final class Counter {
    private int total;

    public Counter() { }

    public Counter(int start) { total = start; }

    public static Counter of(int start) { return new Counter(start); }

    public void add(int k) { total += k; }

    public int get() { return total; }

    public boolean isZero() { return total == 0; }

    public String describe() { return "count=" + total; }

    /** Halving: an exception for an odd total. */
    public int half() {
        if ((total & 1) != 0) throw new IllegalStateException("odd: " + total);
        return total / 2;
    }
}
