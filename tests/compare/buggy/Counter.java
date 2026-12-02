package compare;

/** A counter with a difference callers can see: increments above 1000 are cut to 1000. */
public final class Counter {
    private long total;

    public Counter() { }

    public Counter(int start) { total = start; }

    public static Counter of(int start) { return new Counter(start); }

    public void add(int k) { total = (int) (total + Math.min(k, 1000)); }

    public int get() { return (int) total; }

    public boolean isZero() { return total == 0; }

    public String describe() { return "count=" + get(); }

    public int half() {
        int t = get();
        if ((t & 1) != 0) throw new IllegalStateException("odd: " + t);
        return t / 2;
    }
}
