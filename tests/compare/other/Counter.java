package compare;

import java.util.ArrayList;
import java.util.List;

/** The same counter with another private representation: the start and the list of increments. */
public final class Counter {
    private final int start;
    private final List<Integer> steps = new ArrayList<>();

    public Counter() { this(0); }

    public Counter(int start) { this.start = start; }

    public static Counter of(int start) { return new Counter(start); }

    public void add(int k) { steps.add(k); }

    public int get() {
        int t = start;
        for (int k : steps) t += k;
        return t;
    }

    public boolean isZero() { return get() == 0; }

    public String describe() { return "count=" + get(); }

    public int half() {
        int t = get();
        if ((t & 1) != 0) throw new IllegalStateException("odd: " + t);
        return t / 2;
    }
}
