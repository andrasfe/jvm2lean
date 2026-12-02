package selftest;

/** For the harness's self-test: state only a second call sees — a count in a static field (the
 *  class has no static initialiser), and one in an object. */
public class Tally {
    private static int count;
    private int own;

    public static int next() {
        return ++count;
    }

    public int bump() {
        return ++own;
    }
}
