package selftest;

/** For the harness's self-test: a static count (no static initialiser) that a second call sees,
 *  after looking its own class up by name (which initialises it, if it is not yet). */
public class Registry {
    private static int count;

    public static int touch() throws ClassNotFoundException {
        Class.forName("selftest.Registry");
        return ++count;
    }
}
