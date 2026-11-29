package feat.far;

/** A class of another package with protected members (for feat.Access_; the file is with the
 *  other tests, the package is not). */
public class AccessFar {
    protected static int counter = 7;

    protected static String shout(String s) {
        return s.toUpperCase();
    }

    protected String whisper(String s) {
        return s.toLowerCase();
    }
}
