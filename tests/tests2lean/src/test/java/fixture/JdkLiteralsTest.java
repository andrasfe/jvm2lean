package fixture;

import java.util.Objects;

/**
 * Assertions of the forms {@code scripts/tests2lean.py} reads, on methods of the JDK, for the
 * forms the subject's own test suite has no instance of ({@code assertSame},
 * {@code assertNotNull}).  {@code scripts/tests2lean_selftest.sh} runs this class on the real
 * JVM — every assertion must hold there — and then translates it into Lean theorems
 * ({@code Specs/Fixture}) that the kernel checks.
 */
public final class JdkLiteralsTest {
    private JdkLiteralsTest() { }

    static void assertSame(Object expected, Object actual) {
        if (expected != actual) throw new AssertionError("not the same object: " + expected + " / " + actual);
    }

    static void assertEquals(Object expected, Object actual) {
        if (!Objects.equals(expected, actual)) throw new AssertionError("not equal: " + expected + " / " + actual);
    }

    static void assertNull(Object actual) {
        if (actual != null) throw new AssertionError("not null: " + actual);
    }

    static void assertNotNull(Object actual) {
        if (actual == null) throw new AssertionError("null");
    }

    public static void main(String[] args) {
        // String.valueOf(boolean) returns the literal "true" or "false": the interned object
        assertSame("true", java.lang.String.valueOf(true));
        assertSame("false", java.lang.String.valueOf(false));
        assertSame("true", java.lang.Boolean.toString(true));
        // a character's text is a new string: equal to the literal, not null
        assertEquals("x", java.lang.String.valueOf('x'));
        assertNotNull(java.lang.String.valueOf('y'));
        // Objects.toString(null, default) is the default: here null
        assertNull(java.util.Objects.toString(null, null));
        assertSame("none", java.util.Objects.toString(null, "none"));
        System.out.println("all assertions hold");
    }
}
