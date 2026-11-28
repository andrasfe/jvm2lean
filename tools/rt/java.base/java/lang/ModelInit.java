package java.lang;

/**
 * What the JVM does when the initialisation of a class fails (JVMS 5.5, steps 7, 10 and 11), as
 * HotSpot does it ({@code InstanceKlass::initialize_impl}, {@code add_initialization_error},
 * {@code java_lang_Throwable::create_initialization_error}).  This class is part of every
 * translated program; it is compiled into the package {@code java.lang} of the JDK the program
 * is translated with (scripts/build_tools.sh) and exists only in the model, which calls its
 * methods from the step that initialises a class (JVM/Exec.lean, {@code initStep}).  Its frames
 * are not part of stack traces (JVM/Threads.lean).
 *
 * <p>The specification says which exception the failed initialisation throws and that later
 * attempts throw {@code NoClassDefFoundError}.  HotSpot also keeps, for each class whose
 * initialisation failed, an {@code ExceptionInInitializerError} that describes the original
 * exception and has its stack trace, and makes it the cause of those later errors; the
 * differential tests compare all of it.
 */
final class ModelInit {
    private ModelInit() { }

    /** The field {@code detailMessage} of e (HotSpot reads the field; {@code getMessage()} can be overridden). */
    private static native String message(Throwable e);

    /** Sets the field {@code stackTrace} of saved to trace and its field {@code backtrace} to null. */
    private static native void setTrace(Throwable saved, StackTraceElement[] trace);

    /**
     * The JVM's record that the initialisation of c has failed (from now on c is erroneous),
     * with the error it keeps for later attempts, or null if it could not make one.
     */
    private static native void record(Class<?> c, Throwable saved);

    /** That error, or null. */
    private static native Throwable recorded(Class<?> c);

    /** {@code java_lang_Throwable::create_initialization_error}. */
    private static Throwable saved(Throwable e) {
        String message = message(e);
        StringBuilder text = new StringBuilder("Exception ").append(e.getClass().getName());
        if (message != null) text.append(": ").append(message);
        text.append(" [in thread \"").append(Thread.currentThread().getName()).append("\"]");
        ExceptionInInitializerError saved;
        try {
            saved = new ExceptionInInitializerError(text.toString());
        } catch (Throwable other) {
            // the exception could not be made: HotSpot records none
            return null;
        }
        try {
            setTrace(saved, e.getStackTrace());
        } catch (Throwable ignored) {
            // HotSpot: logged; the error keeps the stack trace it was made with
        }
        return saved;
    }

    /** The static initialiser of c threw e (steps 10 and 11): this always throws. */
    static void failed(Class<?> c, Throwable e) throws Throwable {
        record(c, saved(e));
        if (e instanceof Error) throw e;
        throw new ExceptionInInitializerError(e);
    }

    /** The initialisation of a superclass or superinterface of c threw e (step 7): this always throws. */
    static void superFailed(Class<?> c, Throwable e) throws Throwable {
        record(c, saved(e));
        throw e;
    }

    /** An attempt to initialise c, whose initialisation has failed before (step 5): this always throws. */
    static void erroneous(Class<?> c) {
        Throwable cause = recorded(c);
        NoClassDefFoundError error = new NoClassDefFoundError("Could not initialize class " + c.getName());
        if (cause != null) error.initCause(cause);
        throw error;
    }
}
