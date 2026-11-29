package java.lang.invoke;

import java.util.HashMap;

/**
 * What an {@code ldc} of a method type, a method handle or a dynamic constant gives.  A JVM
 * resolves such a constant when it is first used, by calls of the JDK's own code (JVMS
 * §5.4.3.5, §5.4.3.6: {@code MethodHandleNatives.linkMethodHandleConstant},
 * {@code linkDynamicConstant}), and keeps the result for the class.  The converter writes the
 * {@code ldc} out as a call of this class — in the classes a program makes at run time
 * (Transcriber.definedClasses), where such constants are how a hidden class reads the data it
 * was defined with.  This class exists only in the model (tools/rt, scripts/build_tools.sh).
 */
public final class ModelConstants {
    private ModelConstants() { }

    /** A resolution that failed: every later use of the constant fails in the same way. */
    private static final class Failed {
        final Throwable why;
        Failed(Throwable why) { this.why = why; }
    }

    private static final Object NULL = new Object();

    /** The dynamic constants of a class that have been resolved, by the number the converter gave each. */
    private static final ClassValue<HashMap<Integer, Object>> RESOLVED = new ClassValue<>() {
        @Override protected HashMap<Integer, Object> computeValue(Class<?> c) {
            return new HashMap<>();
        }
    };

    /** The method type with this descriptor, as class {@code c} names it. */
    public static MethodType methodType(Class<?> c, String descriptor) {
        return MethodType.fromMethodDescriptorString(descriptor, c.getClassLoader());
    }

    /** The method handle that class {@code c} names by kind, class, name and type (a method type, or the type of a field). */
    public static MethodHandle methodHandle(Class<?> c, int kind, Class<?> owner, String name, Object type) {
        return MethodHandleNatives.linkMethodHandleConstant(c, kind, owner, name, type);
    }

    /** A dynamic constant of class {@code c}: the result of its bootstrap method, called once. */
    public static Object dynamic(Class<?> c, int index, MethodHandle bootstrap, String name, Class<?> type, Object[] args) throws Throwable {
        HashMap<Integer, Object> done = RESOLVED.get(c);
        Object v;
        synchronized (done) {
            v = done.get(index);
            if (v == null) {
                try {
                    v = MethodHandleNatives.linkDynamicConstant(c, bootstrap, name, type, args);
                    if (v == null) v = NULL;
                } catch (Throwable e) {
                    v = new Failed(e);
                }
                done.put(index, v);
            }
        }
        if (v instanceof Failed f) throw f.why;
        return v == NULL ? null : v;
    }
}
