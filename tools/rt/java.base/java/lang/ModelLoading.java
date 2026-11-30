package java.lang;

import java.util.HashSet;

/**
 * What a JVM does when a class that a class loader of the program's has defined names another
 * class: it asks that loader ({@code loadClass}) — when an instruction that names the class is
 * first executed (JVMS §5.4.3.1), and for the superclass and the superinterfaces when the class
 * is defined (§5.3.5) —, once for a loader and a name: from then on the loader is the class's
 * initiating loader.  The converter links ahead of time; in the classes of such loaders it
 * writes a call of {@link #resolve} before every instruction that names a class
 * (Transcriber.definedClasses), and the model checks that the loader's answer is the class
 * the converter linked (JVM/Native.lean: {@code ModelLoading.linked}) — if it is another,
 * the run is unsupported.  This class exists only in the model (tools/rt).
 */
public final class ModelLoading {
    private ModelLoading() { }

    // (a class with static state has a moment of initialisation: the machine with threads takes
    // over the natives of an initialised class)
    private static final int MODEL = 1;

    /** The names a class has resolved (the JVM keeps the answer in the class's constant pool). */
    private static final ClassValue<HashSet<String>> RESOLVED = new ClassValue<>() {
        @Override protected HashSet<String> computeValue(Class<?> c) {
            return new HashSet<>();
        }
    };

    /** Is the loader one of the JVM's own (or none)? */
    private static native boolean known(ClassLoader loader);

    /** The class the JVM has recorded for the loader under the name (defined by it, or answered by it before); null: none. */
    private static native Class<?> initiated(ClassLoader loader, String name);

    private static native void record(ClassLoader loader, String name, Class<?> answer);

    /** Unsupported unless {@code answer} is the class the translation of {@code self} has under {@code name}. */
    private static native void linked(Class<?> self, String name, Class<?> answer);

    /** The run is outside the model. */
    private static native void refuse(String why);

    /** The loader's class for the name, as a JVM gets it: from its records, or by asking the loader. */
    public static Class<?> load(ClassLoader loader, String name) throws ClassNotFoundException {
        Class<?> c = initiated(loader, name);
        if (c == null) {
            c = loader.loadClass(name);
            if (c == null) throw new ClassNotFoundException(name);
            record(loader, name, c);
        }
        return c;
    }

    /** Before an instruction of {@code self} that names the class {@code name} (with dots). */
    public static void resolve(Class<?> self, String name) {
        HashSet<String> done = RESOLVED.get(self);
        synchronized (done) {
            if (done.contains(name)) return;
        }
        ClassLoader loader = self.getClassLoader();
        if (!known(loader)) {
            Class<?> answer;
            try {
                answer = load(loader, name);
            } catch (ClassNotFoundException e) {
                NoClassDefFoundError error = new NoClassDefFoundError(name.replace('.', '/'));
                error.initCause(e);
                throw error;
            }
            linked(self, name, answer);
        }
        synchronized (done) {
            done.add(name);
        }
    }

    /**
     * How a JVM names a class loader in its messages (HotSpot: the field {@code nameAndId} of
     * the loader, which {@code ClassLoader}'s constructor computes like this; the boot loader
     * has no object).
     */
    private static String described(ClassLoader loader) {
        if (loader == null) return "'bootstrap'";
        String s = loader.getName() != null ? "'" + loader.getName() + "'" : loader.getClass().getName();
        if (!(loader instanceof jdk.internal.loader.BuiltinClassLoader)) s = s + " @" + Integer.toHexString(System.identityHashCode(loader));
        return s;
    }

    /**
     * A loader is given a second class under a name it has defined one under: the JVM's
     * {@code LinkageError} (HotSpot, SystemDictionary: "attempted duplicate ... definition",
     * with where the class is — Klass::class_in_module_of_loader; the parent is named for a
     * loader that is not one of the JVM's own).  {@code kind}: 0 a class, 1 an interface,
     * 2 an abstract class.  Called by the model's native method that defines classes.
     */
    static void duplicate(ClassLoader loader, String name, int kind) {
        String l = described(loader);
        Class<?> first = loader == null ? null : initiated(loader, name);
        if (first != null && first.getModule().isNamed()) {
            refuse("a second class under a name its loader has defined one under, in a named module (LinkageError)");
        }
        String where = name + " is in unnamed module of loader " + l;
        if (loader != null && !(loader instanceof jdk.internal.loader.BuiltinClassLoader)) {
            where = where + ", parent loader " + described(loader.getParent());
        }
        throw new LinkageError("loader " + l + " attempted duplicate " + (kind == 1 ? "interface" : kind == 2 ? "abstract class" : "class")
            + " definition for " + name + ". (" + where + ")");
    }

    /** After a loader has defined {@code c}: what a JVM asks it for while it defines the class. */
    public static Class<?> defined(Class<?> c) {
        if (c == null || known(c.getClassLoader())) return c;
        try {
            Class<?> s = c.getSuperclass();
            if (s != null) resolve(c, s.getName());
            for (Class<?> i : c.getInterfaces()) resolve(c, i.getName());
        } catch (Throwable e) {
            // (a JVM would not have defined the class)
            refuse("a class loader of the program's that does not find the superclass or a superinterface of a class it defines");
        }
        return c;
    }
}
