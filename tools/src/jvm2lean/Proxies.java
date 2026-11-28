package jvm2lean;

import java.lang.reflect.Modifier;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import jvm2lean.Classes.ClassInfo;

/**
 * The classes of {@code java.lang.reflect.Proxy}, generated when the program is translated.
 *
 * <p>A proxy class does not exist until the program asks for one: the JDK then writes a class
 * file ({@code java.lang.reflect.ProxyGenerator.generateProxyClass}) and has the JVM define it
 * ({@code ClassLoader.defineClass1}).  The model cannot turn bytes into a class at run time.
 * So the classes are made here, by the same generator of the same JDK, for the lists of
 * interfaces the program is found to ask for, and translated like every other class.
 *
 * <p>In the model, {@code generateProxyClass} returns the class file made here, with the name
 * the JDK's code chose at run time in place of the name used here (see Boot.PATCHES), and
 * {@code defineClass1} accepts bytes only if they are, byte for byte, such a class file; any
 * other class defined at run time is reported as unsupported.  The generator itself is not
 * run in the model because the class file it writes depends on the order in which the JVM
 * lists the methods of the interfaces ({@code Class.getMethods}), which is not specified: the
 * file made here is the one for the order by name and descriptor (to that end the list each
 * interface caches is sorted before the generator reads it), one of the files the JVM's own
 * run may produce.  Which of them it is cannot be observed through the class: its methods do
 * the same in any order.
 */
final class Proxies {
    private final Classes classes;
    private ClassLoader subjectLoader;
    /** Interface names (internal, joined by ",") -> the class generated for them (null: none can be). */
    private final Map<String, ClassInfo> made = new LinkedHashMap<>();
    private final List<ClassInfo> fresh = new ArrayList<>();
    /** What could not be done, for the report. */
    final List<String> notes = new ArrayList<>();
    private java.lang.reflect.Method generator;
    private boolean unavailable;

    Proxies(Classes classes) {
        this.classes = classes;
    }

    /** Loads the classes of the subject and of its libraries, without initialising them. */
    private final class SubjectLoader extends ClassLoader {
        SubjectLoader() {
            super(ClassLoader.getPlatformClassLoader());
        }

        @Override
        protected Class<?> findClass(String name) throws ClassNotFoundException {
            byte[] b = classes.libraryBytes(name.replace('.', '/'));
            if (b == null) throw new ClassNotFoundException(name);
            return defineClass(name, b, 0, b.length);
        }
    }

    private void note(String what) {
        notes.add(what);
        System.err.println("jvm2lean: " + what);
    }

    /** The classes generated since the last call. */
    List<ClassInfo> takeFresh() {
        List<ClassInfo> out = new ArrayList<>(fresh);
        fresh.clear();
        return out;
    }

    /**
     * The proxy class for these interfaces (internal names, in order), generated on the first
     * call; null if the JDK's generator refuses them or cannot be reached.
     */
    ClassInfo proxyFor(List<String> interfaces) {
        String key = String.join(",", interfaces);
        if (made.containsKey(key)) return made.get(key);
        ClassInfo c = null;
        try {
            c = generate(interfaces);
        } catch (ReflectiveOperationException | LinkageError | RuntimeException e) {
            Throwable cause = e instanceof java.lang.reflect.InvocationTargetException ite ? ite.getCause() : e;
            if (cause instanceof java.lang.reflect.InaccessibleObjectException) {
                if (!unavailable) {
                    note("proxy classes cannot be generated: start the converter with --add-opens "
                        + "java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED");
                }
                unavailable = true;
            } else {
                note("no proxy class for [" + key + "]: " + cause);
            }
        }
        made.put(key, c);
        if (c != null) fresh.add(c);
        return c;
    }

    private ClassInfo generate(List<String> interfaces) throws ReflectiveOperationException {
        if (unavailable) return null;
        if (subjectLoader == null) subjectLoader = new SubjectLoader();
        List<Class<?>> ifs = new ArrayList<>();
        // what Proxy.ProxyBuilder.proxyClassContext decides: a proxy class with a non-public
        // interface is package-private and in that interface's package; otherwise it is public
        // and in a package of the loader's module for proxy classes (jdk.proxy<n>), exported
        // unless an interface is in a package its module does not export
        boolean nonExported = false;
        String ownPackage = null;
        for (String n : interfaces) {
            Class<?> i = Class.forName(n.replace('/', '.'), false, subjectLoader);
            if (!i.isInterface() || i.isHidden() || i.isSealed() || ifs.contains(i)) return null;   // Proxy refuses these itself
            ifs.add(i);
            sortMethods(i);
            if (!Modifier.isPublic(i.getModifiers())) {
                if (ownPackage != null && !ownPackage.equals(i.getPackageName())) return null;
                ownPackage = i.getPackageName();
            } else if (!i.getModule().isExported(i.getPackageName())) {
                nonExported = true;
            }
        }
        int flags = ownPackage != null ? Modifier.FINAL : Modifier.PUBLIC | Modifier.FINAL;
        String pkg = ownPackage != null ? ownPackage : nonExported ? "com.sun.proxy.jdk.proxy1" : "jdk.proxy1";
        String name = (pkg.isEmpty() ? "" : pkg + ".") + "$Proxy" + made.size();
        if (generator == null) {
            Class<?> pg = Class.forName("java.lang.reflect.ProxyGenerator");
            generator = pg.getDeclaredMethod("generateProxyClass", ClassLoader.class, String.class, List.class, int.class);
            generator.setAccessible(true);
        }
        byte[] bytes = (byte[]) generator.invoke(null, subjectLoader, name, ifs, flags);
        ClassInfo c = classes.addRuntime(bytes);
        c.definePieces = pieces(bytes, name.replace('.', '/'));
        c.proxyInterfaces = List.copyOf(interfaces);
        c.proxyFlags = flags;
        return c;
    }

    /** The cached lists, kept reachable so that they stay the ones Class.getMethods copies. */
    private final List<Object> pinned = new ArrayList<>();

    /**
     * Put the list of public methods an interface caches (what {@code Class.getMethods} copies)
     * into the order by name and descriptor, so that the class file generated does not depend
     * on the order in which this JVM happens to list them.
     */
    private void sortMethods(Class<?> i) throws ReflectiveOperationException {
        java.lang.reflect.Field rdf = Class.class.getDeclaredField("reflectionData");
        rdf.setAccessible(true);
        for (int attempt = 0; attempt < 10; attempt++) {
            i.getMethods();
            Object ref = rdf.get(i);
            Object rd = ref == null ? null : ((java.lang.ref.SoftReference<?>) ref).get();
            if (rd == null) continue;
            java.lang.reflect.Field pm = rd.getClass().getDeclaredField("publicMethods");
            pm.setAccessible(true);
            java.lang.reflect.Method[] ms = (java.lang.reflect.Method[]) pm.get(rd);
            if (ms == null) continue;
            java.util.Arrays.sort(ms, java.util.Comparator.comparing(Proxies::sortKey));
            pinned.add(rd);
            return;
        }
        throw new IllegalStateException("the methods of " + i.getName() + " cannot be put in order");
    }

    private static String sortKey(java.lang.reflect.Method m) {
        StringBuilder sb = new StringBuilder(m.getName()).append(":(");
        for (Class<?> p : m.getParameterTypes()) sb.append(p.descriptorString());
        return sb.append(')').append(m.getReturnType().descriptorString()).append(' ').append(m.getDeclaringClass().getName()).toString();
    }

    /**
     * The class file cut at the constant-pool entries (CONSTANT_Utf8) that hold exactly the
     * class's internal name: the bytes before the first, between two, after the last.  If the
     * name occurs anywhere else in the constant pool, the whole file is the only piece (the
     * class can then be defined under this name only).
     */
    static List<byte[]> pieces(byte[] b, String internalName) {
        byte[] name = internalName.getBytes(java.nio.charset.StandardCharsets.UTF_8);
        List<int[]> cuts = new ArrayList<>();
        int count = ((b[8] & 0xFF) << 8) | (b[9] & 0xFF);
        int p = 10;
        boolean elsewhere = false;
        for (int i = 1; i < count; i++) {
            int tag = b[p] & 0xFF;
            switch (tag) {
                case 1 -> {
                    int len = ((b[p + 1] & 0xFF) << 8) | (b[p + 2] & 0xFF);
                    if (len == name.length && java.util.Arrays.equals(b, p + 3, p + 3 + len, name, 0, len)) {
                        cuts.add(new int[] {p, p + 3 + len});
                    } else if (indexOf(b, p + 3, p + 3 + len, name) >= 0) {
                        elsewhere = true;
                    }
                    p += 3 + len;
                }
                case 3, 4, 9, 10, 11, 12, 17, 18 -> p += 5;
                case 5, 6 -> {
                    p += 9;
                    i++;
                }
                case 7, 8, 16, 19, 20 -> p += 3;
                case 15 -> p += 4;
                default -> throw new IllegalStateException("constant pool tag " + tag);
            }
        }
        List<byte[]> out = new ArrayList<>();
        if (elsewhere || cuts.isEmpty()) {
            out.add(b);
            return out;
        }
        int from = 0;
        for (int[] c : cuts) {
            out.add(java.util.Arrays.copyOfRange(b, from, c[0]));
            from = c[1];
        }
        out.add(java.util.Arrays.copyOfRange(b, from, b.length));
        return out;
    }

    private static int indexOf(byte[] b, int from, int to, byte[] what) {
        outer:
        for (int i = from; i + what.length <= to; i++) {
            for (int j = 0; j < what.length; j++) if (b[i + j] != what[j]) continue outer;
            return i;
        }
        return -1;
    }
}
