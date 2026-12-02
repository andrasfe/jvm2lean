package feat;

import java.io.OutputStream;
import java.lang.classfile.ClassFile;
import java.lang.constant.ClassDesc;
import java.lang.constant.ConstantDescs;
import java.lang.constant.MethodTypeDesc;
import java.lang.reflect.AccessFlag;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.Map;
import java.util.jar.Attributes;
import java.util.jar.JarEntry;
import java.util.jar.JarOutputStream;
import java.util.jar.Manifest;

/** Classes that come from somewhere at run time: a jar the program writes, a directory, a map
 *  of bytes — found by a class loader when they are asked for. */
public class Loaders_ {
    /** The bytes of a class `name` with `static int f(int x)`: x + k, and `static String who()`. */
    static byte[] bytes(String name, int k) {
        return ClassFile.of().build(ClassDesc.of(name), cb -> {
            cb.withFlags(AccessFlag.PUBLIC);
            cb.withMethodBody("f", MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC,
                c -> c.iload(0).loadConstant(k).iadd().ireturn());
            cb.withMethodBody("who", MethodTypeDesc.of(ConstantDescs.CD_String), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC,
                c -> c.loadConstant("class " + name + " of " + k).areturn());
        });
    }

    /** A class in a jar the program writes, loaded by a URLClassLoader. */
    public static String jar(int k) throws Exception {
        Path jar = Files.createTempFile("jvm2lean", ".jar");
        try {
            Manifest mf = new Manifest();
            mf.getMainAttributes().put(Attributes.Name.MANIFEST_VERSION, "1.0");
            mf.getMainAttributes().put(Attributes.Name.IMPLEMENTATION_TITLE, "plug " + (k & 7));
            try (OutputStream out = Files.newOutputStream(jar); JarOutputStream jo = new JarOutputStream(out, mf)) {
                jo.putNextEntry(new JarEntry("plug/Gen.class"));
                jo.write(bytes("plug.Gen", k));
                jo.closeEntry();
                jo.putNextEntry(new JarEntry("plug/note.txt"));
                jo.write(("note " + k).getBytes());
                jo.closeEntry();
            }
            try (URLClassLoader loader = new URLClassLoader(new URL[] {jar.toUri().toURL()}, Loaders_.class.getClassLoader())) {
                Class<?> c = loader.loadClass("plug.Gen");
                String missing;
                try { missing = loader.loadClass("plug.Missing").getName(); } catch (ClassNotFoundException e) { missing = "no " + e.getMessage(); }
                String note;
                try (var in = loader.getResourceAsStream("plug/note.txt")) { note = new String(in.readAllBytes()); }
                return c.getMethod("f", int.class).invoke(null, 5) + " " + c.getMethod("who").invoke(null) + " " + (c.getClassLoader() == loader) + " " + (loader.loadClass("plug.Gen") == c)
                    + " " + c.getPackage().getImplementationTitle() + " " + missing + " " + note + " " + (loader.loadClass("java.lang.String") == String.class)
                    + " " + (c.getProtectionDomain().getCodeSource().getLocation() != null) + " " + (loader.findResource("plug/Gen.class") != null);
            }
        } finally {
            Files.delete(jar);
        }
    }

    /** The same from a directory of class files. */
    public static String directory(int k) throws Exception {
        Path dir = Files.createTempDirectory("jvm2lean");
        Path pkg = Files.createDirectories(dir.resolve("plug"));
        Path file = pkg.resolve("Gen.class");
        Files.write(file, bytes("plug.Gen", k));
        try (URLClassLoader loader = new URLClassLoader(new URL[] {dir.toUri().toURL()}, Loaders_.class.getClassLoader())) {
            Class<?> c = loader.loadClass("plug.Gen");
            return c.getMethod("f", int.class).invoke(null, 5) + " " + c.getMethod("who").invoke(null) + " " + (c.getClassLoader() == loader) + " " + c.getPackageName();
        } finally {
            Files.delete(file);
            Files.delete(pkg);
            Files.delete(dir);
        }
    }

    /** A loader that finds classes in a map of bytes when its parent has none. */
    static class Memory extends ClassLoader {
        final Map<String, byte[]> files = new HashMap<>();
        int asked;
        Memory() { super(Loaders_.class.getClassLoader()); }
        @Override protected Class<?> findClass(String name) throws ClassNotFoundException {
            asked++;
            byte[] b = files.get(name);
            if (b == null) throw new ClassNotFoundException(name);
            return defineClass(name, b, 0, b.length);
        }
    }

    public static String memory(int k) throws Exception {
        Memory loader = new Memory();
        loader.files.put("mem.One", bytes("mem.One", k));
        loader.files.put("mem.Two", bytes("mem.Two", k + 1));
        Class<?> one = loader.loadClass("mem.One");
        Class<?> again = Class.forName("mem.One", true, loader);
        Class<?> two = Class.forName("mem.Two", false, loader);
        String missing;
        try { missing = loader.loadClass("mem.Three").getName(); } catch (ClassNotFoundException e) { missing = "no " + e.getMessage(); }
        return one.getMethod("f", int.class).invoke(null, 1) + " " + two.getMethod("f", int.class).invoke(null, 1) + " " + (one == again) + " " + loader.asked + " " + missing
            + " " + two.getMethod("who").invoke(null) + " " + (one.getClassLoader() == loader) + " " + (loader.loadClass("feat.Loaders_") == Loaders_.class);
    }

    /** Two classes of one loader, one of which calls the other: the second is found when the
     *  first needs it.  (Both depend on `k`: the classes a loader defines in a run are learned
     *  together, and a first class that is the same in two runs with different second classes
     *  is the first class of one of them only.) */
    public static String together(int k) throws Exception {
        Memory loader = new Memory();
        ClassDesc b = ClassDesc.of("mem.B");
        loader.files.put("mem.B", bytes("mem.B", k));
        loader.files.put("mem.A", ClassFile.of().build(ClassDesc.of("mem.A"), cb -> {
            cb.withFlags(AccessFlag.PUBLIC);
            cb.withMethodBody("g", MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC,
                c -> c.iload(0).invokestatic(b, "f", MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int)).loadConstant(2 + (k & 1023)).imul().ireturn());
        }));
        Class<?> a = loader.loadClass("mem.A");
        int before = loader.asked;
        Object r = a.getMethod("g", int.class).invoke(null, 10);
        return r + " " + before + " " + loader.asked + " " + (loader.loadClass("mem.B").getClassLoader() == loader);
    }

    /** A class asked of a loader: one that is there but not for the loader, one that is not
     *  there, a name that is none.  (The boot loader's "no" is the JVM's own, with the name
     *  as the JVM has it.) */
    public static String unseen(int k) throws Exception {
        // (a name the program puts together: the class is none of the program's)
        String provider = "javax.sql.rowset.spi." + "Sync" + "Provider";
        String[][] asked = {
            {"javax.sql.rowset.spi.SyncFactory", "boot"}, {"javax/sql/rowset/spi/SyncFactory", "own"},
            {"no.such.Thing", "boot"}, {"no.such.Thing", "own"},
            {"[Ljavax.sql.rowset.spi.SyncFactory;", "boot"}, {"[Lno.such.Thing;", "own"},
            {provider, "boot"}, {"java.lang.String", "platform"}};
        String[] a = asked[k & 7];
        try {
            Class<?> c = a[1].equals("own") ? Class.forName(a[0])
                : Class.forName(a[0], false, a[1].equals("boot") ? null : ClassLoader.getPlatformClassLoader());
            return a[1] + " found " + c.getName();
        } catch (ClassNotFoundException e) {
            return a[1] + " none: " + e.getMessage();
        }
    }

    /** Bits of a field's flags that the class-file format keeps for later are no modifiers of
     *  the field: a JVM ignores them. */
    public static String reserved(int k) throws Exception {
        Memory loader = new Memory();
        String second = "y" + (k & 1023);
        loader.files.put("mem.F", ClassFile.of().build(ClassDesc.of("mem.F"), cb -> {
            cb.withFlags(AccessFlag.PUBLIC);
            cb.withField("x", ConstantDescs.CD_int,
                ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC | 0x0020 | 0x0100 | 0x0200 | 0x0400 | 0x0800 | 0x2000 | 0x8000);
            cb.withField(second, ConstantDescs.CD_int, ClassFile.ACC_PUBLIC | 0x0020);
        }));
        Class<?> c = loader.loadClass("mem.F");
        java.lang.reflect.Field x = c.getField("x"), y = c.getField(second);
        return Integer.toHexString(x.getModifiers()) + " " + java.lang.reflect.Modifier.toString(y.getModifiers()) + " "
            + x.isSynthetic() + " " + x.isEnumConstant() + " " + x.getInt(null);
    }

    /** Two classes of one loader, one of which names the other: what the first makes is an
     *  object of the class that the loader has for the name. */
    public static String shared(int k) throws Exception {
        Memory loader = new Memory();
        ClassDesc p = ClassDesc.of("mem.P"), q = ClassDesc.of("mem.Q");
        MethodTypeDesc noArgs = MethodTypeDesc.of(ConstantDescs.CD_void);
        loader.files.put("mem.Q", ClassFile.of().build(q, cb -> {
            cb.withFlags(AccessFlag.PUBLIC);
            cb.withMethodBody("<init>", noArgs, ClassFile.ACC_PUBLIC,
                c -> c.aload(0).invokespecial(ConstantDescs.CD_Object, "<init>", noArgs).return_());
            cb.withMethodBody("toString", MethodTypeDesc.of(ConstantDescs.CD_String), ClassFile.ACC_PUBLIC,
                c -> c.loadConstant("Q" + (k & 1023)).areturn());
        }));
        loader.files.put("mem.P", ClassFile.of().build(p, cb -> {
            cb.withFlags(AccessFlag.PUBLIC);
            cb.withMethodBody("make", MethodTypeDesc.of(ConstantDescs.CD_Object), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC,
                c -> c.new_(q).dup().invokespecial(q, "<init>", noArgs).areturn());
            cb.withMethodBody("other", MethodTypeDesc.of(ConstantDescs.CD_Class), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC,
                c -> c.loadConstant(q).areturn());
            cb.withMethodBody("tag", MethodTypeDesc.of(ConstantDescs.CD_int), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC,
                c -> c.loadConstant(k & 1023).ireturn());
        }));
        Class<?> first = loader.loadClass("mem.P");
        Object made = first.getMethod("make").invoke(null);
        Class<?> named = (Class<?>) first.getMethod("other").invoke(null);
        Class<?> second = loader.loadClass("mem.Q");
        return made + " " + first.getMethod("tag").invoke(null) + " " + (made.getClass() == second) + " " + (named == second)
            + " " + (second.getClassLoader() == loader) + " " + (made.getClass().getClassLoader() == loader) + " " + second.isInstance(made)
            + " " + loader.asked;
    }
}
