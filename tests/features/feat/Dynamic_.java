package feat;

import java.lang.classfile.ClassFile;
import java.lang.classfile.ClassModel;
import java.lang.classfile.MethodModel;
import java.lang.constant.ClassDesc;
import java.lang.constant.ConstantDescs;
import java.lang.constant.MethodTypeDesc;
import java.lang.invoke.CallSite;
import java.lang.invoke.LambdaMetafactory;
import java.lang.invoke.MethodHandle;
import java.lang.invoke.MethodHandleProxies;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
import java.lang.invoke.StringConcatFactory;
import java.lang.reflect.AccessFlag;
import java.util.function.IntBinaryOperator;
import java.util.function.IntUnaryOperator;

/** Classes that do not exist until the program makes them: bytes written with the JDK's
 *  class-file library and defined by a lookup or a class loader, and the classes the JDK
 *  itself spins when a program calls a bootstrap method directly. */
public class Dynamic_ {
    /** The bytes of a class `name` with `static int f(int x)`: x * k + 1, by a loop for k < 0. */
    static byte[] bytes(String name, int k) {
        return ClassFile.of().build(ClassDesc.of(name), cb -> {
            cb.withFlags(AccessFlag.PUBLIC, AccessFlag.FINAL);
            cb.withField("K", ConstantDescs.CD_int, fb -> fb.withFlags(AccessFlag.PUBLIC, AccessFlag.STATIC));
            cb.withMethodBody(ConstantDescs.CLASS_INIT_NAME, ConstantDescs.MTD_void, ClassFile.ACC_STATIC, c -> {
                c.loadConstant(k).putstatic(ClassDesc.of(name), "K", ConstantDescs.CD_int).return_();
            });
            cb.withMethodBody("f", MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_int), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC, c -> {
                c.iload(0).getstatic(ClassDesc.of(name), "K", ConstantDescs.CD_int).imul().iconst_1().iadd().ireturn();
            });
            cb.withMethodBody("name", MethodTypeDesc.of(ConstantDescs.CD_String), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC, c -> {
                c.loadConstant("made with " + k).areturn();
            });
        });
    }

    /** The class-file library by itself: bytes written and read back. */
    public static String classFile(int k) {
        byte[] b = bytes("feat.Made" + (k & 3), k);
        ClassModel m = ClassFile.of().parse(b);
        StringBuilder sb = new StringBuilder(m.thisClass().asInternalName() + " " + m.majorVersion() + " " + m.flags().flagsMask() + " " + m.fields().size());
        for (MethodModel mm : m.methods()) sb.append(' ').append(mm.methodName().stringValue()).append(mm.methodType().stringValue()).append(mm.code().map(c -> c.elementList().size()).orElse(-1));
        return sb.append(' ').append(b.length).append(' ').append(Integer.toHexString(b[0] << 24 | (b[1] & 255) << 16 | (b[2] & 255) << 8 | b[3] & 255)).toString();
    }

    static int made;

    /** A class defined by a lookup in the package of this class. */
    public static String lookupDefine(int k) throws Throwable {
        // (a name of its own for each definition: the loader keeps the classes it has)
        String name = "feat.Defined" + made++;
        Class<?> c = MethodHandles.lookup().defineClass(bytes(name, k));
        MethodHandle f = MethodHandles.lookup().findStatic(c, "f", MethodType.methodType(int.class, int.class));
        return c.getName().startsWith("feat.Defined") + " " + (int) f.invokeExact(7) + " " + c.getMethod("name").invoke(null) + " " + c.getField("K").getInt(null) + " " + (c.getClassLoader() == Dynamic_.class.getClassLoader())
            + " " + c.getPackageName() + " " + java.lang.reflect.Modifier.toString(c.getModifiers());
    }

    /** A hidden class: no name by which another class could find it. */
    public static String hidden(int k) throws Throwable {
        MethodHandles.Lookup l = MethodHandles.lookup().defineHiddenClass(bytes("feat.Hidden", k), true);
        Class<?> c = l.lookupClass();
        MethodHandle f = l.findStatic(c, "f", MethodType.methodType(int.class, int.class));
        String found;
        try { found = Class.forName(c.getName()).getName(); } catch (ClassNotFoundException e) { found = "not found"; }
        return c.isHidden() + " " + c.getName().startsWith("feat.Hidden/") + " " + (int) f.invokeExact(5) + " " + found + " " + (c.getNestHost() == c) + " " + c.getSimpleName().startsWith("Hidden/");
    }

    static class Loader extends ClassLoader {
        Loader() { super(Dynamic_.class.getClassLoader()); }
        Class<?> define(String name, byte[] b) { return defineClass(name, b, 0, b.length); }
    }

    /** A class loader of the program's: the same bytes twice, in two loaders, are two classes. */
    public static String loaders(int k) throws Throwable {
        byte[] b = bytes("other.pkg.Loaded", k);
        Loader first = new Loader();
        Class<?> c1 = first.define("other.pkg.Loaded", b);
        Loader second = new Loader();
        Class<?> c2 = second.define("other.pkg.Loaded", b);
        c2.getField("K").setInt(null, 1000);
        String byName;
        try { byName = Class.forName("other.pkg.Loaded").getName(); } catch (ClassNotFoundException e) { byName = "not the application's"; }
        return (c1 != c2) + " " + c1.getName() + " " + c1.getMethod("f", int.class).invoke(null, 3) + " " + c2.getMethod("f", int.class).invoke(null, 3) + " " + (c1.getClassLoader() == first)
            + " " + (c2.getClassLoader() == second) + " " + c2.getMethod("name").invoke(null) + " " + c1.getPackage().getName() + " " + (c1.getModule() == first.getUnnamedModule())
            + " " + (Class.forName("other.pkg.Loaded", true, first) == c1) + " " + (second.loadClass("other.pkg.Loaded") == c2) + " " + byName
            + " " + (second.loadClass("java.lang.String") == String.class) + " " + c1.getProtectionDomain().getClassLoader().getClass().getSimpleName();
    }

    /** What a loader refuses: a second class of one name, a file under another name, half a file. */
    public static String refused(int k) throws Throwable {
        byte[] b = bytes("other.pkg.Loaded", k);
        Loader loader = new Loader();
        loader.define("other.pkg.Loaded", b);
        String again;
        try { loader.define("other.pkg.Loaded", b); again = "defined twice"; } catch (LinkageError e) { again = e.getClass().getSimpleName(); }
        String wrong;
        try { new Loader().define("other.pkg.Wrong", b); wrong = "defined"; } catch (NoClassDefFoundError e) { wrong = e.getClass().getSimpleName(); }
        String broken;
        try { new Loader().define("other.pkg.Loaded", java.util.Arrays.copyOf(b, b.length / 2)); broken = "defined"; } catch (ClassFormatError e) { broken = e.getClass().getSimpleName(); }
        return again + " " + wrong + " " + broken;
    }

    static int twice(int x) { return 2 * x; }

    static int plus(int captured, int x) { return captured + x; }

    /** The bootstrap method of lambdas, called as a method. */
    public static String metafactory(int k) throws Throwable {
        MethodHandles.Lookup l = MethodHandles.lookup();
        MethodType intInt = MethodType.methodType(int.class, int.class);
        CallSite plain = LambdaMetafactory.metafactory(l, "applyAsInt", MethodType.methodType(IntUnaryOperator.class), intInt,
            l.findStatic(Dynamic_.class, "twice", intInt), intInt);
        IntUnaryOperator f = (IntUnaryOperator) plain.getTarget().invokeExact();
        CallSite capturing = LambdaMetafactory.metafactory(l, "applyAsInt", MethodType.methodType(IntUnaryOperator.class, int.class), intInt,
            l.findStatic(Dynamic_.class, "plus", MethodType.methodType(int.class, int.class, int.class)), intInt);
        IntUnaryOperator g = (IntUnaryOperator) capturing.getTarget().invokeExact(k);
        return f.applyAsInt(k) + " " + g.applyAsInt(10) + " " + f.getClass().isHidden() + " " + f.getClass().isSynthetic() + " " + (f.getClass() != g.getClass()) + " " + f.andThen(g).applyAsInt(1);
    }

    /** A method handle as an object of an interface. */
    public static String handleProxy(int k) throws Throwable {
        MethodHandle max = MethodHandles.lookup().findStatic(Math.class, "max", MethodType.methodType(int.class, int.class, int.class));
        IntBinaryOperator op = MethodHandleProxies.asInterfaceInstance(IntBinaryOperator.class, max);
        return op.applyAsInt(k, 100) + " " + MethodHandleProxies.isWrapperInstance(op) + " " + (MethodHandleProxies.wrapperInstanceTarget(op) == max) + " " + MethodHandleProxies.wrapperInstanceType(op).getSimpleName();
    }

    /** The bootstrap method of string concatenation, called as a method. */
    public static String concatFactory(int k, String s) throws Throwable {
        CallSite cs = StringConcatFactory.makeConcatWithConstants(MethodHandles.lookup(), "x", MethodType.methodType(String.class, int.class, String.class, double.class), "<\u0001|\u0001|\u0002|\u0001>", "const");
        return (String) cs.getTarget().invokeExact(k, s, k / 8.0);
    }

    static final String DOC = "<library><book id=\"b1\"><title>One &amp; Two</title></book><book id=\"b2\"><title>Three &lt; Four</title></book></library>";

    /** A stylesheet: the JDK compiles it into a class when it is used — a class whose bytes
     *  are made at run time. */
    public static String xslt(int k) throws Exception {
        String sheet = "<xsl:stylesheet version=\"1.0\" xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\">" +
            "<xsl:output method=\"text\"/><xsl:template match=\"/\"><xsl:for-each select=\"//book\"><xsl:value-of select=\"@id\"/>=" +
            "<xsl:value-of select=\"title\"/>;</xsl:for-each></xsl:template></xsl:stylesheet>";
        javax.xml.transform.Transformer t = javax.xml.transform.TransformerFactory.newInstance().newTransformer(new javax.xml.transform.stream.StreamSource(new java.io.StringReader(sheet)));
        java.io.StringWriter w = new java.io.StringWriter();
        t.transform(new javax.xml.transform.stream.StreamSource(new java.io.StringReader(DOC)), new javax.xml.transform.stream.StreamResult(w));
        return w.toString() + k;
    }
}
