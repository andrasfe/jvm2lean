package jvm2lean;

import java.lang.classfile.ClassBuilder;
import java.lang.classfile.ClassFile;
import java.lang.classfile.CodeBuilder;
import java.lang.classfile.CodeModel;
import java.lang.classfile.Label;
import java.lang.classfile.MethodModel;
import java.lang.constant.ClassDesc;
import java.lang.constant.ConstantDescs;
import java.lang.constant.MethodTypeDesc;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Optional;
import java.util.function.Consumer;

/**
 * The JVM's start-up, as bytecode the model executes; and the few JDK methods whose body the
 * model replaces.
 *
 * <p>TRUSTED like the transcriber.  A Java program never starts in an empty JVM: before
 * {@code main}, the JVM creates the main thread and its thread groups and calls
 * {@code System.initPhase1}, which sets up the system properties and the standard streams.
 * The class {@code jvm2lean/Boot} generated here has a static method {@code boot()} that
 * performs those steps in the order of HotSpot's {@code Threads::initialize_java_lang_classes}
 * (src/hotspot/share/runtime/threads.cpp), by running the JDK's own bytecode.  Every test
 * case of the differential tester starts in the state {@code boot()} leaves.
 *
 * <p>Not replayed: the module system (phase 2) and the creation of the system class loader
 * (phase 3).  Static fields those phases set stay unsupported to read (see
 * {@code Transcriber.fieldRef}); what the model sets in their place is listed in {@code boot}.
 *
 * <p>The replaced method bodies ({@link #PATCHES}) each say why the JDK's own body cannot
 * be used and why the replacement does the same.
 */
public final class Boot {
    public static final String CLASS = "jvm2lean/Boot";
    public static final String METHOD = "boot";
    public static final String KEY = CLASS + "." + METHOD + ":()V";

    private static final ClassDesc SELF = ClassDesc.ofInternalName(CLASS);
    private static final ClassDesc CD_Thread = ClassDesc.of("java.lang.Thread");
    private static final ClassDesc CD_ThreadGroup = ClassDesc.of("java.lang.ThreadGroup");
    private static final ClassDesc CD_Holder = ClassDesc.ofInternalName("java/lang/Thread$FieldHolder");
    private static final ClassDesc CD_System = ClassDesc.of("java.lang.System");
    private static final ClassDesc CD_VM = ClassDesc.of("jdk.internal.misc.VM");
    private static final ClassDesc CD_ClassLoader = ClassDesc.of("java.lang.ClassLoader");
    private static final ClassDesc CD_Class = ConstantDescs.CD_Class;
    private static final ClassDesc CD_String = ConstantDescs.CD_String;
    private static final ClassDesc CD_ObjectArray = ConstantDescs.CD_Object.arrayType();
    private static final MethodTypeDesc MTD_V = MethodTypeDesc.ofDescriptor("()V");

    /** Native methods of {@code jvm2lean/Boot}, implemented in JVM/Native.lean. */
    public static final Map<String, String> NATIVES = new LinkedHashMap<>();
    static {
        // makes the object the one Thread.currentThread() returns
        NATIVES.put("setCurrentThread", "(Ljava/lang/Thread;)V");
        // the application class loader (an object of which the model has only the identity)
        NATIVES.put("appLoader", "()Ljava/lang/ClassLoader;");
        // initialises a class (JVMS 5.5)
        NATIVES.put("init", "(Ljava/lang/Class;)V");
        // calls the static method values() of an enum class
        NATIVES.put("enumValues", "(Ljava/lang/Class;)[Ljava/lang/Object;");
        // the class with this name that the loader can see, among the classes of the program
        NATIVES.put("findClass", "(Ljava/lang/String;Ljava/lang/ClassLoader;)Ljava/lang/Class;");
    }

    private Boot() {}

    private static void init(CodeBuilder cb, ClassDesc c) {
        cb.ldc(c).invokestatic(SELF, "init", MethodTypeDesc.of(ConstantDescs.CD_void, CD_Class));
    }

    private static void newString(CodeBuilder cb, String s) {
        // the JVM creates these strings itself: they are not the interned literal
        cb.new_(CD_String).dup().ldc(s).invokespecial(CD_String, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String));
    }

    public static byte[] classBytes() {
        return ClassFile.of(ClassFile.StackMapsOption.DROP_STACK_MAPS).build(SELF, clb -> {
            clb.withFlags(ClassFile.ACC_FINAL | ClassFile.ACC_SUPER | ClassFile.ACC_SYNTHETIC);
            for (Map.Entry<String, String> n : NATIVES.entrySet()) {
                clb.withMethod(n.getKey(), MethodTypeDesc.ofDescriptor(n.getValue()),
                    ClassFile.ACC_STATIC | ClassFile.ACC_NATIVE, mb -> { });
            }
            clb.withMethodBody(METHOD, MTD_V, ClassFile.ACC_STATIC, Boot::boot);
        });
    }

    private static void boot(CodeBuilder cb) {
        MethodTypeDesc initLevel = MethodTypeDesc.ofDescriptor("(I)V");
        MethodTypeDesc appLoader = MethodTypeDesc.of(CD_ClassLoader);
        // --- Threads::initialize_java_lang_classes
        init(cb, CD_String);
        init(cb, CD_System);
        init(cb, CD_Class);
        init(cb, CD_ThreadGroup);
        // create_initial_thread_group: the "system" group and the "main" group in it
        cb.new_(CD_ThreadGroup).dup().invokespecial(CD_ThreadGroup, "<init>", MTD_V).astore(0);
        cb.new_(CD_ThreadGroup).dup().aload(0);
        newString(cb, "main");
        cb.invokespecial(CD_ThreadGroup, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_ThreadGroup, CD_String)).astore(1);
        init(cb, CD_Thread);
        // create_initial_thread: the object is the current thread before its constructor runs
        cb.new_(CD_Thread).dup().astore(2)
            .invokestatic(SELF, "setCurrentThread", MethodTypeDesc.of(ConstantDescs.CD_void, CD_Thread));
        cb.aload(2).aload(1);
        newString(cb, "main");
        cb.invokespecial(CD_Thread, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_ThreadGroup, CD_String));
        // java_lang_Thread::set_thread_status(RUNNABLE): JVMTI_THREAD_STATE_ALIVE + _RUNNABLE
        cb.aload(2).getfield(CD_Thread, "holder", CD_Holder).loadConstant(5).putfield(CD_Holder, "threadStatus", ConstantDescs.CD_int);
        init(cb, ClassDesc.of("java.lang.Module"));
        init(cb, ClassDesc.of("jdk.internal.misc.UnsafeConstants"));
        init(cb, ClassDesc.of("java.lang.reflect.Method"));
        init(cb, ClassDesc.of("java.lang.ref.Finalizer"));
        // --- call_initPhase1
        cb.invokestatic(CD_System, "initPhase1", MTD_V);
        // --- of phases 2 and 3: the init level; the system class loader and the context class
        // loader of the main thread are the application class loader
        cb.loadConstant(2).invokestatic(CD_VM, "initLevel", initLevel);
        cb.loadConstant(3).invokestatic(CD_VM, "initLevel", initLevel);
        cb.invokestatic(SELF, "appLoader", appLoader).putstatic(CD_ClassLoader, "scl", CD_ClassLoader);
        cb.aload(2).invokestatic(SELF, "appLoader", appLoader).putfield(CD_Thread, "contextClassLoader", CD_ClassLoader);
        cb.loadConstant(4).invokestatic(CD_VM, "initLevel", initLevel);
        cb.return_();
    }

    // ---- replaced method bodies -----------------------------------------------------

    /** method key -> its body in the model. */
    public static final Map<String, Consumer<CodeBuilder>> PATCHES = new LinkedHashMap<>();
    static {
        // System.setIn0/setOut0/setErr0 are native because the fields are final: they store
        // their argument in System.in / out / err.
        PATCHES.put("java/lang/System.setIn0:(Ljava/io/InputStream;)V",
            cb -> cb.aload(0).putstatic(CD_System, "in", ClassDesc.of("java.io.InputStream")).return_());
        PATCHES.put("java/lang/System.setOut0:(Ljava/io/PrintStream;)V",
            cb -> cb.aload(0).putstatic(CD_System, "out", ClassDesc.of("java.io.PrintStream")).return_());
        PATCHES.put("java/lang/System.setErr0:(Ljava/io/PrintStream;)V",
            cb -> cb.aload(0).putstatic(CD_System, "err", ClassDesc.of("java.io.PrintStream")).return_());
        // Terminator.setup installs handlers for the signals HUP, INT and TERM. No signal arrives
        // in the model, so no handler ever runs.
        PATCHES.put("java/lang/Terminator.setup:()V", cb -> cb.return_());
        // Reference$1.startThreads starts the reference-handler and finalizer threads, which act
        // only after a garbage collection has cleared a reference; the model has none.
        PATCHES.put("java/lang/ref/Reference$1.startThreads:()V", cb -> cb.return_());
        // Class.forName0 is the JVM's class lookup: find the class the loader sees under the name
        // (the model knows the classes of the translated program; any other name is unsupported),
        // initialise it if asked to, and return it.
        PATCHES.put("java/lang/Class.forName0:(Ljava/lang/String;ZLjava/lang/ClassLoader;Ljava/lang/Class;)Ljava/lang/Class;", cb -> {
            Label done = cb.newLabel();
            cb.aload(0).aload(2).invokestatic(SELF, "findClass",
                MethodTypeDesc.of(CD_Class, CD_String, CD_ClassLoader)).astore(4);
            cb.iload(1).ifeq(done);
            cb.aload(4).invokestatic(SELF, "init", MethodTypeDesc.of(ConstantDescs.CD_void, CD_Class));
            cb.labelBinding(done).aload(4).areturn();
        });
        // Class.getEnumConstantsShared finds the method values() by reflection, calls it and keeps
        // the result in the field enumConstants; if anything goes wrong the result is null.
        // Here values() is called directly (through Boot.enumValues).
        PATCHES.put("java/lang/Class.getEnumConstantsShared:()[Ljava/lang/Object;", cb -> {
            Label have = cb.newLabel();
            Label isEnum = cb.newLabel();
            cb.aload(0).getfield(CD_Class, "enumConstants", CD_ObjectArray).astore(1);
            cb.aload(1).ifnonnull(have);
            cb.aload(0).invokevirtual(CD_Class, "isEnum", MethodTypeDesc.of(ConstantDescs.CD_boolean)).ifne(isEnum);
            cb.aconst_null().areturn();
            cb.labelBinding(isEnum);
            cb.trying(
                b -> b.aload(0).invokestatic(SELF, "enumValues", MethodTypeDesc.of(CD_ObjectArray, CD_Class)).astore(1),
                c -> c.catchingAll(h -> h.pop().aconst_null().areturn()));
            cb.aload(0).aload(1).putfield(CD_Class, "enumConstants", CD_ObjectArray);
            cb.labelBinding(have).aload(1).areturn();
        });
    }

    /** The code that replaces the body of the method with this key, if it is replaced. */
    public static Optional<CodeModel> patch(String key) {
        Consumer<CodeBuilder> body = PATCHES.get(key);
        if (body == null) return Optional.empty();
        String owner = key.substring(0, key.indexOf('.'));
        String name = key.substring(key.indexOf('.') + 1, key.indexOf(':'));
        String desc = key.substring(key.indexOf(':') + 1);
        // with stack maps: the class-file reader finds branch targets through them
        byte[] bytes = ClassFile.of().build(ClassDesc.ofInternalName(owner),
            (ClassBuilder clb) -> clb.withMethodBody(name, MethodTypeDesc.ofDescriptor(desc),
                key.startsWith("java/lang/System.") || key.startsWith("java/lang/Terminator.")
                    || key.startsWith("java/lang/Class.forName0:") ? ClassFile.ACC_STATIC : 0,
                body::accept));
        for (MethodModel mm : ClassFile.of().parse(bytes).methods()) {
            if (mm.methodName().stringValue().equals(name)) return mm.code();
        }
        throw new IllegalStateException(key);
    }
}
