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

    /** Methods of {@code jvm2lean/Boot} with bytecode that the model's native methods call: name -> descriptor. */
    public static final Map<String, String> HELPERS;
    static {
        // sorted: what is generated must not depend on the run
        java.util.TreeMap<String, String> hs = new java.util.TreeMap<>();
        for (String n : new String[] {"ioException", "illegalArgument", "illegalArgumentBare", "classNotFound", "fileNotFound",
                                      "indexOutOfBounds", "interruptedException", "interrupted", "unixException", "dataFormat",
                                      "noSuchMethodError", "noSuchFieldError", "illegalAccessError", "incompatibleClassChange",
                                      "classFormatError", "noClassDefFound", "instantiation", "instantiationBare", "illegalAccess"}) {
            hs.put(n, "(Ljava/lang/String;)V");
        }
        hs.put("throwIt", "(Ljava/lang/Throwable;)V");
        HELPERS = java.util.Collections.unmodifiableMap(hs);
    }

    /** Native methods of {@code jvm2lean/Boot}, implemented in JVM/Native.lean. */
    public static final Map<String, String> NATIVES = new LinkedHashMap<>();
    static {
        // the bytecode index of a frame of a stack walk (JVM/Native.lean: from the converter's
        // table of the frame's method)
        NATIVES.put("bytecodeIndex", "(Ljava/lang/StackFrameInfo;)I");
        // a new object of the class, its fields zero (no constructor runs)
        NATIVES.put("allocate", "(Ljava/lang/Class;)Ljava/lang/Object;");
        // ClassLoader.defineClass1 without what a JVM asks the loader for while it defines the class
        NATIVES.put("define1", "(Ljava/lang/ClassLoader;Ljava/lang/String;[BIILjava/security/ProtectionDomain;Ljava/lang/String;)Ljava/lang/Class;");
        // ClassLoader.defineClass0 without the initialisation it may be asked for
        NATIVES.put("define0", "(Ljava/lang/ClassLoader;Ljava/lang/Class;Ljava/lang/String;[BIILjava/security/ProtectionDomain;ZILjava/lang/Object;)Ljava/lang/Class;");
        // the class file of the proxy class for these interfaces and access flags, under this name
        NATIVES.put("proxyClassFile", "(Ljava/lang/String;[Ljava/lang/Object;I)[B");
        // makes the object the one Thread.currentThread() returns
        NATIVES.put("setCurrentThread", "(Ljava/lang/Thread;)V");
        // the application and the platform class loader (objects of which the model has only the identity)
        NATIVES.put("registerLoaders", "(Ljava/lang/ClassLoader;Ljava/lang/ClassLoader;)V");
        // initialises a class (JVMS 5.5)
        NATIVES.put("init", "(Ljava/lang/Class;)V");
        // calls the static method values() of an enum class
        NATIVES.put("enumValues", "(Ljava/lang/Class;)[Ljava/lang/Object;");
        // the class with this name that the loader can see, among the classes of the program
        NATIVES.put("findClass", "(Ljava/lang/String;Ljava/lang/ClassLoader;)Ljava/lang/Class;");
        // is the loader one of the JVM's own (or none)?
        NATIVES.put("knownLoader", "(Ljava/lang/ClassLoader;)Z");
        // does the module of the run-time image contain the resource?
        NATIVES.put("imageHas", "(Ljava/lang/String;Ljava/lang/String;)Z");
        // the contents of a resource of a module of the run-time image (a new array), or null
        NATIVES.put("imageBytes", "(Ljava/lang/String;Ljava/lang/String;)[B");
        // the size of a page of memory on this machine
        NATIVES.put("pageSize", "()I");
        // reflective invocation (HotSpot's Reflection::invoke), in steps: initialise the declaring
        // class; allocate (for a constructor); check receiver and arguments; call
        NATIVES.put("reflInit", "(Ljava/lang/reflect/Executable;)V");
        NATIVES.put("reflAllocate", "(Ljava/lang/reflect/Constructor;)Ljava/lang/Object;");
        NATIVES.put("reflCheck", "(Ljava/lang/reflect/Executable;Ljava/lang/Object;[Ljava/lang/Object;)V");
        NATIVES.put("reflReturnKind", "(Ljava/lang/reflect/Method;)I");
        NATIVES.put("reflCallV", "(Ljava/lang/reflect/Executable;Ljava/lang/Object;[Ljava/lang/Object;)V");
        NATIVES.put("reflCallI", "(Ljava/lang/reflect/Executable;Ljava/lang/Object;[Ljava/lang/Object;)I");
        NATIVES.put("reflCallJ", "(Ljava/lang/reflect/Executable;Ljava/lang/Object;[Ljava/lang/Object;)J");
        NATIVES.put("reflCallF", "(Ljava/lang/reflect/Executable;Ljava/lang/Object;[Ljava/lang/Object;)F");
        NATIVES.put("reflCallD", "(Ljava/lang/reflect/Executable;Ljava/lang/Object;[Ljava/lang/Object;)D");
        NATIVES.put("reflCallA", "(Ljava/lang/reflect/Executable;Ljava/lang/Object;[Ljava/lang/Object;)Ljava/lang/Object;");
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
            // ... and to report that there is no class with a name
            ClassDesc cnfe = ClassDesc.of("java.lang.ClassNotFoundException");
            clb.withMethodBody("classNotFound", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                cb -> cb.new_(cnfe).dup().aload(0)
                    .invokespecial(cnfe, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String)).athrow());
            // sun.nio.fs.UnixException(errno): the argument is the number, in decimal
            ClassDesc ux = ClassDesc.of("sun.nio.fs.UnixException");
            clb.withMethodBody("unixException", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                cb -> cb.new_(ux).dup().aload(0)
                    .invokestatic(ConstantDescs.CD_Integer, "parseInt", MethodTypeDesc.of(ConstantDescs.CD_int, CD_String))
                    .invokespecial(ux, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, ConstantDescs.CD_int)).athrow());
            ClassDesc fnfe = ClassDesc.of("java.io.FileNotFoundException");
            clb.withMethodBody("fileNotFound", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                cb -> cb.new_(fnfe).dup().aload(0)
                    .invokespecial(fnfe, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String)).athrow());
            // the JDK's native code throws this one without a message (the argument is not used)
            ClassDesc ioobe = ClassDesc.of("java.lang.IndexOutOfBoundsException");
            clb.withMethodBody("indexOutOfBounds", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                cb -> cb.new_(ioobe).dup().invokespecial(ioobe, "<init>", MTD_V).athrow());
            // IllegalArgumentException, with a message and (the argument is not used) without one
            ClassDesc iae = ClassDesc.of("java.lang.IllegalArgumentException");
            clb.withMethodBody("illegalArgument", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                cb -> cb.new_(iae).dup().aload(0)
                    .invokespecial(iae, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String)).athrow());
            clb.withMethodBody("illegalArgumentBare", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                cb -> cb.new_(iae).dup().invokespecial(iae, "<init>", MTD_V).athrow());
            // the errors of resolution (JVMS 5.4.3), with the JVM's message
            for (String[] le : new String[][] {{"noSuchMethodError", "java.lang.NoSuchMethodError"}, {"noSuchFieldError", "java.lang.NoSuchFieldError"},
                                               {"illegalAccessError", "java.lang.IllegalAccessError"},
                                               {"incompatibleClassChange", "java.lang.IncompatibleClassChangeError"},
                                               // what a JVM says of a class file it does not define (JVM/Native.lean: defineNamed)
                                               {"classFormatError", "java.lang.ClassFormatError"},
                                               {"noClassDefFound", "java.lang.NoClassDefFoundError"},
                                               // what a JVM says of a class of which no object can be made (Unsafe.allocateInstance)
                                               {"instantiation", "java.lang.InstantiationException"},
                                               {"illegalAccess", "java.lang.IllegalAccessException"}}) {
                ClassDesc ec = ClassDesc.of(le[1]);
                clb.withMethodBody(le[0], MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                    cb -> cb.new_(ec).dup().aload(0)
                        .invokespecial(ec, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String)).athrow());
            }
            // ... of a primitive type: without a message (the argument is not used)
            ClassDesc inst = ClassDesc.of("java.lang.InstantiationException");
            clb.withMethodBody("instantiationBare", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                cb -> cb.new_(inst).dup().invokespecial(inst, "<init>", MTD_V).athrow());
            // an exception thrown as it is (Unsafe.throwException)
            clb.withMethodBody("throwIt", MethodTypeDesc.of(ConstantDescs.CD_void, ClassDesc.of("java.lang.Throwable")), ClassFile.ACC_STATIC,
                cb -> cb.aload(0).athrow());
            // java.util.zip.DataFormatException, with zlib's message
            ClassDesc dfe = ClassDesc.of("java.util.zip.DataFormatException");
            clb.withMethodBody("dataFormat", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                cb -> cb.new_(dfe).dup().aload(0)
                    .invokespecial(dfe, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String)).athrow());
            // InterruptedException, with a message and (the argument is not used) without one
            ClassDesc ie = ClassDesc.of("java.lang.InterruptedException");
            clb.withMethodBody("interruptedException", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                cb -> cb.new_(ie).dup().aload(0)
                    .invokespecial(ie, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String)).athrow());
            clb.withMethodBody("interrupted", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                cb -> cb.new_(ie).dup().invokespecial(ie, "<init>", MTD_V).athrow());
            // what a native method of the model calls to fail with an I/O error
            ClassDesc ioe = ClassDesc.of("java.io.IOException");
            clb.withMethodBody("ioException", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String), ClassFile.ACC_STATIC,
                cb -> cb.new_(ioe).dup().aload(0)
                    .invokespecial(ioe, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String)).athrow());
        });
    }

    private static void boot(CodeBuilder cb) {
        MethodTypeDesc initLevel = MethodTypeDesc.ofDescriptor("(I)V");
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
        // java_lang_Thread::set_thread: the object has its JVM thread (eetop is not zero: the thread is alive)
        cb.aload(2).lconst_1().putfield(CD_Thread, "eetop", ConstantDescs.CD_long);
        // java.lang.Math: HotSpot's start-up initialises it a little later, in the static
        // initialiser of Module (ImmutableCollections.SetN.probe calls Math.floorMod).  Its
        // initialiser, and those of Float and Double it initialises, only compute constants:
        // no program can tell the difference.  Here it comes before anything of the start-up
        // depends on the environment (ImmutableCollections' salt, from System.nanoTime), so
        // that the kernel can follow the start-up to it in every environment: the heaps a
        // client starts from have Math initialised (Specs/Client.lean, GitHub #8).
        init(cb, ClassDesc.of("java.lang.Math"));
        init(cb, ClassDesc.of("java.lang.Module"));
        init(cb, ClassDesc.of("jdk.internal.misc.UnsafeConstants"));
        init(cb, ClassDesc.of("java.lang.reflect.Method"));
        init(cb, ClassDesc.of("java.lang.ref.Finalizer"));
        // --- call_initPhase1
        cb.invokestatic(CD_System, "initPhase1", MTD_V);
        // --- call_initPhase2: System.initPhase2 (without its reporting of a failure): the module
        // system.  ModuleBootstrap.boot creates the built-in class loaders and defines the modules
        // of the boot layer.
        ClassDesc layer = ClassDesc.of("java.lang.ModuleLayer");
        ClassDesc loaders = ClassDesc.of("jdk.internal.loader.ClassLoaders");
        cb.invokestatic(ClassDesc.of("jdk.internal.module.ModuleBootstrap"), "boot", MethodTypeDesc.of(layer))
            .putstatic(CD_System, "bootLayer", layer);
        cb.loadConstant(2).invokestatic(CD_VM, "initLevel", initLevel);
        // --- call_initPhase3: the system class loader, the context class loader of the main thread
        cb.invokestatic(CD_System, "initPhase3", MTD_V);
        // --- SystemDictionary::compute_java_loaders: the JVM learns which objects the platform
        // and the application class loader are
        cb.invokestatic(loaders, "platformClassLoader", MethodTypeDesc.of(CD_ClassLoader))
            .invokestatic(loaders, "appClassLoader", MethodTypeDesc.of(CD_ClassLoader))
            .invokestatic(SELF, "registerLoaders", MethodTypeDesc.of(ConstantDescs.CD_void, CD_ClassLoader, CD_ClassLoader));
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
        // Loading one of the JDK's own native libraries (libnio, libnet, ...): their functions
        // are the native methods the model implements itself, there is nothing to load.
        PATCHES.put("jdk/internal/loader/BootLoader.loadLibrary:(Ljava/lang/String;)V", cb -> cb.return_());
        // Unsafe.pageSize() reads a constant the JVM stores at start-up (UnsafeConstants.PAGE_SIZE):
        // the page size of the machine, which the model's environment says.
        PATCHES.put("jdk/internal/misc/Unsafe.pageSize:()I",
            cb -> cb.invokestatic(SELF, "pageSize", MethodTypeDesc.of(ConstantDescs.CD_int)).ireturn());
        // Reference$1.startThreads starts the reference-handler and finalizer threads, which act
        // only after a garbage collection has cleared a reference; the model has none.
        PATCHES.put("java/lang/ref/Reference$1.startThreads:()V", cb -> cb.return_());
        // ProxyGenerator.generateProxyClass writes the class file of a proxy class.  The file
        // depends on the order in which the JVM lists the interfaces' methods, which is not
        // specified; the model takes the file the same generator wrote when the program was
        // translated (for the order by name and descriptor), with the name asked for
        // (Proxies.java; JVM/Native.lean: Boot.proxyClassFile).
        PATCHES.put("java/lang/reflect/ProxyGenerator.generateProxyClass:(Ljava/lang/ClassLoader;Ljava/lang/String;Ljava/util/List;I)[B",
            cb -> cb.aload(1).aload(2).invokeinterface(ClassDesc.of("java.util.List"), "toArray", MethodTypeDesc.of(CD_ObjectArray))
                .iload(3).invokestatic(SELF, "proxyClassFile",
                    MethodTypeDesc.of(ConstantDescs.CD_byte.arrayType(), CD_String, CD_ObjectArray, ConstantDescs.CD_int)).areturn());
        // Unsafe.allocateInstance makes an object without running a constructor, after it has
        // initialised the class (HotSpot: Unsafe_AllocateInstance).
        PATCHES.put("jdk/internal/misc/Unsafe.allocateInstance:(Ljava/lang/Class;)Ljava/lang/Object;",
            cb -> cb.aload(0).aload(1).invokevirtual(ClassDesc.of("jdk.internal.misc.Unsafe"), "ensureClassInitialized",
                    MethodTypeDesc.of(ConstantDescs.CD_void, CD_Class))
                .aload(1).invokestatic(SELF, "allocate", MethodTypeDesc.of(ConstantDescs.CD_Object, CD_Class)).areturn());
        // StackFrameInfo.getByteCodeIndex: -1 for a native method, else the index the JVM stored.
        // The model stores its own number of the instruction there (for the line numbers); the
        // bytecode index is that of the instruction it transcribes (Boot.bytecodeIndex).
        PATCHES.put("java/lang/StackFrameInfo.getByteCodeIndex:()I", cb -> {
            Label notNative = cb.newLabel();
            cb.aload(0).invokevirtual(ClassDesc.of("java.lang.StackFrameInfo"), "isNativeMethod", MethodTypeDesc.of(ConstantDescs.CD_boolean))
                .ifeq(notNative).iconst_m1().ireturn();
            cb.labelBinding(notNative).aload(0).invokestatic(SELF, "bytecodeIndex",
                MethodTypeDesc.of(ConstantDescs.CD_int, ClassDesc.of("java.lang.StackFrameInfo"))).ireturn();
        });
        // Lambda forms are interpreted (tools/rt: java.lang.invoke.ModelHandles has the whole
        // story).  HotSpot runs a method handle through bytecode the JDK generates from the
        // handle's lambda form when the form is made ("prepared", "compiled"); the model
        // generates nothing: these two do nothing ...
        PATCHES.put("java/lang/invoke/LambdaForm.prepare:()V", cb -> cb.return_());
        // Perf.createLong: a counter in the JVM's own statistics, which the JVM hands out as a
        // direct buffer over its eight bytes (JNI NewDirectByteBuffer: DirectByteBuffer(addr, cap)).
        // The model has no such statistics: the eight bytes are memory of their own.
        PATCHES.put("jdk/internal/perf/Perf.createLong:(Ljava/lang/String;IIJ)Ljava/nio/ByteBuffer;", cb -> {
            ClassDesc unsafe = ClassDesc.of("jdk.internal.misc.Unsafe");
            ClassDesc dbb = ClassDesc.of("java.nio.DirectByteBuffer");
            cb.invokestatic(unsafe, "getUnsafe", MethodTypeDesc.of(unsafe)).ldc(8L)
                .invokevirtual(unsafe, "allocateMemory", MethodTypeDesc.of(ConstantDescs.CD_long, ConstantDescs.CD_long)).lstore(6);
            cb.invokestatic(unsafe, "getUnsafe", MethodTypeDesc.of(unsafe)).lload(6).lload(4)
                .invokevirtual(unsafe, "putLong", MethodTypeDesc.of(ConstantDescs.CD_void, ConstantDescs.CD_long, ConstantDescs.CD_long));
            cb.new_(dbb).dup().lload(6).ldc(8L)
                .invokespecial(dbb, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, ConstantDescs.CD_long, ConstantDescs.CD_long)).areturn();
        });
        PATCHES.put("java/lang/invoke/LambdaForm.compileToBytecode:()V", cb -> cb.return_());
        // ... and the interpreter calls a function of a lambda form directly, where the JDK's
        // body would go through generated bytecode once more.
        PATCHES.put("java/lang/invoke/LambdaForm$NamedFunction.invokeWithArguments:([Ljava/lang/Object;)Ljava/lang/Object;",
            cb -> cb.aload(0).aload(1).invokestatic(ClassDesc.of("java.lang.invoke.ModelHandles"), "invokeFunction",
                MethodTypeDesc.of(ConstantDescs.CD_Object, ClassDesc.of("java.lang.invoke.LambdaForm$NamedFunction"), CD_ObjectArray))
                .areturn());
        // Class.forName0 is the JVM's class lookup: find the class the loader sees under the name
        // (the model knows the classes of the translated program; any other name is unsupported),
        // initialise it if asked to, and return it.
        // A loader that is not one of the JVM's own is asked itself (loadClass), as a JVM asks
        // it; if it answers with no class, there is none.
        PATCHES.put("java/lang/Class.forName0:(Ljava/lang/String;ZLjava/lang/ClassLoader;Ljava/lang/Class;)Ljava/lang/Class;", cb -> {
            Label done = cb.newLabel();
            Label known = cb.newLabel();
            Label found = cb.newLabel();
            ClassDesc cnfe = ClassDesc.of("java.lang.ClassNotFoundException");
            cb.aload(2).invokestatic(SELF, "knownLoader", MethodTypeDesc.of(ConstantDescs.CD_boolean, CD_ClassLoader)).ifne(known);
            // (from the JVM's records for the loader, or by loadClass: tools/rt, ModelLoading.load)
            cb.aload(2).aload(0).invokestatic(ClassDesc.ofInternalName("java/lang/ModelLoading"), "load",
                MethodTypeDesc.of(CD_Class, CD_ClassLoader, CD_String)).astore(4);
            cb.goto_(found);
            cb.labelBinding(known);
            cb.aload(0).aload(2).invokestatic(SELF, "findClass",
                MethodTypeDesc.of(CD_Class, CD_String, CD_ClassLoader)).astore(4);
            cb.labelBinding(found);
            cb.iload(1).ifeq(done);
            cb.aload(4).invokestatic(SELF, "init", MethodTypeDesc.of(ConstantDescs.CD_void, CD_Class));
            cb.labelBinding(done).aload(4).areturn();
        });
        // The modules of the run-time image are read from the image file (lib/modules).  Which
        // resources it contains is fixed by the JDK; the model has the list (Image.resources).
        PATCHES.put("jdk/internal/module/SystemModuleFinders$SystemModuleReader.containsImageLocation:(Ljava/lang/String;)Z", cb -> {
            ClassDesc reader = ClassDesc.ofInternalName("jdk/internal/module/SystemModuleFinders$SystemModuleReader");
            ClassDesc ioe = ClassDesc.of("java.io.IOException");
            Label open = cb.newLabel();
            cb.aload(1).invokestatic(ClassDesc.of("java.util.Objects"), "requireNonNull",
                MethodTypeDesc.of(ConstantDescs.CD_Object, ConstantDescs.CD_Object)).pop();
            cb.aload(0).getfield(reader, "closed", ConstantDescs.CD_boolean).ifeq(open);
            cb.new_(ioe).dup().ldc("ModuleReader is closed")
                .invokespecial(ioe, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String)).athrow();
            cb.labelBinding(open).aload(0).getfield(reader, "module", CD_String).aload(1)
                .invokestatic(SELF, "imageHas", MethodTypeDesc.of(ConstantDescs.CD_boolean, CD_String, CD_String)).ireturn();
        });
        // ... and for the modules listed in Image.WITH_CONTENTS their contents.  The reader's
        // open(name) is read(name).map(toInputStream): a ByteArrayInputStream over the bytes.
        PATCHES.put("jdk/internal/module/SystemModuleFinders$SystemModuleReader.open:(Ljava/lang/String;)Ljava/util/Optional;", cb -> {
            ClassDesc reader = ClassDesc.ofInternalName("jdk/internal/module/SystemModuleFinders$SystemModuleReader");
            ClassDesc ioe = ClassDesc.of("java.io.IOException");
            ClassDesc optional = ClassDesc.of("java.util.Optional");
            ClassDesc bais = ClassDesc.of("java.io.ByteArrayInputStream");
            ClassDesc bytes = ConstantDescs.CD_byte.arrayType();
            Label open = cb.newLabel();
            Label found = cb.newLabel();
            cb.aload(1).invokestatic(ClassDesc.of("java.util.Objects"), "requireNonNull",
                MethodTypeDesc.of(ConstantDescs.CD_Object, ConstantDescs.CD_Object)).pop();
            cb.aload(0).getfield(reader, "closed", ConstantDescs.CD_boolean).ifeq(open);
            cb.new_(ioe).dup().ldc("ModuleReader is closed")
                .invokespecial(ioe, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String)).athrow();
            cb.labelBinding(open).aload(0).getfield(reader, "module", CD_String).aload(1)
                .invokestatic(SELF, "imageBytes", MethodTypeDesc.of(bytes, CD_String, CD_String)).astore(2);
            cb.aload(2).ifnonnull(found);
            cb.invokestatic(optional, "empty", MethodTypeDesc.of(optional)).areturn();
            cb.labelBinding(found).new_(bais).dup().aload(2)
                .invokespecial(bais, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, bytes))
                .invokestatic(optional, "of", MethodTypeDesc.of(optional, ConstantDescs.CD_Object)).areturn();
        });
        // read(name) gives the bytes as a buffer: a read-only view of the memory the image is
        // mapped into (BasicImageReader.readBuffer).  (A class the loaders of the JDK read this
        // way is one that is not part of the program: the model says so.)
        PATCHES.put("jdk/internal/module/SystemModuleFinders$SystemModuleReader.read:(Ljava/lang/String;)Ljava/util/Optional;", cb -> {
            ClassDesc reader = ClassDesc.ofInternalName("jdk/internal/module/SystemModuleFinders$SystemModuleReader");
            ClassDesc ioe = ClassDesc.of("java.io.IOException");
            ClassDesc optional = ClassDesc.of("java.util.Optional");
            ClassDesc bb = ClassDesc.of("java.nio.ByteBuffer");
            ClassDesc bytes = ConstantDescs.CD_byte.arrayType();
            Label open = cb.newLabel();
            Label found = cb.newLabel();
            cb.aload(1).invokestatic(ClassDesc.of("java.util.Objects"), "requireNonNull",
                MethodTypeDesc.of(ConstantDescs.CD_Object, ConstantDescs.CD_Object)).pop();
            cb.aload(0).getfield(reader, "closed", ConstantDescs.CD_boolean).ifeq(open);
            cb.new_(ioe).dup().ldc("ModuleReader is closed")
                .invokespecial(ioe, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String)).athrow();
            cb.labelBinding(open).aload(0).getfield(reader, "module", CD_String).aload(1)
                .invokestatic(SELF, "imageBytes", MethodTypeDesc.of(bytes, CD_String, CD_String)).astore(2);
            cb.aload(2).ifnonnull(found);
            cb.invokestatic(optional, "empty", MethodTypeDesc.of(optional)).areturn();
            cb.labelBinding(found).aload(2).arraylength()
                .invokestatic(bb, "allocateDirect", MethodTypeDesc.of(bb, ConstantDescs.CD_int))
                .aload(2).invokevirtual(bb, "put", MethodTypeDesc.of(bb, bytes))
                .invokevirtual(bb, "flip", MethodTypeDesc.of(bb))
                .invokevirtual(bb, "asReadOnlyBuffer", MethodTypeDesc.of(bb))
                .invokestatic(optional, "of", MethodTypeDesc.of(optional, ConstantDescs.CD_Object)).areturn();
        });
        // The natives of the networking code that make Java objects: Java code of the model
        // (java.net.ModelNet, tools/rt), over natives of the model that give numbers and bytes.
        {
            ClassDesc net = ClassDesc.ofInternalName("java/net/ModelNet");
            ClassDesc ia = ClassDesc.of("java.net.InetAddress");
            ClassDesc fd = ClassDesc.of("java.io.FileDescriptor");
            ClassDesc isa = ClassDesc.of("java.net.InetSocketAddress");
            MethodTypeDesc lookup = MethodTypeDesc.of(ia.arrayType(), CD_String, ConstantDescs.CD_int);
            PATCHES.put("java/net/Inet6AddressImpl.lookupAllHostAddr:(Ljava/lang/String;I)[Ljava/net/InetAddress;",
                cb -> cb.aload(1).iload(2).invokestatic(net, "lookup", lookup).areturn());
            // (the IPv4 implementation looks up IPv4 addresses: LookupPolicy.IPV4)
            PATCHES.put("java/net/Inet4AddressImpl.lookupAllHostAddr:(Ljava/lang/String;)[Ljava/net/InetAddress;",
                cb -> cb.aload(1).iconst_1().invokestatic(net, "lookup", lookup).areturn());
            PATCHES.put("java/net/NetworkInterface.getAll:()[Ljava/net/NetworkInterface;",
                cb -> cb.invokestatic(net, "allInterfaces", MethodTypeDesc.of(ClassDesc.of("java.net.NetworkInterface").arrayType())).areturn());
            ClassDesc nif = ClassDesc.of("java.net.NetworkInterface");
            PATCHES.put("java/net/NetworkInterface.getByName0:(Ljava/lang/String;)Ljava/net/NetworkInterface;",
                cb -> cb.aload(0).invokestatic(net, "byName", MethodTypeDesc.of(nif, CD_String)).areturn());
            PATCHES.put("java/net/NetworkInterface.getByIndex0:(I)Ljava/net/NetworkInterface;",
                cb -> cb.iload(0).invokestatic(net, "byIndex", MethodTypeDesc.of(nif, ConstantDescs.CD_int)).areturn());
            PATCHES.put("java/net/NetworkInterface.getByInetAddress0:(Ljava/net/InetAddress;)Ljava/net/NetworkInterface;",
                cb -> cb.aload(0).invokestatic(net, "byAddress", MethodTypeDesc.of(nif, ia)).areturn());
            PATCHES.put("sun/nio/ch/Net.localInetAddress:(Ljava/io/FileDescriptor;)Ljava/net/InetAddress;",
                cb -> cb.aload(0).invokestatic(net, "localInetAddress", MethodTypeDesc.of(ia, fd)).areturn());
            PATCHES.put("sun/nio/ch/Net.remoteInetAddress:(Ljava/io/FileDescriptor;)Ljava/net/InetAddress;",
                cb -> cb.aload(0).invokestatic(net, "remoteInetAddress", MethodTypeDesc.of(ia, fd)).areturn());
            PATCHES.put("sun/nio/ch/Net.accept:(Ljava/io/FileDescriptor;Ljava/io/FileDescriptor;[Ljava/net/InetSocketAddress;)I",
                cb -> cb.aload(0).aload(1).aload(2)
                    .invokestatic(net, "accept", MethodTypeDesc.of(ConstantDescs.CD_int, fd, fd, isa.arrayType())).ireturn());
        }
        // A jrt: URL names a resource of the run-time image; its connection reads the image file
        // through the same reader.  In the model: the same tables.  (The connection's Resource
        // is the JDK's own class, made without a location in the image file.)
        {
            ClassDesc conn = ClassDesc.ofInternalName("sun/net/www/protocol/jrt/JavaRuntimeURLConnection");
            ClassDesc res = ClassDesc.ofInternalName("sun/net/www/protocol/jrt/JavaRuntimeURLConnection$1");
            ClassDesc url = ClassDesc.of("java.net.URL");
            ClassDesc loc = ClassDesc.ofInternalName("jdk/internal/jimage/ImageLocation");
            ClassDesc bais = ClassDesc.of("java.io.ByteArrayInputStream");
            ClassDesc bytes = ConstantDescs.CD_byte.arrayType();
            PATCHES.put("sun/net/www/protocol/jrt/JavaRuntimeURLConnection.<clinit>:()V", cb -> cb.return_());
            PATCHES.put("sun/net/www/protocol/jrt/JavaRuntimeURLConnection.findResource:(Ljava/lang/String;Ljava/lang/String;)Ljdk/internal/loader/Resource;", cb -> {
                Label has = cb.newLabel();
                cb.aload(0).aload(1).invokestatic(SELF, "imageHas", MethodTypeDesc.of(ConstantDescs.CD_boolean, CD_String, CD_String)).ifne(has);
                cb.aconst_null().areturn();
                cb.labelBinding(has).new_(res).dup().aload(1)
                    .aload(0).aload(1).invokestatic(conn, "toJrtURL", MethodTypeDesc.of(url, CD_String, CD_String))
                    .aload(0).aconst_null()
                    .invokespecial(res, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, CD_String, url, CD_String, loc)).areturn();
            });
            PATCHES.put("sun/net/www/protocol/jrt/JavaRuntimeURLConnection$1.getInputStream:()Ljava/io/InputStream;", cb ->
                cb.new_(bais).dup().aload(0).getfield(res, "val$module", CD_String).aload(0).getfield(res, "val$name", CD_String)
                    .invokestatic(SELF, "imageBytes", MethodTypeDesc.of(bytes, CD_String, CD_String))
                    .invokespecial(bais, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, bytes)).areturn());
            PATCHES.put("sun/net/www/protocol/jrt/JavaRuntimeURLConnection$1.getContentLength:()I", cb ->
                cb.aload(0).getfield(res, "val$module", CD_String).aload(0).getfield(res, "val$name", CD_String)
                    .invokestatic(SELF, "imageBytes", MethodTypeDesc.of(bytes, CD_String, CD_String)).arraylength().ireturn());
        }
        // Reflection has two implementations of calling a method or constructor: through method
        // handles, and the JVM's own (used during start-up, and always with
        // -Djdk.reflect.useNativeAccessorOnly=true).  They behave the same; the model takes the
        // JVM's own, because it has no method handles.
        PATCHES.put("jdk/internal/reflect/MethodHandleAccessorFactory.useNativeAccessor:(Ljava/lang/reflect/Executable;)Z",
            cb -> cb.iconst_1().ireturn());
        // ... which is native (HotSpot: Reflection::invoke_constructor): initialise the class,
        // allocate, check the arguments, run the constructor; what the constructor throws is
        // wrapped in an InvocationTargetException.
        ClassDesc exec = ClassDesc.of("java.lang.reflect.Executable");
        ClassDesc ctor = ClassDesc.of("java.lang.reflect.Constructor");
        ClassDesc meth = ClassDesc.of("java.lang.reflect.Method");
        ClassDesc ite = ClassDesc.of("java.lang.reflect.InvocationTargetException");
        ClassDesc obj = ConstantDescs.CD_Object;
        MethodTypeDesc callSig = MethodTypeDesc.of(ConstantDescs.CD_void, exec, obj, CD_ObjectArray);
        PATCHES.put("jdk/internal/reflect/DirectConstructorHandleAccessor$NativeAccessor.newInstance0:(Ljava/lang/reflect/Constructor;[Ljava/lang/Object;)Ljava/lang/Object;", cb -> {
            cb.aload(0).invokestatic(SELF, "reflInit", MethodTypeDesc.of(ConstantDescs.CD_void, exec));
            cb.aload(0).invokestatic(SELF, "reflAllocate", MethodTypeDesc.of(obj, ctor)).astore(2);
            cb.aload(0).aload(2).aload(1).invokestatic(SELF, "reflCheck", callSig);
            cb.trying(
                b -> b.aload(0).aload(2).aload(1).invokestatic(SELF, "reflCallV", callSig),
                c -> c.catchingAll(h -> h.astore(3).new_(ite).dup().aload(3)
                    .invokespecial(ite, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, ConstantDescs.CD_Throwable)).athrow()));
            cb.aload(2).areturn();
        });
        // ... and for methods (Reflection::invoke_method): the result is boxed in a new object
        PATCHES.put("jdk/internal/reflect/DirectMethodHandleAccessor$NativeAccessor.invoke0:(Ljava/lang/reflect/Method;Ljava/lang/Object;[Ljava/lang/Object;)Ljava/lang/Object;", cb -> {
            cb.aload(0).invokestatic(SELF, "reflInit", MethodTypeDesc.of(ConstantDescs.CD_void, exec));
            cb.aload(0).aload(1).aload(2).invokestatic(SELF, "reflCheck", callSig);
            cb.aload(0).invokestatic(SELF, "reflReturnKind", MethodTypeDesc.of(ConstantDescs.CD_int, meth)).istore(3);
            cb.trying(b -> {
                // 0 void, 1 boolean, 2 byte, 3 char, 4 short, 5 int, 6 long, 7 float, 8 double, 9 reference
                String[] wrapper = {null, "Boolean", "Byte", "Character", "Short", "Integer", "Long", "Float", "Double"};
                String[] prim = {null, "Z", "B", "C", "S", "I", "J", "F", "D"};
                String[] call = {"reflCallV", "reflCallI", "reflCallI", "reflCallI", "reflCallI", "reflCallI", "reflCallJ", "reflCallF", "reflCallD"};
                for (int k = 0; k <= 8; k++) {
                    Label next = b.newLabel();
                    b.iload(3).loadConstant(k).if_icmpne(next);
                    if (k == 0) {
                        b.aload(0).aload(1).aload(2).invokestatic(SELF, "reflCallV", callSig).aconst_null().areturn();
                    } else {
                        ClassDesc w = ClassDesc.of("java.lang." + wrapper[k]);
                        ClassDesc ret = ClassDesc.ofDescriptor(k <= 5 ? "I" : prim[k]);
                        b.new_(w).dup().aload(0).aload(1).aload(2)
                            .invokestatic(SELF, call[k], MethodTypeDesc.of(ret, exec, obj, CD_ObjectArray));
                        b.invokespecial(w, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, ClassDesc.ofDescriptor(prim[k]))).areturn();
                    }
                    b.labelBinding(next);
                }
                b.aload(0).aload(1).aload(2).invokestatic(SELF, "reflCallA", MethodTypeDesc.of(obj, exec, obj, CD_ObjectArray)).areturn();
            }, c -> c.catchingAll(h -> h.astore(4).new_(ite).dup().aload(4)
                .invokespecial(ite, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, ConstantDescs.CD_Throwable)).athrow()));
            // not reached: every branch of the try block returns
            cb.aconst_null().areturn();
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

    /** The replaced methods that are static (the others above are instance methods, or named in {@link #patch}). */
    private static final java.util.Set<String> STATIC_PATCHES = new java.util.HashSet<>();

    /**
     * The method with this key is a call of the static method {@code name} of {@code target}
     * with the method's parameters, whose result it returns.
     */
    private static void delegate(String key, boolean isStatic, ClassDesc target) {
        String name = key.substring(key.indexOf('.') + 1, key.indexOf(':'));
        MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(key.substring(key.indexOf(':') + 1));
        if (isStatic) STATIC_PATCHES.add(key);
        PATCHES.put(key, cb -> {
            int slot = isStatic ? 0 : 1;
            for (ClassDesc pd : mt.parameterList()) {
                java.lang.classfile.TypeKind k = java.lang.classfile.TypeKind.from(pd);
                cb.loadLocal(k, slot);
                slot += k.slotSize();
            }
            cb.invokestatic(target, name, mt).return_(java.lang.classfile.TypeKind.from(mt.returnType()));
        });
    }

    static {
        // ClassLoader.defineClass0(loader, lookup, name, bytes, off, len, domain, initialize, flags,
        // classData) defines a class for a Lookup and, if it is asked to, initialises it before
        // it returns: the definition is the model's native, the initialisation is Unsafe's.
        String define0 = "(Ljava/lang/ClassLoader;Ljava/lang/Class;Ljava/lang/String;[BIILjava/security/ProtectionDomain;ZILjava/lang/Object;)Ljava/lang/Class;";
        STATIC_PATCHES.add("java/lang/ClassLoader.defineClass0:" + define0);
        PATCHES.put("java/lang/ClassLoader.defineClass0:" + define0, cb -> {
            ClassDesc unsafe = ClassDesc.of("jdk.internal.misc.Unsafe");
            Label done = cb.newLabel();
            cb.aload(0).aload(1).aload(2).aload(3).iload(4).iload(5).aload(6).iload(7).iload(8).aload(9)
                .invokestatic(SELF, "define0", MethodTypeDesc.ofDescriptor(define0))
                .invokestatic(ClassDesc.ofInternalName("java/lang/ModelLoading"), "defined", MethodTypeDesc.of(CD_Class, CD_Class)).astore(10);
            cb.iload(7).ifeq(done);
            cb.invokestatic(unsafe, "getUnsafe", MethodTypeDesc.of(unsafe)).aload(10)
                .invokevirtual(unsafe, "ensureClassInitialized", MethodTypeDesc.of(ConstantDescs.CD_void, CD_Class));
            cb.labelBinding(done).aload(10).areturn();
        });
        // ClassLoader.defineClass1(loader, name, bytes, off, len, domain, source): the definition
        // is the model's native; then the loader — if it is one of the program's — is asked for
        // the superclass and the superinterfaces, as a JVM asks it (tools/rt: ModelLoading).
        String define1 = "(Ljava/lang/ClassLoader;Ljava/lang/String;[BIILjava/security/ProtectionDomain;Ljava/lang/String;)Ljava/lang/Class;";
        STATIC_PATCHES.add("java/lang/ClassLoader.defineClass1:" + define1);
        PATCHES.put("java/lang/ClassLoader.defineClass1:" + define1, cb ->
            cb.aload(0).aload(1).aload(2).iload(3).iload(4).aload(5).aload(6)
                .invokestatic(SELF, "define1", MethodTypeDesc.ofDescriptor(define1))
                .invokestatic(ClassDesc.ofInternalName("java/lang/ModelLoading"), "defined", MethodTypeDesc.of(CD_Class, CD_Class)).areturn());
        // What the system hands a program as Java objects, by native code of libraries other than
        // the JVM's own: Java code of the model (jdk.internal.misc.ModelEnv, tools/rt) over
        // questions to the environment.
        ClassDesc env = ClassDesc.ofInternalName("jdk/internal/misc/ModelEnv");
        // java.util.prefs on macOS: the system's preferences
        for (String m : new String[] {
                "addNode:(Ljava/lang/String;Ljava/lang/String;JJ)Z", "removeNode:(Ljava/lang/String;Ljava/lang/String;JJ)V",
                "addChildToNode:(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JJ)Z",
                "removeChildFromNode:(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JJ)V",
                "addKeyToNode:(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JJ)V",
                "removeKeyFromNode:(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JJ)V",
                "getKeyFromNode:(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JJ)Ljava/lang/String;",
                "getChildrenForNode:(Ljava/lang/String;Ljava/lang/String;JJ)[Ljava/lang/String;",
                "getKeysForNode:(Ljava/lang/String;Ljava/lang/String;JJ)[Ljava/lang/String;",
                "synchronize:(Ljava/lang/String;JJ)Z", "currentUser:()J", "anyUser:()J", "currentHost:()J", "anyHost:()J"}) {
            delegate("java/util/prefs/MacOSXPreferencesFile." + m, true, env);
        }
        // java.lang.management: the JVM's account of itself.  The version of the JVM's management
        // interface, what of it the JVM supports, the arguments it was started with, and the
        // use of memory (a MemoryUsage, whose constructor checks the numbers) — the numbers
        // themselves are natives of the model (JVM/Native.lean: managementCall).
        ClassDesc vm = ClassDesc.ofInternalName("sun/management/VMManagementImpl");
        STATIC_PATCHES.add("sun/management/VMManagementImpl.getVersion0:()Ljava/lang/String;");
        PATCHES.put("sun/management/VMManagementImpl.getVersion0:()Ljava/lang/String;", cb -> {
            cb.loadConstant("management version").loadConstant("");
            cb.invokestatic(env, "text", MethodTypeDesc.of(CD_String, CD_String, CD_String)).areturn();
        });
        STATIC_PATCHES.add("sun/management/VMManagementImpl.initOptionalSupportFields:()V");
        PATCHES.put("sun/management/VMManagementImpl.initOptionalSupportFields:()V", cb -> {
            String[] fields = {"compTimeMonitoringSupport", "threadContentionMonitoringSupport", "currentThreadCpuTimeSupport",
                "otherThreadCpuTimeSupport", "objectMonitorUsageSupport", "synchronizerUsageSupport", "threadAllocatedMemorySupport",
                "gcNotificationSupport", "remoteDiagnosticCommandsSupport"};
            for (int i = 0; i < fields.length; i++) {
                cb.loadConstant("management supports");
                cb.loadConstant((long) i).invokestatic(env, "flag", MethodTypeDesc.of(ConstantDescs.CD_boolean, CD_String, ConstantDescs.CD_long))
                    .putstatic(vm, fields[i], ConstantDescs.CD_boolean);
            }
            cb.return_();
        });
        PATCHES.put("sun/management/VMManagementImpl.getVmArguments0:()[Ljava/lang/String;",
            cb -> cb.invokestatic(env, "vmArguments", MethodTypeDesc.of(CD_String.arrayType())).areturn());
        // The objects of the JVM's memory pools, memory managers and collectors, and their
        // numbers: the model's class in sun.management makes them of the environment's
        // description (tools/rt/java.management: ModelManagement).
        ClassDesc mm = ClassDesc.ofInternalName("sun/management/ModelManagement");
        ClassDesc poolBean = ClassDesc.of("java.lang.management.MemoryPoolMXBean");
        ClassDesc managerBean = ClassDesc.of("java.lang.management.MemoryManagerMXBean");
        ClassDesc usageDesc = ClassDesc.of("java.lang.management.MemoryUsage");
        STATIC_PATCHES.add("sun/management/MemoryImpl.getMemoryPools0:()[Ljava/lang/management/MemoryPoolMXBean;");
        PATCHES.put("sun/management/MemoryImpl.getMemoryPools0:()[Ljava/lang/management/MemoryPoolMXBean;",
            cb -> cb.invokestatic(mm, "pools", MethodTypeDesc.of(poolBean.arrayType())).areturn());
        STATIC_PATCHES.add("sun/management/MemoryImpl.getMemoryManagers0:()[Ljava/lang/management/MemoryManagerMXBean;");
        PATCHES.put("sun/management/MemoryImpl.getMemoryManagers0:()[Ljava/lang/management/MemoryManagerMXBean;",
            cb -> cb.invokestatic(mm, "managers", MethodTypeDesc.of(managerBean.arrayType())).areturn());
        PATCHES.put("sun/management/MemoryPoolImpl.getMemoryManagers0:()[Ljava/lang/management/MemoryManagerMXBean;",
            cb -> cb.aload(0).invokestatic(mm, "managersOf", MethodTypeDesc.of(managerBean.arrayType(), poolBean)).areturn());
        PATCHES.put("sun/management/MemoryManagerImpl.getMemoryPools0:()[Ljava/lang/management/MemoryPoolMXBean;",
            cb -> cb.aload(0).invokestatic(mm, "poolsOf", MethodTypeDesc.of(poolBean.arrayType(), managerBean)).areturn());
        String[] usages = {"getUsage0", "getPeakUsage0", "getCollectionUsage0"};
        for (int which = 0; which < usages.length; which++) {
            int w = which;
            PATCHES.put("sun/management/MemoryPoolImpl." + usages[which] + ":()Ljava/lang/management/MemoryUsage;",
                cb -> cb.aload(0).loadConstant(w).invokestatic(mm, "usage", MethodTypeDesc.of(usageDesc, poolBean, ConstantDescs.CD_int)).areturn());
        }
        for (String m : new String[] {"setUsageThreshold0", "setCollectionThreshold0"}) {
            PATCHES.put("sun/management/MemoryPoolImpl." + m + ":(JJ)V",
                cb -> cb.lload(3).invokestatic(mm, "threshold", MethodTypeDesc.of(ConstantDescs.CD_void, ConstantDescs.CD_long)).return_());
        }
        // (the peak is the JVM's number whenever it is asked for; the sensors are the JVM's to
        // set off, which it does for a threshold: there is none)
        PATCHES.put("sun/management/MemoryPoolImpl.resetPeakUsage0:()V", cb -> cb.return_());
        for (String m : new String[] {"setPoolUsageSensor", "setPoolCollectionSensor"}) {
            PATCHES.put("sun/management/MemoryPoolImpl." + m + ":(Lsun/management/Sensor;)V", cb -> cb.return_());
        }
        String[] counts = {"getCollectionCount", "getCollectionTime"};
        for (int which = 0; which < counts.length; which++) {
            int w = which;
            PATCHES.put("sun/management/GarbageCollectorImpl." + counts[which] + ":()J",
                cb -> cb.aload(0).loadConstant(w).invokestatic(mm, "collections", MethodTypeDesc.of(ConstantDescs.CD_long, managerBean, ConstantDescs.CD_boolean)).lreturn());
        }
        // accept on a socket with the name of a file: the model's accept, and the name of the
        // other end (java.net.ModelNet, tools/rt)
        {
            ClassDesc fdDesc = ClassDesc.of("java.io.FileDescriptor");
            String unixAccept = "sun/nio/ch/UnixDomainSockets.accept0:(Ljava/io/FileDescriptor;Ljava/io/FileDescriptor;[Ljava/lang/Object;)I";
            STATIC_PATCHES.add(unixAccept);
            PATCHES.put(unixAccept, cb -> cb.aload(0).aload(1).aload(2)
                .invokestatic(ClassDesc.ofInternalName("java/net/ModelNet"), "unixAccept",
                    MethodTypeDesc.of(ConstantDescs.CD_int, fdDesc, fdDesc, ConstantDescs.CD_Object.arrayType())).ireturn());
        }
        // Unsafe.throwException(e) throws e, checked or not (the JDK uses it where the compiler
        // would not let it throw: ScopedValue's calls).
        PATCHES.put("jdk/internal/misc/Unsafe.throwException:(Ljava/lang/Throwable;)V", cb -> cb.aload(1).athrow());
        // Native code (java.lang.foreign.Linker): the model has some functions of the C library,
        // written in Java (jdk.internal.foreign.abi.ModelNative, tools/rt).  A symbol of a
        // library is one of them or outside the model; the code a JVM makes for a call of one
        // shape is an address and nothing else.
        {
            ClassDesc mn = ClassDesc.ofInternalName("jdk/internal/foreign/abi/ModelNative");
            String find = "jdk/internal/loader/NativeLibrary.findEntry0:(JLjava/lang/String;)J";
            STATIC_PATCHES.add(find);
            PATCHES.put(find, cb -> cb.aload(2).invokestatic(mn, "symbol", MethodTypeDesc.of(ConstantDescs.CD_long, CD_String)).lreturn());
            String stub = "jdk/internal/foreign/abi/NativeEntryPoint.makeDowncallStub:(Ljava/lang/invoke/MethodType;"
                + "Ljdk/internal/foreign/abi/ABIDescriptor;[Ljdk/internal/foreign/abi/VMStorage;[Ljdk/internal/foreign/abi/VMStorage;ZIZ)J";
            STATIC_PATCHES.add(stub);
            PATCHES.put(stub, cb -> cb.iload(4).iload(5)
                .invokestatic(mn, "stub", MethodTypeDesc.of(ConstantDescs.CD_long, ConstantDescs.CD_boolean, ConstantDescs.CD_int)).lreturn());
            String free = "jdk/internal/foreign/abi/NativeEntryPoint.freeDowncallStub0:(J)Z";
            STATIC_PATCHES.add(free);
            PATCHES.put(free, cb -> cb.iconst_1().ireturn());
        }
        // The thread that runs finalizers, of a class only Finalizer names (java.lang.ref.ModelRefs,
        // tools/rt, starts it as Finalizer.startFinalizerThread does)
        {
            ClassDesc ft = ClassDesc.ofInternalName("java/lang/ref/Finalizer$FinalizerThread");
            ClassDesc tg = ClassDesc.of("java.lang.ThreadGroup");
            String make = "java/lang/ref/ModelRefs.finalizerThread:(Ljava/lang/ThreadGroup;)Ljava/lang/Thread;";
            STATIC_PATCHES.add(make);
            PATCHES.put(make, cb -> cb.new_(ft).dup().aload(0)
                .invokespecial(ft, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, tg)).areturn());
        }
        // The JVM's diagnostic commands (what jcmd runs), which the platform's MBean server
        // offers as operations of one bean: their names are the environment's; the description
        // of a command and what running it gives are not modelled, so a JVM that has commands
        // is outside the model for a program that looks at them.
        String dcmd = "com/sun/management/internal/DiagnosticCommandImpl.";
        ClassDesc dinfo = ClassDesc.ofInternalName("com/sun/management/internal/DiagnosticCommandInfo");
        MethodTypeDesc outside = MethodTypeDesc.of(ConstantDescs.CD_void, CD_String);
        PATCHES.put(dcmd + "getDiagnosticCommands:()[Ljava/lang/String;", cb ->
            cb.loadConstant("diagnostic commands of the JVM").loadConstant("")
                .invokestatic(env, "list", MethodTypeDesc.of(CD_String.arrayType(), CD_String, CD_String)).areturn());
        PATCHES.put(dcmd + "getDiagnosticCommandInfo:([Ljava/lang/String;)[Lcom/sun/management/internal/DiagnosticCommandInfo;", cb -> {
            Label some = cb.newLabel();
            cb.aload(1).arraylength().ifne(some).iconst_0().anewarray(dinfo).areturn();
            cb.labelBinding(some).loadConstant("the JVM's description of its diagnostic commands").invokestatic(env, "outside", outside)
                .aconst_null().areturn();
        });
        PATCHES.put(dcmd + "executeDiagnosticCommand:(Ljava/lang/String;)Ljava/lang/String;", cb ->
            cb.loadConstant("a diagnostic command of the JVM").invokestatic(env, "outside", outside).aconst_null().areturn());
        // (the JVM tells of commands that come and go: none does)
        PATCHES.put(dcmd + "setNotificationEnabled:(Z)V", cb -> cb.return_());
        ClassDesc usage = ClassDesc.of("java.lang.management.MemoryUsage");
        PATCHES.put("sun/management/MemoryImpl.getMemoryUsage0:(Z)Ljava/lang/management/MemoryUsage;", cb -> {
            cb.iload(1).invokestatic(env, "memoryUsage", MethodTypeDesc.of(ConstantDescs.CD_long.arrayType(), ConstantDescs.CD_boolean)).astore(2);
            cb.new_(usage).dup();
            for (int i = 0; i < 4; i++) cb.aload(2).loadConstant(i).laload();
            cb.invokespecial(usage, "<init>", MethodTypeDesc.of(ConstantDescs.CD_void, ConstantDescs.CD_long, ConstantDescs.CD_long,
                ConstantDescs.CD_long, ConstantDescs.CD_long)).areturn();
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
                    || key.startsWith("java/lang/Class.forName0:") || key.startsWith("jdk/internal/reflect/")
                    || STATIC_PATCHES.contains(key)

                    ? ClassFile.ACC_STATIC : 0,
                body::accept));
        for (MethodModel mm : ClassFile.of().parse(bytes).methods()) {
            if (mm.methodName().stringValue().equals(name)) return mm.code();
        }
        throw new IllegalStateException(key);
    }
}
