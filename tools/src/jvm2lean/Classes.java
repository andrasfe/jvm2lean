package jvm2lean;

import java.io.IOException;
import java.io.InputStream;
import java.lang.classfile.Attributes;
import java.lang.classfile.ClassFile;
import java.lang.classfile.ClassModel;
import java.lang.classfile.FieldModel;
import java.lang.classfile.MethodModel;
import java.lang.classfile.constantpool.ClassEntry;
import java.lang.constant.ConstantDesc;
import java.lang.reflect.AccessFlag;
import java.net.URI;
import java.nio.file.FileSystem;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.TreeMap;
import java.util.jar.JarFile;
import java.util.stream.Stream;

/**
 * The classes of a program and the link-time rules of the JVM specification.
 *
 * <p>TRUSTED like the transcriber: field layout, field and method resolution (JVMS §5.4.3),
 * the overriding relation (§5.4.5), method selection (§5.4.6), the {@code invokespecial} rule
 * (§6.5) and the initialisation order (§5.5 step 7) are computed here, once, and written into
 * the instructions and the class table of the Lean program.  Each method below follows the
 * numbered rules of the specification literally; the differential tests run programs whose
 * outcome depends on them (random class hierarchies with overriding, interfaces with default
 * methods, private and package-private methods, static state).
 */
public final class Classes {
    public static final String OBJECT = "java/lang/Object";
    /** Classes with a fixed id in every program ({@code JVM.Cls}). */
    public static final List<String> WELL_KNOWN = List.of(
        "java/lang/Object", "java/lang/String", "java/lang/Class", "java/lang/Cloneable", "java/io/Serializable");

    public static final class FieldInfo {
        public final ClassInfo owner;
        public final String name;
        public final String desc;
        public final boolean isStatic;
        /** Value of the ConstantValue attribute (Integer, Long, Float, Double, String), or null. */
        public final ConstantDesc constant;
        /** Access flags, the Signature attribute (or null), whether it has RuntimeVisibleAnnotations. */
        public final int flags;
        public final String signature;
        public final boolean annotated;

        FieldInfo(ClassInfo owner, FieldModel fm) {
            this.owner = owner;
            this.flags = fm.flags().flagsMask();
            this.signature = fm.findAttribute(Attributes.signature()).map(a -> a.signature().stringValue()).orElse(null);
            this.annotated = fm.findAttribute(Attributes.runtimeVisibleAnnotations()).isPresent();
            this.name = fm.fieldName().stringValue();
            this.desc = fm.fieldType().stringValue();
            this.isStatic = fm.flags().has(AccessFlag.STATIC);
            this.constant = isStatic
                ? fm.findAttribute(Attributes.constantValue()).map(a -> a.constant().constantValue()).orElse(null)
                : null;
        }
    }

    /** A method declared by a class. */
    public static final class MethodInfo {
        public final ClassInfo owner;
        public final MethodModel mm;
        public final String name;
        public final String desc;

        MethodInfo(ClassInfo owner, MethodModel mm) {
            this.owner = owner;
            this.mm = mm;
            this.name = mm.methodName().stringValue();
            this.desc = mm.methodType().stringValue();
        }

        public String key() {
            return owner.name + "." + name + ":" + desc;
        }

        public boolean is(AccessFlag f) {
            return mm.flags().has(f);
        }

        public boolean isStatic() {
            return is(AccessFlag.STATIC);
        }

        public boolean isPrivate() {
            return is(AccessFlag.PRIVATE);
        }

        public boolean isAbstract() {
            return is(AccessFlag.ABSTRACT);
        }

        /** The access flags reflection reports (HotSpot: JVM_RECOGNIZED_METHOD_MODIFIERS). */
        public int reflectedModifiers() {
            return mm.flags().flagsMask() & 0x1DFF;
        }

        public String signature() {
            return mm.findAttribute(Attributes.signature()).map(a -> a.signature().stringValue()).orElse(null);
        }

        /** Descriptors of the classes in the Exceptions attribute. */
        public List<String> exceptions() {
            List<String> out = new ArrayList<>();
            mm.findAttribute(Attributes.exceptions()).ifPresent(a -> {
                for (ClassEntry e : a.exceptions()) out.add("L" + e.asInternalName() + ";");
            });
            return out;
        }

        /**
         * The MethodParameters attribute: for each parameter its name (null if it has none) and
         * its access flags; null if the method has no such attribute.
         */
        public List<Object[]> methodParameters() {
            var a = mm.findAttribute(Attributes.methodParameters());
            if (a.isEmpty()) return null;
            List<Object[]> out = new ArrayList<>();
            for (var mp : a.get().parameters()) {
                out.add(new Object[] {mp.name().map(u -> u.stringValue()).orElse(null), mp.flagsMask()});
            }
            return out;
        }

        /**
         * Four characters 0/1: has RuntimeVisibleAnnotations, RuntimeVisibleParameterAnnotations,
         * AnnotationDefault; is {@code @CallerSensitive} to the JVM.
         */
        public String annotationFlags() {
            return (mm.findAttribute(Attributes.runtimeVisibleAnnotations()).isPresent() ? "1" : "0")
                + (mm.findAttribute(Attributes.runtimeVisibleParameterAnnotations()).isPresent() ? "1" : "0")
                + (mm.findAttribute(Attributes.annotationDefault()).isPresent() ? "1" : "0")
                + (callerSensitiveAnnotation() ? "1" : "0");
        }

        /** HotSpot honours {@code @CallerSensitive} in classes of the boot and the platform loader. */
        public boolean callerSensitiveAnnotation() {
            if (owner.loader() > 1) return false;
            return mm.findAttribute(Attributes.runtimeVisibleAnnotations()).map(a -> a.annotations().stream()
                .anyMatch(x -> x.className().stringValue().equals("Ljdk/internal/reflect/CallerSensitive;"))).orElse(false);
        }

        /** A frame HotSpot leaves out of stack traces: {@code @Hidden} in a class of the boot loader. */
        public boolean hiddenFrameAnnotation() {
            if (owner.loader() > 0) return false;
            return mm.findAttribute(Attributes.runtimeVisibleAnnotations()).map(a -> a.annotations().stream()
                .anyMatch(x -> x.className().stringValue().equals("Ljdk/internal/vm/annotation/Hidden;")
                    || x.className().stringValue().equals("Ljava/lang/invoke/LambdaForm$Hidden;"))).orElse(false);
        }

        boolean sameSig(MethodInfo o) {
            return name.equals(o.name) && desc.equals(o.desc);
        }

        @Override
        public String toString() {
            return key();
        }
    }

    public final class ClassInfo {
        public final String name;
        public final ClassModel cm;
        /** Not a class of the subject: from the JDK run-time image or from a library jar. */
        public final boolean fromJdk;
        /** The module of the JDK run-time image the class comes from, or null. */
        public String module;
        /** Generated for an invokedynamic call site (see {@link Desugar}); like a JVM hidden class. */
        public boolean hidden;
        /** A class the program defines at run time (see {@link Proxies}); {@code JVM.Class.runtime}. */
        public boolean runtime;
        /** For such a class: its class file cut at the entries with its name ({@link Proxies#pieces}). */
        public List<byte[]> definePieces;
        /** For a class the program made at run time and the converter learned (Transcriber.definedClasses):
         *  the name in its class file; the converter knows it under a name of its own. */
        public String definedAs;
        /** ... and how the program defined it: as a hidden class; as a nestmate of this class (else null). */
        public boolean definedHidden;
        public String definedHost;
        /** ... and by which of the JVM's loaders (0 boot, 1 platform, 2 application); -1: not such a class. */
        public int definedLoader = -1;
        /** ... with which other classes of one loader of the program's (a number; 0: by itself), and
         *  under which name the file was learned. */
        public int definedGroup;
        public String definedKey;
        /** For a proxy class: the interfaces it was generated for, in order, and its access flags. */
        public List<String> proxyInterfaces;
        public int proxyFlags;
        public final String superName;                       // null for Object
        public final List<String> interfaceNames = new ArrayList<>();
        public final boolean isInterface;
        public final boolean isAbstract;
        public final List<FieldInfo> ownInstance = new ArrayList<>();
        public final List<FieldInfo> ownStatic = new ArrayList<>();
        /** All declared fields, in class-file order (what reflection lists). */
        public final List<FieldInfo> declaredFields = new ArrayList<>();
        public final Map<String, MethodInfo> methods = new LinkedHashMap<>();

        /** The SourceFile attribute, or null. */
        public String sourceFile() {
            return cm.findAttribute(Attributes.sourceFile()).map(a -> a.sourceFile().stringValue()).orElse(null);
        }
        private List<FieldInfo> layout;
        private Set<String> supers;

        private RawAttrs rawAttrs;
        /** The class file. */
        byte[] bytes;

        /** The annotation attributes as the class file has them (see {@link RawAttrs}). */
        public RawAttrs rawAttrs() {
            if (rawAttrs == null) rawAttrs = new RawAttrs(bytes);
            return rawAttrs;
        }

        ClassInfo(ClassModel cm, boolean fromJdk) {
            this.cm = cm;
            this.fromJdk = fromJdk;
            this.name = cm.thisClass().asInternalName();
            this.superName = cm.superclass().map(ClassEntry::asInternalName).orElse(null);
            for (ClassEntry e : cm.interfaces()) interfaceNames.add(e.asInternalName());
            this.isInterface = cm.flags().has(AccessFlag.INTERFACE);
            this.isAbstract = cm.flags().has(AccessFlag.ABSTRACT);
            for (FieldModel fm : cm.fields()) {
                FieldInfo f = new FieldInfo(this, fm);
                (f.isStatic ? ownStatic : ownInstance).add(f);
                declaredFields.add(f);
            }
            for (MethodModel mm : cm.methods()) {
                MethodInfo m = new MethodInfo(this, mm);
                methods.put(m.name + ":" + m.desc, m);
            }
        }

        public MethodInfo declared(String name, String desc) {
            return methods.get(name + ":" + desc);
        }

        /**
         * What HotSpot stores in the field {@code modifiers} of the class's {@code java.lang.Class}
         * object ({@code InstanceKlass::compute_modifier_flags}): the access flags of the class,
         * or those of its own entry in its InnerClasses attribute; without ACC_SUPER.
         */
        public int modifiers() {
            int access = cm.flags().flagsMask();
            var inner = cm.findAttribute(Attributes.innerClasses());
            if (inner.isPresent()) {
                for (var ic : inner.get().classes()) {
                    if (ic.innerClass().asInternalName().equals(name)) {
                        access = ic.flagsMask();
                        break;
                    }
                }
            }
            return access & ~0x20 & 0xFFFF;
        }

        /**
         * The nest host (JVMS 5.4.4): the class named by the NestHost attribute if that class
         * is in the same run-time package and lists this class among its NestMembers;
         * otherwise the class itself.  Null if the named class is not available.
         */
        public String nestHost() {
            // (a class the program defined at run time as a nestmate of its lookup class)
            if (definedHost != null) {
                ClassInfo dh = get(definedHost);
                return dh == null ? null : dh.nestHost();
            }
            var nh = cm.findAttribute(Attributes.nestHost());
            if (nh.isEmpty()) return name;
            ClassInfo h = get(nh.get().nestHost().asInternalName());
            if (h == null) return null;
            if (!h.pkg().equals(pkg()) || h.loader() != loader()) return name;
            var nm = h.cm.findAttribute(Attributes.nestMembers());
            if (nm.isEmpty()) return name;
            for (var m : nm.get().nestMembers()) if (m.asInternalName().equals(name)) return h.name;
            return name;
        }

        /** The PermittedSubclasses attribute (internal names), or null if there is none or it is empty. */
        public List<String> permittedSubclasses() {
            var a = cm.findAttribute(Attributes.permittedSubclasses());
            if (a.isEmpty() || a.get().permittedSubclasses().isEmpty()) return null;
            List<String> out = new ArrayList<>();
            for (ClassEntry e : a.get().permittedSubclasses()) out.add(e.asInternalName());
            return out;
        }

        /**
         * The components of a record class, each {name, descriptor, signature or null, "1" if it
         * has run-time visible annotations else "0", the same for type annotations}; null for a
         * class that is not a record as HotSpot's InstanceKlass::is_record has it: a final class
         * with superclass java.lang.Record and a Record attribute.
         */
        public List<String[]> recordComponents() {
            var a = cm.findAttribute(Attributes.record());
            if (a.isEmpty() || (cm.flags().flagsMask() & 0x10) == 0) return null;
            if (cm.superclass().isEmpty() || !cm.superclass().get().asInternalName().equals("java/lang/Record")) return null;
            List<String[]> out = new ArrayList<>();
            for (var rc : a.get().components()) {
                out.add(new String[] {rc.name().stringValue(), rc.descriptor().stringValue(),
                    rc.findAttribute(Attributes.signature()).map(x -> x.signature().stringValue()).orElse(null),
                    rc.findAttribute(Attributes.runtimeVisibleAnnotations()).isPresent() ? "1" : "0",
                    rc.findAttribute(Attributes.runtimeVisibleTypeAnnotations()).isPresent() ? "1" : "0"});
            }
            return out;
        }

        /** The Signature attribute of the class, or null. */
        public String classSignature() {
            return cm.findAttribute(Attributes.signature()).map(a -> a.signature().stringValue()).orElse(null);
        }

        /**
         * The classes the InnerClasses attribute lists as members of this class, in the
         * attribute's order (what Class.getDeclaredClasses returns: JVM_GetDeclaredClasses).
         */
        public List<String> memberClasses() {
            List<String> out = new ArrayList<>();
            var inner = cm.findAttribute(Attributes.innerClasses());
            if (inner.isEmpty()) return out;
            for (var ic : inner.get().classes()) {
                if (ic.outerClass().isPresent() && ic.outerClass().get().asInternalName().equals(name)) {
                    out.add(ic.innerClass().asInternalName());
                }
            }
            return out;
        }

        /**
         * The classes of the NestMembers attribute that are available and have this class as
         * their nest host, in the attribute's order (JVM_GetNestMembers leaves out the others).
         */
        public List<String> nestMembers() {
            List<String> out = new ArrayList<>();
            var nm = cm.findAttribute(Attributes.nestMembers());
            if (nm.isEmpty()) return out;
            for (var m : nm.get().nestMembers()) {
                ClassInfo mc = get(m.asInternalName());
                if (mc != null && name.equals(mc.nestHost())) out.add(mc.name);
            }
            return out;
        }

        /** The version of the class file as Class.getClassFileVersion0 gives it: minor << 16 | major. */
        public int version() {
            return (cm.minorVersion() << 16) | cm.majorVersion();
        }

        /**
         * The class's own entry in its InnerClasses attribute: {outer class or null, simple name
         * or null}; null if there is none (HotSpot: InstanceKlass::find_inner_classes_attr).
         */
        public String[] innerEntry() {
            var inner = cm.findAttribute(Attributes.innerClasses());
            if (inner.isEmpty()) return null;
            for (var ic : inner.get().classes()) {
                if (ic.innerClass().asInternalName().equals(name)) {
                    return new String[] {ic.outerClass().map(ClassEntry::asInternalName).orElse(null),
                        ic.innerName().map(u -> u.stringValue()).orElse(null)};
                }
            }
            return null;
        }

        /**
         * The class that declares this one as a member, as Class.getDeclaringClass finds it
         * (HotSpot: InstanceKlass::compute_enclosing_class with inner_is_member), or null.
         * @throws IllegalStateException if the outer class does not list this class (the JVM
         *     throws IncompatibleClassChangeError then)
         */
        public String declaringClass() {
            String[] e = innerEntry();
            if (e == null || e[0] == null) return null;
            ClassInfo outer = get(e[0]);
            if (outer == null) throw new IllegalStateException("outer class not available: " + e[0]);
            boolean listed = false;
            var inner = outer.cm.findAttribute(Attributes.innerClasses());
            if (inner.isPresent()) {
                for (var ic : inner.get().classes()) {
                    if (ic.innerClass().asInternalName().equals(name)
                        && ic.outerClass().map(ClassEntry::asInternalName).orElse("").equals(e[0])) listed = true;
                }
            }
            if (!listed) throw new IllegalStateException(e[0] + " does not declare " + name);
            return e[0];
        }

        /** What {@code Class.getSimpleName()} returns for the class (Class.getSimpleName0). */
        public String simpleName() {
            boolean topLevel = enclosingMethod() == null && declaringClass() == null;
            if (topLevel) return name.substring(name.lastIndexOf('/') + 1);
            String[] e = innerEntry();
            return e == null || e[1] == null ? "" : e[1];
        }

        /** The EnclosingMethod attribute: {class, method name or null, descriptor or null}; or null. */
        public String[] enclosingMethod() {
            var em = cm.findAttribute(Attributes.enclosingMethod());
            if (em.isEmpty()) return null;
            return new String[] {em.get().enclosingClass().asInternalName(),
                em.get().enclosingMethod().map(nt -> nt.name().stringValue()).orElse(null),
                em.get().enclosingMethod().map(nt -> nt.type().stringValue()).orElse(null)};
        }

        /** The class this one was generated for (see {@link Desugar}), or itself. */
        public ClassInfo host() {
            int i = name.indexOf("$$Indy$");
            ClassInfo h = i < 0 ? null : get(name.substring(0, i));
            return h == null ? this : h;
        }

        /** Name of the class's module; empty for the unnamed module of the application. */
        public String moduleName() {
            ClassInfo h = host();
            if (h != this) return h.moduleName();
            if (name.startsWith("jvm2lean/")) return "java.base";
            return module == null ? "" : module;
        }

        /** The defining loader: 0 bootstrap, 1 platform, 2 application ({@code JVM.Class.loader}). */
        public int loader() {
            if (definedLoader >= 0) return definedLoader;
            String m = moduleName();
            if (m.isEmpty()) return 2;
            ClassLoader l = ModuleLayer.boot().findModule(m).map(Module::getClassLoader).orElse(null);
            if (l == null) return 0;
            return l == ClassLoader.getPlatformClassLoader() ? 1 : 2;
        }

        public ClassInfo superClass() {
            return superName == null ? null : get(superName);
        }

        public String pkg() {
            int i = name.lastIndexOf('/');
            return i < 0 ? "" : name.substring(0, i);
        }

        /** Instance fields in layout order: those of the superclass, then the declared ones in class-file order. */
        public List<FieldInfo> layout() {
            if (layout == null) {
                List<FieldInfo> l = new ArrayList<>();
                ClassInfo s = superClass();
                if (s != null) l.addAll(s.layout());
                l.addAll(ownInstance);
                layout = l;
            }
            return layout;
        }

        /** All proper supertypes (superclasses and, transitively, superinterfaces), by name, in a fixed order. */
        public Set<String> supers() {
            if (supers == null) {
                Set<String> s = new LinkedHashSet<>();
                if (superName != null) {
                    s.add(superName);
                    ClassInfo sc = superClass();
                    if (sc != null) s.addAll(sc.supers());
                }
                for (String i : interfaceNames) {
                    s.add(i);
                    ClassInfo ic = get(i);
                    if (ic != null) s.addAll(ic.supers());
                }
                supers = s;
            }
            return supers;
        }

        public boolean isSubOf(String other) {
            return name.equals(other) || supers().contains(other);
        }

        public MethodInfo clinit() {
            return declared("<clinit>", "()V");
        }

        /**
         * JVMS §5.5 step 7: what is initialised before this class, in order.  For a class: the
         * superclass, then the superinterfaces that declare at least one non-abstract, non-static
         * method, in the recursive enumeration of the directly implemented interfaces (each
         * interface after its own superinterfaces).  For an interface: nothing.
         */
        public List<String> initFirst() {
            List<String> out = new ArrayList<>();
            if (isInterface) return out;
            if (superName != null) out.add(superName);
            Set<String> seen = new LinkedHashSet<>();
            for (String i : interfaceNames) enumerate(i, seen);
            for (String i : seen) {
                ClassInfo ic = get(i);
                if (ic != null && ic.declaresDefault()) out.add(i);
            }
            return out;
        }

        private void enumerate(String iface, Set<String> seen) {
            ClassInfo ic = get(iface);
            if (ic != null) for (String j : ic.interfaceNames) enumerate(j, seen);
            seen.add(iface);
        }

        private boolean declaresDefault() {
            for (MethodInfo m : methods.values()) if (!m.isAbstract() && !m.isStatic()) return true;
            return false;
        }

        @Override
        public String toString() {
            return name;
        }
    }

    // ---- loading --------------------------------------------------------------------

    private final Map<String, byte[]> subject = new TreeMap<>();
    private final List<JarFile> jars = new ArrayList<>();
    private final Map<String, Optional<ClassInfo>> cache = new HashMap<>();
    private final Map<String, List<String>> pkgModules = new HashMap<>();
    private FileSystem jrt;

    public void addSubjectDir(Path classesDir) throws IOException {
        try (Stream<Path> s = Files.walk(classesDir)) {
            for (Path p : (Iterable<Path>) s.filter(x -> x.toString().endsWith(".class")).sorted()::iterator) {
                addSubjectBytes(Files.readAllBytes(p));
            }
        }
    }

    public void addSubjectBytes(byte[] bytes) {
        ClassModel cm = ClassFile.of().parse(bytes);
        if (!cm.isModuleInfo()) subject.put(cm.thisClass().asInternalName(), bytes);
    }

    /** A class generated for an invokedynamic call site of a class that is / is not part of the subject. */
    public ClassInfo addSynthetic(byte[] bytes, boolean fromJdk) {
        ClassInfo c = make(bytes, fromJdk);
        c.hidden = true;
        cache.put(c.name, Optional.of(c));
        return c;
    }

    private ClassInfo make(byte[] bytes, boolean fromJdk) {
        ClassInfo c = new ClassInfo(ClassFile.of().parse(bytes), fromJdk);
        c.bytes = bytes;
        return c;
    }

    /** A class the program defines at run time, generated beforehand (see {@link Proxies}). */
    public ClassInfo addRuntime(byte[] bytes) {
        return addRuntime(bytes, false);
    }

    /** ... {@code fromJdk}: it is a class of the JDK's own (not one made for the subject). */
    public ClassInfo addRuntime(byte[] bytes, boolean fromJdk) {
        ClassInfo c = make(bytes, fromJdk);
        c.runtime = true;
        cache.put(c.name, Optional.of(c));
        return c;
    }

    /** The class file of a class of the subject or of one of its libraries; null for any other class. */
    public byte[] libraryBytes(String internalName) {
        byte[] b = subject.get(internalName);
        if (b != null) return b;
        try {
            for (JarFile jf : jars) {
                var e = jf.getEntry(internalName + ".class");
                if (e != null) {
                    try (InputStream in = jf.getInputStream(e)) {
                        return in.readAllBytes();
                    }
                }
            }
        } catch (IOException e) {
            throw new java.io.UncheckedIOException(e);
        }
        return null;
    }

    /** A library the subject depends on: its classes are transcribed on demand, like the JDK's. */
    public void addJar(Path jar) throws IOException {
        jars.add(new JarFile(jar.toFile()));
    }

    public Set<String> subjectClassNames() {
        return subject.keySet();
    }

    private java.util.TreeMap<String, Integer> available;

    /**
     * Every class a class loader of the program's world can find, by internal name, with the
     * number of its defining loader (0 bootstrap, 1 platform, 2 application): the classes of
     * the run-time image, of the libraries and of the subject.
     */
    public synchronized java.util.SortedMap<String, Integer> available() {
        if (available == null) {
            java.util.TreeMap<String, Integer> out = new java.util.TreeMap<>();
            try {
                if (jrt == null) jrt = FileSystems.getFileSystem(URI.create("jrt:/"));
                List<Path> mods;
                try (Stream<Path> s = Files.list(jrt.getPath("modules"))) {
                    mods = s.sorted().toList();
                }
                for (Path m : mods) {
                    String module = m.getFileName().toString();
                    ClassLoader l = ModuleLayer.boot().findModule(module).map(Module::getClassLoader).orElse(null);
                    int loader = l == null ? 0 : l == ClassLoader.getPlatformClassLoader() ? 1 : 2;
                    try (Stream<Path> w = Files.walk(m)) {
                        for (Path f : (Iterable<Path>) w.filter(x -> x.toString().endsWith(".class"))::iterator) {
                            String n = m.relativize(f).toString();
                            n = n.substring(0, n.length() - 6);
                            if (!n.equals("module-info")) out.putIfAbsent(n, loader);
                        }
                    }
                }
            } catch (IOException e) {
                throw new java.io.UncheckedIOException(e);
            }
            for (JarFile jf : jars) {
                jf.stream().filter(e -> e.getName().endsWith(".class") && !e.getName().endsWith("module-info.class")
                        && !e.getName().startsWith("META-INF/"))
                    .forEach(e -> out.put(e.getName().substring(0, e.getName().length() - 6), 2));
            }
            for (String n : subject.keySet()) out.put(n, 2);
            available = out;
        }
        return available;
    }

    /** Internal names of the classes of module java.base in a package (internal name of the package). */
    public List<String> baseClassesIn(String pkg) {
        try {
            if (jrt == null) jrt = FileSystems.getFileSystem(URI.create("jrt:/"));
            Path dir = jrt.getPath("modules", "java.base", pkg);
            if (!Files.isDirectory(dir)) return List.of();
            try (Stream<Path> s = Files.list(dir)) {
                return s.map(x -> x.getFileName().toString()).filter(x -> x.endsWith(".class")).sorted()
                    .map(x -> pkg + "/" + x.substring(0, x.length() - 6)).toList();
            }
        } catch (IOException e) {
            throw new java.io.UncheckedIOException(e);
        }
    }

    public boolean isSubject(String name) {
        return subject.containsKey(name);
    }

    /** The class with this internal name, or null if it is in none of the sources. */
    public ClassInfo get(String name) {
        return cache.computeIfAbsent(name, this::load).orElse(null);
    }

    private Optional<ClassInfo> load(String n) {
        try {
            byte[] b = subject.get(n);
            if (b != null) return Optional.of(make(b, false));
            for (JarFile jf : jars) {
                var e = jf.getEntry(n + ".class");
                if (e != null) {
                    try (InputStream in = jf.getInputStream(e)) {
                        return Optional.of(make(in.readAllBytes(), true));
                    }
                }
            }
            if (jrt == null) jrt = FileSystems.getFileSystem(URI.create("jrt:/"));
            int slash = n.lastIndexOf('/');
            String pkg = slash < 0 ? "" : n.substring(0, slash).replace('/', '.');
            // jrt:/packages/<package> lists the modules that have classes in the package
            List<String> modules = pkgModules.computeIfAbsent(pkg, p -> {
                Path dir = jrt.getPath("packages", p);
                if (!Files.isDirectory(dir)) return List.of();
                try (Stream<Path> s = Files.list(dir)) {
                    return s.map(x -> x.getFileName().toString()).sorted().toList();
                } catch (IOException e) {
                    return List.of();
                }
            });
            for (String module : modules) {
                Path p = jrt.getPath("modules", module, n + ".class");
                if (Files.exists(p)) {
                    ClassInfo c = make(Files.readAllBytes(p), true);
                    c.module = module;
                    return Optional.of(c);
                }
            }
            return Optional.empty();
        } catch (IOException | IllegalArgumentException e) {
            return Optional.empty();
        }
    }

    // ---- static state the JVM sets up before the program runs ----------------------------

    /** module -> static fields ("owner.name:desc") written by code other than the owner's static initialiser. */
    private final Map<String, Set<String>> writtenOutsideClinit = new HashMap<>();

    private Set<String> scanModule(String module) {
        Set<String> out = new java.util.HashSet<>();
        try {
            if (jrt == null) jrt = FileSystems.getFileSystem(URI.create("jrt:/"));
            List<Path> files;
            try (Stream<Path> s = Files.walk(jrt.getPath("modules", module))) {
                files = s.filter(x -> x.toString().endsWith(".class")).sorted().toList();
            }
            List<ClassModel> models = new ArrayList<>();
            for (Path p : files) {
                ClassModel cm = ClassFile.of().parse(Files.readAllBytes(p));
                if (!cm.isModuleInfo()) models.add(cm);
            }
            // Part of a static initialiser: a private static method that is only called from the
            // static initialiser of its class, or from other such methods (static { init(); }).
            // callers: "owner.name:desc" of a private static method -> the methods that call it
            Map<String, Set<String>> callers = new HashMap<>();
            Set<String> privateStatic = new java.util.HashSet<>();
            for (ClassModel cm : models) {
                String cn = cm.thisClass().asInternalName();
                for (MethodModel mm : cm.methods()) {
                    String key = cn + "." + mm.methodName().stringValue() + ":" + mm.methodType().stringValue();
                    if (mm.flags().has(AccessFlag.PRIVATE) && mm.flags().has(AccessFlag.STATIC)) privateStatic.add(key);
                    if (mm.code().isEmpty()) continue;
                    for (var e : mm.code().get().elementList()) {
                        if (e instanceof java.lang.classfile.instruction.InvokeInstruction x) {
                            callers.computeIfAbsent(x.owner().asInternalName() + "." + x.name().stringValue() + ":"
                                + x.type().stringValue(), k -> new java.util.HashSet<>()).add(key);
                        } else if (e instanceof java.lang.classfile.instruction.InvokeDynamicInstruction x) {
                            // a method handed out as a method handle (a lambda's body, a method
                            // reference) can be called at any time
                            for (ConstantDesc a : x.bootstrapArgs()) {
                                if (a instanceof java.lang.constant.DirectMethodHandleDesc mh) {
                                    callers.computeIfAbsent(mh.owner().descriptorString().substring(1, mh.owner().descriptorString().length() - 1)
                                        + "." + mh.methodName() + ":" + mh.lookupDescriptor(), k -> new java.util.HashSet<>()).add("(method handle)");
                                }
                            }
                        } else if (e instanceof java.lang.classfile.instruction.ConstantInstruction.LoadConstantInstruction lc
                                && lc.constantValue() instanceof java.lang.constant.DirectMethodHandleDesc mh) {
                            callers.computeIfAbsent(mh.owner().descriptorString().substring(1, mh.owner().descriptorString().length() - 1)
                                + "." + mh.methodName() + ":" + mh.lookupDescriptor(), k -> new java.util.HashSet<>()).add("(method handle)");
                        }
                    }
                }
            }
            Set<String> initOnly = new java.util.HashSet<>();
            for (String m : privateStatic) {
                String owner = m.substring(0, m.indexOf('.'));
                if (callers.containsKey(m)) initOnly.add(m);
            }
            boolean changed = true;
            while (changed) {
                changed = false;
                for (String m : new ArrayList<>(initOnly)) {
                    String owner = m.substring(0, m.indexOf('.'));
                    for (String c : callers.get(m)) {
                        if (!c.equals(owner + ".<clinit>:()V") && !(initOnly.contains(c) && c.startsWith(owner + "."))) {
                            initOnly.remove(m);
                            changed = true;
                            break;
                        }
                    }
                }
            }
            for (ClassModel cm : models) {
                String writer = cm.thisClass().asInternalName();
                for (MethodModel mm : cm.methods()) {
                    if (mm.code().isEmpty()) continue;
                    String key = writer + "." + mm.methodName().stringValue() + ":" + mm.methodType().stringValue();
                    boolean clinit = mm.methodName().stringValue().equals("<clinit>") || initOnly.contains(key);
                    for (var e : mm.code().get().elementList()) {
                        if (!(e instanceof java.lang.classfile.instruction.FieldInstruction fi)) continue;
                        if (fi.opcode() != java.lang.classfile.Opcode.PUTSTATIC) continue;
                        ClassInfo ref = get(fi.owner().asInternalName());
                        if (ref == null) continue;
                        FieldInfo f = resolveField(ref, fi.name().stringValue(), fi.type().stringValue());
                        if (f == null) continue;
                        if (clinit && f.owner.name.equals(writer)) continue;
                        out.add(f.owner.name + "." + f.name + ":" + f.desc);
                    }
                }
            }
        } catch (IOException e) {
            throw new java.io.UncheckedIOException(e);
        }
        return out;
    }

    private Set<String> startup;

    /**
     * The classes a JVM of this JDK has initialised when it calls the main method of a program
     * (internal names), found by starting one on a program that does nothing, with the options
     * of the model's JVM (TRUST.md) and without a class-data archive, and reading its log of
     * class initialisation.  Null if that cannot be done.
     */
    public synchronized Set<String> initialisedAtStartup() {
        if (startup != null) return startup.isEmpty() ? null : startup;
        startup = new java.util.TreeSet<>();
        try {
            Process p = new ProcessBuilder(Path.of(System.getProperty("java.home"), "bin", "java").toString(),
                "-Xshare:off", "-XX:-ShowCodeDetailsInExceptionMessages", "-XX:-OmitStackTraceInFastThrow",
                "-XX:+UnlockExperimentalVMOptions", "-XX:-VMContinuations", "-Xlog:class+init=info:stdout",
                "-cp", System.getProperty("java.class.path"), "jvm2lean.Nop").redirectErrorStream(true).start();
            java.util.regex.Pattern init = java.util.regex.Pattern.compile("Initializing '([^']+)'");
            try (java.io.BufferedReader r = new java.io.BufferedReader(new java.io.InputStreamReader(p.getInputStream(),
                    java.nio.charset.StandardCharsets.UTF_8))) {
                for (String line; (line = r.readLine()) != null; ) {
                    java.util.regex.Matcher m = init.matcher(line);
                    if (m.find()) startup.add(m.group(1));
                }
            }
            if (p.waitFor() != 0 || !startup.contains("java/lang/Object")) startup.clear();
        } catch (IOException | InterruptedException e) {
            startup.clear();
        }
        return startup.isEmpty() ? null : startup;
    }

    /**
     * True if the value of this static field of a JDK class may have been set by the time a
     * program starts in a way the model does not know: the JVM itself sets it; or the class is
     * initialised when a JVM calls a program ({@link #initialisedAtStartup}) and code other than
     * its static initialiser assigns the field (JVM start-up runs a good part of java.base, and
     * the model's replay of it may not have taken every path the JVM's took).  A class that is
     * not initialised when the program starts has no state yet: assigning a static field
     * initialises its class (JVMS 5.5).
     */
    public boolean setBeforeProgram(FieldInfo f) {
        if (f.owner.module == null || !f.isStatic) return false;
        String key = f.owner.name + "." + f.name + ":" + f.desc;
        if (f.owner.name.equals("java/lang/System") && (f.name.equals("in") || f.name.equals("out") || f.name.equals("err"))) {
            return true;                              // assigned by native code during start-up
        }
        if (f.owner.name.equals("jdk/internal/misc/UnsafeConstants")) return true;   // injected by the JVM
        Set<String> atStartup = initialisedAtStartup();
        if (atStartup != null && !atStartup.contains(f.owner.name)) return false;
        return writtenOutsideClinit.computeIfAbsent(f.owner.module, this::scanModule).contains(key);
    }

    // ---- JVMS §5.4.3.2: field resolution --------------------------------------------

    /** Field lookup in C: declared; else in the direct superinterfaces (recursively); else in the superclass. */
    public FieldInfo resolveField(ClassInfo c, String name, String desc) {
        for (FieldInfo f : c.ownInstance) if (f.name.equals(name) && f.desc.equals(desc)) return f;
        for (FieldInfo f : c.ownStatic) if (f.name.equals(name) && f.desc.equals(desc)) return f;
        for (String i : c.interfaceNames) {
            ClassInfo ic = get(i);
            if (ic == null) continue;
            FieldInfo f = resolveField(ic, name, desc);
            if (f != null) return f;
        }
        ClassInfo s = c.superClass();
        return s == null ? null : resolveField(s, name, desc);
    }

    // ---- JVMS §5.4.3.3 / §5.4.3.4: method resolution --------------------------------

    /** All superinterfaces of {@code c} (direct and indirect, through superclasses too). */
    private Set<ClassInfo> superInterfaces(ClassInfo c) {
        Set<ClassInfo> out = new LinkedHashSet<>();
        for (String s : c.supers()) {
            ClassInfo k = get(s);
            if (k != null && k.isInterface) out.add(k);
        }
        return out;
    }

    /**
     * JVMS §5.4.3.3: the maximally-specific superinterface methods of C for a name and descriptor:
     * declared in a superinterface, neither private nor static, and not declared again in a
     * subinterface of that interface which is itself a superinterface of C.
     */
    public List<MethodInfo> maximallySpecific(ClassInfo c, String name, String desc) {
        List<MethodInfo> cands = new ArrayList<>();
        for (ClassInfo i : superInterfaces(c)) {
            MethodInfo m = i.declared(name, desc);
            if (m != null && !m.isPrivate() && !m.isStatic()) cands.add(m);
        }
        List<MethodInfo> out = new ArrayList<>();
        for (MethodInfo m : cands) {
            boolean shadowed = false;
            for (MethodInfo o : cands) {
                if (o != m && o.owner.supers().contains(m.owner.name)) shadowed = true;
            }
            if (!shadowed) out.add(m);
        }
        return out;
    }

    private MethodInfo fromSuperInterfaces(ClassInfo c, String name, String desc) {
        // "if the maximally-specific superinterface methods include exactly one method that does not
        // have its ACC_ABSTRACT flag set, then this method is chosen"
        List<MethodInfo> ms = maximallySpecific(c, name, desc);
        MethodInfo only = null;
        int concrete = 0;
        for (MethodInfo m : ms) {
            if (!m.isAbstract()) {
                concrete++;
                only = m;
            }
        }
        if (concrete == 1) return only;
        // "otherwise, if any superinterface of C declares a method with the name and descriptor that
        // has neither its ACC_PRIVATE flag nor its ACC_STATIC flag set, one of these is arbitrarily chosen"
        for (ClassInfo i : superInterfaces(c)) {
            MethodInfo m = i.declared(name, desc);
            if (m != null && !m.isPrivate() && !m.isStatic()) return m;
        }
        return null;
    }

    /** JVMS §5.4.3.3: method resolution in a class C (null if C is an interface or lookup fails). */
    public MethodInfo resolveMethod(ClassInfo c, String name, String desc) {
        if (c.isInterface) return null;
        for (ClassInfo k = c; k != null; k = k.superClass()) {
            MethodInfo m = k.declared(name, desc);
            if (m != null) return m;
        }
        return fromSuperInterfaces(c, name, desc);
    }

    /** JVMS §5.4.3.4: interface method resolution in an interface C. */
    public MethodInfo resolveInterfaceMethod(ClassInfo c, String name, String desc) {
        if (!c.isInterface) return null;
        MethodInfo m = c.declared(name, desc);
        if (m != null) return m;
        ClassInfo obj = get(OBJECT);
        MethodInfo o = obj == null ? null : obj.declared(name, desc);
        if (o != null && o.is(AccessFlag.PUBLIC) && !o.isStatic()) return o;
        return fromSuperInterfaces(c, name, desc);
    }

    // ---- JVMS §5.4.5: overriding ----------------------------------------------------

    private final Map<String, Boolean> overrideMemo = new HashMap<>();

    /** JVMS §5.4.5: can instance method mC override instance method mA? */
    public boolean canOverride(MethodInfo mC, MethodInfo mA) {
        if (!mC.sameSig(mA) || mC.isPrivate() || mC.isStatic() || mA.isStatic()) return false;
        if (mC == mA) return true;
        // No subclass condition: a method a class inherits from its superclass implements an
        // interface method although the superclass does not implement the interface.
        String key = mC.key() + ">" + mA.key();
        Boolean memo = overrideMemo.get(key);
        if (memo != null) return memo;
        boolean r;
        if (mA.is(AccessFlag.PUBLIC) || mA.is(AccessFlag.PROTECTED)) {
            r = true;
        } else if (mA.isPrivate()) {
            r = false;
        } else if (mA.owner.pkg().equals(mC.owner.pkg())) {
            r = true;                       // package access, same run-time package
        } else {
            // "there exists a method mB declared in a class B such that C is a subclass of B and B is a
            // subclass of A and mC can override mB and mB can override mA"
            r = false;
            boolean below = !mA.owner.isInterface && mC.owner.supers().contains(mA.owner.name);
            for (ClassInfo b = mC.owner.superClass(); below && b != null && b != mA.owner; b = b.superClass()) {
                MethodInfo mB = b.declared(mA.name, mA.desc);
                if (mB != null && !mB.isStatic() && canOverride(mC, mB) && canOverride(mB, mA)) {
                    r = true;
                    break;
                }
            }
        }
        overrideMemo.put(key, r);
        return r;
    }

    // ---- JVMS §5.4.6: method selection ----------------------------------------------

    /**
     * The method selected for a receiver of class C when the resolved method is mR; null if the
     * selected method is abstract or there is none (the JVM then throws AbstractMethodError or
     * IncompatibleClassChangeError).
     */
    public MethodInfo select(ClassInfo c, MethodInfo mR) {
        if (mR.isPrivate()) return mR;
        for (ClassInfo k = c; k != null; k = k.superClass()) {
            MethodInfo m = k.declared(mR.name, mR.desc);
            if (m != null && !m.isStatic() && canOverride(m, mR)) return m.isAbstract() ? null : m;
        }
        List<MethodInfo> ms = maximallySpecific(c, mR.name, mR.desc);
        MethodInfo only = null;
        int concrete = 0;
        for (MethodInfo m : ms) {
            if (!m.isAbstract()) {
                concrete++;
                only = m;
            }
        }
        return concrete == 1 ? only : null;
    }

    // ---- JVMS §6.5 invokespecial ----------------------------------------------------

    /**
     * The method {@code invokespecial} runs: {@code ref} is the class named by the instruction,
     * {@code mR} the resolved method, {@code current} the class containing the instruction.
     */
    public MethodInfo selectSpecial(ClassInfo current, ClassInfo ref, MethodInfo mR) {
        ClassInfo c = ref;
        if (!mR.name.equals("<init>") && !ref.isInterface && current.supers().contains(ref.name)
            && current.cm.flags().has(AccessFlag.SUPER)) {
            c = current.superClass();
        }
        if (c == null) return null;
        // 1. C declares an instance method with the same name and descriptor
        // 2. otherwise, if C is a class with a superclass, search the superclasses
        for (ClassInfo k = c; k != null; k = k.isInterface ? null : k.superClass()) {
            MethodInfo m = k.declared(mR.name, mR.desc);
            if (m != null && !m.isStatic()) return m.isAbstract() ? null : m;
        }
        // 3. otherwise, if C is an interface and Object declares a public instance method with that name
        if (c.isInterface) {
            ClassInfo obj = get(OBJECT);
            MethodInfo o = obj == null ? null : obj.declared(mR.name, mR.desc);
            if (o != null && o.is(AccessFlag.PUBLIC) && !o.isStatic()) return o;
        }
        // 4. otherwise, exactly one maximally-specific superinterface method that is not abstract
        List<MethodInfo> ms = maximallySpecific(c, mR.name, mR.desc);
        MethodInfo only = null;
        int concrete = 0;
        for (MethodInfo m : ms) {
            if (!m.isAbstract()) {
                concrete++;
                only = m;
            }
        }
        return concrete == 1 ? only : null;
    }
}
