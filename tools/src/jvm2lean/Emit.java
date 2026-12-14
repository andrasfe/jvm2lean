package jvm2lean;

import java.io.IOException;
import java.lang.constant.ClassDesc;
import java.lang.constant.ConstantDesc;
import java.lang.constant.MethodTypeDesc;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.stream.Stream;

import jvm2lean.Analysis.Status;
import jvm2lean.Classes.ClassInfo;
import jvm2lean.Classes.FieldInfo;
import jvm2lean.Ir.HandlerIr;
import jvm2lean.Ir.Ins;
import jvm2lean.Ir.MethodIr;

/** Writes the generated Lean sources, the text IR and the manifest. Output is deterministic. */
public final class Emit {
    private final Analysis an;
    private final Transcriber t;
    private final Path root;
    /** Method key -> reason, for methods whose lifting proof is known to fail (reported as unverified). */
    private final Map<String, String> excluded;
    /** Lift library methods too (by default only the subject's methods are lifted). */
    public boolean liftLibrary;
    /** If set, only methods whose key matches are lifted (for quick partial builds). */
    public java.util.regex.Pattern liftOnly;
    /** JDK and library methods whose key matches are lifted too (the ones specifications reason about). */
    public java.util.regex.Pattern liftLib;
    /** The Lean package (module prefix and namespace) the program is written to: {@code Gen} for
     *  the subject, another name for a second codebase converted next to it. */
    public static String PKG = "Gen";

    /** Where the program's IR and manifest go: {@code out/gen}, or {@code out/gen-<package>}. */
    static String outDir() {
        return PKG.equals("Gen") ? "out/gen" : "out/gen-" + PKG;
    }
    private final Map<String, String> classNs = new HashMap<>();
    private final Map<String, String> methodNs = new HashMap<>();
    private final Map<String, String> codeModule = new HashMap<>();
    private final Map<String, String> liftStatus = new TreeMap<>();
    private final Map<String, int[]> liftLines = new TreeMap<>();
    private final Map<String, Integer> blockCounts = new TreeMap<>();
    private final Map<String, Lifter> lifters = new TreeMap<>();

    /** Rows of the method and class tables (must equal the row size of {@code JVM.tableGet}). */
    private static final int ROW = 64;
    /** Longest bytecode array written as one literal; also the size limit for lifting a method. */
    private static final int CODE_PART = 1500;
    /** Library classes are packed into code modules of about this many instructions. */
    private static final int LIB_MODULE_INSTRS = 12_000;

    private static final Set<String> KEYWORDS = Set.of(
        "end", "at", "from", "in", "do", "then", "else", "if", "open", "match", "with", "def", "theorem",
        "instance", "structure", "class", "where", "show", "have", "let", "import", "namespace", "section",
        "variable", "universe", "mutual", "private", "protected", "partial", "unsafe", "macro", "syntax",
        "notation", "prefix", "infix", "infixl", "infixr", "postfix", "deriving", "extends", "Type", "Prop",
        "Sort", "by", "calc", "for", "return", "try", "catch", "finally", "unless", "inductive", "abbrev",
        "example", "axiom", "opaque", "export", "local", "attribute", "nomatch", "nofun", "using", "fun",
        "public", "meta", "module", "noncomputable", "scoped", "elab", "mut", "break", "continue", "rec",
        "suffices", "obtain", "exists", "forall", "code", "method", "id", "step", "conc", "len", "sim", "St",
        "correct", "this", "hnd", "true", "false", "init", "run");

    public Emit(Analysis an, Path root, Map<String, String> excluded) {
        this.an = an;
        this.t = an.t;
        this.root = root;
        this.excluded = excluded;
        assignNames();
    }

    private static String sanitize(String s) {
        StringBuilder sb = new StringBuilder();
        for (char c : s.toCharArray()) {
            if (c == '/' || c == '.') sb.append('_');
            else if (c == '$') sb.append("_S_");
            else if (Character.isLetterOrDigit(c) && c < 128 || c == '_') sb.append(c);
            else sb.append("_u").append(Integer.toHexString(c)).append('_');
        }
        return sb.toString();
    }

    private static String mangleDesc(String desc) {
        return sanitize(desc.replace("(", "").replace(")", "_").replace("[", "A").replace(";", ""));
    }

    private static String baseName(MethodIr m) {
        if (m.name.equals("<init>")) return "new";
        if (m.name.equals("<clinit>")) return "clinit";
        return sanitize(m.name);
    }

    private void assignNames() {
        Map<String, String> seenLower = new HashMap<>();
        Map<String, Map<String, Integer>> nameCount = new HashMap<>();
        for (MethodIr m : an.program) {
            if (m == null || !m.inProgram) continue;
            nameCount.computeIfAbsent(m.owner, k -> new HashMap<>()).merge(baseName(m).toLowerCase(), 1, Integer::sum);
        }
        for (String owner : an.classOrder) {
            if (owner == null) continue;
            String ns = sanitize(owner);
            if (!ns.contains("_")) ns = "C_" + ns;          // a class in the default package
            // module files live on possibly case-insensitive file systems
            String base = ns;
            int k = 1;
            while (seenLower.containsKey(ns.toLowerCase())) ns = base + "_" + (++k);
            seenLower.put(ns.toLowerCase(), owner);
            classNs.put(owner, ns);
        }
        for (MethodIr m : an.program) {
            if (m == null || !m.inProgram) continue;
            String mn = baseName(m);
            if (nameCount.get(m.owner).get(mn.toLowerCase()) > 1) mn = mn + "_" + mangleDesc(m.desc);
            if (KEYWORDS.contains(mn) || Character.isDigit(mn.charAt(0))) mn = "m_" + mn;
            // Any Java method name may be a Lean keyword or tactic name (`repeat`, `initialize`,
            // `exact`, ...): always write the name in French quotes, which makes it an identifier.
            methodNs.put(m.key(), "«" + mn + "»");
        }
    }

    /** Fully qualified Lean namespace of a method, e.g. {@code Gen.Foo.bar}. */
    public String leanName(String key) {
        MethodIr m = an.methods.get(key);
        return PKG + "." + classNs.get(m.owner) + "." + methodNs.get(m.key());
    }

    private static void write(Path p, String s) throws IOException {
        Files.createDirectories(p.getParent());
        Files.writeString(p, s, StandardCharsets.UTF_8);
    }

    private static void clean(Path dir) throws IOException {
        if (!Files.isDirectory(dir)) return;
        try (Stream<Path> s = Files.list(dir)) {
            for (Path p : (Iterable<Path>) s::iterator) {
                if (p.toString().endsWith(".lean")) Files.delete(p);
            }
        }
    }

    private boolean lifted(MethodIr m) {
        if (liftOnly != null && !liftOnly.matcher(m.key()).find()) return false;
        return m.inProgram && !m.isNative
            && (!m.fromJdk || liftLibrary || liftLib != null && liftLib.matcher(m.key()).find());
    }

    // ---- values ---------------------------------------------------------------------

    /** The zero of a field's type as a Lean {@code Value}. */
    private static String zero(String desc) {
        switch (Ir.kindOf(desc)) {
            case 'I': return ".int 0#32";
            case 'J': return ".long 0#64";
            case 'F': return ".float 0#32";
            case 'D': return ".double 0#64";
            default: return ".ref .null";
        }
    }

    private static String zeroText(String desc) {
        return String.valueOf(Ir.kindOf(desc));
    }

    /** Initial value of a static field (JVMS 5.5 step 6): its ConstantValue, else zero. Strings are separate. */
    private static String staticInit(FieldInfo f, boolean text) {
        ConstantDesc c = f.constant;
        if (c instanceof Integer i) return text ? "I:" + i : ".int " + Ir.lit32(i);
        if (c instanceof Long l) return text ? "J:" + l : ".long " + Ir.lit64(l);
        if (c instanceof Float x) {
            int b = Float.floatToIntBits(x);
            return text ? "F:" + b : ".float " + Ir.bits32(b);
        }
        if (c instanceof Double x) {
            long b = Double.doubleToLongBits(x);
            return text ? "D:" + b : ".double " + Ir.bits64(b);
        }
        return text ? zeroText(f.desc) : zero(f.desc);
    }

    /**
     * The classes of the program that a class file names: as classes in its constant pool
     * (for an array type, the class of its elements), and in every descriptor there — in the
     * order of the pool, each once.
     */
    private List<Integer> namedClasses(ClassInfo c) {
        java.util.LinkedHashSet<Integer> out = new java.util.LinkedHashSet<>();
        java.util.regex.Pattern inDescriptor = java.util.regex.Pattern.compile("L([^;<>()\\[.]+);");
        for (java.lang.classfile.constantpool.PoolEntry e : c.cm.constantPool()) {
            List<String> names = new ArrayList<>();
            if (e instanceof java.lang.classfile.constantpool.ClassEntry ce) {
                String n = ce.asInternalName();
                if (!n.startsWith("[")) names.add(n);
                else {
                    java.util.regex.Matcher m = inDescriptor.matcher(n);
                    if (m.find()) names.add(m.group(1));
                }
            } else if (e instanceof java.lang.classfile.constantpool.Utf8Entry u) {
                String s = u.stringValue();
                if (s.matches("\\(?[\\[BCDFIJSZVL][^ ]*")) {
                    java.util.regex.Matcher m = inDescriptor.matcher(s);
                    while (m.find()) names.add(m.group(1));
                }
            }
            for (String n : names) {
                if (t.classes.get(n) != null && t.programClasses.contains(n)) out.add(an.cls(n));
            }
        }
        return new ArrayList<>(out);
    }

    private String classLean(String cn) {
        ClassInfo c = t.classes.get(cn);
        StringBuilder sb = new StringBuilder("{ name := ").append(Ir.leanString(c.definedAs != null ? c.definedAs : cn));
        if (!c.isInterface && c.superName != null && t.programClasses.contains(c.superName)) {
            sb.append(", super := some ").append(an.cls(c.superName));
        }
        if (c.isInterface) sb.append(", isInterface := true");
        if (c.hidden || c.definedHidden) sb.append(", hidden := true");
        if (c.runtime) sb.append(", runtime := true");
        sb.append(", supers := [");
        boolean first = true;
        for (String s : c.supers()) {
            if (!t.programClasses.contains(s)) continue;
            sb.append(first ? "" : ", ").append(an.cls(s));
            first = false;
        }
        sb.append("], fields := #[");
        first = true;
        for (FieldInfo f : c.layout()) {
            sb.append(first ? "" : ", ").append(zero(f.desc));
            first = false;
        }
        sb.append("]");
        if (!c.layout().isEmpty()) {
            sb.append(", fieldNames := [");
            first = true;
            for (FieldInfo f : c.layout()) {
                sb.append(first ? "" : ", ").append(Ir.leanString(f.name));
                first = false;
            }
            sb.append("]");
        }
        Map<String, String> vt = t.vtables.get(cn);
        if (vt != null && !vt.isEmpty()) {
            sb.append(", vtable := [");
            first = true;
            for (Map.Entry<String, String> e : vt.entrySet()) {
                sb.append(first ? "" : ", ").append("(").append(an.method(e.getKey())).append(", ")
                    .append(an.method(e.getValue())).append(")");
                first = false;
            }
            sb.append("]");
        }
        if (t.clinitKey(c) != null) sb.append(", clinit := some ").append(an.method(t.clinitKey(c)));
        if (!c.ownStatic.isEmpty()) {
            sb.append(", statics := #[");
            first = true;
            for (FieldInfo f : c.ownStatic) {
                sb.append(first ? "" : ", ").append(staticInit(f, false));
                first = false;
            }
            sb.append("]");
            StringBuilder ss = new StringBuilder();
            for (int i = 0; i < c.ownStatic.size(); i++) {
                if (c.ownStatic.get(i).constant instanceof String s && Ir.wellFormed(s)) {
                    ss.append(ss.length() == 0 ? "" : ", ").append("(").append(i).append(", ").append(Ir.leanString(s)).append(")");
                }
            }
            if (ss.length() > 0) sb.append(", staticStrings := [").append(ss).append("]");
            StringBuilder su = new StringBuilder();
            for (int i = 0; i < c.ownStatic.size(); i++) {
                if (c.ownStatic.get(i).constant instanceof String s && !Ir.wellFormed(s)) {
                    su.append(su.length() == 0 ? "" : ", ").append("(").append(i).append(", ").append(Ir.leanUnits(s)).append(")");
                }
            }
            if (su.length() > 0) sb.append(", staticUnits := [").append(su).append("]");
        }
        List<String> init = initFirst(c);
        if (!init.isEmpty()) {
            sb.append(", initFirst := [");
            first = true;
            for (String s : init) {
                sb.append(first ? "" : ", ").append(an.cls(s));
                first = false;
            }
            sb.append("]");
        }
        if (!c.ownStatic.isEmpty()) {
            sb.append(", staticNames := [");
            first = true;
            for (FieldInfo f : c.ownStatic) {
                sb.append(first ? "" : ", ").append(Ir.leanString(f.name));
                first = false;
            }
            sb.append("]");
        }
        sb.append(", modifiers := ").append(c.modifiers());
        if (c.loader() != 0) sb.append(", loader := ").append(c.loader());
        if (!c.moduleName().equals("java.base")) sb.append(", module := ").append(Ir.leanString(c.moduleName()));
        return sb.append(" }").toString();
    }

    /** The type of a field as a {@code JVM.Ty} (text or Lean), or "-" / "none" if its class is not in the program. */
    private String fieldTy(FieldInfo f, boolean text) {
        String base = Ir.baseClass(f.desc);
        if (base != null && !t.programClasses.contains(base)) return text ? "-" : "none";
        return text ? Ir.textTy(f.desc, an) : "some (" + Ir.leanTy(f.desc, an) + ")";
    }

    /** A type descriptor as a {@code JVM.Ty} (text or Lean), or "-" / "none" if its class is not in the program. */
    private String descTy(String desc, boolean text) {
        String base = Ir.baseClass(desc);
        if (base != null && !t.programClasses.contains(base)) return text ? "-" : "none";
        return text ? Ir.textTy(desc, an) : "some (" + Ir.leanTy(desc, an) + ")";
    }

    /**
     * Class ids of the named classes: as text ({@code " 3 - 7"}, {@code -} for a class that is not
     * part of the program) or as a Lean list of {@code Option Nat}.
     */
    private String idList(List<String> names, boolean text) {
        StringBuilder sb = new StringBuilder(text ? "" : "[");
        for (String n : names) {
            boolean in = t.programClasses.contains(n);
            if (text) sb.append(' ').append(in ? String.valueOf(an.cls(n)) : "-");
            else sb.append(sb.length() == 1 ? "" : ", ").append(in ? "some " + an.cls(n) : "none");
        }
        return text ? sb.toString() : sb.append("]").toString();
    }

    /**
     * Can reflection call the method: it is part of the program, or it is abstract and every
     * class that may be instantiated has its selection for it (a call selects by the receiver).
     */
    private boolean callable(MethodIr ir) {
        return ir != null && (ir.inProgram || (ir.isAbstract && t.isVirtualRoot(ir.key())));
    }

    /**
     * The constant-pool entries the annotation attributes of a class refer to: {index, kind,
     * value as text (a string in hex, a number in decimal, a float or double by its bits)}.
     * An entry of another kind, or a string that is not well-formed UTF-16, has no row.
     */
    private List<String[]> cpEntries(ClassInfo c) {
        List<String[]> out = new ArrayList<>();
        var cp = c.cm.constantPool();
        for (int i : c.rawAttrs().refs) {
            if (i <= 0 || i >= cp.size()) continue;
            var e = cp.entryByIndex(i);
            if (e instanceof java.lang.classfile.constantpool.Utf8Entry u) {
                if (Ir.wellFormed(u.stringValue())) out.add(new String[] {String.valueOf(i), "u", u.stringValue()});
            } else if (e instanceof java.lang.classfile.constantpool.IntegerEntry x) {
                out.add(new String[] {String.valueOf(i), "i", String.valueOf(x.intValue())});
            } else if (e instanceof java.lang.classfile.constantpool.LongEntry x) {
                out.add(new String[] {String.valueOf(i), "j", String.valueOf(x.longValue())});
            } else if (e instanceof java.lang.classfile.constantpool.FloatEntry x) {
                out.add(new String[] {String.valueOf(i), "f", Integer.toUnsignedString(Float.floatToRawIntBits(x.floatValue()))});
            } else if (e instanceof java.lang.classfile.constantpool.DoubleEntry x) {
                out.add(new String[] {String.valueOf(i), "d", Long.toUnsignedString(Double.doubleToRawLongBits(x.doubleValue()))});
            }
        }
        for (String[] e : out) if (e[1].equals("u")) e[2] = Ir.hex(e[2]);
        return out;
    }

    /** A list of bytes as a Lean term: from a string of hexadecimal digits (a string literal is
     *  one token; a list literal of a hundred thousand numbers is a term Lean cannot elaborate). */
    private static String leanBytes(byte[] bs) {
        if (bs.length == 0) return "[]";
        StringBuilder sb = new StringBuilder("(JVM.bytesOfHex \"");
        for (byte b : bs) sb.append(Character.forDigit((b >> 4) & 0xF, 16)).append(Character.forDigit(b & 0xF, 16));
        return sb.append("\".toList)").toString();
    }

    private String tyList(List<String> descs, boolean text) {
        if (text) {
            if (descs.isEmpty()) return ".";
            StringBuilder sb = new StringBuilder();
            for (String d : descs) sb.append(sb.length() == 0 ? "" : ",").append(descTy(d, true));
            return sb.toString();
        }
        StringBuilder sb = new StringBuilder("[");
        for (String d : descs) sb.append(sb.length() == 1 ? "" : ", ").append(descTy(d, false));
        return sb.append("]").toString();
    }

    /** HotSpot's fieldDescriptor::is_trusted_final: a final field that is static or of a record or hidden class. */
    private static boolean trustedFinal(ClassInfo c, FieldInfo f) {
        boolean isFinal = (f.flags & 0x10) != 0;
        boolean record = "java/lang/Record".equals(c.superName);
        return isFinal && (f.isStatic || record || c.hidden);
    }

    /**
     * The nest host of a class that is not its own nest host: its class id, or {@code -} if it
     * is not part of the program.  Null for a class that is its own host.
     */
    private String nestHostOf(ClassInfo c) {
        String h = c.hidden ? c.host().name : c.nestHost();
        if (h != null && h.equals(c.name)) return null;
        return h != null && t.programClasses.contains(h) ? String.valueOf(an.cls(h)) : "-";
    }

    /**
     * What the class file says about the nesting of a class ({@code JVM.Meta}): {id of the
     * declaring class, simple name, id of the class of the EnclosingMethod attribute, name and
     * descriptor of that method}; each null if absent.  Classes generated for invokedynamic
     * call sites have none (a JVM hidden class has no such attributes).
     */
    private String[] nesting(ClassInfo c) {
        String[] out = new String[5];
        if (c.hidden) return out;
        String[] e = c.innerEntry();
        try {
            String d = c.declaringClass();
            if (d != null && t.programClasses.contains(d)) out[0] = String.valueOf(an.cls(d));
        } catch (IllegalStateException ex) {
            // Class.getDeclaringClass would throw IncompatibleClassChangeError: no entry, and the
            // natives that would consult it are unsupported for this class... which the model
            // cannot express per class; such class files do not come from javac
            throw new IllegalStateException("class file with inconsistent InnerClasses attributes: " + ex.getMessage());
        }
        if (e != null && e[1] != null) out[1] = e[1];
        String[] em = c.enclosingMethod();
        if (em != null && t.programClasses.contains(em[0])) {
            out[2] = String.valueOf(an.cls(em[0]));
            out[3] = em[1];
            out[4] = em[2];
        }
        return out;
    }

    /** (class, "values:()[L...;", method) for every enum class of the program: {@code JVM.Meta.declared}. */
    private List<String[]> enumValues() {
        List<String[]> out = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null) continue;
            ClassInfo c = t.classes.get(cn);
            Classes.MethodInfo v = c.declared("values", "()[L" + cn + ";");
            if (v == null || !v.isStatic()) continue;
            MethodIr m = an.methods.get(v.key());
            if (m != null && m.inProgram) out.add(new String[] {String.valueOf(an.cls(cn)), "values:()[L" + cn + ";", String.valueOf(m.id)});
        }
        // the methods of the model's class for method handles that its natives call
        ClassInfo handles = t.programClasses.contains(Transcriber.MODEL_HANDLES) ? t.classes.get(Transcriber.MODEL_HANDLES) : null;
        if (handles != null) {
            for (Classes.MethodInfo hm : handles.methods.values()) {
                MethodIr m = an.methods.get(hm.key());
                if (m != null && m.inProgram && !m.isNative) {
                    out.add(new String[] {String.valueOf(an.cls(handles.name)), hm.name + ":" + hm.desc, String.valueOf(m.id)});
                }
            }
        }
        // the method of the model's class for class loaders that its natives call
        ClassInfo loading = t.programClasses.contains(Transcriber.MODEL_LOADING) ? t.classes.get(Transcriber.MODEL_LOADING) : null;
        if (loading != null) {
            Classes.MethodInfo dm = loading.declared("duplicate", "(Ljava/lang/ClassLoader;Ljava/lang/String;I)V");
            MethodIr m = dm == null ? null : an.methods.get(dm.key());
            if (m != null && m.inProgram) out.add(new String[] {String.valueOf(an.cls(loading.name)), dm.name + ":" + dm.desc, String.valueOf(m.id)});
        }
        // ... of its class for the JVM's account of itself
        ClassInfo management = t.programClasses.contains(Transcriber.MODEL_MANAGEMENT) ? t.classes.get(Transcriber.MODEL_MANAGEMENT) : null;
        if (management != null) {
            for (Classes.MethodInfo hm : management.methods.values()) {
                MethodIr m = an.methods.get(hm.key());
                if (m != null && m.inProgram && !m.isNative && (hm.name.equals("threadInfos") || hm.name.equals("threadDump"))) {
                    out.add(new String[] {String.valueOf(an.cls(management.name)), hm.name + ":" + hm.desc, String.valueOf(m.id)});
                }
            }
        }
        // ... and of its class for the references a collection has cleared
        ClassInfo refs = t.programClasses.contains(Transcriber.MODEL_REFS) ? t.classes.get(Transcriber.MODEL_REFS) : null;
        if (refs != null) {
            for (Classes.MethodInfo cm : refs.methods.values()) {
                MethodIr m = an.methods.get(cm.key());
                if (m != null && m.inProgram && !m.isNative && !cm.name.startsWith("<") && !cm.name.equals("finalizerThread")) {
                    out.add(new String[] {String.valueOf(an.cls(refs.name)), cm.name + ":" + cm.desc, String.valueOf(m.id)});
                }
            }
        }
        // the methods of the model's networking class that its natives call
        ClassInfo net = t.programClasses.contains(Transcriber.MODEL_NET) ? t.classes.get(Transcriber.MODEL_NET) : null;
        if (net != null) {
            for (Classes.MethodInfo nm : net.methods.values()) {
                MethodIr m = an.methods.get(nm.key());
                if (m != null && m.inProgram && !m.isNative) {
                    out.add(new String[] {String.valueOf(an.cls(net.name)), nm.name + ":" + nm.desc, String.valueOf(m.id)});
                }
            }
        }
        // the methods of the start-up class that the model's native methods call
        for (Map.Entry<String, String> hm : Boot.HELPERS.entrySet()) {
            MethodIr m = an.methods.get(Boot.CLASS + "." + hm.getKey() + ":" + hm.getValue());
            if (m != null && m.inProgram) {
                out.add(new String[] {String.valueOf(an.cls(Boot.CLASS)), hm.getKey() + ":" + hm.getValue(), String.valueOf(m.id)});
            }
        }
        return out;
    }

    /** The line number table of a method for the model's instruction indices: index, line,
     *  index, line, ... (a new pair where the line changes); empty without line numbers. */
    private static List<Integer> lineTable(MethodIr m) {
        List<Integer> out = new ArrayList<>();
        int cur = -1;
        for (int i = 0; i < m.code.size(); i++) {
            int l = m.code.get(i).line;
            if (l != cur && l >= 0) {
                out.add(i);
                out.add(l);
            }
            if (l >= 0) cur = l;
        }
        return out;
    }

    /** Per class of the program: its id and the line tables of its methods ("name:descriptor" -> table). */
    private Map<Integer, Map<String, List<Integer>>> lineTables() {
        Map<Integer, Map<String, List<Integer>>> out = new TreeMap<>();
        for (MethodIr m : an.program) {
            if (m == null || !m.inProgram || m.isNative) continue;
            ClassInfo c = t.classes.get(m.owner);
            if (c == null || c.hidden) continue;
            List<Integer> lt = lineTable(m);
            if (!lt.isEmpty()) out.computeIfAbsent(an.cls(m.owner), k -> new TreeMap<>()).put(m.name + ":" + m.desc, lt);
        }
        return out;
    }

    /** The bytecode indices of a method's instructions, for the model's instruction indices:
     *  index, bytecode index, ... (the instructions the model adds have none). */
    private static List<Integer> bciTable(MethodIr m) {
        List<Integer> out = new ArrayList<>();
        for (int i = 0; i < m.code.size(); i++) {
            int b = m.code.get(i).bci;
            if (b >= 0) {
                out.add(i);
                out.add(b);
            }
        }
        return out;
    }

    /** Per class of the program that is not the JDK's: its id and the bytecode-index tables of
     *  its methods ("name:descriptor" -> table). */
    private Map<Integer, Map<String, List<Integer>>> bciTables() {
        Map<Integer, Map<String, List<Integer>>> out = new TreeMap<>();
        for (MethodIr m : an.program) {
            if (m == null || !m.inProgram || m.isNative) continue;
            ClassInfo c = t.classes.get(m.owner);
            if (c == null || c.hidden || c.fromJdk) continue;
            List<Integer> bt = bciTable(m);
            if (!bt.isEmpty()) out.computeIfAbsent(an.cls(m.owner), k -> new TreeMap<>()).put(m.name + ":" + m.desc, bt);
        }
        return out;
    }

    /** Classes whose constants describe the platform the JDK was built for. */
    private static final List<String> PLATFORM_CONSTANTS = List.of("sun/nio/fs/UnixConstants");

    /** The {@code int} constants of {@link #PLATFORM_CONSTANTS}: {"class.field", value}. */
    private List<String[]> platformConstants() {
        List<String[]> out = new ArrayList<>();
        for (String cn : PLATFORM_CONSTANTS) {
            ClassInfo c = t.classes.get(cn);
            if (c == null) continue;
            for (java.lang.classfile.FieldModel f : c.cm.fields()) {
                if (!f.fieldType().stringValue().equals("I")) continue;
                f.findAttribute(java.lang.classfile.Attributes.constantValue()).ifPresent(a ->
                    out.add(new String[] {cn + "." + f.fieldName().stringValue(), String.valueOf(a.constant().constantValue())}));
            }
        }
        // how this JDK's platform names a native library (System.mapLibraryName, a constant of
        // the JDK's libjava): 0 lib<name>.so, 1 lib<name>.dylib, 2 <name>.dll
        String lib = System.mapLibraryName("x");
        out.add(new String[] {"java/lang/System.mapLibraryName", lib.equals("libx.dylib") ? "1" : lib.equals("x.dll") ? "2" : "0"});
        return out;
    }

    /**
     * What the modules of the program's classes export, as their descriptors say: {module,
     * package, the modules it is exported to separated by commas ("" for all)}; and which
     * modules each reads in the JDK's own module graph: {module, modules separated by commas}.
     */
    private List<String[]> moduleExports() {
        List<String[]> out = new ArrayList<>();
        for (String mn : programModules()) {
            ModuleLayer.boot().findModule(mn).ifPresent(m -> {
                if (m.getDescriptor() == null) return;
                for (var ex : new java.util.TreeSet<>(m.getDescriptor().exports())) {
                    out.add(new String[] {mn, ex.source(), String.join(",", new java.util.TreeSet<>(ex.targets()))});
                }
            });
        }
        return out;
    }

    private List<String[]> moduleReads() {
        List<String[]> out = new ArrayList<>();
        for (String mn : programModules()) {
            ModuleLayer.boot().configuration().findModule(mn).ifPresent(rm -> {
                java.util.TreeSet<String> reads = new java.util.TreeSet<>();
                for (var r : rm.reads()) reads.add(r.name());
                out.add(new String[] {mn, String.join(",", reads)});
            });
        }
        return out;
    }

    /** The packages (with dots) of the program's classes that the boot loader defines, each with its module. */
    private java.util.SortedMap<String, String> bootPackages() {
        java.util.TreeMap<String, String> out = new java.util.TreeMap<>();
        for (String cn : an.classOrder) {
            if (cn == null) continue;
            ClassInfo c = t.classes.get(cn);
            if (c.hidden || c.runtime || c.loader() != 0 || c.moduleName().isEmpty() || cn.indexOf('/') < 0) continue;
            out.put(cn.substring(0, cn.lastIndexOf('/')).replace('/', '.'), c.moduleName());
        }
        return out;
    }

    private java.util.SortedSet<String> programModules() {
        java.util.TreeSet<String> ms = new java.util.TreeSet<>();
        for (String cn : an.classOrder) if (cn != null && !t.classes.get(cn).moduleName().isEmpty()) ms.add(t.classes.get(cn).moduleName());
        return ms;
    }

    /** The methods that are native in their class file and have a body in the model (the
     *  translator's replacement): their frames are those of native methods. */
    private List<String[]> nativeFrames() {
        List<String[]> out = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null) continue;
            for (Classes.MethodInfo m : t.classes.get(cn).methods.values()) {
                MethodIr ir = an.methods.get(m.key());
                if (ir != null && ir.inProgram && !ir.isNative && m.is(java.lang.reflect.AccessFlag.NATIVE)) {
                    out.add(new String[] {String.valueOf(an.cls(cn)), m.name + ":" + m.desc});
                }
            }
        }
        return out;
    }

    /** The classes of the program whose objects wait for a finalizer ({@code JVM.Meta.finalizes}), in a program with finalizers: their ids. */
    private List<String> finalizing() {
        List<String> out = new ArrayList<>();
        if (!t.finalizers) return out;
        for (String cn : an.classOrder) {
            if (cn != null && t.hasFinalizer(t.classes.get(cn))) out.add(String.valueOf(an.cls(cn)));
        }
        return out;
    }

    /** The methods of the program whose frames stack traces leave out: {class id, "name:descriptor"}. */
    private List<String[]> hiddenFrames() {
        List<String[]> out = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null) continue;
            for (Classes.MethodInfo m : t.classes.get(cn).methods.values()) {
                MethodIr ir = an.methods.get(m.key());
                if (ir != null && ir.inProgram && m.hiddenFrameAnnotation()) {
                    out.add(new String[] {String.valueOf(an.cls(cn)), m.name + ":" + m.desc});
                }
            }
        }
        return out;
    }

    private List<String> initFirst(ClassInfo c) {
        List<String> out = new ArrayList<>();
        for (String s : c.initFirst()) if (t.programClasses.contains(s)) out.add(s);
        return out;
    }

    private String classText(String cn) {
        ClassInfo c = t.classes.get(cn);
        StringBuilder sb = new StringBuilder();
        // (a class the program defines at run time has a name of the translator's as well, which
        // its methods' keys carry: a frame's method leads to its class by it)
        if (c.definedAs != null && !c.definedAs.equals(cn)) sb.append("alias ").append(an.cls(cn)).append(' ').append(Ir.hex(cn)).append('\n');
        sb.append("class ").append(an.cls(cn)).append(' ').append(Ir.hex(c.definedAs != null ? c.definedAs : cn)).append('\n');
        sb.append("super ").append(!c.isInterface && c.superName != null && t.programClasses.contains(c.superName)
            ? String.valueOf(an.cls(c.superName)) : "-");
        sb.append("\ninterface ").append(c.isInterface ? 1 : 0);
        sb.append("\nhidden ").append(c.hidden || c.definedHidden ? 1 : 0);
        if (c.runtime) {
            sb.append("\nruntime 1\ndefine");
            for (byte[] piece : c.definePieces) sb.append(' ').append(piece.length == 0 ? "-" : java.util.HexFormat.of().formatHex(piece));
            if (c.definedAs != null) {
                sb.append("\nrefs");
                for (int r : namedClasses(c)) sb.append(' ').append(r);
                sb.append("\ngroup ").append(c.definedGroup).append("\nkey ").append(c.definedKey);
            }
            if (c.proxyInterfaces != null) sb.append("\nproxy ").append(c.proxyFlags).append(idList(c.proxyInterfaces, true));
        }
        sb.append("\nsupers");
        for (String s : c.supers()) if (t.programClasses.contains(s)) sb.append(' ').append(an.cls(s));
        sb.append("\nfields");
        for (FieldInfo f : c.layout()) sb.append(' ').append(zeroText(f.desc));
        sb.append("\nfieldnames");
        for (FieldInfo f : c.layout()) sb.append(' ').append(Ir.hex(f.name));
        sb.append("\nvtable");
        Map<String, String> vt = t.vtables.get(cn);
        if (vt != null) {
            for (Map.Entry<String, String> e : vt.entrySet()) {
                sb.append(' ').append(an.method(e.getKey())).append(':').append(an.method(e.getValue()));
            }
        }
        sb.append("\nclinit ");
        sb.append(t.clinitKey(c) != null ? String.valueOf(an.method(t.clinitKey(c))) : "-");
        sb.append("\nstatics");
        for (FieldInfo f : c.ownStatic) sb.append(' ').append(staticInit(f, true));
        sb.append("\nsstr");
        for (int i = 0; i < c.ownStatic.size(); i++) {
            if (c.ownStatic.get(i).constant instanceof String s && Ir.wellFormed(s)) sb.append(' ').append(i).append(':').append(Ir.hex(s));
            if (c.ownStatic.get(i).constant instanceof String s && !Ir.wellFormed(s)) {
                sb.append(' ').append(i).append('=').append(Ir.hexUnits(s));
            }
        }
        sb.append("\ninitfirst");
        for (String s : initFirst(c)) sb.append(' ').append(an.cls(s));
        sb.append("\nstaticnames");
        for (FieldInfo f : c.ownStatic) sb.append(' ').append(Ir.hex(f.name));
        sb.append("\nmodifiers ").append(c.modifiers());
        sb.append("\nloader ").append(c.loader());
        sb.append("\nmodule ").append(Ir.hex(c.moduleName()));
        sb.append("\nclassflags ").append(c.cm.flags().flagsMask() & 0xFFFF);
        for (FieldInfo f : c.declaredFields) {
            sb.append("\nfield ").append(Ir.hex(f.name)).append(' ').append(fieldTy(f, true)).append(' ')
                .append(f.flags & 0x50DF).append(' ').append(trustedFinal(c, f) ? 1 : 0).append(' ')
                .append(f.signature == null ? "null" : Ir.hex(f.signature)).append(' ').append(f.annotated ? 1 : 0);
        }
        if (!c.hidden) {
            for (Classes.MethodInfo m : c.methods.values()) {
                MethodIr ir = an.methods.get(m.key());
                java.lang.constant.MethodTypeDesc mt = java.lang.constant.MethodTypeDesc.ofDescriptor(m.desc);
                sb.append("\nexec ").append(Ir.hex(m.name)).append(' ').append(callable(ir) ? String.valueOf(ir.id) : "-")
                    .append(' ').append(m.reflectedModifiers()).append(' ').append(descTy(mt.returnType().descriptorString(), true)).append(' ');
                sb.append(tyList(mt.parameterList().stream().map(d -> d.descriptorString()).toList(), true)).append(' ');
                sb.append(tyList(m.exceptions(), true)).append(' ');
                sb.append(m.signature() == null ? "null" : Ir.hex(m.signature())).append(' ').append(m.annotationFlags());
            }
        }
        if (!c.interfaceNames.isEmpty()) sb.append("\ninterfaces").append(idList(c.interfaceNames, true));
        sb.append("\nclassversion ").append(Integer.toUnsignedString(c.version()));
        if (!c.hidden) {
            if (c.permittedSubclasses() != null) sb.append("\npermitted").append(idList(c.permittedSubclasses(), true));
            if (c.recordComponents() != null) {
                sb.append("\nrecord");
                for (String[] rc : c.recordComponents()) {
                    sb.append("\ncomponent ").append(Ir.hex(rc[0])).append(' ').append(descTy(rc[1], true)).append(' ')
                        .append(rc[2] == null ? "null" : Ir.hex(rc[2])).append(' ').append(rc[3]).append(' ').append(rc[4]);
                }
            }
            if (c.classSignature() != null) sb.append("\nclasssig ").append(Ir.hex(c.classSignature()));
            if (!c.memberClasses().isEmpty()) sb.append("\nmembers").append(idList(c.memberClasses(), true));
            if (!c.nestMembers().isEmpty()) sb.append("\nnestmembers").append(idList(c.nestMembers(), true));
        }
        if (!c.hidden) {
            for (Map.Entry<String, byte[]> e : c.rawAttrs().raw.entrySet()) {
                sb.append("\nraw ").append(Ir.hex(e.getKey())).append(' ').append(java.util.HexFormat.of().formatHex(e.getValue()));
            }
            for (String[] e : cpEntries(c)) sb.append("\ncp ").append(e[0]).append(' ').append(e[1]).append(' ').append(e[2]);
            int slot = 0;
            for (Classes.MethodInfo m : c.methods.values()) {
                if (m.methodParameters() != null) {
                    sb.append("\nmparams ").append(slot);
                    for (Object[] mp : m.methodParameters()) {
                        sb.append(' ').append(paramName(mp[0]) == null ? "-" : Ir.hex(paramName(mp[0]))).append(':').append(mp[1]);
                    }
                }
                slot++;
            }
        }
        String nh = nestHostOf(c);
        if (nh != null) sb.append("\nnesthost ").append(nh);
        String[] n = nesting(c);
        if (n[0] != null) sb.append("\ndeclaring ").append(n[0]);
        if (n[1] != null) sb.append("\nsimplename ").append(Ir.hex(n[1]));
        if (n[2] != null) sb.append("\nenclosing ").append(n[2]).append(n[3] == null ? "" : " " + Ir.hex(n[3]) + " " + Ir.hex(n[4]));
        return sb.append("\nendclass\n").toString();
    }

    private String methodLean(MethodIr m) {
        StringBuilder c = new StringBuilder();
        c.append("\nnamespace ").append(methodNs.get(m.key())).append("\n");
        c.append("/-- Bytecode of `").append(m.key()).append("`. -/\n");
        if (m.code.size() <= CODE_PART) {
            c.append("def code : Array JVM.Instr := #[");
            for (int i = 0; i < m.code.size(); i++) {
                c.append(i == 0 ? "\n  " : ",\n  ").append(m.code.get(i).lean(an));
            }
            c.append("]\n");
        } else {
            // a very long array literal exceeds Lean's recursion limits: write it in parts
            int parts = (m.code.size() + CODE_PART - 1) / CODE_PART;
            for (int k = 0; k < parts; k++) {
                c.append("def code_p").append(k).append(" : Array JVM.Instr := #[");
                for (int i = k * CODE_PART; i < Math.min(m.code.size(), (k + 1) * CODE_PART); i++) {
                    c.append(i == k * CODE_PART ? "\n  " : ",\n  ").append(m.code.get(i).lean(an));
                }
                c.append("]\n");
            }
            c.append("def code : Array JVM.Instr := ");
            for (int k = 0; k < parts; k++) c.append(k == 0 ? "" : " ++ ").append("code_p").append(k);
            c.append("\n");
        }
        c.append("def method : JVM.Method := { name := ").append(Ir.leanString(m.key()))
            .append(", maxLocals := ").append(m.maxLocals).append(", code := code");
        if (!m.handlers.isEmpty()) {
            c.append(", handlers := [");
            boolean first = true;
            for (HandlerIr h : m.handlers) {
                c.append(first ? "" : ", ").append("{ start := ").append(h.start()).append(", stop := ").append(h.stop())
                    .append(", target := ").append(h.target()).append(", catchType := ")
                    .append(h.catchType() == null ? "none" : "some " + an.cls(h.catchType())).append(" }");
                first = false;
            }
            c.append("]");
        }
        c.append(m.isNative ? ", native := true" : "").append(" }\n");
        c.append("/-- Method id in `" + PKG + ".Prog`. -/\nabbrev id : Nat := ").append(m.id).append("\n");
        c.append("end ").append(methodNs.get(m.key())).append("\n");
        return c.toString();
    }

    public void writeAll(String subjectLabel) throws IOException {
        Path gen = root.resolve(PKG);
        clean(gen.resolve("Code"));
        clean(gen.resolve("Lift"));
        clean(gen.resolve("Closed"));
        clean(gen.resolve("Classes"));
        Map<String, List<MethodIr>> byClass = new LinkedHashMap<>();
        for (MethodIr m : an.program) if (m != null && m.inProgram) byClass.computeIfAbsent(m.owner, k -> new ArrayList<>()).add(m);
        String banner = "/- Generated by jvm2lean from " + subjectLabel + ". DO NOT EDIT. -/\n";

        // ---- deep embedding: one module per subject class, library classes packed into modules
        List<String> codeModules = new ArrayList<>();
        StringBuilder lib = null;
        int libInstrs = 0;
        int libIndex = 0;
        for (Map.Entry<String, List<MethodIr>> e : byClass.entrySet()) {
            String ns = classNs.get(e.getKey());
            StringBuilder c = new StringBuilder("\nnamespace " + PKG + ".").append(ns).append("\n");
            int instrs = 0;
            for (MethodIr m : e.getValue()) {
                c.append(methodLean(m));
                instrs += m.code.size();
            }
            c.append("\nend " + PKG + ".").append(ns).append("\n");
            if (!e.getValue().get(0).fromJdk) {
                write(gen.resolve("Code").resolve(ns + ".lean"), banner + "import JVM.Instr\n" + c);
                codeModules.add(PKG + ".Code." + ns);
                codeModule.put(e.getKey(), PKG + ".Code." + ns);
            } else {
                if (lib == null) lib = new StringBuilder(banner).append("import JVM.Instr\n");
                lib.append(c);
                libInstrs += instrs;
                codeModule.put(e.getKey(), PKG + ".Code.Lib" + libIndex);
                if (libInstrs >= LIB_MODULE_INSTRS) {
                    write(gen.resolve("Code").resolve("Lib" + libIndex + ".lean"), lib.toString());
                    codeModules.add(PKG + ".Code.Lib" + libIndex);
                    libIndex++;
                    lib = null;
                    libInstrs = 0;
                }
            }
        }
        if (lib != null) {
            write(gen.resolve("Code").resolve("Lib" + libIndex + ".lean"), lib.toString());
            codeModules.add(PKG + ".Code.Lib" + libIndex);
        }

        // ---- lifted form + proofs
        List<String> liftModules = new ArrayList<>();
        for (Map.Entry<String, List<MethodIr>> e : byClass.entrySet()) {
            String ns = classNs.get(e.getKey());
            StringBuilder l = new StringBuilder(banner);
            l.append("import JVM.Tactics\nimport ").append(codeModule.get(e.getKey())).append("\n\nopen JVM\n\n");
            l.append("set_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n");
            l.append("set_option maxRecDepth 100000\nset_option maxHeartbeats 2000000\n\n");
            l.append("namespace " + PKG + ".").append(ns).append("\n");
            int line = (int) l.chars().filter(ch -> ch == '\n').count() + 1;
            boolean any = false;
            for (MethodIr m : e.getValue()) {
                if (m.isNative) {
                    liftStatus.put(m.key(), m.isModelled ? "native (implemented by the model)" : "native (not modelled)");
                    continue;
                }
                if (!lifted(m)) {
                    liftStatus.put(m.key(), "library method (transcribed, not lifted)");
                    continue;
                }
                if (excluded.containsKey(m.key())) {
                    liftStatus.put(m.key(), "failed: " + excluded.get(m.key()));
                    continue;
                }
                String body;
                try {
                    if (m.code.size() > CODE_PART) throw new Lifter.LiftFailure("method too large (" + m.code.size() + " instructions)");
                    Lifter lf = null;
                    body = null;
                    for (int level = 0; body == null; level++) {
                        try {
                            lf = new Lifter(m, an, level);
                            lf.analyse();
                            body = lf.emit();
                        } catch (Lifter.LiftFailure ex) {
                            // cut the code into smaller blocks and try again
                            if (!ex.getMessage().contains("too large") || level + 1 >= Lifter.LEVELS) throw ex;
                        }
                    }
                    blockCounts.put(m.key(), lf.blockCount());
                    lifters.put(m.key(), lf);
                } catch (Lifter.LiftFailure ex) {
                    liftStatus.put(m.key(), "not lifted: " + ex.getMessage());
                    continue;
                }
                String text = "\nnamespace " + methodNs.get(m.key()) + "\n" + body + "end " + methodNs.get(m.key()) + "\n";
                int n = (int) text.chars().filter(ch -> ch == '\n').count();
                liftLines.put(m.key(), new int[] {line, line + n});
                line += n;
                l.append(text);
                liftStatus.put(m.key(), "lifted");
                any = true;
            }
            l.append("\nend " + PKG + ".").append(ns).append("\n");
            if (any) {
                write(gen.resolve("Lift").resolve(ns + ".lean"), l.toString());
                liftModules.add(PKG + ".Lift." + ns);
            }
        }

        // ---- class table, in rows
        int nClasses = an.classOrder.size();
        int classRows = (nClasses + ROW - 1) / ROW;
        for (int r = 0; r < classRows; r++) {
            // (a class with some hundred constants of its own is a deep term: the Xerces table of names)
            StringBuilder c = new StringBuilder(banner).append("import JVM.Instr\n\nset_option maxRecDepth 100000\n\nnamespace " + PKG + "\n\n");
            c.append("def classRow").append(r).append(" : Array (Option JVM.Class) := #[");
            for (int i = r * ROW; i < Math.min(nClasses, (r + 1) * ROW); i++) {
                String cn = an.classOrder.get(i);
                c.append(i == r * ROW ? "\n  " : ",\n  ").append(cn == null ? "none" : "some " + classLean(cn));
            }
            c.append("]\n\nend " + PKG + "\n");
            write(gen.resolve("Classes").resolve("C" + r + ".lean"), c.toString());
        }

        // ---- program.  Its tables are in modules of their own (Gen/Meta): Lean checks each in a
        // process of its own, which bounds the memory any one of them needs.
        StringBuilder metaImports = new StringBuilder();
        StringBuilder p = new StringBuilder(banner).append("import JVM.Native\n");
        for (int r = 0; r < classRows; r++) p.append("import " + PKG + ".Classes.C").append(r).append("\n");
        p.append("%%META_IMPORTS%%");
        p.append("\nnamespace " + PKG + "\n\n");
        int nMethods = an.program.size();
        int methodRows = (nMethods + ROW - 1) / ROW;
        StringBuilder mm = new StringBuilder(banner).append("import JVM.Instr\n");
        for (String mod : codeModules) mm.append("import ").append(mod).append("\n");
        mm.append("\nnamespace " + PKG + "\n\n");
        for (int r = 0; r < methodRows; r++) {
            mm.append("def methodRow").append(r).append(" : Array (Option JVM.Method) := #[");
            for (int i = r * ROW; i < Math.min(nMethods, (r + 1) * ROW); i++) {
                MethodIr m = an.program.get(i);
                mm.append(i == r * ROW ? "" : ", ");
                mm.append(m != null && m.inProgram ? "some " + classNs.get(m.owner) + "." + methodNs.get(m.key()) + ".method" : "none");
            }
            mm.append("]\n");
        }
        mm.append("\n/-- All methods, by method id, in rows of ").append(ROW).append(". -/\n");
        mm.append("def methodTable : Array (Array (Option JVM.Method)) := #[");
        for (int r = 0; r < methodRows; r++) mm.append(r == 0 ? "" : ", ").append("methodRow").append(r);
        mm.append("]\n\nend " + PKG + "\n");
        write(gen.resolve("Meta").resolve("Methods.lean"), mm.toString());
        metaImports.append("import " + PKG + ".Meta.Methods\n");
        p.append("/-- All classes, by class id, in rows of ").append(ROW).append(". -/\n");
        p.append("def classTable : Array (Array (Option JVM.Class)) := #[");
        for (int r = 0; r < classRows; r++) p.append(r == 0 ? "" : ", ").append("classRow").append(r);
        p.append("]\n\n");
        // reflective data natives use, as association lists (in pieces: Lean elaborates a long
        // literal slowly)
        List<String> ev = new ArrayList<>();
        for (String[] e : enumValues()) ev.add("(" + e[0] + ", " + Ir.leanString(e[1]) + ", " + e[2] + ")");
        List<String> dc = new ArrayList<>();
        List<String> sn = new ArrayList<>();
        List<String> en = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null) continue;
            String[] n = nesting(t.classes.get(cn));
            int id = an.cls(cn);
            if (n[0] != null) dc.add("(" + id + ", " + n[0] + ")");
            if (n[1] != null) sn.add("(" + id + ", " + Ir.leanString(n[1]) + ")");
            if (n[2] != null) {
                en.add("(" + id + ", " + n[2] + ", "
                    + (n[3] == null ? "none" : "some (" + Ir.leanString(n[3]) + ", " + Ir.leanString(n[4]) + ")") + ")");
            }
        }
        List<String> nhs = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null) continue;
            String nh = nestHostOf(t.classes.get(cn));
            if (nh != null) nhs.add("(" + an.cls(cn) + ", " + (nh.equals("-") ? "none" : "some " + nh) + ")");
        }
        List<String> ifs = new ArrayList<>(), perm = new ArrayList<>(), recs = new ArrayList<>(), csig = new ArrayList<>(),
            mems = new ArrayList<>(), nms = new ArrayList<>(), vers = new ArrayList<>();
        Map<Integer, Integer> versionCount = new TreeMap<>();
        for (String cn : an.classOrder) if (cn != null) versionCount.merge(t.classes.get(cn).version(), 1, Integer::sum);
        int commonVersion = 0;
        for (Map.Entry<Integer, Integer> e : versionCount.entrySet()) {
            if (commonVersion == 0 || e.getValue() > versionCount.get(commonVersion)) commonVersion = e.getKey();
        }
        for (String cn : an.classOrder) {
            if (cn == null) continue;
            ClassInfo c = t.classes.get(cn);
            int id = an.cls(cn);
            if (!c.interfaceNames.isEmpty()) {
                StringBuilder row = new StringBuilder("(" + id + ", [");
                for (String i : c.interfaceNames) row.append(row.charAt(row.length() - 1) == '[' ? "" : ", ").append(an.cls(i));
                ifs.add(row.append("])").toString());
            }
            // (the 32 bits as a natural number: a preview class file has the minor version 65535)
            if (c.version() != commonVersion) vers.add("(" + id + ", " + Integer.toUnsignedString(c.version()) + ")");
            if (c.hidden) continue;
            if (c.permittedSubclasses() != null) perm.add("(" + id + ", " + idList(c.permittedSubclasses(), false) + ")");
            if (c.recordComponents() != null) {
                StringBuilder row = new StringBuilder("(" + id + ", [");
                for (String[] rc : c.recordComponents()) {
                    row.append(row.charAt(row.length() - 1) == '[' ? "" : ", ").append("{ name := ").append(Ir.leanString(rc[0]))
                        .append(", ty := ").append(descTy(rc[1], false))
                        .append(", signature := ").append(rc[2] == null ? "none" : "some " + Ir.leanString(rc[2]))
                        .append(", annotated := ").append(rc[3].equals("1")).append(", typeAnnotated := ").append(rc[4].equals("1")).append(" }");
                }
                recs.add(row.append("])").toString());
            }
            if (c.classSignature() != null) csig.add("(" + id + ", " + Ir.leanString(c.classSignature()) + ")");
            if (!c.memberClasses().isEmpty()) mems.add("(" + id + ", " + idList(c.memberClasses(), false) + ")");
            if (!c.nestMembers().isEmpty()) nms.add("(" + id + ", " + idList(c.nestMembers(), false) + ")");
        }
        StringBuilder shape = new StringBuilder(banner).append("import JVM.Native\n\nset_option maxRecDepth 100000\n\nnamespace " + PKG + "\n\n");
        table(shape, "interfacesTable", "Nat × List Nat", ifs);
        table(shape, "permittedTable", "Nat × List (Option Nat)", perm);
        table(shape, "recordsTable", "Nat × List JVM.RecordMeta", recs);
        table(shape, "classSigTable", "Nat × String", csig);
        table(shape, "memberClassesTable", "Nat × List (Option Nat)", mems);
        table(shape, "nestMembersTable", "Nat × List (Option Nat)", nms);
        table(shape, "classVersionTable", "Nat × Nat", vers);
        List<String> defs = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null || !t.classes.get(cn).runtime) continue;
            StringBuilder row = new StringBuilder("(" + an.cls(cn) + ", [");
            boolean firstPiece = true;
            for (byte[] piece : t.classes.get(cn).definePieces) {
                row.append(firstPiece ? "" : ", ").append(leanBytes(piece));
                firstPiece = false;
            }
            defs.add(row.append("])").toString());
        }
        table(shape, "definableTable", "Nat × List (List Nat)", defs);
        List<String> refRows = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null || t.classes.get(cn).definedAs == null) continue;
            StringBuilder row = new StringBuilder("(" + an.cls(cn) + ", [");
            boolean firstRef = true;
            for (int r : namedClasses(t.classes.get(cn))) {
                row.append(firstRef ? "" : ", ").append(r);
                firstRef = false;
            }
            refRows.add(row.append("])").toString());
        }
        table(shape, "refsTable", "Nat × List Nat", refRows);
        List<String> groupRows = new ArrayList<>();
        List<String> keyRows = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null || t.classes.get(cn).definedAs == null) continue;
            groupRows.add("(" + an.cls(cn) + ", " + t.classes.get(cn).definedGroup + ")");
            keyRows.add("(" + an.cls(cn) + ", " + Ir.leanString(t.classes.get(cn).definedKey) + ")");
        }
        table(shape, "groupTable", "Nat × Nat", groupRows);
        table(shape, "learnedKeyTable", "Nat × String", keyRows);
        List<String> prox = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null || t.classes.get(cn).proxyInterfaces == null) continue;
            ClassInfo c = t.classes.get(cn);
            StringBuilder row = new StringBuilder("([");
            for (String i : c.proxyInterfaces) row.append(row.length() == 2 ? "" : ", ").append(an.cls(i));
            prox.add(row.append("], ").append(c.proxyFlags).append(", ").append(an.cls(cn)).append(")").toString());
        }
        table(shape, "proxiesTable", "List Nat × Nat × Nat", prox);
        List<String> raws = new ArrayList<>(), cps = new ArrayList<>(), mps = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null || t.classes.get(cn).hidden) continue;
            ClassInfo c = t.classes.get(cn);
            int id = an.cls(cn);
            if (!c.rawAttrs().raw.isEmpty()) {
                StringBuilder row = new StringBuilder("(" + id + ", [");
                for (Map.Entry<String, byte[]> e : c.rawAttrs().raw.entrySet()) {
                    row.append(row.charAt(row.length() - 1) == '[' ? "" : ", ").append("(").append(Ir.leanString(e.getKey())).append(", ")
                        .append(leanBytes(e.getValue())).append(")");
                }
                raws.add(row.append("])").toString());
            }
            List<String[]> ces = cpEntries(c);
            if (!ces.isEmpty()) {
                StringBuilder row = new StringBuilder("(" + id + ", [");
                var cp = c.cm.constantPool();
                for (String[] e : ces) {
                    String v = switch (e[1]) {
                        case "u" -> ".utf8 " + Ir.leanString(((java.lang.classfile.constantpool.Utf8Entry) cp.entryByIndex(Integer.parseInt(e[0]))).stringValue());
                        case "i" -> ".int (" + e[2] + ")";
                        case "j" -> ".long (" + e[2] + ")";
                        case "f" -> ".float " + e[2];
                        default -> ".double " + e[2];
                    };
                    row.append(row.charAt(row.length() - 1) == '[' ? "" : ", ").append("(").append(e[0]).append(", ").append(v).append(")");
                }
                cps.add(row.append("])").toString());
            }
            int slot = 0;
            for (Classes.MethodInfo m : c.methods.values()) {
                if (m.methodParameters() != null) {
                    StringBuilder row = new StringBuilder("((" + id + ", " + slot + "), [");
                    for (Object[] mp : m.methodParameters()) {
                        row.append(row.charAt(row.length() - 1) == '[' ? "" : ", ").append("(")
                            .append(paramName(mp[0]) == null ? "none" : "some " + Ir.leanString(paramName(mp[0])))
                            .append(", ").append(mp[1]).append(")");
                    }
                    mps.add(row.append("])").toString());
                }
                slot++;
            }
        }
        table(shape, "rawAttrTable", "Nat × List (String × List Nat)", raws);
        table(shape, "cpTable", "Nat × List (Nat × JVM.CpEntry)", cps);
        table(shape, "methodParamsTable", "(Nat × Nat) × List (Option String × Nat)", mps);
        shape.append("/-- The class-file version of all classes that are not in `classVersionTable`. -/\n");
        shape.append("def commonClassVersion : Nat := ").append(Integer.toUnsignedString(commonVersion)).append("\n\n");
        write(gen.resolve("Meta").resolve("Shape.lean"), shape.append("end " + PKG + "\n").toString());
        metaImports.append("import " + PKG + ".Meta.Shape\n");
        StringBuilder nest = new StringBuilder(banner).append("namespace " + PKG + "\n\n");
        table(nest, "nestHostTable", "Nat × Option Nat", nhs);
        table(nest, "enumValuesTable", "Nat × String × Nat", ev);
        table(nest, "declaringTable", "Nat × Nat", dc);
        table(nest, "simpleNameTable", "Nat × String", sn);
        table(nest, "enclosingTable", "Nat × Nat × Option (String × String)", en);
        write(gen.resolve("Meta").resolve("Nesting.lean"), nest.append("end " + PKG + "\n").toString());
        metaImports.append("import " + PKG + ".Meta.Nesting\n");
        List<String> fl = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null) continue;
            ClassInfo c = t.classes.get(cn);
            if (c.declaredFields.isEmpty() || c.hidden) continue;
            StringBuilder row = new StringBuilder("(").append(an.cls(cn)).append(", [");
            boolean firstF = true;
            for (FieldInfo f : c.declaredFields) {
                row.append(firstF ? "" : ", ").append("{ name := ").append(Ir.leanString(f.name)).append(", ty := ").append(fieldTy(f, false))
                    .append(", modifiers := ").append(f.flags & 0x50DF).append(", trustedFinal := ").append(trustedFinal(c, f))
                    .append(", signature := ").append(f.signature == null ? "none" : "some " + Ir.leanString(f.signature))
                    .append(", annotated := ").append(f.annotated).append(" }");
                firstF = false;
            }
            fl.add(row.append("])").toString());
        }
        tableModules(banner, gen, metaImports, p, "Fields", "fieldsTable", "Nat × List JVM.FieldMeta", fl, 30);
        // methods and constructors as reflection lists them: one module per 150 classes
        List<String> ex = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null) continue;
            ClassInfo c = t.classes.get(cn);
            if (c.methods.isEmpty() || c.hidden) continue;
            StringBuilder row = new StringBuilder("(").append(an.cls(cn)).append(", [");
            boolean firstM = true;
            for (Classes.MethodInfo m : c.methods.values()) {
                MethodIr ir = an.methods.get(m.key());
                java.lang.constant.MethodTypeDesc mt = java.lang.constant.MethodTypeDesc.ofDescriptor(m.desc);
                String fl3 = m.annotationFlags();
                row.append(firstM ? "" : ", ").append("{ name := ").append(Ir.leanString(m.name))
                    .append(", id := ").append(callable(ir) ? "some " + ir.id : "none")
                    .append(", params := ").append(tyList(mt.parameterList().stream().map(d -> d.descriptorString()).toList(), false))
                    .append(", ret := ").append(descTy(mt.returnType().descriptorString(), false))
                    .append(", exceptions := ").append(tyList(m.exceptions(), false))
                    .append(", modifiers := ").append(m.reflectedModifiers())
                    .append(", signature := ").append(m.signature() == null ? "none" : "some " + Ir.leanString(m.signature()))
                    .append(", annotated := ").append(fl3.charAt(0) == '1').append(", paramAnnotated := ").append(fl3.charAt(1) == '1')
                    .append(", hasDefault := ").append(fl3.charAt(2) == '1')
                    .append(fl3.charAt(3) == '1' ? ", callerSensitive := true" : "").append(" }");
                firstM = false;
            }
            ex.add(row.append("])").toString());
        }
        int execMods = Math.max(1, (ex.size() + 149) / 150);
        for (int k = 0; k < execMods; k++) {
            StringBuilder em = new StringBuilder(banner).append("import JVM.Native\n\nnamespace " + PKG + "\n\n");
            List<String> part = ex.subList(k * 150, Math.min(ex.size(), (k + 1) * 150));
            for (int q = 0; q * 15 < part.size(); q++) {
                em.append("def execs").append(k).append("_").append(q).append(" : List (Nat × List JVM.ExecMeta) := [")
                    .append(String.join(", ", part.subList(q * 15, Math.min(part.size(), (q + 1) * 15)))).append("]\n");
            }
            em.append("def execs").append(k).append(" : List (Nat × List JVM.ExecMeta) := ");
            for (int q = 0; q * 15 < part.size(); q++) em.append(q == 0 ? "" : " ++ ").append("execs").append(k).append("_").append(q);
            if (part.isEmpty()) em.append("[]");
            em.append("\n\nend " + PKG + "\n");
            write(gen.resolve("Meta").resolve("E" + k + ".lean"), em.toString());
        }
        // contents of resources of the run-time image, in a module of their own
        StringBuilder rm = new StringBuilder(banner).append("namespace " + PKG + "\n\n");
        List<String[]> rc = resourceContents();
        for (int k = 0; k < rc.size(); k++) {
            rm.append("def imageData").append(k).append(" : String × String × String :=\n  (").append(Ir.leanString(rc.get(k)[0]))
                .append(", ").append(Ir.leanString(rc.get(k)[1])).append(", \"").append(rc.get(k)[2]).append("\")\n");
        }
        rm.append("\n/-- Resources of the run-time image with their contents: module, name, bytes in hexadecimal. -/\n");
        rm.append("def imageDataTable : List (String × String × String) := [");
        for (int k = 0; k < rc.size(); k++) rm.append(k == 0 ? "" : ", ").append("imageData").append(k);
        rm.append("]\n\nend " + PKG + "\n");
        write(gen.resolve("Meta").resolve("Res.lean"), rm.toString());
        p.append("def execsTable : List (Nat × List JVM.ExecMeta) := ");
        metaImports.append("import " + PKG + ".Meta.Res\n");
        for (int k = 0; k < execMods; k++) {
            p.append(k == 0 ? "" : " ++ ").append("execs").append(k);
            metaImports.append("import " + PKG + ".Meta.E").append(k).append("\n");
        }
        p.append("\n\n");
        List<String> cflags = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn != null) cflags.add("(" + an.cls(cn) + ", " + (t.classes.get(cn).cm.flags().flagsMask() & 0xFFFF) + ")");
        }
        StringBuilder names = new StringBuilder(banner).append("namespace " + PKG + "\n\n");
        table(names, "classFlagsTable", "Nat × Nat", cflags);
        List<String> cnames = new ArrayList<>();
        for (String cn : an.classOrder) if (cn != null) cnames.add("(" + Ir.leanString(cn) + ", " + an.cls(cn) + ")");
        table(names, "classNamesTable", "String × Nat", cnames);
        List<String> avail = new ArrayList<>();
        for (Map.Entry<String, Integer> av : t.classes.available().entrySet()) {
            if (!t.programClasses.contains(av.getKey())) avail.add("(" + Ir.leanString(av.getKey()) + ", " + av.getValue() + ")");
        }
        tableModules(banner, gen, metaImports, p, "Other", "otherClassesTable", "String × Nat", avail, 60);
        List<String> ires = new ArrayList<>();
        for (String[] r : Image.resources()) ires.add("(" + Ir.leanString(r[0]) + ", " + Ir.leanString(r[1]) + ")");
        table(names, "imageResourcesTable", "String × String", ires);
        List<String> srcs = new ArrayList<>();
        for (String cn : an.classOrder) {
            if (cn == null || t.classes.get(cn).hidden) continue;
            String sf = t.classes.get(cn).sourceFile();
            if (sf != null) srcs.add("(" + an.cls(cn) + ", " + Ir.leanString(sf) + ")");
        }
        table(names, "sourceFileTable", "Nat × String", srcs);
        List<String> hf = new ArrayList<>();
        for (String[] x : hiddenFrames()) hf.add("(" + x[0] + ", " + Ir.leanString(x[1]) + ")");
        table(names, "hiddenFrameTable", "Nat × String", hf);
        List<String> fin = finalizing();
        if (!fin.isEmpty()) table(names, "finalizesTable", "Nat", fin);
        List<String> nf = new ArrayList<>();
        for (String[] x : nativeFrames()) nf.add("(" + x[0] + ", " + Ir.leanString(x[1]) + ")");
        table(names, "nativeFrameTable", "Nat × String", nf);
        List<String> pc = new ArrayList<>();
        for (String[] x : platformConstants()) pc.add("(" + Ir.leanString(x[0]) + ", (" + x[1] + " : Int))");
        table(names, "platformConstTable", "String × Int", pc);
        List<String> exps = new ArrayList<>(), rds = new ArrayList<>();
        for (String[] x : moduleExports()) {
            StringBuilder row = new StringBuilder("((" + Ir.leanString(x[0]) + ", " + Ir.leanString(x[1]) + "), [");
            if (!x[2].isEmpty()) for (String tm : x[2].split(",")) row.append(row.charAt(row.length() - 1) == '[' ? "" : ", ").append(Ir.leanString(tm));
            exps.add(row.append("])").toString());
        }
        for (String[] x : moduleReads()) {
            StringBuilder row = new StringBuilder("(" + Ir.leanString(x[0]) + ", [");
            if (!x[1].isEmpty()) for (String tm : x[1].split(",")) row.append(row.charAt(row.length() - 1) == '[' ? "" : ", ").append(Ir.leanString(tm));
            rds.add(row.append("])").toString());
        }
        List<String> bps = new ArrayList<>();
        for (Map.Entry<String, String> x : bootPackages().entrySet()) bps.add("(" + Ir.leanString(x.getKey()) + ", " + Ir.leanString(x.getValue()) + ")");
        table(names, "bootPackagesTable", "String × String", bps);
        table(names, "exportsTable", "(String × String) × List String", exps);
        table(names, "readsTable", "String × List String", rds);
        write(gen.resolve("Meta").resolve("Names.lean"), names.append("end " + PKG + "\n").toString());
        metaImports.append("import " + PKG + ".Meta.Names\n");
        // line numbers: per class, per method
        List<String> lns = new ArrayList<>();
        for (Map.Entry<Integer, Map<String, List<Integer>>> ce : lineTables().entrySet()) {
            StringBuilder row = new StringBuilder("(").append(ce.getKey()).append(", [");
            boolean firstL = true;
            for (Map.Entry<String, List<Integer>> me : ce.getValue().entrySet()) {
                row.append(firstL ? "" : ", ").append("(").append(Ir.leanString(me.getKey())).append(", ").append(me.getValue()).append(")");
                firstL = false;
            }
            lns.add(row.append("])").toString());
        }
        tableModules(banner, gen, metaImports, p, "Lines", "linesTable", "Nat × List (String × List Nat)", lns, 30);
        p.append("/-- Reflective data about the classes (`JVM.Meta`): the `values()` method of each enum class,\n");
        p.append("    and what the class files say about nesting. -/\n");
        p.append("def refl : JVM.Meta where\n");
        p.append("  declared := fun c s => (enumValuesTable.find? fun e => e.1 == c && e.2.1 == s).map fun e => e.2.2\n");
        p.append("  declaring := fun c => declaringTable.lookup c\n");
        p.append("  nestHost := fun c => (nestHostTable.lookup c).getD (some c)\n");
        p.append("  simpleName := fun c => simpleNameTable.lookup c\n");
        p.append("  enclosing := fun c => enclosingTable.lookup c\n");
        p.append("  fields := fun c => (fieldsTable.lookup c).getD []\n");
        p.append("  execs := fun c => (execsTable.lookup c).getD []\n");
        p.append("  classFlags := fun c => (classFlagsTable.lookup c).getD 0\n");
        p.append("  classNamed := fun n => classNamesTable.lookup n\n");
        p.append("  imageHas := fun m n => imageResourcesTable.any fun r => r.1 == m && r.2 == n\n");
        p.append("  otherClass := fun n => otherClassesTable.lookup n\n");
        p.append("  imageData := fun m n => (imageDataTable.find? fun r => r.1 == m && r.2.1 == n).map fun r => r.2.2\n");
        p.append("  sourceFile := fun c => sourceFileTable.lookup c\n");
        p.append("  hiddenFrame := fun c s => hiddenFrameTable.any fun e => e.1 == c && e.2 == s\n");
        if (!fin.isEmpty()) p.append("  finalizes := fun c => finalizesTable.contains c\n");
        p.append("  nativeFrame := fun c s => nativeFrameTable.any fun e => e.1 == c && e.2 == s\n");
        p.append("  platformConst := fun n => platformConstTable.lookup n\n");
        p.append("  exports := fun m p => exportsTable.lookup (m, p)\n");
        p.append("  bootPackage := fun p => bootPackagesTable.lookup p\n");
        p.append("  reads := fun m => (readsTable.lookup m).getD []\n");
        p.append("  interfaces := fun c => (interfacesTable.lookup c).getD []\n");
        p.append("  permitted := fun c => permittedTable.lookup c\n");
        p.append("  recordComponents := fun c => recordsTable.lookup c\n");
        p.append("  classSignature := fun c => classSigTable.lookup c\n");
        p.append("  memberClasses := fun c => (memberClassesTable.lookup c).getD []\n");
        p.append("  nestMembers := fun c => (nestMembersTable.lookup c).getD []\n");
        p.append("  classVersion := fun c => (classVersionTable.lookup c).getD commonClassVersion\n");
        p.append("  definable := definableTable\n");
        p.append("  refs := refsTable\n");
        p.append("  group := groupTable\n");
        p.append("  learnedKey := learnedKeyTable\n");
        p.append("  proxies := proxiesTable\n");
        p.append("  rawAttr := fun c k => (rawAttrTable.lookup c).bind fun rs => rs.lookup k\n");
        p.append("  cpEntry := fun c i => (cpTable.lookup c).bind fun es => es.lookup i\n");
        p.append("  methodParameters := fun c s => methodParamsTable.lookup (c, s)\n");
        p.append("  lines := fun c s => ((linesTable.lookup c).bind fun ms => ms.lookup s).getD []\n\n");
        MethodIr boot = an.methods.get(Boot.KEY);
        p.append("/-- Class and method that replay the JVM's start-up (`tools/src/jvm2lean/Boot.java`). -/\n");
        p.append("def bootClass : Nat := ").append(an.cls(Boot.CLASS)).append("\ndef bootMethod : Nat := ").append(boot.id).append("\n\n");
        p.append("/-- The program every statement about the subject refers to, in an environment. -/\n");
        p.append("def Prog (env : JVM.Env) : JVM.Program where\n  methods := JVM.tableGet methodTable\n  classes := JVM.tableGet classTable\n");
        p.append("  native := JVM.nativeCall env refl\n");
        p.append("  initFail := ").append(initFail(false) == null ? "none" : "some " + initFail(false)).append("\n");
        p.append("  sys := fun e =>\n    match e with\n");
        for (Map.Entry<String, String> e : Transcriber.SYS_EXN.entrySet()) {
            p.append("    | .").append(e.getKey()).append(" => some ").append(sysInfo(e.getValue(), false)).append("\n");
        }
        p.append("\nend " + PKG + "\n");
        write(gen.resolve("Program.lean"), p.toString().replace("%%META_IMPORTS%%", metaImports.toString()));

        // ---- facts about the concrete program
        // Gen/Base.lean: class ids, and the classes whose initialisation does nothing (no static
        // state, here and in what is initialised first).  Needs the program, not the lifted code.
        StringBuilder f = new StringBuilder(banner).append("import JVM\nimport " + PKG + ".Program\n");
        f.append("\nopen JVM\n\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nnamespace " + PKG + "\n");
        Map<String, Boolean> stateless = new HashMap<>();
        List<String> order = new ArrayList<>();
        for (MethodIr m : an.program) {
            if (m != null && lifters.containsKey(m.key())) noState(m.owner, stateless, order);
        }
        f.append("\n/-! Class ids in `" + PKG + ".Prog`. -/\n");
        for (String cn : an.classOrder) {
            if (cn == null || t.classes.get(cn).hidden) continue;
            f.append("abbrev ").append(classNs.get(cn)).append(".cls : Nat := ").append(an.cls(cn)).append("\n");
        }
        for (String cn : order) {
            if (!stateless.get(cn)) continue;
            f.append("\n/-- Initialising `").append(cn).append("` changes nothing: it has no static state. -/\n");
            f.append("theorem ").append(classNs.get(cn)).append(".init_noop (env : JVM.Env) (h : Heap) :\n");
            f.append("    Runs (Prog env) (.init ").append(an.cls(cn)).append(" h) (.returned none h) :=\n");
            StringBuilder first = new StringBuilder();
            int close = 0;
            for (String s : initFirst(t.classes.get(cn))) {
                first.append("(And.intro (").append(classNs.get(s)).append(".init_noop env) ");
                close++;
            }
            first.append("True.intro").append(")".repeat(close));
            f.append("  JVM.init_noop (P := Prog env) (c := ").append(an.cls(cn)).append(") rfl rfl rfl ").append(close == 0 ? "True.intro" : first).append(" h\n");
        }
        f.append("\nend " + PKG + "\n");
        write(gen.resolve("Base.lean"), f.toString());

        // Gen/Facts/<class>.lean: what a call of each lifted method of the class is.  One module
        // per class, so that a specification depends only on the lifted code it is about.
        Map<String, StringBuilder> perClass = new TreeMap<>();
        for (MethodIr m : an.program) {
            if (m == null || !lifters.containsKey(m.key())) continue;
            String cns = classNs.get(m.owner);
            StringBuilder c = perClass.computeIfAbsent(cns, k -> new StringBuilder(banner)
                .append("import " + PKG + ".Base\nimport " + PKG + ".Lift.").append(k).append("\n")
                .append("\nopen JVM\n\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nnamespace " + PKG + "\n"));
            String ns = cns + "." + methodNs.get(m.key());
            Lifter lf = lifters.get(m.key());
            c.append("\nnamespace ").append(ns).append("\n");
            c.append("/-- `").append(m.key()).append("` is where its id says. -/\n");
            c.append("theorem at_prog (env : JVM.Env) : (Prog env).methods id = some method := rfl\n");
            if (m.isStatic) {
                try {
                    boolean noop = Boolean.TRUE.equals(stateless.get(m.owner));
                    String st = lf.entryState();
                    // any program that has the bytecode as method `id` (JVM.HasGlue) ...
                    c.append("/-- In any program that has this bytecode as its method `id`: calling the method in a heap\n"
                        + "    in which entering its class initialises nothing is running its lifted form. -/\n");
                    c.append("theorem calls_iff_of (Q : Program)").append(lf.entryBinders()).append(" (h : Heap)")
                        .append(" (hg : JVM.HasGlue Q ").append(an.cls(m.owner)).append(" id method h) (o : Outcome) :\n");
                    c.append("    Calls Q ").append(an.cls(m.owner)).append(" id [").append(lf.entryValues()).append("] h o ↔\n");
                    c.append("      AReaches Q (step Q) ").append(st).append(" h o :=\n");
                    c.append("  (hg.calls_iff rfl _ o).trans (correct Q").append(lf.entryNames()).append(" h o)\n");
                    // ... and this program
                    c.append(noop ? "/-- Calling the method is running its lifted form. -/\n"
                        : "/-- Once the class is initialised, calling the method is running its lifted form. -/\n");
                    c.append("theorem calls_iff (env : JVM.Env)").append(lf.entryBinders()).append(" (h : Heap)");
                    if (!noop) c.append(" (hs : h.started ").append(an.cls(m.owner)).append(" = true)");
                    c.append(" (o : Outcome) :\n");
                    c.append("    Calls (Prog env) ").append(an.cls(m.owner)).append(" id [").append(lf.entryValues()).append("] h o ↔\n");
                    c.append("      AReaches (Prog env) (step (Prog env)) ").append(st).append(" h o :=\n");
                    c.append("  calls_iff_of (Prog env)").append(lf.entryNames()).append(" h ⟨at_prog env, ")
                        .append(noop ? cns + ".init_noop env h"
                            : "JVM.init_started (P := Prog env) (c := " + an.cls(m.owner) + ") rfl hs")
                        .append("⟩ o\n");
                } catch (Lifter.LiftFailure e) {
                    throw new IllegalStateException(e);
                }
            }
            c.append("end ").append(ns).append("\n");
        }
        StringBuilder all = new StringBuilder(banner).append("import " + PKG + ".Base\n");
        for (Map.Entry<String, StringBuilder> e : perClass.entrySet()) {
            write(gen.resolve("Facts").resolve(e.getKey() + ".lean"), e.getValue().append("\nend " + PKG + "\n").toString());
            all.append("import " + PKG + ".Facts.").append(e.getKey()).append("\n");
        }
        write(gen.resolve("Facts.lean"), all.toString());

        write(root.resolve(PKG + ".lean"), banner + "import " + PKG + ".Facts\n");

        write(root.resolve(outDir() + "/program.ir"), irText(an, subjectLabel));
        write(root.resolve(outDir() + "/manifest.json"), manifest());
    }

    /** A list constant, written in pieces of 200 entries. */
    private static void table(StringBuilder p, String name, String type, List<String> rows) {
        int per = name.startsWith("linesTable") ? 8 : name.startsWith("definableTable") ? 16 : name.startsWith("fieldsTable") ? 40 : 200;
        int parts = Math.max(1, (rows.size() + per - 1) / per);
        for (int k = 0; k < parts; k++) {
            p.append("def ").append(name).append(k).append(" : List (").append(type).append(") := [");
            p.append(String.join(", ", rows.subList(k * per, Math.min(rows.size(), (k + 1) * per)))).append("]\n");
        }
        p.append("def ").append(name).append(" : List (").append(type).append(") := ");
        for (int k = 0; k < parts; k++) p.append(k == 0 ? "" : " ++ ").append(name).append(k);
        p.append("\n\n");
    }

    /** A list constant in modules of its own, {@code Gen/Meta/<file><k>.lean} with {@code pieces}
     *  pieces each (as {@code table} writes them); its definition in the program module puts
     *  them together. */
    private static void tableModules(String banner, Path gen, StringBuilder imports, StringBuilder p, String file, String name,
                                     String type, List<String> rows, int pieces) throws IOException {
        int per = name.startsWith("linesTable") ? 8 : name.startsWith("fieldsTable") ? 40 : 200;
        int perModule = per * pieces;
        int mods = Math.max(1, (rows.size() + perModule - 1) / perModule);
        p.append("def ").append(name).append(" : List (").append(type).append(") := ");
        for (int k = 0; k < mods; k++) {
            // (a long list literal is a deep term)
            StringBuilder m = new StringBuilder(banner).append("import JVM.Native\n\nset_option maxRecDepth 100000\n\nnamespace " + PKG + "\n\n");
            table(m, name + "_" + k + "_", type, rows.subList(Math.min(rows.size(), k * perModule), Math.min(rows.size(), (k + 1) * perModule)));
            write(gen.resolve("Meta").resolve(file + k + ".lean"), m.append("end " + PKG + "\n").toString());
            imports.append("import " + PKG + ".Meta.").append(file).append(k).append("\n");
            p.append(k == 0 ? "" : " ++ ").append(name).append("_").append(k).append("_");
        }
        p.append("\n\n");
    }

    /** Does initialising the class leave the heap as it is (JVM.init_noop)? Fills {@code order} callees first. */
    private boolean noState(String cn, Map<String, Boolean> memo, List<String> order) {
        Boolean known = memo.get(cn);
        if (known != null) return known;
        memo.put(cn, false);                      // cycles cannot occur among supertypes
        ClassInfo c = t.classes.get(cn);
        boolean ok = t.clinitKey(c) == null && c.ownStatic.isEmpty();
        for (String s : initFirst(c)) ok &= noState(s, memo, order);
        // (JVM.ClassTable.canFail looks 64 classes deep)
        ok &= initDepth(c) < 60;
        memo.put(cn, ok);
        order.add(cn);
        return ok;
    }

    /**
     * The name of a parameter as the MethodParameters attribute has it (null: none).  A name
     * that is not well-formed UTF-16 is none javac writes and none the model can hold: the
     * conversion stops rather than leave it out.
     */
    private static String paramName(Object name) {
        if (name != null && !Ir.wellFormed((String) name)) {
            throw new IllegalStateException("a parameter name with an unpaired surrogate (MethodParameters): not supported");
        }
        return (String) name;
    }

    /**
     * The resources the model has with their contents: those of java.base, and those of the
     * other modules that have a class in the program.
     */
    private List<String[]> resourceContents() {
        Set<String> modules = new java.util.HashSet<>(List.of("java.base"));
        for (String cn : t.programClasses) {
            ClassInfo c = t.classes.get(cn);
            if (c != null && c.module != null) modules.add(c.module);
        }
        List<String[]> out = new ArrayList<>();
        for (String[] r : Image.contents()) if (modules.contains(r[0])) out.add(r);
        // the class files a run has read as resources (scripts/learn.py), in a fixed order: their
        // bytes, or "-" for one the module does not have
        for (String[] r : Transcriber.learnedResources()) out.add(new String[] {r[0], r[1], Image.classFileHex(r[0], r[1])});
        return out;
    }

    /** How many classes deep what is initialised before this class goes. */
    private int initDepth(ClassInfo c) {
        int d = 0;
        for (String s : initFirst(c)) d = Math.max(d, initDepth(t.classes.get(s)));
        return d + 1;
    }

    /** The model's code for a failed class initialisation ({@code JVM.InitFail}), or null if the program has none. */
    private String initFail(boolean text) {
        ClassInfo c = t.programClasses.contains(Transcriber.MODEL_INIT) ? t.classes.get(Transcriber.MODEL_INIT) : null;
        if (c == null) return null;
        int[] ids = new int[3];
        String[] names = {"failed", "superFailed", "erroneous"};
        for (int k = 0; k < 3; k++) {
            Classes.MethodInfo found = null;
            for (Classes.MethodInfo mi : c.methods.values()) if (mi.name.equals(names[k])) found = mi;
            MethodIr m = found == null ? null : an.methods.get(found.key());
            if (m == null || !m.inProgram) return null;
            ids[k] = m.id;
        }
        int c0 = an.cls(c.name);
        return text ? c0 + " " + ids[0] + " " + ids[1] + " " + ids[2]
            : "{ cls := " + c0 + ", failed := " + ids[0] + ", superFailed := " + ids[1] + ", erroneous := " + ids[2] + " }";
    }

    private String sysInfo(String cn, boolean text) {
        ClassInfo c = t.classes.get(cn);
        int c0 = an.cls(cn);
        int g0 = an.method(c.declared("<init>", "()V").key());
        int g1 = an.method(c.declared("<init>", "(Ljava/lang/String;)V").key());
        return text ? c0 + " " + g0 + " " + g1 : "{ cls := " + c0 + ", init0 := " + g0 + ", init1 := " + g1 + " }";
    }

    /** The whole program in the text format read by {@code Run/Text.lean}. */
    public static String irText(Analysis an, String label) {
        Emit e = new Emit(an, Path.of("."), Map.of());
        StringBuilder ir = new StringBuilder("# jvm2lean ir v2: " + label + "\n");
        for (String cn : an.classOrder) if (cn != null) ir.append(e.classText(cn));
        for (Map.Entry<String, String> s : Transcriber.SYS_EXN.entrySet()) {
            ir.append("sys ").append(s.getKey()).append(' ').append(e.sysInfo(s.getValue(), true)).append('\n');
        }
        if (e.initFail(true) != null) ir.append("initfail ").append(e.initFail(true)).append('\n');
        MethodIr boot = an.methods.get(Boot.KEY);
        if (boot != null) ir.append("boot ").append(an.cls(Boot.CLASS)).append(' ').append(boot.id).append('\n');
        for (String[] r : Image.resources()) ir.append("imageres ").append(Ir.hex(r[0])).append(' ').append(Ir.hex(r[1])).append('\n');
        for (String[] r : e.resourceContents()) {
            ir.append("imagedata ").append(Ir.hex(r[0])).append(' ').append(Ir.hex(r[1])).append(' ')
                .append(r[2].isEmpty() ? "-" : r[2]).append('\n');
        }
        // every class a loader can find that is not part of the program: <loader> <name>
        for (Map.Entry<String, Integer> av : an.t.classes.available().entrySet()) {
            if (!an.t.programClasses.contains(av.getKey())) {
                ir.append("avail ").append(av.getValue()).append(' ').append(Ir.hex(av.getKey())).append('\n');
            }
        }
        for (String cn : an.classOrder) {
            if (cn == null || an.t.classes.get(cn).hidden) continue;
            String sf = an.t.classes.get(cn).sourceFile();
            if (sf != null) ir.append("srcfile ").append(an.cls(cn)).append(' ').append(Ir.hex(sf)).append('\n');
        }
        for (String[] x : e.hiddenFrames()) ir.append("hiddenframe ").append(x[0]).append(' ').append(Ir.hex(x[1])).append('\n');
        for (String x : e.finalizing()) ir.append("finalizes ").append(x).append('\n');
        for (String[] x : e.platformConstants()) ir.append("const ").append(Ir.hex(x[0])).append(' ').append(x[1]).append('\n');
        for (String[] x : e.moduleExports()) {
            ir.append("exports ").append(Ir.hex(x[0])).append(' ').append(Ir.hex(x[1]));
            if (!x[2].isEmpty()) for (String tm : x[2].split(",")) ir.append(' ').append(Ir.hex(tm));
            ir.append('\n');
        }
        for (Map.Entry<String, String> x : e.bootPackages().entrySet()) {
            ir.append("bootpackage ").append(Ir.hex(x.getKey())).append(' ').append(Ir.hex(x.getValue())).append('\n');
        }
        for (String[] x : e.moduleReads()) {
            ir.append("reads ").append(Ir.hex(x[0]));
            if (!x[1].isEmpty()) for (String tm : x[1].split(",")) ir.append(' ').append(Ir.hex(tm));
            ir.append('\n');
        }
        for (String[] x : e.nativeFrames()) ir.append("nativeframe ").append(x[0]).append(' ').append(Ir.hex(x[1])).append('\n');
        for (Map.Entry<Integer, Map<String, List<Integer>>> ce : e.lineTables().entrySet()) {
            for (Map.Entry<String, List<Integer>> me : ce.getValue().entrySet()) {
                ir.append("lines ").append(ce.getKey()).append(' ').append(Ir.hex(me.getKey()));
                for (int x : me.getValue()) ir.append(' ').append(x);
                ir.append('\n');
            }
        }
        for (Map.Entry<Integer, Map<String, List<Integer>>> ce : e.bciTables().entrySet()) {
            for (Map.Entry<String, List<Integer>> me : ce.getValue().entrySet()) {
                ir.append("bcis ").append(ce.getKey()).append(' ').append(Ir.hex(me.getKey()));
                for (int x : me.getValue()) ir.append(' ').append(x);
                ir.append('\n');
            }
        }
        for (MethodIr m : an.program) if (m != null && m.inProgram) ir.append(m.text(an));
        return ir.toString();
    }

    // ---- manifest -------------------------------------------------------------------

    private static String js(String s) {
        StringBuilder sb = new StringBuilder("\"");
        for (char c : s.toCharArray()) {
            if (c == '"') sb.append("\\\"");
            else if (c == '\\') sb.append("\\\\");
            else if (c == '\n') sb.append("\\n");
            else if (c < 0x20 || c > 0x7e) sb.append(String.format("\\u%04x", (int) c));
            else sb.append(c);
        }
        return sb.append('"').toString();
    }

    private String manifest() {
        StringBuilder sb = new StringBuilder("{\n  \"methods\": [\n");
        boolean first = true;
        for (MethodIr m : an.methods.values()) {
            Status s = an.status.get(m.key());
            if (!first) sb.append(",\n");
            first = false;
            sb.append("    {\"key\": ").append(js(m.key()));
            sb.append(", \"owner\": ").append(js(m.owner)).append(", \"name\": ").append(js(m.name));
            sb.append(", \"desc\": ").append(js(m.desc));
            sb.append(", \"origin\": ").append(js(m.fromJdk ? "jdk" : "subject"));
            sb.append(", \"status\": ").append(js(s.name()));
            sb.append(", \"static\": ").append(m.isStatic);
            sb.append(", \"private\": ").append(m.isPrivate);
            sb.append(", \"interface\": ").append(t.classes.get(m.owner) != null && t.classes.get(m.owner).isInterface);
            sb.append(", \"instructions\": ").append(m.code.size());
            sb.append(", \"id\": ").append(m.id);
            sb.append(", \"class\": ").append(an.cls(m.owner));
            if (!m.inProgram) sb.append(", \"skip\": ").append(js(m.isAbstract ? "abstract method" : "left out (size limit)"));
            if (m.inProgram) {
                sb.append(", \"lean\": ").append(js(PKG + "." + classNs.get(m.owner) + "." + methodNs.get(m.key())));
                sb.append(", \"module\": ").append(js(classNs.get(m.owner)));
                sb.append(", \"lift\": ").append(js(liftStatus.getOrDefault(m.key(), "not lifted")));
                int[] ln = liftLines.get(m.key());
                if (ln != null) sb.append(", \"liftLines\": [").append(ln[0]).append(", ").append(ln[1]).append("]");
                if (blockCounts.containsKey(m.key())) sb.append(", \"blocks\": ").append(blockCounts.get(m.key()));
                sb.append(", \"sig\": ").append(js(sig(m)));
            }
            // reachable unsupported instructions
            Map<String, Integer> why = new TreeMap<>();
            Map<String, Integer> cats = new TreeMap<>();
            for (Ins x : an.blockers.get(m.key())) {
                why.merge(x.s, 1, Integer::sum);
                cats.merge(x.category, 1, Integer::sum);
            }
            if (!why.isEmpty()) {
                sb.append(", \"unsupported\": [");
                boolean f2 = true;
                for (String w : why.keySet()) {
                    if (!f2) sb.append(", ");
                    f2 = false;
                    sb.append(js(w));
                }
                sb.append("], \"categories\": {");
                f2 = true;
                for (Map.Entry<String, Integer> c : cats.entrySet()) {
                    if (!f2) sb.append(", ");
                    f2 = false;
                    sb.append(js(c.getKey())).append(": ").append(c.getValue());
                }
                sb.append("}");
            }
            sb.append("}");
        }
        sb.append("\n  ],\n  \"classes\": ").append(an.classOrder.size()).append("\n}\n");
        return sb.toString();
    }

    /** Parameter and return kinds as the harness needs them, e.g. {@code "int,long,int[]->boolean"}. */
    static String sig(MethodIr m) {
        MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(m.desc);
        StringBuilder sb = new StringBuilder();
        for (ClassDesc p : mt.parameterList()) {
            if (sb.length() > 0) sb.append(',');
            sb.append(p.displayName());
        }
        return sb.append("->").append(mt.returnType().displayName()).toString();
    }
}
