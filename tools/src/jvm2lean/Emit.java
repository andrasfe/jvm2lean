package jvm2lean;

import java.io.IOException;
import java.lang.constant.ClassDesc;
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
import jvm2lean.Ir.Ins;
import jvm2lean.Ir.MethodIr;

/** Writes the generated Lean sources, the text IR and the manifest. Output is deterministic. */
public final class Emit {
    private final Analysis an;
    private final Path root;
    /** Method key -> reason, for methods whose lifting proof is known to fail (reported as unverified). */
    private final Map<String, String> excluded;
    private final Map<String, String> classNs = new HashMap<>();
    private final Map<String, String> methodNs = new HashMap<>();
    private final Map<String, String> liftStatus = new TreeMap<>();
    private final Map<String, int[]> liftLines = new TreeMap<>();
    private final Map<String, Integer> blockCounts = new TreeMap<>();
    private final Map<String, Lifter> lifters = new TreeMap<>();
    /** Closed-form layer of a method (longest call chain below it), or -1 with a reason. */
    private final Map<String, Integer> layer = new HashMap<>();
    private final Map<String, String> closedWhy = new TreeMap<>();

    private static final Set<String> KEYWORDS = Set.of(
        "end", "at", "from", "in", "do", "then", "else", "if", "open", "match", "with", "def", "theorem",
        "instance", "structure", "class", "where", "show", "have", "let", "import", "namespace", "section",
        "variable", "universe", "mutual", "private", "protected", "partial", "unsafe", "macro", "syntax",
        "notation", "prefix", "infix", "infixl", "infixr", "postfix", "deriving", "extends", "Type", "Prop",
        "Sort", "by", "calc", "for", "return", "try", "catch", "finally", "unless", "inductive", "abbrev",
        "example", "axiom", "opaque", "export", "local", "attribute", "nomatch", "nofun", "using", "fun",
        "public", "meta", "module", "noncomputable", "scoped", "elab", "mut", "break", "continue", "rec",
        "suffices", "obtain", "exists", "forall", "code", "method", "id", "step", "conc", "len", "sim", "St",
        "correct", "this");

    public Emit(Analysis an, Path root, Map<String, String> excluded) {
        this.an = an;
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

    private void assignNames() {
        Map<String, String> seenLower = new HashMap<>();
        Map<String, Map<String, Integer>> nameCount = new HashMap<>();
        for (MethodIr m : an.program) {
            nameCount.computeIfAbsent(m.owner, k -> new HashMap<>()).merge(m.name, 1, Integer::sum);
        }
        for (MethodIr m : an.program) {
            if (!classNs.containsKey(m.owner)) {
                String ns = sanitize(m.owner);
                // module files live on possibly case-insensitive file systems
                String base = ns;
                int k = 1;
                while (seenLower.containsKey(ns.toLowerCase()) && !seenLower.get(ns.toLowerCase()).equals(m.owner)) {
                    ns = base + "_" + (++k);
                }
                seenLower.put(ns.toLowerCase(), m.owner);
                classNs.put(m.owner, ns);
            }
            String mn = sanitize(m.name);
            if (nameCount.get(m.owner).get(m.name) > 1) mn = mn + "_" + mangleDesc(m.desc);
            if (KEYWORDS.contains(mn) || Character.isDigit(mn.charAt(0))) mn = "m_" + mn;
            methodNs.put(m.key(), mn);
        }
    }

    /** Fully qualified Lean namespace of a method, e.g. {@code Gen.Foo.bar}. */
    public String leanName(String key) {
        MethodIr m = an.methods.get(key);
        return "Gen." + classNs(m) + "." + methodNs(m);
    }

    private int layerOf(String key, Set<String> visiting) {
        Integer memo = layer.get(key);
        if (memo != null) return memo;
        Lifter lf = lifters.get(key);
        int result;
        if (an.methods.get(key).isNative) {
            result = 0;                      // its closed form is `nativeCall` itself
        } else if (lf == null) {
            closedWhy.put(key, "not lifted");
            result = -1;
        } else if (lf.closedObstacle() != null) {
            closedWhy.put(key, lf.closedObstacle());
            result = -1;
        } else if (!visiting.add(key)) {
            return -1;                       // recursion; the method on the cycle gets its reason below
        } else {
            result = 0;
            for (String c : lf.callees()) {
                int k = layerOf(c, visiting);
                if (k < 0) {
                    closedWhy.put(key, c.equals(key) ? "is recursive" : "calls a method without a closed form");
                    result = -1;
                    break;
                }
                result = Math.max(result, k + 1);
            }
            visiting.remove(key);
        }
        layer.put(key, result);
        return result;
    }

    public String classNs(MethodIr m) {
        return classNs.get(m.owner);
    }

    public String methodNs(MethodIr m) {
        return methodNs.get(m.key());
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

    public void writeAll(String subjectLabel) throws IOException {
        Path gen = root.resolve("Gen");
        clean(gen.resolve("Code"));
        clean(gen.resolve("Lift"));
        clean(gen.resolve("Closed"));
        Map<String, List<MethodIr>> byClass = new LinkedHashMap<>();
        for (MethodIr m : an.program) byClass.computeIfAbsent(m.owner, k -> new ArrayList<>()).add(m);

        String banner = "/- Generated by jvm2lean from " + subjectLabel + ". DO NOT EDIT. -/\n";
        List<String> liftModules = new ArrayList<>();
        for (Map.Entry<String, List<MethodIr>> e : byClass.entrySet()) {
            String ns = classNs.get(e.getKey());
            // deep embedding
            StringBuilder c = new StringBuilder(banner);
            c.append("import JVM\n\nnamespace Gen.").append(ns).append("\n");
            for (MethodIr m : e.getValue()) {
                c.append("\nnamespace ").append(methodNs(m)).append("\n");
                c.append("/-- Bytecode of `").append(m.key()).append("`. -/\n");
                c.append("def code : Array JVM.Instr := #[");
                for (int i = 0; i < m.code.size(); i++) {
                    c.append(i == 0 ? "\n  " : ",\n  ").append(m.code.get(i).lean(an::idOf));
                }
                c.append("]\n");
                c.append("def method : JVM.Method := { name := ").append(Ir.leanString(m.key()))
                    .append(", maxLocals := ").append(m.maxLocals).append(", code := code")
                    .append(m.isNative ? ", native := true" : "").append(" }\n");
                c.append("/-- Method id in `Gen.Prog`. -/\nabbrev id : Nat := ").append(m.id).append("\n");
                c.append("end ").append(methodNs(m)).append("\n");
            }
            c.append("\nend Gen.").append(ns).append("\n");
            write(gen.resolve("Code").resolve(ns + ".lean"), c.toString());

            // lifted form + proofs
            StringBuilder l = new StringBuilder(banner);
            l.append("import JVM\nimport Gen.Code.").append(ns).append("\n\nopen JVM\n\n");
            l.append("set_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n");
            l.append("set_option maxRecDepth 100000\nset_option maxHeartbeats 2000000\n\n");
            l.append("namespace Gen.").append(ns).append("\n");
            int line = (int) l.chars().filter(ch -> ch == '\n').count() + 1;
            boolean any = false;
            for (MethodIr m : e.getValue()) {
                String body;
                if (m.isNative) {
                    liftStatus.put(m.key(), "native (implemented by the model)");
                    continue;
                }
                if (excluded.containsKey(m.key())) {
                    liftStatus.put(m.key(), "failed: " + excluded.get(m.key()));
                    continue;
                }
                try {
                    if (m.code.size() > 1500) throw new Lifter.LiftFailure("method too large (" + m.code.size() + " instructions)");
                    Lifter lf = new Lifter(m, an);
                    lf.analyse();
                    body = lf.emit();
                    blockCounts.put(m.key(), lf.blockCount());
                    lifters.put(m.key(), lf);
                } catch (Lifter.LiftFailure ex) {
                    liftStatus.put(m.key(), "not lifted: " + ex.getMessage());
                    continue;
                }
                String text = "\nnamespace " + methodNs(m) + "\n" + body + "end " + methodNs(m) + "\n";
                int n = (int) text.chars().filter(ch -> ch == '\n').count();
                liftLines.put(m.key(), new int[] {line, line + n});
                line += n;
                l.append(text);
                liftStatus.put(m.key(), "lifted");
                any = true;
            }
            l.append("\nend Gen.").append(ns).append("\n");
            if (any) {
                write(gen.resolve("Lift").resolve(ns + ".lean"), l.toString());
                liftModules.add("Gen.Lift." + ns);
            }
        }

        // closed forms of loop-free methods, layered so that a callee's file never imports its caller's
        for (MethodIr m : an.program) layerOf(m.key(), new java.util.HashSet<>());
        Map<String, List<MethodIr>> closedFiles = new TreeMap<>();
        for (MethodIr m : an.program) {
            int k = layer.getOrDefault(m.key(), -1);
            if (k >= 0) closedFiles.computeIfAbsent(classNs(m) + "_L" + k, x -> new ArrayList<>()).add(m);
        }
        List<String> closedModules = new ArrayList<>();
        for (Map.Entry<String, List<MethodIr>> e : closedFiles.entrySet()) {
            java.util.TreeSet<String> imports = new java.util.TreeSet<>();
            StringBuilder body = new StringBuilder();
            for (MethodIr m : e.getValue()) {
                Lifter lf = lifters.get(m.key());
                if (m.isNative) {
                    imports.add("Gen.Code." + classNs(m));
                    String[] nb = nativeBinders(m);
                    body.append("\nnamespace ").append(methodNs(m)).append("\n")
                        .append("def Deps (P : Program) : Prop :=\n  P id = some method ∧ True\n\n")
                        .append("/-- The native method as a function of its arguments and the heap. -/\n")
                        .append("@[jvm_fn] def fn").append(nb[0]).append(" (h : Heap) : Outcome :=\n  nativeCall ")
                        .append(Ir.leanString(m.key())).append(" [").append(nb[2]).append("] h\n\n")
                        .append("theorem fn_ok (P : Program) (hd : Deps P)").append(nb[0])
                        .append(" (h : Heap) :\n    Calls P id [").append(nb[2]).append("] h (fn").append(nb[1])
                        .append(" h) :=\n  Calls.native hd.1 rfl _ h\n")
                        .append("end ").append(methodNs(m)).append("\n");
                    continue;
                }
                imports.add("Gen.Lift." + classNs(m));
                for (String c : lf.callees()) {
                    MethodIr cm = an.methods.get(c);
                    imports.add("Gen.Closed." + classNs(cm) + "_L" + layer.get(c));
                }
                try {
                    String text = lf.emitClosed(this::leanName);
                    body.append("\nnamespace ").append(methodNs(m)).append("\n").append(text).append("end ")
                        .append(methodNs(m)).append("\n");
                } catch (Lifter.LiftFailure ex) {
                    throw new IllegalStateException("closed form of " + m.key() + ": " + ex.getMessage());
                }
            }
            StringBuilder c = new StringBuilder(banner).append("import JVM\n");
            for (String imp : imports) c.append("import ").append(imp).append("\n");
            c.append("\nopen JVM\n\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n");
            c.append("set_option maxHeartbeats 2000000\n\nnamespace Gen.").append(classNs(e.getValue().get(0))).append("\n");
            c.append(body).append("\nend Gen.").append(classNs(e.getValue().get(0))).append("\n");
            write(gen.resolve("Closed").resolve(e.getKey() + ".lean"), c.toString());
            closedModules.add("Gen.Closed." + e.getKey());
        }

        // program table
        StringBuilder p = new StringBuilder(banner);
        for (String owner : byClass.keySet()) p.append("import Gen.Code.").append(classNs.get(owner)).append("\n");
        p.append("\nnamespace Gen\n\n/-- All transcribed methods, indexed by method id. -/\n");
        p.append("def progArr : Array JVM.Method := #[");
        for (int i = 0; i < an.program.size(); i++) {
            MethodIr m = an.program.get(i);
            p.append(i == 0 ? "\n  " : ",\n  ").append(classNs(m)).append(".").append(methodNs(m)).append(".method");
        }
        p.append("]\n\n/-- The program every `Calls Prog ...` statement is about. -/\n");
        p.append("def Prog : JVM.Program := fun i => progArr[i]?\n\nend Gen\n");
        write(gen.resolve("Program.lean"), p.toString());

        // facts about the concrete program: every lifted method is where its id says, hence its
        // equivalence theorem and (if any) its closed form hold for `Gen.Prog`
        StringBuilder f = new StringBuilder(banner).append("import Gen.Program\n");
        for (String mod : liftModules) f.append("import ").append(mod).append("\n");
        for (String mod : closedModules) f.append("import ").append(mod).append("\n");
        f.append("\nopen JVM\n\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nnamespace Gen\n");
        List<MethodIr> ordered = new ArrayList<>(an.program);
        ordered.sort(java.util.Comparator.comparing((MethodIr m) -> layer.getOrDefault(m.key(), -1)).thenComparing(m -> m.id));
        for (MethodIr m : ordered) {
            Lifter lf = lifters.get(m.key());
            if (m.isNative) {
                String ns = classNs(m) + "." + methodNs(m);
                String[] nb = nativeBinders(m);
                f.append("\nnamespace ").append(ns).append("\n");
                f.append("theorem at_prog : Prog id = some method := rfl\n");
                f.append("theorem deps : Deps Prog := ⟨at_prog, trivial⟩\n");
                f.append("/-- Calling the native method `").append(m.key()).append("` yields `fn args h`. -/\n");
                f.append("theorem calls").append(nb[0]).append(" (h : Heap) :\n    Calls Prog id [").append(nb[2])
                    .append("] h (fn").append(nb[1]).append(" h) :=\n  fn_ok Prog deps").append(nb[1]).append(" h\n");
                f.append("end ").append(ns).append("\n");
                continue;
            }
            if (lf == null) continue;
            String ns = classNs(m) + "." + methodNs(m);
            f.append("\nnamespace ").append(ns).append("\n");
            f.append("theorem at_prog : Prog id = some method := rfl\n");
            try {
                f.append("/-- Equivalence of `").append(m.key()).append("` with its lifted form, for the concrete program. -/\n");
                f.append("theorem prog_correct").append(lf.entryBinders()).append(" (h : Heap) (o : Outcome) :\n    Calls Prog id [")
                    .append(lf.entryValues()).append("] h o ↔ AReaches Prog step ").append(lf.entryState())
                    .append(" h o :=\n  correct Prog at_prog").append(lf.entryNames()).append(" h o\n");
                if (layer.getOrDefault(m.key(), -1) >= 0) {
                    f.append("theorem deps : Deps Prog := ⟨at_prog");
                    for (String c : lf.callees()) f.append(", ").append(leanName(c)).append(".deps");
                    f.append(", trivial⟩\n");
                    f.append("/-- Calling `").append(m.key()).append("` terminates with outcome `fn args h`. -/\n");
                    f.append("theorem calls").append(lf.entryBinders()).append(" (h : Heap) :\n    Calls Prog id [")
                        .append(lf.entryValues()).append("] h (fn").append(lf.entryNames()).append(" h) :=\n  fn_ok Prog deps")
                        .append(lf.entryNames()).append(" h\n");
                }
            } catch (Lifter.LiftFailure ex) {
                throw new IllegalStateException(ex);
            }
            f.append("end ").append(ns).append("\n");
        }
        f.append("\nend Gen\n");
        write(gen.resolve("Facts.lean"), f.toString());

        StringBuilder all = new StringBuilder(banner);
        all.append("import Gen.Facts\n");
        write(root.resolve("Gen.lean"), all.toString());

        // text IR for the differential tester
        StringBuilder ir = new StringBuilder("# jvm2lean ir v1: " + subjectLabel + "\n");
        for (MethodIr m : an.program) ir.append(m.text(an::idOf));
        write(root.resolve("out/gen/program.ir"), ir.toString());
        write(root.resolve("out/gen/manifest.json"), manifest());
    }

    /** Lean binders, names and argument values of a native method's parameters: a0, a1, ... */
    private static String[] nativeBinders(MethodIr m) {
        MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(m.desc);
        StringBuilder binders = new StringBuilder();
        StringBuilder names = new StringBuilder();
        List<String> vals = new ArrayList<>();
        int i = 0;
        for (ClassDesc p : mt.parameterList()) {
            Lifter.T t = Lifter.typeOf(Transcriber.argKind(p));
            String nm = "a" + (i++);
            binders.append(" (").append(nm).append(" : ").append(Lifter.leanType(t)).append(")");
            names.append(' ').append(nm);
            vals.add(new Lifter.SV(t, nm).asValue());
        }
        return new String[] {binders.toString(), names.toString(), String.join(", ", vals)};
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
            sb.append(", \"instructions\": ").append(m.code.size());
            if (m.skipReason != null) sb.append(", \"skip\": ").append(js(m.skipReason));
            if (m.id >= 0) {
                sb.append(", \"id\": ").append(m.id);
                sb.append(", \"lean\": ").append(js("Gen." + classNs(m) + "." + methodNs(m)));
                sb.append(", \"module\": ").append(js(classNs(m)));
                sb.append(", \"lift\": ").append(js(liftStatus.getOrDefault(m.key(), "not lifted")));
                int[] ln = liftLines.get(m.key());
                if (ln != null) sb.append(", \"liftLines\": [").append(ln[0]).append(", ").append(ln[1]).append("]");
                if (blockCounts.containsKey(m.key())) sb.append(", \"blocks\": ").append(blockCounts.get(m.key()));
                sb.append(", \"mayDiverge\": ").append(an.mayDiverge(m));
                int lay = layer.getOrDefault(m.key(), -1);
                sb.append(", \"closed\": ").append(lay >= 0);
                if (lay < 0 && closedWhy.containsKey(m.key())) sb.append(", \"closedWhy\": ").append(js(closedWhy.get(m.key())));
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
            if (!m.initAssumptions.isEmpty()) {
                sb.append(", \"initAssumptions\": [");
                boolean f2 = true;
                for (String c : m.initAssumptions) {
                    if (!f2) sb.append(", ");
                    f2 = false;
                    sb.append(js(c));
                }
                sb.append("]");
            }
            sb.append("}");
        }
        sb.append("\n  ]\n}\n");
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
