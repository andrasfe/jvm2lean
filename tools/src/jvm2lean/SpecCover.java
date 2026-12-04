package jvm2lean;

import java.io.IOException;
import java.lang.classfile.ClassFile;
import java.lang.classfile.ClassHierarchyResolver;
import java.lang.classfile.ClassModel;
import java.lang.classfile.ClassTransform;
import java.lang.classfile.CodeElement;
import java.lang.classfile.CodeModel;
import java.lang.classfile.CodeTransform;
import java.lang.classfile.MethodModel;
import java.lang.classfile.Opcode;
import java.lang.classfile.instruction.BranchInstruction;
import java.lang.classfile.instruction.ConstantInstruction;
import java.lang.classfile.instruction.IncrementInstruction;
import java.lang.classfile.instruction.OperatorInstruction;
import java.lang.reflect.Method;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.EnumMap;
import java.util.List;
import java.util.Map;
import java.util.SplittableRandom;
import java.util.TreeSet;

/**
 * How strong are the subject's specifications (issue #15)?  The mutation operators applied to
 * the subject's bytecode: in the classes of the specified methods, one instruction at a time,
 * an arithmetic or logical operator replaced by another, a comparison by its negation, a
 * constant or an increment by the next number.  A mutant HotSpot tells from the original on
 * generated inputs, and that still satisfies every check of the specifications — the inputs of
 * the claims' domains, the counterexamples of refuted claims, the calls of the theorems derived
 * from the subject's tests, on each of which the original's outcome is the specified one — is
 * behaviour the specifications do not pin ("admitted").
 *
 * <p>{@code jvm2lean speccover <classes> <checks.tsv> <report.json> [dep.jar ...]}: the checks a
 * line each, {@code <method key> TAB <arguments, ;-separated, in the case format>}; the classes
 * mutated are those of the checks' methods named by a line {@code mutate <class>}.
 */
public final class SpecCover {
    record Check(String key, List<String> args) { }

    record Mutant(String cls, String method, int index, String op) {
        String id() {
            return cls + "." + method + "@" + index + ":" + op;
        }
    }

    private static final Map<Opcode, Opcode> SWAP = new EnumMap<>(Opcode.class);

    static {
        Opcode[][] pairs = {
            {Opcode.IADD, Opcode.ISUB}, {Opcode.ISUB, Opcode.IADD}, {Opcode.IMUL, Opcode.IDIV}, {Opcode.IDIV, Opcode.IMUL},
            {Opcode.IREM, Opcode.IDIV}, {Opcode.IAND, Opcode.IOR}, {Opcode.IOR, Opcode.IAND}, {Opcode.IXOR, Opcode.IOR},
            {Opcode.ISHL, Opcode.ISHR}, {Opcode.ISHR, Opcode.ISHL}, {Opcode.IUSHR, Opcode.ISHR},
            {Opcode.LADD, Opcode.LSUB}, {Opcode.LSUB, Opcode.LADD}, {Opcode.LMUL, Opcode.LDIV}, {Opcode.LDIV, Opcode.LMUL},
            {Opcode.LREM, Opcode.LDIV}, {Opcode.LAND, Opcode.LOR}, {Opcode.LOR, Opcode.LAND}, {Opcode.LXOR, Opcode.LOR},
            {Opcode.LSHL, Opcode.LSHR}, {Opcode.LSHR, Opcode.LSHL}, {Opcode.LUSHR, Opcode.LSHR},
            {Opcode.IF_ICMPEQ, Opcode.IF_ICMPNE}, {Opcode.IF_ICMPNE, Opcode.IF_ICMPEQ}, {Opcode.IF_ICMPLT, Opcode.IF_ICMPGE},
            {Opcode.IF_ICMPGE, Opcode.IF_ICMPLT}, {Opcode.IF_ICMPGT, Opcode.IF_ICMPLE}, {Opcode.IF_ICMPLE, Opcode.IF_ICMPGT},
            {Opcode.IFEQ, Opcode.IFNE}, {Opcode.IFNE, Opcode.IFEQ}, {Opcode.IFLT, Opcode.IFGE}, {Opcode.IFGE, Opcode.IFLT},
            {Opcode.IFGT, Opcode.IFLE}, {Opcode.IFLE, Opcode.IFGT}, {Opcode.IF_ACMPEQ, Opcode.IF_ACMPNE},
            {Opcode.IF_ACMPNE, Opcode.IF_ACMPEQ}, {Opcode.IFNULL, Opcode.IFNONNULL}, {Opcode.IFNONNULL, Opcode.IFNULL},
        };
        for (Opcode[] p : pairs) SWAP.put(p[0], p[1]);
    }

    /** What the mutation of an instruction is, or null if the operators do not apply to it. */
    private static String opOf(CodeElement e) {
        if (e instanceof OperatorInstruction oi && SWAP.containsKey(oi.opcode())) return oi.opcode() + "->" + SWAP.get(oi.opcode());
        if (e instanceof BranchInstruction br && SWAP.containsKey(br.opcode())) return br.opcode() + "->" + SWAP.get(br.opcode());
        if (e instanceof ConstantInstruction ci && ci.constantValue() instanceof Integer v) return "const " + v + "->" + (v + 1);
        if (e instanceof ConstantInstruction ci && ci.constantValue() instanceof Long v && ci.opcode() != Opcode.LDC2_W) return "const " + v + "L->" + (v + 1);
        if (e instanceof IncrementInstruction ii) return "iinc " + ii.constant() + "->" + (ii.constant() + 1);
        return null;
    }

    static List<Mutant> mutants(ClassModel cm) {
        List<Mutant> out = new ArrayList<>();
        String cls = cm.thisClass().asInternalName();
        for (MethodModel mm : cm.methods()) {
            CodeModel code = mm.code().orElse(null);
            if (code == null) continue;
            String m = mm.methodName().stringValue() + ":" + mm.methodType().stringValue();
            if (mm.methodName().stringValue().equals("<clinit>")) continue;
            int i = 0;
            for (CodeElement e : code) {
                String op = opOf(e);
                if (op != null) out.add(new Mutant(cls, m, i, op));
                i++;
            }
        }
        return out;
    }

    static byte[] apply(ClassFile cf, ClassModel cm, Mutant mu) {
        return cf.transformClass(cm, ClassTransform.transformingMethodBodies(
            mm -> (mm.methodName().stringValue() + ":" + mm.methodType().stringValue()).equals(mu.method()),
            CodeTransform.ofStateful(() -> new CodeTransform() {
                int i = 0;

                @Override
                public void accept(java.lang.classfile.CodeBuilder b, CodeElement e) {
                    if (i++ != mu.index()) {
                        b.with(e);
                        return;
                    }
                    if (e instanceof OperatorInstruction oi) b.with(OperatorInstruction.of(SWAP.get(oi.opcode())));
                    else if (e instanceof BranchInstruction br) b.with(BranchInstruction.of(SWAP.get(br.opcode()), br.target()));
                    else if (e instanceof ConstantInstruction ci && ci.constantValue() instanceof Integer v) b.loadConstant(v + 1);
                    else if (e instanceof ConstantInstruction ci && ci.constantValue() instanceof Long v) b.loadConstant(v + 1);
                    else if (e instanceof IncrementInstruction ii) b.iinc(ii.slot(), ii.constant() + 1);
                    else b.with(e);
                }
            })));
    }

    /** The subject's classes, one of them replaced, instrumented with budget ticks. */
    private static final class Loader extends ClassLoader {
        private final Path dir;
        private final String replaced;
        private final byte[] bytes;
        private final ClassFile cf;

        Loader(Path dir, ClassLoader parent, ClassFile cf, String replaced, byte[] bytes) {
            super(parent);
            this.dir = dir;
            this.replaced = replaced;
            this.bytes = bytes;
            this.cf = cf;
        }

        @Override
        protected Class<?> findClass(String name) throws ClassNotFoundException {
            String internal = name.replace('.', '/');
            try {
                byte[] b;
                if (internal.equals(replaced)) b = bytes;
                else {
                    Path p = dir.resolve(internal + ".class");
                    if (!Files.exists(p)) throw new ClassNotFoundException(name);
                    b = Files.readAllBytes(p);
                }
                b = Harness.instrument(cf, b);
                return defineClass(name, b, 0, b.length);
            } catch (IOException e) {
                throw new ClassNotFoundException(name, e);
            }
        }
    }

    /** The outcome of a call, as the harness shows it; "inconclusive ..." for a run that does not end in its budget or time. */
    static String call(ClassLoader cl, String key, Object[] args) {
        int dot = key.indexOf('.');
        int colon = key.indexOf(':');
        String cls = key.substring(0, dot).replace('/', '.');
        String name = key.substring(dot + 1, colon);
        String desc = key.substring(colon + 1);
        String[] out = new String[1];
        String[] why = new String[1];
        Thread t = new Thread(null, () -> {
            try {
                Class<?> c = Class.forName(cls, false, cl);
                Method m = null;
                for (Method x : c.getDeclaredMethods()) {
                    if (x.getName().equals(name) && Compare.descriptorOf(x).equals(desc)) m = x;
                }
                if (m == null) {
                    why[0] = "no method";
                    return;
                }
                m.setAccessible(true);
                Budget.reset(2_000_000);
                out[0] = Harness.run(m, args, why);
            } catch (Throwable e) {
                why[0] = e.getClass().getSimpleName();
            }
        }, "call", 1 << 22);
        t.setDaemon(true);
        t.start();
        try {
            t.join(5000);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
        }
        if (t.isAlive()) return "inconclusive time";
        return out[0] != null ? out[0] : "inconclusive " + why[0];
    }

    public static void main(Path classes, Path checksFile, Path report, List<Path> deps) throws Exception {
        List<Check> checks = new ArrayList<>();
        TreeSet<String> mutate = new TreeSet<>();
        for (String line : Files.readAllLines(checksFile)) {
            if (line.isBlank() || line.startsWith("#")) continue;
            if (line.startsWith("mutate ")) {
                mutate.add(line.substring(7).strip());
                continue;
            }
            String[] f = line.split("\t", -1);
            checks.add(new Check(f[0], f.length < 2 || f[1].isBlank() ? List.of() : List.of(f[1].split(";"))));
        }
        ClassLoader deps0 = new URLClassLoader(Harness.urls(deps), SpecCover.class.getClassLoader());
        ClassHierarchyResolver r = ClassHierarchyResolver.ofResourceParsing(cd -> {
            String ds = cd.descriptorString();
            Path p = classes.resolve(ds.substring(1, ds.length() - 1) + ".class");
            try {
                return Files.exists(p) ? Files.newInputStream(p) : null;
            } catch (IOException e) {
                return null;
            }
        }).orElse(ClassHierarchyResolver.defaultResolver());
        ClassFile cf = ClassFile.of(ClassFile.ClassHierarchyResolverOption.of(r));
        // the original's outcomes: of the checks, and of generated inputs for the methods of the mutated classes
        Loader orig = new Loader(classes, deps0, cf, "", null);
        List<String> want = new ArrayList<>();
        for (Check c : checks) want.add(call(orig, c.key(), args(c, orig)));
        StringBuilder out = new StringBuilder("{\"checks\": " + checks.size() + ", \"mutants\": [\n");
        int admitted = 0, total = 0;
        for (String cls : mutate) {
            byte[] bytes = Files.readAllBytes(classes.resolve(cls + ".class"));
            ClassModel cm = cf.parse(bytes);
            List<Probe> probes = probes(cm, orig);
            for (Mutant mu : mutants(cm)) {
                total++;
                String status;
                String detail = "";
                byte[] mb;
                try {
                    mb = apply(cf, cm, mu);
                } catch (RuntimeException e) {
                    continue;      // (no valid class: not a mutant)
                }
                Loader ml = new Loader(classes, deps0, cf, cls, mb);
                // a check it fails?
                String failed = null;
                for (int i = 0; i < checks.size() && failed == null; i++) {
                    String got = call(ml, checks.get(i).key(), args(checks.get(i), ml));
                    if (!got.equals(want.get(i))) failed = checks.get(i).key() + " " + String.join(";", checks.get(i).args());
                }
                if (failed != null) {
                    status = "killed";
                    detail = failed;
                } else {
                    // does HotSpot tell it from the original on generated inputs?
                    String seen = null;
                    for (Probe p : probes) {
                        String got = call(ml, p.key, p.args);
                        if (!got.startsWith("inconclusive") && !p.want.startsWith("inconclusive") && !got.equals(p.want)) {
                            seen = p.key + " " + p.shown;
                            break;
                        }
                    }
                    if (seen == null) status = "indistinguishable";
                    else {
                        status = "admitted";
                        detail = seen;
                        admitted++;
                    }
                }
                out.append("  {\"id\": ").append(js(mu.id())).append(", \"status\": \"").append(status)
                   .append("\", \"detail\": ").append(js(detail)).append("},\n");
            }
        }
        if (out.charAt(out.length() - 2) == ',') out.setLength(out.length() - 2);
        out.append("\n], \"total\": ").append(total).append(", \"admitted\": ").append(admitted).append("}\n");
        Files.writeString(report, out.toString());
        System.out.println("speccover: " + total + " mutants of " + mutate.size() + " classes, " + admitted + " admitted by the specifications");
        System.exit(0);
    }

    private record Probe(String key, Object[] args, String shown, String want) { }

    /** Generated inputs for the methods of the class whose parameters the harness generates. */
    private static List<Probe> probes(ClassModel cm, ClassLoader orig) throws ReflectiveOperationException {
        List<Probe> out = new ArrayList<>();
        String cls = cm.thisClass().asInternalName();
        Class<?> c = Class.forName(cls.replace('/', '.'), false, orig);
        for (Method m : c.getDeclaredMethods()) {
            if (!java.lang.reflect.Modifier.isStatic(m.getModifiers())) continue;
            boolean ok = true;
            for (Class<?> p : m.getParameterTypes()) ok &= Harness.supportedType(p, false);
            if (!ok) continue;
            String key = cls + "." + m.getName() + ":" + Compare.descriptorOf(m);
            SplittableRandom rnd = new SplittableRandom(key.hashCode());
            for (int k = 0; k < 48; k++) {
                Object[] as = new Object[m.getParameterCount()];
                for (int i = 0; i < as.length; i++) as[i] = Harness.genArg(m.getParameterTypes()[i], rnd, k < 32 ? (k * (i + 1) + 7 * i) % 64 : 1000 + k);
                out.add(new Probe(key, as, java.util.Arrays.deepToString(as), call(orig, key, as)));
            }
        }
        return out;
    }

    /** The class of a type of the subject's methods, by the subject's loader (a parameter may be one of its classes). */
    private static Class<?> classOf(java.lang.constant.ClassDesc d, ClassLoader cl) throws ReflectiveOperationException {
        if (d.isPrimitive()) return (Class<?>) d.resolveConstantDesc(java.lang.invoke.MethodHandles.lookup());
        if (d.isArray()) return classOf(d.componentType(), cl).arrayType();
        String s = d.descriptorString();
        return Class.forName(s.substring(1, s.length() - 1).replace('/', '.'), false, cl);
    }

    private static Object[] args(Check c, ClassLoader cl) {
        String desc = c.key().substring(c.key().indexOf(':') + 1);
        java.lang.constant.MethodTypeDesc mt = java.lang.constant.MethodTypeDesc.ofDescriptor(desc);
        Object[] out = new Object[c.args().size()];
        try {
            for (int i = 0; i < out.length; i++) {
                Class<?> t = classOf(mt.parameterType(i), cl);
                out[i] = Harness.parseArg(c.args().get(i), t);
            }
        } catch (ReflectiveOperationException e) {
            throw new IllegalStateException(e);
        }
        return out;
    }

    private static String js(String s) {
        return "\"" + s.replace("\\", "\\\\").replace("\"", "\\\"") + "\"";
    }
}
