package jvm2lean;

import java.io.IOException;
import java.lang.classfile.ClassFile;
import java.lang.classfile.ClassModel;
import java.lang.classfile.CodeElement;
import java.lang.classfile.CodeModel;
import java.lang.classfile.Instruction;
import java.lang.classfile.Label;
import java.lang.classfile.MethodModel;
import java.lang.classfile.Opcode;
import java.lang.classfile.TypeKind;
import java.lang.classfile.attribute.CodeAttribute;
import java.lang.classfile.constantpool.ClassEntry;
import java.lang.classfile.instruction.ArrayLoadInstruction;
import java.lang.classfile.instruction.ArrayStoreInstruction;
import java.lang.classfile.instruction.BranchInstruction;
import java.lang.classfile.instruction.ConstantInstruction;
import java.lang.classfile.instruction.ConvertInstruction;
import java.lang.classfile.instruction.ExceptionCatch;
import java.lang.classfile.instruction.FieldInstruction;
import java.lang.classfile.instruction.IncrementInstruction;
import java.lang.classfile.instruction.InvokeDynamicInstruction;
import java.lang.classfile.instruction.InvokeInstruction;
import java.lang.classfile.instruction.LabelTarget;
import java.lang.classfile.instruction.LineNumber;
import java.lang.classfile.instruction.LoadInstruction;
import java.lang.classfile.instruction.LocalVariable;
import java.lang.classfile.instruction.LookupSwitchInstruction;
import java.lang.classfile.instruction.MonitorInstruction;
import java.lang.classfile.instruction.NewMultiArrayInstruction;
import java.lang.classfile.instruction.NewObjectInstruction;
import java.lang.classfile.instruction.NewPrimitiveArrayInstruction;
import java.lang.classfile.instruction.NewReferenceArrayInstruction;
import java.lang.classfile.instruction.NopInstruction;
import java.lang.classfile.instruction.OperatorInstruction;
import java.lang.classfile.instruction.ReturnInstruction;
import java.lang.classfile.instruction.StackInstruction;
import java.lang.classfile.instruction.StoreInstruction;
import java.lang.classfile.instruction.SwitchCase;
import java.lang.classfile.instruction.TableSwitchInstruction;
import java.lang.classfile.instruction.ThrowInstruction;
import java.lang.classfile.instruction.TypeCheckInstruction;
import java.lang.constant.ClassDesc;
import java.lang.constant.ConstantDesc;
import java.lang.constant.MethodTypeDesc;
import java.lang.reflect.AccessFlag;
import java.net.URI;
import java.nio.file.FileSystem;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.TreeMap;
import java.util.stream.Stream;

import jvm2lean.Ir.Ins;
import jvm2lean.Ir.MethodIr;
import jvm2lean.Ir.Op;

/**
 * Class files to IR.
 *
 * <p>Policy: an instruction is transcribed to a modelled {@code Instr} only if the Lean
 * model gives it exactly the JVMS meaning; anything else becomes {@code unsupported}
 * with a reason, so that execution reaching it is reported as unverified instead of
 * being approximated.
 */
public final class Transcriber {

    /**
     * JDK exception classes whose constructors {@code ()} and {@code (String)} only record the
     * detail message (java.lang.Throwable contract), so that {@code getClass()} and
     * {@code getMessage()} of the thrown object are fully determined by the model.
     */
    public static final Set<String> EXN_CLASSES = Set.of(
        "java/lang/Throwable", "java/lang/Exception", "java/lang/RuntimeException", "java/lang/Error",
        "java/lang/ArithmeticException", "java/lang/IllegalArgumentException",
        "java/lang/IllegalStateException", "java/lang/IndexOutOfBoundsException",
        "java/lang/ArrayIndexOutOfBoundsException", "java/lang/NullPointerException",
        "java/lang/UnsupportedOperationException", "java/lang/NumberFormatException",
        "java/lang/NegativeArraySizeException", "java/lang/ClassCastException",
        "java/lang/ArrayStoreException", "java/util/NoSuchElementException",
        "java/util/InputMismatchException", "java/util/ConcurrentModificationException");

    /**
     * {@code java.lang.Math} methods whose result the JDK specifies only up to an error bound
     * ("within 1 ulp", "within 2 ulps"): HotSpot replaces them by platform intrinsics that need not
     * agree with the bytecode in {@code java.base}.  They have no exact meaning to model.
     * ({@code StrictMath} is exact and is transcribed like any other method.)
     */
    public static final Set<String> INEXACT_MATH = Set.of(
        "java/lang/Math.sin:(D)D", "java/lang/Math.cos:(D)D", "java/lang/Math.tan:(D)D",
        "java/lang/Math.asin:(D)D", "java/lang/Math.acos:(D)D", "java/lang/Math.atan:(D)D",
        "java/lang/Math.exp:(D)D", "java/lang/Math.log:(D)D", "java/lang/Math.log10:(D)D",
        "java/lang/Math.cbrt:(D)D", "java/lang/Math.atan2:(DD)D", "java/lang/Math.pow:(DD)D",
        "java/lang/Math.sinh:(D)D", "java/lang/Math.cosh:(D)D", "java/lang/Math.tanh:(D)D",
        "java/lang/Math.asinh:(D)D", "java/lang/Math.acosh:(D)D", "java/lang/Math.atanh:(D)D",
        "java/lang/Math.hypot:(DD)D", "java/lang/Math.expm1:(D)D", "java/lang/Math.log1p:(D)D");

    /** Native methods implemented by {@code JVM.nativeCall} in the Lean model (same keys). */
    public static final Set<String> MODELED_NATIVES = Set.of(
        "java/lang/Float.floatToRawIntBits:(F)I", "java/lang/Float.intBitsToFloat:(I)F",
        "java/lang/Double.doubleToRawLongBits:(D)J", "java/lang/Double.longBitsToDouble:(J)D");

    /** Subject classes by internal name. */
    public final Map<String, ClassModel> subject = new TreeMap<>();
    private final Map<String, Optional<ClassModel>> jdkCache = new HashMap<>();
    /** Every method looked at, by key. */
    public final Map<String, MethodIr> methods = new TreeMap<>();
    private final Deque<Resolved> pending = new ArrayDeque<>();
    private FileSystem jrt;

    private record Resolved(ClassModel cm, MethodModel mm, boolean fromJdk) {
        String key() {
            return cm.thisClass().asInternalName() + "." + mm.methodName().stringValue() + ":"
                + mm.methodType().stringValue();
        }
    }

    // ---- loading --------------------------------------------------------------------

    public void loadSubjectDir(Path classesDir) throws IOException {
        try (Stream<Path> s = Files.walk(classesDir)) {
            for (Path p : (Iterable<Path>) s.filter(x -> x.toString().endsWith(".class")).sorted()::iterator) {
                loadSubjectBytes(Files.readAllBytes(p));
            }
        }
    }

    public void loadSubjectBytes(byte[] bytes) {
        ClassModel cm = ClassFile.of().parse(bytes);
        if (!cm.isModuleInfo()) subject.put(cm.thisClass().asInternalName(), cm);
    }

    private Optional<ClassModel> classOf(String internalName) {
        ClassModel s = subject.get(internalName);
        if (s != null) return Optional.of(s);
        return jdkCache.computeIfAbsent(internalName, n -> {
            try {
                if (jrt == null) jrt = FileSystems.getFileSystem(URI.create("jrt:/"));
                Path p = jrt.getPath("modules", "java.base", n + ".class");
                if (!Files.exists(p)) return Optional.empty();
                return Optional.of(ClassFile.of().parse(Files.readAllBytes(p)));
            } catch (IOException e) {
                return Optional.empty();
            }
        });
    }

    private boolean isSubject(String internalName) {
        return subject.containsKey(internalName);
    }

    /** JVMS §5.4.3.3 method resolution restricted to the class and its superclasses. */
    private Resolved resolveStatic(String owner, String name, String desc) {
        String c = owner;
        while (c != null) {
            Optional<ClassModel> cm = classOf(c);
            if (cm.isEmpty()) return null;
            for (MethodModel m : cm.get().methods()) {
                if (m.methodName().stringValue().equals(name) && m.methodType().stringValue().equals(desc)) {
                    return new Resolved(cm.get(), m, !isSubject(c));
                }
            }
            c = cm.get().superclass().map(ClassEntry::asInternalName).orElse(null);
        }
        return null;
    }

    /** True if a subject class (or a subject superclass) declares a static initialiser. */
    private boolean subjectClinit(String internalName) {
        String c = internalName;
        while (c != null && isSubject(c)) {
            ClassModel cm = subject.get(c);
            for (MethodModel m : cm.methods()) {
                if (m.methodName().stringValue().equals("<clinit>")) return true;
            }
            c = cm.superclass().map(ClassEntry::asInternalName).orElse(null);
        }
        return false;
    }

    // ---- driver ---------------------------------------------------------------------

    /** Transcribe every method of every subject class, then the JDK methods they call. */
    public void transcribeAll() {
        for (ClassModel cm : subject.values()) {
            for (MethodModel mm : cm.methods()) {
                transcribe(new Resolved(cm, mm, false));
            }
        }
        while (!pending.isEmpty()) {
            Resolved r = pending.poll();
            if (!methods.containsKey(r.key())) transcribe(r);
        }
        // class-initialiser assumptions: own class plus everything reachable through calls
        for (MethodIr m : methods.values()) {
            Set<String> seen = new java.util.HashSet<>();
            Deque<MethodIr> work = new ArrayDeque<>(List.of(m));
            while (!work.isEmpty()) {
                MethodIr x = work.poll();
                if (!seen.add(x.key())) continue;
                if (subjectClinit(x.owner)) m.initAssumptions.add(x.owner);
                for (String c : x.callees()) {
                    MethodIr y = methods.get(c);
                    if (y != null) work.add(y);
                }
            }
        }
    }

    private MethodIr transcribe(Resolved r) {
        ClassModel cm = r.cm();
        MethodModel mm = r.mm();
        MethodIr m = new MethodIr(cm.thisClass().asInternalName(), mm.methodName().stringValue(),
            mm.methodType().stringValue(), r.fromJdk());
        methods.put(m.key(), m);
        m.isStatic = mm.flags().has(AccessFlag.STATIC);
        Optional<CodeModel> code = mm.code();
        if (code.isEmpty()) {
            if (mm.flags().has(AccessFlag.NATIVE) && MODELED_NATIVES.contains(m.key())) m.isNative = true;
            else m.skipReason = mm.flags().has(AccessFlag.NATIVE) ? "native method" : "abstract method";
            return m;
        }
        if (mm.flags().has(AccessFlag.SYNCHRONIZED)) {
            m.skipReason = "synchronized method (threads are not modelled)";
        } else if (!m.isStatic) {
            m.skipReason = m.name.equals("<init>") ? "constructor (objects are not modelled)"
                : "instance method (objects are not modelled)";
        } else if (m.name.equals("<clinit>")) {
            m.skipReason = "static initialiser (static state is not modelled)";
        }
        CodeAttribute ca = (CodeAttribute) code.get();
        m.maxLocals = ca.maxLocals();

        // pass 1: label -> instruction index
        Map<Label, Integer> labelIdx = new HashMap<>();
        List<Instruction> instrs = new ArrayList<>();
        List<Integer> lines = new ArrayList<>();
        int curLine = -1;
        for (CodeElement e : code.get().elementList()) {
            if (e instanceof LabelTarget lt) {
                labelIdx.put(lt.label(), instrs.size());
            } else if (e instanceof LineNumber ln) {
                curLine = ln.line();
            } else if (e instanceof Instruction ins) {
                instrs.add(ins);
                lines.add(curLine);
            }
        }
        for (CodeElement e : code.get().elementList()) {
            if (e instanceof LocalVariable lv) {
                Integer s = labelIdx.get(lv.startScope());
                Integer t = labelIdx.get(lv.endScope());
                if (s != null && t != null) {
                    m.localNames.add(new Ir.LocalName(lv.slot(), s, t, lv.name().stringValue()));
                }
            }
        }
        // exception table: instruction ranges protected by some handler
        boolean[] inTry = new boolean[instrs.size() + 1];
        for (ExceptionCatch ec : code.get().exceptionHandlers()) {
            int s = labelIdx.getOrDefault(ec.tryStart(), 0);
            int t = labelIdx.getOrDefault(ec.tryEnd(), instrs.size());
            for (int i = s; i < t && i < instrs.size(); i++) inTry[i] = true;
        }

        // pass 2
        for (int idx = 0; idx < instrs.size(); idx++) {
            Ins out = convert(instrs.get(idx), labelIdx, m);
            if (inTry[idx] && mayThrow(out.op)) {
                out = Ins.unsupported(out.op.lname() + " inside a try block (exception handlers are not modelled)",
                    "exception-handler");
            }
            out.line = lines.get(idx);
            m.code.add(out);
        }
        return m;
    }

    private static boolean mayThrow(Op op) {
        switch (op) {
            case idiv: case irem: case ldiv: case lrem:
            case iaload: case laload: case faload: case daload: case baload: case caload: case saload:
            case iastore: case lastore: case fastore: case dastore: case bastore: case castore: case sastore:
            case arraylength: case newarray: case newarray_long: case newarray_double:
            case athrow: case invokestatic:
                return true;
            default:
                return false;
        }
    }

    // ---- one instruction ------------------------------------------------------------

    private static final Map<Opcode, Op> SIMPLE = new java.util.EnumMap<>(Opcode.class);
    static {
        Object[][] t = {
            {Opcode.POP, Op.pop}, {Opcode.POP2, Op.pop2}, {Opcode.DUP, Op.dup}, {Opcode.DUP_X1, Op.dup_x1},
            {Opcode.DUP_X2, Op.dup_x2}, {Opcode.DUP2, Op.dup2}, {Opcode.DUP2_X1, Op.dup2_x1},
            {Opcode.DUP2_X2, Op.dup2_x2}, {Opcode.SWAP, Op.swap},
            {Opcode.IADD, Op.iadd}, {Opcode.ISUB, Op.isub}, {Opcode.IMUL, Op.imul}, {Opcode.IDIV, Op.idiv},
            {Opcode.IREM, Op.irem}, {Opcode.INEG, Op.ineg}, {Opcode.ISHL, Op.ishl}, {Opcode.ISHR, Op.ishr},
            {Opcode.IUSHR, Op.iushr}, {Opcode.IAND, Op.iand}, {Opcode.IOR, Op.ior}, {Opcode.IXOR, Op.ixor},
            {Opcode.LADD, Op.ladd}, {Opcode.LSUB, Op.lsub}, {Opcode.LMUL, Op.lmul}, {Opcode.LDIV, Op.ldiv},
            {Opcode.LREM, Op.lrem}, {Opcode.LNEG, Op.lneg}, {Opcode.LSHL, Op.lshl}, {Opcode.LSHR, Op.lshr},
            {Opcode.LUSHR, Op.lushr}, {Opcode.LAND, Op.land}, {Opcode.LOR, Op.lor}, {Opcode.LXOR, Op.lxor},
            {Opcode.I2L, Op.i2l}, {Opcode.L2I, Op.l2i}, {Opcode.I2B, Op.i2b}, {Opcode.I2C, Op.i2c},
            {Opcode.I2S, Op.i2s}, {Opcode.LCMP, Op.lcmp}, {Opcode.ARRAYLENGTH, Op.arraylength},
            {Opcode.IALOAD, Op.iaload}, {Opcode.LALOAD, Op.laload}, {Opcode.BALOAD, Op.baload},
            {Opcode.CALOAD, Op.caload}, {Opcode.SALOAD, Op.saload},
            {Opcode.IASTORE, Op.iastore}, {Opcode.LASTORE, Op.lastore}, {Opcode.BASTORE, Op.bastore},
            {Opcode.CASTORE, Op.castore}, {Opcode.SASTORE, Op.sastore},
            {Opcode.FADD, Op.fadd}, {Opcode.FSUB, Op.fsub}, {Opcode.FMUL, Op.fmul}, {Opcode.FDIV, Op.fdiv},
            {Opcode.FREM, Op.frem}, {Opcode.FNEG, Op.fneg},
            {Opcode.DADD, Op.dadd}, {Opcode.DSUB, Op.dsub}, {Opcode.DMUL, Op.dmul}, {Opcode.DDIV, Op.ddiv},
            {Opcode.DREM, Op.drem}, {Opcode.DNEG, Op.dneg},
            {Opcode.I2F, Op.i2f}, {Opcode.I2D, Op.i2d}, {Opcode.L2F, Op.l2f}, {Opcode.L2D, Op.l2d},
            {Opcode.F2I, Op.f2i}, {Opcode.F2L, Op.f2l}, {Opcode.F2D, Op.f2d},
            {Opcode.D2I, Op.d2i}, {Opcode.D2L, Op.d2l}, {Opcode.D2F, Op.d2f},
            {Opcode.FCMPL, Op.fcmpl}, {Opcode.FCMPG, Op.fcmpg}, {Opcode.DCMPL, Op.dcmpl}, {Opcode.DCMPG, Op.dcmpg},
            {Opcode.FALOAD, Op.faload}, {Opcode.DALOAD, Op.daload},
            {Opcode.FASTORE, Op.fastore}, {Opcode.DASTORE, Op.dastore},
        };
        for (Object[] r : t) SIMPLE.put((Opcode) r[0], (Op) r[1]);
    }

    private Ins convert(Instruction ins, Map<Label, Integer> labelIdx, MethodIr m) {
        Opcode opc = ins.opcode();
        String mn = opc.name().toLowerCase();
        switch (ins) {
            case NopInstruction x: return Ins.of(Op.nop);
            case ConstantInstruction x: {
                if (opc == Opcode.ACONST_NULL) return Ins.of(Op.aconst_null);
                ConstantDesc v = x.constantValue();
                if (v instanceof Integer i) {
                    Ins o = Ins.of(Op.iconst);
                    o.imm = i;
                    return o;
                }
                if (v instanceof Long l) {
                    Ins o = Ins.of(Op.lconst);
                    o.imm = l;
                    return o;
                }
                if (v instanceof String s) {
                    if (!Ir.wellFormed(s)) return Ins.unsupported("ldc of a string with an unpaired surrogate", "string");
                    Ins o = Ins.of(Op.ldc_str);
                    o.s = s;
                    return o;
                }
                if (v instanceof Float f) {
                    // floatToIntBits: every NaN constant becomes the canonical NaN (the model has only one)
                    Ins o = Ins.of(Op.fconst);
                    o.imm = Float.floatToIntBits(f);
                    return o;
                }
                if (v instanceof Double d) {
                    Ins o = Ins.of(Op.dconst);
                    o.imm = Double.doubleToLongBits(d);
                    return o;
                }
                return Ins.unsupported(mn + " of a non-primitive constant", "object");
            }
            case LoadInstruction x:
                return local(x.typeKind(), x.slot(), Op.iload, Op.lload, Op.fload, Op.dload, Op.aload, mn);
            case StoreInstruction x:
                return local(x.typeKind(), x.slot(), Op.istore, Op.lstore, Op.fstore, Op.dstore, Op.astore, mn);
            case IncrementInstruction x: {
                Ins o = Ins.of(Op.iinc);
                o.n = x.slot();
                o.imm = x.constant();
                return o;
            }
            case StackInstruction x: return simple(opc, mn, "stack");
            case OperatorInstruction x: return simple(opc, mn, "other");
            case ConvertInstruction x: return simple(opc, mn, "other");
            case ArrayLoadInstruction x:
                return simple(opc, mn, opc == Opcode.AALOAD ? "array:reference" : "other");
            case ArrayStoreInstruction x:
                return simple(opc, mn, opc == Opcode.AASTORE ? "array:reference" : "other");
            case BranchInstruction x: {
                int t = labelIdx.get(x.target());
                String name = opc.name();
                if (name.endsWith("_W")) name = name.substring(0, name.length() - 2);
                Ins o;
                if (name.equals("GOTO")) {
                    o = Ins.of(Op.goto_);
                } else if (name.equals("IFNULL")) {
                    o = Ins.of(Op.ifnull);
                } else if (name.equals("IFNONNULL")) {
                    o = Ins.of(Op.ifnonnull);
                } else if (name.startsWith("IF_ICMP")) {
                    o = Ins.of(Op.if_icmp);
                    o.s = name.substring(7).toLowerCase();
                } else if (name.startsWith("IF_ACMP")) {
                    o = Ins.of(Op.if_acmp);
                    o.flag = name.endsWith("EQ");
                } else if (name.startsWith("IF")) {
                    o = Ins.of(Op.if_);
                    o.s = name.substring(2).toLowerCase();
                } else {
                    return Ins.unsupported(mn, "jsr");
                }
                o.target = t;
                return o;
            }
            case TableSwitchInstruction x: return sw(Op.tableswitch, x.cases(), x.defaultTarget(), labelIdx);
            case LookupSwitchInstruction x: return sw(Op.lookupswitch, x.cases(), x.defaultTarget(), labelIdx);
            case ReturnInstruction x:
                switch (x.typeKind()) {
                    case VOID: return Ins.of(Op.return_);
                    case INT: case BOOLEAN: case BYTE: case CHAR: case SHORT: {
                        // JVMS 6.5 ireturn: the value is narrowed to the declared return type
                        Ins o = Ins.of(Op.ireturn);
                        String rt = m.desc.substring(m.desc.indexOf(')') + 1);
                        o.s = rt.equals("Z") ? "bool" : rt.equals("B") ? "byte" : rt.equals("C") ? "char"
                            : rt.equals("S") ? "short" : "int";
                        return o;
                    }
                    case LONG: return Ins.of(Op.lreturn);
                    case FLOAT: return Ins.of(Op.freturn);
                    case DOUBLE: return Ins.of(Op.dreturn);
                    default: return Ins.of(Op.areturn);
                }
            case NewPrimitiveArrayInstruction x: {
                String k = elemKind(x.typeKind());
                if (x.typeKind() == TypeKind.LONG) return Ins.of(Op.newarray_long);
                if (x.typeKind() == TypeKind.DOUBLE) return Ins.of(Op.newarray_double);
                if (k == null) return Ins.unsupported("newarray of " + x.typeKind().name().toLowerCase(), "other");
                Ins o = Ins.of(Op.newarray);
                o.s = k;
                return o;
            }
            case NewReferenceArrayInstruction x: return Ins.unsupported("anewarray", "array:reference");
            case NewMultiArrayInstruction x: return Ins.unsupported("multianewarray", "array:reference");
            case NewObjectInstruction x: {
                String c = x.className().asInternalName();
                if (EXN_CLASSES.contains(c)) {
                    Ins o = Ins.of(Op.new_exn);
                    o.s = c;
                    return o;
                }
                return Ins.unsupported("new " + c, "object:new");
            }
            case ThrowInstruction x: return Ins.of(Op.athrow);
            case FieldInstruction x: {
                boolean st = opc == Opcode.GETSTATIC || opc == Opcode.PUTSTATIC;
                return Ins.unsupported(mn + " " + x.owner().asInternalName() + "." + x.name().stringValue(),
                    st ? "field:static" : "field:instance");
            }
            case InvokeDynamicInstruction x: {
                String owner = x.bootstrapMethod().owner().descriptorString();
                boolean concat = owner.equals("Ljava/lang/invoke/StringConcatFactory;");
                return Ins.unsupported("invokedynamic " + x.bootstrapMethod().methodName()
                    + (concat ? " (string concatenation)" : ""), concat ? "indy:string-concat" : "indy:lambda");
            }
            case InvokeInstruction x: return invoke(x, opc, m);
            case TypeCheckInstruction x: return Ins.unsupported(mn, "object:typecheck");
            case MonitorInstruction x: return Ins.unsupported(mn, "monitor");
            default: return Ins.unsupported(mn, "other");
        }
    }

    private static Ins local(TypeKind k, int slot, Op i, Op l, Op f, Op d, Op a, String mn) {
        Op op;
        switch (k) {
            case INT: case BOOLEAN: case BYTE: case CHAR: case SHORT: op = i; break;
            case LONG: op = l; break;
            case FLOAT: op = f; break;
            case DOUBLE: op = d; break;
            case REFERENCE: op = a; break;
            default: return Ins.unsupported(mn, "other");
        }
        Ins o = Ins.of(op);
        o.n = slot;
        return o;
    }

    private static Ins simple(Opcode opc, String mn, String category) {
        Op op = SIMPLE.get(opc);
        if (op != null) return Ins.of(op);
        return Ins.unsupported(mn, category);
    }

    private static Ins sw(Op op, List<SwitchCase> cases, Label def, Map<Label, Integer> labelIdx) {
        Ins o = Ins.of(op);
        o.target = labelIdx.get(def);
        o.keys = new int[cases.size()];
        o.targets = new int[cases.size()];
        for (int i = 0; i < cases.size(); i++) {
            o.keys[i] = cases.get(i).caseValue();
            o.targets[i] = labelIdx.get(cases.get(i).target());
        }
        return o;
    }

    /** Element kind of a primitive array with 32-bit storage. */
    static String elemKind(TypeKind k) {
        switch (k) {
            case BOOLEAN: return "bool";
            case BYTE: return "byte";
            case CHAR: return "char";
            case SHORT: return "short";
            case INT: return "int";
            case FLOAT: return "float";
            default: return null;
        }
    }

    /** Value kind of a descriptor type at a call boundary: I, J, F, D, A (reference). */
    static char argKind(ClassDesc d) {
        String s = d.descriptorString();
        switch (s.charAt(0)) {
            case 'I': case 'Z': case 'B': case 'S': case 'C': return 'I';
            case 'J': return 'J';
            case 'F': return 'F';
            case 'D': return 'D';
            default: return 'A';
        }
    }

    /** Return kind at a call site, or 0 if values of that type cannot be returned in the model. */
    static char retKind(ClassDesc d) {
        String s = d.descriptorString();
        switch (s) {
            case "V": return 'V';
            case "I": case "Z": case "B": case "S": case "C": return 'I';
            case "J": return 'J';
            case "F": return 'F';
            case "D": return 'D';
            case "[I": case "[Z": case "[B": case "[S": case "[C": case "[J": case "[F": case "[D": return 'A';
            default: return 0;
        }
    }

    private Ins invoke(InvokeInstruction x, Opcode opc, MethodIr m) {
        String owner = x.owner().asInternalName();
        String name = x.name().stringValue();
        String desc = x.type().stringValue();
        String ref = owner + "." + name + ":" + desc;
        if (opc == Opcode.INVOKESPECIAL && name.equals("<init>") && EXN_CLASSES.contains(owner)
            && (desc.equals("()V") || desc.equals("(Ljava/lang/String;)V"))) {
            Ins o = Ins.of(Op.init_exn);
            o.flag = desc.startsWith("(L");
            return o;
        }
        if (opc != Opcode.INVOKESTATIC) {
            String cat = opc == Opcode.INVOKESPECIAL ? (name.equals("<init>") ? "object:constructor" : "call:special")
                : opc == Opcode.INVOKEINTERFACE ? "call:interface" : "call:virtual";
            return Ins.unsupported(opc.name().toLowerCase() + " " + ref, cat);
        }
        MethodTypeDesc mt = x.typeSymbol();
        char rk = retKind(mt.returnType());
        if (rk == 0) return Ins.unsupported("invokestatic " + ref + " (returns an object)", "call:returns-object");
        if (INEXACT_MATH.contains(ref)) {
            return Ins.unsupported("invokestatic " + ref + " (the JDK specifies the result only to within 1-2 ulp)",
                "float:inexact");
        }
        Resolved r = resolveStatic(owner, name, desc);
        if (r == null) return Ins.unsupported("invokestatic " + ref + " (class not available)", "call:unresolved");
        if (!r.mm().flags().has(AccessFlag.STATIC)) return Ins.unsupported("invokestatic " + ref + " (not static)", "call:unresolved");
        if (r.mm().code().isEmpty() && !MODELED_NATIVES.contains(r.key())) {
            return Ins.unsupported("invokestatic " + ref + " (native)", "call:native");
        }
        if (r.mm().flags().has(AccessFlag.SYNCHRONIZED)) return Ins.unsupported("invokestatic " + ref + " (synchronized)", "monitor");
        Ins o = Ins.of(Op.invokestatic);
        o.callee = r.key();
        o.n = mt.parameterCount();
        o.ret = rk;
        if (!methods.containsKey(o.callee)) pending.add(r);
        return o;
    }
}
