package jvm2lean;

import java.io.PrintWriter;
import java.lang.classfile.ClassFile;
import java.lang.classfile.CodeBuilder;
import java.lang.classfile.Label;
import java.lang.classfile.Opcode;
import java.lang.classfile.TypeKind;
import java.lang.classfile.instruction.SwitchCase;
import java.lang.constant.ClassDesc;
import java.lang.constant.ConstantDescs;
import java.lang.constant.MethodTypeDesc;
import java.lang.reflect.Method;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.SplittableRandom;
import java.util.TreeMap;

import jvm2lean.Ir.Ins;
import jvm2lean.Ir.MethodIr;

/**
 * Conformance tests for the Lean model: random, verifiable, terminating bytecode.
 *
 * <p>Programs are built directly as class files (not from Java source), so they exercise
 * instruction sequences javac never emits: arbitrary operand-stack shuffles, all forms of
 * the {@code dup} family, comparisons of references, switches on arbitrary keys, stores of
 * out-of-range values into narrow arrays, and so on.  Each class is run on HotSpot and
 * transcribed by the same {@link Transcriber} as a subject; the Lean model must then
 * produce identical outcomes.
 */
public final class RandGen {

    enum Ty {
        I, J, F, D, S, N, AI, AJ, AB, AC, AS, AZ, AF, AD;

        boolean ref() {
            return ordinal() >= S.ordinal();
        }

        boolean arr() {
            return ordinal() >= AI.ordinal();
        }

        boolean cat2() {
            return this == J || this == D;
        }

        ClassDesc desc() {
            switch (this) {
                case I: return ConstantDescs.CD_int;
                case J: return ConstantDescs.CD_long;
                case F: return ConstantDescs.CD_float;
                case D: return ConstantDescs.CD_double;
                case AF: return ConstantDescs.CD_float.arrayType();
                case AD: return ConstantDescs.CD_double.arrayType();
                case AI: return ConstantDescs.CD_int.arrayType();
                case AJ: return ConstantDescs.CD_long.arrayType();
                case AB: return ConstantDescs.CD_byte.arrayType();
                case AC: return ConstantDescs.CD_char.arrayType();
                case AS: return ConstantDescs.CD_short.arrayType();
                case AZ: return ConstantDescs.CD_boolean.arrayType();
                default: throw new IllegalStateException();
            }
        }

        TypeKind elem() {
            switch (this) {
                case AI: return TypeKind.INT;
                case AJ: return TypeKind.LONG;
                case AB: return TypeKind.BYTE;
                case AC: return TypeKind.CHAR;
                case AS: return TypeKind.SHORT;
                case AF: return TypeKind.FLOAT;
                case AD: return TypeKind.DOUBLE;
                default: return TypeKind.BOOLEAN;
            }
        }

        /** Type of an element loaded from an array of this type. */
        Ty loaded() {
            return this == AJ ? J : this == AF ? F : this == AD ? D : I;
        }

        static Ty ofDesc(String d) {
            switch (d) {
                case "J": return J;
                case "F": return F;
                case "D": return D;
                default: return I;
            }
        }
    }

    static final Ty[] ARR = {Ty.AI, Ty.AJ, Ty.AB, Ty.AC, Ty.AS, Ty.AZ, Ty.AF, Ty.AD};

    /**
     * @param narrow for an int-like result, the declared return type: I, Z, B, C or S.  The body
     *     returns an arbitrary int; the JVM narrows it to the declared type (JVMS 6.5 ireturn).
     */
    record Sig(String name, List<Ty> params, Ty ret, char narrow) {
        MethodTypeDesc desc() {
            List<ClassDesc> ps = new ArrayList<>();
            for (Ty t : params) ps.add(t.desc());
            ClassDesc r = ret == null ? ConstantDescs.CD_void : ret != Ty.I ? ret.desc()
                : narrow == 'Z' ? ConstantDescs.CD_boolean : narrow == 'B' ? ConstantDescs.CD_byte
                : narrow == 'C' ? ConstantDescs.CD_char : narrow == 'S' ? ConstantDescs.CD_short : ConstantDescs.CD_int;
            return MethodTypeDesc.of(r, ps);
        }
    }

    /** A JDK static method the model covers completely. */
    record Lib(ClassDesc owner, String name, String desc) {
        MethodTypeDesc mtd() {
            return MethodTypeDesc.ofDescriptor(desc);
        }
    }

    private static final String[][] LIB_CANDIDATES = {
        {"java.lang.Math", "abs", "(I)I"}, {"java.lang.Math", "abs", "(J)J"}, {"java.lang.Math", "max", "(II)I"},
        {"java.lang.Math", "min", "(II)I"}, {"java.lang.Math", "max", "(JJ)J"}, {"java.lang.Math", "min", "(JJ)J"},
        {"java.lang.Math", "addExact", "(II)I"}, {"java.lang.Math", "subtractExact", "(II)I"},
        {"java.lang.Math", "multiplyExact", "(II)I"}, {"java.lang.Math", "negateExact", "(I)I"},
        {"java.lang.Math", "addExact", "(JJ)J"}, {"java.lang.Math", "subtractExact", "(JJ)J"},
        {"java.lang.Math", "multiplyExact", "(JJ)J"}, {"java.lang.Math", "floorDiv", "(II)I"},
        {"java.lang.Math", "floorMod", "(II)I"}, {"java.lang.Math", "floorDiv", "(JJ)J"},
        {"java.lang.Math", "floorMod", "(JJ)J"}, {"java.lang.Math", "toIntExact", "(J)I"},
        {"java.lang.Math", "absExact", "(I)I"}, {"java.lang.Math", "multiplyHigh", "(JJ)J"},
        {"java.lang.Math", "incrementExact", "(I)I"}, {"java.lang.Math", "decrementExact", "(I)I"},
        {"java.lang.Math", "ceilDiv", "(II)I"}, {"java.lang.Math", "ceilMod", "(II)I"},
        {"java.lang.Integer", "bitCount", "(I)I"}, {"java.lang.Integer", "numberOfTrailingZeros", "(I)I"},
        {"java.lang.Integer", "numberOfLeadingZeros", "(I)I"}, {"java.lang.Integer", "reverse", "(I)I"},
        {"java.lang.Integer", "reverseBytes", "(I)I"}, {"java.lang.Integer", "signum", "(I)I"},
        {"java.lang.Integer", "highestOneBit", "(I)I"}, {"java.lang.Integer", "lowestOneBit", "(I)I"},
        {"java.lang.Integer", "rotateLeft", "(II)I"}, {"java.lang.Integer", "rotateRight", "(II)I"},
        {"java.lang.Integer", "compare", "(II)I"}, {"java.lang.Integer", "compareUnsigned", "(II)I"},
        {"java.lang.Integer", "divideUnsigned", "(II)I"}, {"java.lang.Integer", "remainderUnsigned", "(II)I"},
        {"java.lang.Integer", "sum", "(II)I"}, {"java.lang.Integer", "toUnsignedLong", "(I)J"},
        {"java.lang.Long", "bitCount", "(J)I"}, {"java.lang.Long", "numberOfTrailingZeros", "(J)I"},
        {"java.lang.Long", "numberOfLeadingZeros", "(J)I"}, {"java.lang.Long", "signum", "(J)I"},
        {"java.lang.Long", "compare", "(JJ)I"}, {"java.lang.Long", "hashCode", "(J)I"},
        {"java.lang.Long", "reverse", "(J)J"}, {"java.lang.Long", "reverseBytes", "(J)J"},
        {"java.lang.Long", "highestOneBit", "(J)J"}, {"java.lang.Long", "lowestOneBit", "(J)J"},
        {"java.lang.Long", "rotateLeft", "(JI)J"}, {"java.lang.Long", "sum", "(JJ)J"},
        {"java.lang.Long", "compareUnsigned", "(JJ)I"}, {"java.lang.Long", "divideUnsigned", "(JJ)J"},
        {"java.lang.Long", "remainderUnsigned", "(JJ)J"},
        {"java.lang.Byte", "toUnsignedInt", "(B)I"}, {"java.lang.Short", "toUnsignedInt", "(S)I"},
        {"java.lang.Short", "reverseBytes", "(S)S"}, {"java.lang.Character", "reverseBytes", "(C)C"},
        {"java.lang.Boolean", "logicalXor", "(ZZ)Z"}, {"java.lang.Boolean", "hashCode", "(Z)I"},
        // floating point: only methods that never ask for the bit pattern of a NaN
        {"java.lang.Float", "floatToIntBits", "(F)I"}, {"java.lang.Double", "doubleToLongBits", "(D)J"},
        {"java.lang.Float", "intBitsToFloat", "(I)F"}, {"java.lang.Double", "longBitsToDouble", "(J)D"},
        {"java.lang.Float", "compare", "(FF)I"}, {"java.lang.Double", "compare", "(DD)I"},
        {"java.lang.Float", "isNaN", "(F)Z"}, {"java.lang.Double", "isNaN", "(D)Z"},
        {"java.lang.Float", "hashCode", "(F)I"}, {"java.lang.Double", "hashCode", "(D)I"},
        {"java.lang.Float", "sum", "(FF)F"}, {"java.lang.Double", "sum", "(DD)D"},
        {"java.lang.Math", "max", "(FF)F"}, {"java.lang.Math", "min", "(FF)F"},
        {"java.lang.Math", "max", "(DD)D"}, {"java.lang.Math", "min", "(DD)D"},
        {"java.lang.Math", "toRadians", "(D)D"}, {"java.lang.Math", "toDegrees", "(D)D"},
    };

    private static final int[] IC = {
        0, 1, -1, 2, 3, 5, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 127, 128, 255, 256, -128, -129, 32767, 32768,
        -32768, 65535, 65536, 1 << 30, Integer.MAX_VALUE, Integer.MIN_VALUE, 0x55555555, 0xAAAAAAAA, 1000003};
    private static final long[] JC = {
        0, 1, -1, 2, 31, 32, 63, 64, 255, 65535, 1L << 31, (1L << 31) - 1, 1L << 32, 1L << 62, Long.MAX_VALUE,
        Long.MIN_VALUE, 0x5555555555555555L, 0xAAAAAAAAAAAAAAAAL, -1000000007L, 0xFFFFFFFFL};
    /** Exception classes thrown by generated code (each has constructors () and (String)). */
    private static final String[] EXNS = {
        "java/lang/Throwable", "java/lang/Exception", "java/lang/RuntimeException", "java/lang/Error",
        "java/lang/ArithmeticException", "java/lang/IllegalArgumentException",
        "java/lang/IllegalStateException", "java/lang/IndexOutOfBoundsException",
        "java/lang/ArrayIndexOutOfBoundsException", "java/lang/NullPointerException",
        "java/lang/UnsupportedOperationException", "java/lang/NumberFormatException",
        "java/lang/NegativeArraySizeException", "java/lang/ClassCastException",
        "java/lang/ArrayStoreException", "java/util/NoSuchElementException",
        "java/util/InputMismatchException", "java/util/ConcurrentModificationException"};
    private static final String[] MSGS = {"", "x", "integer overflow", "n must be >= 0", "é中\"\\\n", "a b c"};

    private final SplittableRandom r;
    private final List<Lib> libs = new ArrayList<>();

    public RandGen(long seed) {
        this.r = new SplittableRandom(seed);
        probeLibs();
    }

    /** Keep the library methods that this JDK has. */
    private void probeLibs() {
        ClassDesc probe = ClassDesc.of("gen.Probe");
        byte[] bytes = ClassFile.of().build(probe, clb -> {
            for (int i = 0; i < LIB_CANDIDATES.length; i++) {
                String[] c = LIB_CANDIDATES[i];
                MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(c[2]);
                clb.withMethodBody("p" + i, mt, ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC, cb -> {
                    int slot = 0;
                    for (ClassDesc p : mt.parameterList()) {
                        TypeKind tk = TypeKind.from(p).asLoadable();
                        cb.loadLocal(tk, slot);
                        slot += tk.slotSize();
                    }
                    cb.invokestatic(ClassDesc.of(c[0]), c[1], mt);
                    cb.return_(TypeKind.from(mt.returnType()).asLoadable());
                });
            }
        });
        Transcriber t = new Transcriber();
        t.classes.addSubjectBytes(bytes);
        t.transcribeAll();
        Analysis a = new Analysis(t);
        for (int i = 0; i < LIB_CANDIDATES.length; i++) {
            String[] c = LIB_CANDIDATES[i];
            MethodIr m = t.methods.get("gen/Probe.p" + i + ":" + c[2]);
            // every candidate is hand-picked to be within the model; the conformance run itself
            // (which rejects any `unsupported` outcome) checks that
            MethodIr callee = t.methods.get(c[0].replace('.', '/') + "." + c[1] + ":" + c[2]);
            if (m != null && callee != null && callee.inProgram) {
                libs.add(new Lib(ClassDesc.of(c[0]), c[1], c[2]));
            }
        }
    }

    public int libCount() {
        return libs.size();
    }

    // ---- one method -----------------------------------------------------------------

    private final class Ctx {
        final CodeBuilder cb;
        final Sig sig;
        final List<Sig> later;
        final ClassDesc self;
        final List<Ty> stack = new ArrayList<>();
        final List<Integer> ints = new ArrayList<>();      // readable int slots
        final List<Integer> wints = new ArrayList<>();     // writable int slots
        final List<Integer> longs = new ArrayList<>();
        final List<Integer> wlongs = new ArrayList<>();
        final List<Integer> floats = new ArrayList<>();
        final List<Integer> wfloats = new ArrayList<>();
        final List<Integer> doubles = new ArrayList<>();
        final List<Integer> wdoubles = new ArrayList<>();
        int accF;
        int accD;
        int tmpD;
        final Map<Ty, List<Integer>> arrs = new LinkedHashMap<>();
        int acc;
        int accL;
        int tmpJ;
        int strSlot;
        int next;
        int nest;

        Ctx(CodeBuilder cb, Sig sig, List<Sig> later, ClassDesc self) {
            this.cb = cb;
            this.sig = sig;
            this.later = later;
            this.self = self;
            for (Ty t : ARR) arrs.put(t, new ArrayList<>());
        }

        int alloc(boolean wide) {
            int s = next;
            next += wide ? 2 : 1;
            return s;
        }

        void push(Ty t) {
            stack.add(t);
        }

        Ty pop() {
            return stack.remove(stack.size() - 1);
        }

        Ty top(int k) {
            return stack.get(stack.size() - 1 - k);
        }

        int depth() {
            return stack.size();
        }

        boolean has(int n) {
            return stack.size() >= n;
        }
    }

    private int pick(List<Integer> xs) {
        return xs.get(r.nextInt(xs.size()));
    }

    private int ic() {
        return r.nextInt(4) == 0 ? r.nextInt() : r.nextInt(3) == 0 ? r.nextInt(-9, 10) : IC[r.nextInt(IC.length)];
    }

    private long jc() {
        return r.nextInt(4) == 0 ? r.nextLong() : r.nextInt(3) == 0 ? r.nextInt(-9, 10) : JC[r.nextInt(JC.length)];
    }

    private float fc() {
        return Harness.genFloat(r, r.nextInt(3) == 0 ? 1000 : r.nextInt(Harness.FBITS.length));
    }

    private double dc() {
        return Harness.genDouble(r, r.nextInt(3) == 0 ? 1000 : r.nextInt(Harness.DBITS.length));
    }

    private void body(Ctx c) {
        CodeBuilder cb = c.cb;
        // parameters
        for (Ty t : c.sig.params()) {
            int s = c.alloc(t.cat2());
            if (t == Ty.I) c.ints.add(s);
            else if (t == Ty.J) c.longs.add(s);
            else if (t == Ty.F) c.floats.add(s);
            else if (t == Ty.D) c.doubles.add(s);
            else c.arrs.get(t).add(s);
        }
        // scratch locals, all initialised here so that every slot has one type for the whole method
        for (int i = 0; i < 3; i++) {
            int s = c.alloc(false);
            if (c.ints.isEmpty() || r.nextBoolean()) cb.loadConstant(ic());
            else cb.iload(pick(c.ints));
            cb.istore(s);
            c.ints.add(s);
            c.wints.add(s);
        }
        for (int i = 0; i < 2; i++) {
            int s = c.alloc(true);
            if (c.longs.isEmpty() || r.nextBoolean()) cb.loadConstant(jc());
            else cb.lload(pick(c.longs));
            cb.lstore(s);
            c.longs.add(s);
            c.wlongs.add(s);
        }
        for (int i = 0; i < 2; i++) {
            int s = c.alloc(false);
            if (c.floats.isEmpty() || r.nextBoolean()) cb.loadConstant(fc());
            else cb.fload(pick(c.floats));
            cb.fstore(s);
            c.floats.add(s);
            c.wfloats.add(s);
        }
        for (int i = 0; i < 2; i++) {
            int s = c.alloc(true);
            if (c.doubles.isEmpty() || r.nextBoolean()) cb.loadConstant(dc());
            else cb.dload(pick(c.doubles));
            cb.dstore(s);
            c.doubles.add(s);
            c.wdoubles.add(s);
        }
        c.accF = c.alloc(false);
        cb.fconst_0();
        cb.fstore(c.accF);
        c.accD = c.alloc(true);
        cb.dconst_0();
        cb.dstore(c.accD);
        c.tmpD = c.alloc(true);
        cb.dconst_0();
        cb.dstore(c.tmpD);
        for (Ty t : ARR) {
            int s = c.alloc(false);
            cb.loadConstant(r.nextInt(3) == 0 ? 4 : 8);
            cb.newarray(t.elem());
            cb.astore(s);
            c.arrs.get(t).add(s);
        }
        c.strSlot = c.alloc(false);
        cb.loadConstant(MSGS[r.nextInt(MSGS.length)]);
        cb.astore(c.strSlot);
        c.acc = c.alloc(false);
        cb.iconst_0();
        cb.istore(c.acc);
        c.accL = c.alloc(true);
        cb.lconst_0();
        cb.lstore(c.accL);
        c.tmpJ = c.alloc(true);
        cb.lconst_0();
        cb.lstore(c.tmpJ);

        stmts(c, 2 + r.nextInt(4));
        finish(c);
    }

    private void finish(Ctx c) {
        CodeBuilder cb = c.cb;
        Ty ret = c.sig.ret();
        if (ret == null) {
            cb.return_();
        } else if (ret == Ty.I) {
            cb.iload(c.acc);
            cb.lload(c.accL);
            cb.lload(c.accL);
            cb.bipush(32);
            cb.lushr();
            cb.lxor();
            cb.l2i();
            cb.ixor();
            cb.ireturn();
        } else if (ret == Ty.J) {
            cb.lload(c.accL);
            cb.loadConstant(31L);
            cb.lmul();
            cb.iload(c.acc);
            cb.i2l();
            cb.ladd();
            cb.lreturn();
        } else if (ret == Ty.F) {
            cb.fload(c.accF);
            cb.freturn();
        } else if (ret == Ty.D) {
            cb.dload(c.accD);
            cb.dreturn();
        } else {
            cb.aload(pick(c.arrs.get(ret)));
            cb.areturn();
        }
    }

    private void stmts(Ctx c, int n) {
        for (int i = 0; i < n; i++) {
            int k = r.nextInt(100);
            if (c.nest >= 3 || k < 50) {
                soup(c, 4 + r.nextInt(22));
            } else if (k < 64) {
                ifElse(c);
            } else if (k < 76) {
                loop(c);
            } else if (k < 86) {
                sw(c);
            } else if (k < 94) {
                guarded(c, true);
            } else {
                guarded(c, false);
            }
        }
    }

    private static final Opcode[] IF1 = {Opcode.IFEQ, Opcode.IFNE, Opcode.IFLT, Opcode.IFGE, Opcode.IFGT, Opcode.IFLE};
    private static final Opcode[] IF2 = {Opcode.IF_ICMPEQ, Opcode.IF_ICMPNE, Opcode.IF_ICMPLT, Opcode.IF_ICMPGE,
        Opcode.IF_ICMPGT, Opcode.IF_ICMPLE};

    private void ifElse(Ctx c) {
        CodeBuilder cb = c.cb;
        Label els = cb.newLabel();
        Label end = cb.newLabel();
        cb.iload(pick(c.ints));
        if (r.nextBoolean()) {
            cb.loadConstant(r.nextInt(-2, 3));
            cb.branch(IF2[r.nextInt(6)], els);
        } else {
            cb.branch(IF1[r.nextInt(6)], els);
        }
        c.nest++;
        stmts(c, 1 + r.nextInt(2));
        cb.goto_(end);
        cb.labelBinding(els);
        stmts(c, 1 + r.nextInt(2));
        c.nest--;
        cb.labelBinding(end);
    }

    private void loop(Ctx c) {
        CodeBuilder cb = c.cb;
        int ctr = c.alloc(false);
        Label head = cb.newLabel();
        Label end = cb.newLabel();
        cb.iconst_0();
        cb.istore(ctr);
        cb.labelBinding(head);
        cb.iload(ctr);
        cb.loadConstant(1 + r.nextInt(4));
        cb.if_icmpge(end);
        c.nest++;
        c.ints.add(ctr);
        stmts(c, 1 + r.nextInt(2));
        c.ints.remove(Integer.valueOf(ctr));
        c.nest--;
        cb.iinc(ctr, 1);
        cb.goto_(head);
        cb.labelBinding(end);
    }

    private void sw(Ctx c) {
        CodeBuilder cb = c.cb;
        Label def = cb.newLabel();
        Label end = cb.newLabel();
        int n = 1 + r.nextInt(4);
        List<SwitchCase> cases = new ArrayList<>();
        List<Label> labels = new ArrayList<>();
        boolean table = r.nextBoolean();
        cb.iload(pick(c.ints));
        if (table) {
            int low = r.nextInt(-2, 3);
            if (r.nextInt(4) != 0) {
                cb.bipush(7);
                cb.iand();
            }
            for (int i = 0; i < n; i++) {
                Label l = cb.newLabel();
                labels.add(l);
                cases.add(SwitchCase.of(low + i, l));
            }
            cb.tableswitch(low, low + n - 1, def, cases);
        } else {
            java.util.TreeSet<Integer> keys = new java.util.TreeSet<>();
            while (keys.size() < n) keys.add(r.nextInt(3) == 0 ? ic() : r.nextInt(-3, 9));
            if (r.nextInt(3) != 0) {
                cb.bipush(15);
                cb.iand();
            }
            for (int k : keys) {
                Label l = cb.newLabel();
                labels.add(l);
                cases.add(SwitchCase.of(k, l));
            }
            cb.lookupswitch(def, cases);
        }
        c.nest++;
        for (Label l : labels) {
            cb.labelBinding(l);
            soup(c, 2 + r.nextInt(8));
            cb.goto_(end);
        }
        cb.labelBinding(def);
        soup(c, 2 + r.nextInt(8));
        c.nest--;
        cb.labelBinding(end);
    }

    /** A rarely taken branch that throws a modelled exception, or returns early. */
    private void guarded(Ctx c, boolean thr) {
        CodeBuilder cb = c.cb;
        Label skip = cb.newLabel();
        cb.iload(pick(c.ints));
        cb.bipush(r.nextBoolean() ? 3 : 15);
        cb.iand();
        cb.loadConstant(r.nextInt(4));
        cb.if_icmpne(skip);
        if (thr && r.nextInt(8) == 0) {
            cb.aconst_null();                     // `throw null` raises NullPointerException
            cb.athrow();
        } else if (thr) {
            ClassDesc ex = ClassDesc.ofInternalName(EXNS[r.nextInt(EXNS.length)]);
            cb.new_(ex);
            cb.dup();
            int k = r.nextInt(4);
            if (k == 0) {
                cb.invokespecial(ex, "<init>", MethodTypeDesc.ofDescriptor("()V"));
            } else {
                if (k == 1) cb.aconst_null();
                else cb.loadConstant(MSGS[r.nextInt(MSGS.length)]);
                cb.invokespecial(ex, "<init>", MethodTypeDesc.ofDescriptor("(Ljava/lang/String;)V"));
            }
            cb.athrow();
        } else {
            finish(c);
        }
        cb.labelBinding(skip);
    }

    // ---- instruction soup -----------------------------------------------------------

    private void soup(Ctx c, int n) {
        for (int i = 0; i < n; i++) {
            for (int tries = 0; tries < 30; tries++) {
                if (action(c, c.depth() >= 7 ? 40 + r.nextInt(60) : r.nextInt(100))) break;
            }
        }
        while (c.depth() > 0) fold(c);
    }

    /** Consume the top of the stack into an accumulator so that it influences the result. */
    private void fold(Ctx c) {
        CodeBuilder cb = c.cb;
        Ty t = c.pop();
        if (t == Ty.I) {
            cb.iload(c.acc);
            cb.bipush(31);
            cb.imul();
            cb.iadd();
            cb.istore(c.acc);
        } else if (t == Ty.J) {
            cb.lload(c.accL);
            cb.loadConstant(31L);
            cb.lmul();
            cb.ladd();
            cb.lstore(c.accL);
        } else if (t == Ty.F) {
            if (r.nextInt(3) == 0) {
                cb.fstore(c.accF);
            } else {
                // exact bits (NaN canonicalised) into the int accumulator
                cb.invokestatic(ClassDesc.of("java.lang.Float"), "floatToIntBits", MethodTypeDesc.ofDescriptor("(F)I"));
                c.push(Ty.I);
                fold(c);
            }
        } else if (t == Ty.D) {
            if (r.nextInt(3) == 0) {
                cb.dstore(c.accD);
            } else {
                cb.invokestatic(ClassDesc.of("java.lang.Double"), "doubleToLongBits", MethodTypeDesc.ofDescriptor("(D)J"));
                c.push(Ty.J);
                fold(c);
            }
        } else if (t.arr() && r.nextBoolean()) {
            Label nul = cb.newLabel();
            Label end = cb.newLabel();
            cb.dup();
            cb.ifnull(nul);
            cb.arraylength();
            cb.goto_(end);
            cb.labelBinding(nul);
            cb.pop();
            cb.iconst_m1();
            cb.labelBinding(end);
            c.push(Ty.I);
            fold(c);
        } else {
            cb.pop();
        }
    }

    private void pushInt(Ctx c) {
        if (r.nextInt(3) == 0) c.cb.loadConstant(ic());
        else c.cb.iload(pick(c.ints));
    }

    /** An index for an array of length at least 4, in bounds most of the time. */
    private void pushIndex(Ctx c) {
        pushInt(c);
        if (r.nextInt(10) != 0) {
            c.cb.iconst_3();
            c.cb.iand();
        }
    }

    /** Floating-point actions: constants, locals, arithmetic, conversions, comparisons, stores. */
    private boolean fpAction(Ctx c) {
        CodeBuilder cb = c.cb;
        int k = r.nextInt(100);
        if (k < 10) {
            cb.loadConstant(fc());
            c.push(Ty.F);
        } else if (k < 20) {
            cb.loadConstant(dc());
            c.push(Ty.D);
        } else if (k < 32) {
            cb.fload(r.nextInt(8) == 0 ? c.accF : pick(c.floats));
            c.push(Ty.F);
        } else if (k < 44) {
            cb.dload(r.nextInt(8) == 0 ? c.accD : pick(c.doubles));
            c.push(Ty.D);
        } else if (k < 64) {
            if (!c.has(2)) return false;
            Ty b = c.top(0);
            Ty a = c.top(1);
            if (a == Ty.F && b == Ty.F) {
                switch (r.nextInt(7)) {
                    case 0: cb.fadd(); break;
                    case 1: cb.fsub(); break;
                    case 2: cb.fmul(); break;
                    case 3: cb.fdiv(); break;
                    case 4: cb.frem(); break;
                    default:
                        if (r.nextBoolean()) cb.fcmpl();
                        else cb.fcmpg();
                        c.pop();
                        c.pop();
                        c.push(Ty.I);
                        return true;
                }
                c.pop();
                return true;
            }
            if (a == Ty.D && b == Ty.D) {
                switch (r.nextInt(7)) {
                    case 0: cb.dadd(); break;
                    case 1: cb.dsub(); break;
                    case 2: cb.dmul(); break;
                    case 3: cb.ddiv(); break;
                    case 4: cb.drem(); break;
                    default:
                        if (r.nextBoolean()) cb.dcmpl();
                        else cb.dcmpg();
                        c.pop();
                        c.pop();
                        c.push(Ty.I);
                        return true;
                }
                c.pop();
                return true;
            }
            return false;
        } else if (k < 90) {
            if (!c.has(1)) return false;
            Ty a = c.top(0);
            Ty to;
            if (a == Ty.F) {
                switch (r.nextInt(4)) {
                    case 0: cb.fneg(); to = Ty.F; break;
                    case 1: cb.f2i(); to = Ty.I; break;
                    case 2: cb.f2l(); to = Ty.J; break;
                    default: cb.f2d(); to = Ty.D; break;
                }
            } else if (a == Ty.D) {
                switch (r.nextInt(4)) {
                    case 0: cb.dneg(); to = Ty.D; break;
                    case 1: cb.d2i(); to = Ty.I; break;
                    case 2: cb.d2l(); to = Ty.J; break;
                    default: cb.d2f(); to = Ty.F; break;
                }
            } else if (a == Ty.I) {
                if (r.nextBoolean()) {
                    cb.i2f();
                    to = Ty.F;
                } else {
                    cb.i2d();
                    to = Ty.D;
                }
            } else if (a == Ty.J) {
                if (r.nextBoolean()) {
                    cb.l2f();
                    to = Ty.F;
                } else {
                    cb.l2d();
                    to = Ty.D;
                }
            } else {
                return false;
            }
            c.pop();
            c.push(to);
        } else {
            if (!c.has(1)) return false;
            Ty a = c.top(0);
            if (a == Ty.F) cb.fstore(pick(c.wfloats));
            else if (a == Ty.D) cb.dstore(pick(c.wdoubles));
            else return false;
            c.pop();
        }
        return true;
    }

    private boolean action(Ctx c, int k) {
        CodeBuilder cb = c.cb;
        if (r.nextInt(4) == 0) return fpAction(c);
        if (k < 5) {
            cb.loadConstant(ic());
            c.push(Ty.I);
        } else if (k < 6) {
            refCompare(c);
        } else if (k < 9) {
            cb.loadConstant(jc());
            c.push(Ty.J);
        } else if (k < 17) {
            cb.iload(pick(c.ints));
            c.push(Ty.I);
        } else if (k < 21) {
            cb.lload(pick(c.longs));
            c.push(Ty.J);
        } else if (k < 24) {
            Ty t = ARR[r.nextInt(ARR.length)];
            cb.aload(pick(c.arrs.get(t)));
            c.push(t);
        } else if (k < 25) {
            switch (r.nextInt(3)) {
                case 0:
                    cb.aconst_null();
                    c.push(Ty.N);
                    break;
                case 1:
                    cb.loadConstant(MSGS[r.nextInt(MSGS.length)]);
                    c.push(Ty.S);
                    break;
                default:
                    cb.aload(c.strSlot);          // a String local (possibly holding null)
                    c.push(Ty.S);
                    break;
            }
        } else if (k < 27) {
            cb.iinc(pick(c.wints), r.nextInt(5) == 0 ? ic() >> 17 : r.nextInt(-3, 4));
        } else if (k < 29) {
            return arrayLoad(c);
        } else if (k < 31) {
            return call(c);
        } else if (k < 32) {
            cb.nop();
        } else if (k < 40) {
            return newArray(c);
        } else if (k < 52) {
            return binop(c);
        } else if (k < 60) {
            return unop(c);
        } else if (k < 68) {
            return store(c);
        } else if (k < 82) {
            return stackOp(c);
        } else if (k < 92) {
            return condGadget(c);
        } else {
            return arrayStore(c);
        }
        return true;
    }

    private boolean binop(Ctx c) {
        CodeBuilder cb = c.cb;
        if (!c.has(2)) return false;
        Ty b = c.top(0);
        Ty a = c.top(1);
        if (a == Ty.I && b == Ty.I) {
            int k = r.nextInt(11);
            if (k >= 9 && r.nextInt(5) != 0) {
                cb.iconst_1();
                cb.ior();
            }
            switch (k) {
                case 0: cb.iadd(); break;
                case 1: cb.isub(); break;
                case 2: cb.imul(); break;
                case 3: cb.iand(); break;
                case 4: cb.ior(); break;
                case 5: cb.ixor(); break;
                case 6: cb.ishl(); break;
                case 7: cb.ishr(); break;
                case 8: cb.iushr(); break;
                case 9: cb.idiv(); break;
                default: cb.irem(); break;
            }
            c.pop();
            return true;
        }
        if (a == Ty.J && b == Ty.J) {
            int k = r.nextInt(9);
            if (k >= 6 && k <= 7 && r.nextInt(5) != 0) {
                cb.lconst_1();
                cb.lor();
            }
            switch (k) {
                case 0: cb.ladd(); break;
                case 1: cb.lsub(); break;
                case 2: cb.lmul(); break;
                case 3: cb.land(); break;
                case 4: cb.lor(); break;
                case 5: cb.lxor(); break;
                case 6: cb.ldiv(); break;
                case 7: cb.lrem(); break;
                default:
                    cb.lcmp();
                    c.pop();
                    c.pop();
                    c.push(Ty.I);
                    return true;
            }
            c.pop();
            return true;
        }
        if (a == Ty.J && b == Ty.I) {
            switch (r.nextInt(3)) {
                case 0: cb.lshl(); break;
                case 1: cb.lshr(); break;
                default: cb.lushr(); break;
            }
            c.pop();
            return true;
        }
        return false;
    }

    private boolean unop(Ctx c) {
        CodeBuilder cb = c.cb;
        if (!c.has(1)) return false;
        Ty a = c.top(0);
        if (a == Ty.I) {
            switch (r.nextInt(5)) {
                case 0: cb.ineg(); break;
                case 1: cb.i2b(); break;
                case 2: cb.i2c(); break;
                case 3: cb.i2s(); break;
                default:
                    cb.i2l();
                    c.pop();
                    c.push(Ty.J);
                    break;
            }
            return true;
        }
        if (a == Ty.J) {
            if (r.nextBoolean()) {
                cb.lneg();
            } else {
                cb.l2i();
                c.pop();
                c.push(Ty.I);
            }
            return true;
        }
        if (a.arr() || a == Ty.N) {
            if (a == Ty.N && r.nextInt(4) != 0) return false;
            cb.arraylength();
            c.pop();
            c.push(Ty.I);
            return true;
        }
        return false;
    }

    private boolean store(Ctx c) {
        CodeBuilder cb = c.cb;
        if (!c.has(1)) return false;
        Ty a = c.top(0);
        if (a == Ty.I) {
            cb.istore(pick(c.wints));
        } else if (a == Ty.J) {
            cb.lstore(pick(c.wlongs));
        } else if (a.arr()) {
            List<Integer> own = c.arrs.get(a);
            cb.astore(own.get(own.size() - 1));
        } else if (a == Ty.S) {
            cb.astore(c.strSlot);
        } else if (a == Ty.N && r.nextInt(6) == 0) {
            if (r.nextBoolean()) {
                cb.astore(c.strSlot);
            } else {
                List<Integer> own = c.arrs.get(ARR[r.nextInt(ARR.length)]);
                cb.astore(own.get(own.size() - 1));
            }
        } else {
            return false;
        }
        c.pop();
        return true;
    }

    private boolean stackOp(Ctx c) {
        CodeBuilder cb = c.cb;
        List<Ty> s = c.stack;
        int n = s.size();
        switch (r.nextInt(9)) {
            case 0:
                if (n < 1 || c.top(0).cat2()) return false;
                cb.pop();
                c.pop();
                return true;
            case 1:
                if (n >= 1 && c.top(0).cat2()) {
                    cb.pop2();
                    c.pop();
                    return true;
                }
                if (n >= 2 && !c.top(1).cat2()) {
                    cb.pop2();
                    c.pop();
                    c.pop();
                    return true;
                }
                return false;
            case 2:
                if (n < 1 || c.top(0).cat2()) return false;
                cb.dup();
                c.push(c.top(0));
                return true;
            case 3: {
                if (n < 2 || c.top(0).cat2() || c.top(1).cat2()) return false;
                cb.dup_x1();
                Ty v1 = c.pop();
                Ty v2 = c.pop();
                c.push(v1); c.push(v2); c.push(v1);
                return true;
            }
            case 4: {
                if (n < 2 || c.top(0).cat2()) return false;
                if (c.top(1).cat2()) {
                    cb.dup_x2();
                    Ty v1 = c.pop();
                    Ty v2 = c.pop();
                    c.push(v1); c.push(v2); c.push(v1);
                    return true;
                }
                if (n < 3 || c.top(2).cat2()) return false;
                cb.dup_x2();
                Ty v1 = c.pop();
                Ty v2 = c.pop();
                Ty v3 = c.pop();
                c.push(v1); c.push(v3); c.push(v2); c.push(v1);
                return true;
            }
            case 5: {
                if (n >= 1 && c.top(0).cat2()) {
                    cb.dup2();
                    c.push(c.top(0));
                    return true;
                }
                if (n < 2 || c.top(1).cat2()) return false;
                cb.dup2();
                Ty v1 = c.top(0);
                Ty v2 = c.top(1);
                c.push(v2); c.push(v1);
                return true;
            }
            case 6: {
                if (n < 2) return false;
                if (c.top(0).cat2()) {
                    if (c.top(1).cat2()) return false;
                    cb.dup2_x1();
                    Ty v1 = c.pop();
                    Ty v2 = c.pop();
                    c.push(v1); c.push(v2); c.push(v1);
                    return true;
                }
                if (c.top(1).cat2() || n < 3 || c.top(2).cat2()) return false;
                cb.dup2_x1();
                Ty v1 = c.pop();
                Ty v2 = c.pop();
                Ty v3 = c.pop();
                c.push(v2); c.push(v1); c.push(v3); c.push(v2); c.push(v1);
                return true;
            }
            case 7: {
                if (n < 2) return false;
                if (c.top(0).cat2()) {
                    if (c.top(1).cat2()) {
                        cb.dup2_x2();
                        Ty v1 = c.pop();
                        Ty v2 = c.pop();
                        c.push(v1); c.push(v2); c.push(v1);
                        return true;
                    }
                    if (n < 3 || c.top(2).cat2()) return false;
                    cb.dup2_x2();
                    Ty v1 = c.pop();
                    Ty v2 = c.pop();
                    Ty v3 = c.pop();
                    c.push(v1); c.push(v3); c.push(v2); c.push(v1);
                    return true;
                }
                if (c.top(1).cat2() || n < 3) return false;
                if (c.top(2).cat2()) {
                    cb.dup2_x2();
                    Ty v1 = c.pop();
                    Ty v2 = c.pop();
                    Ty v3 = c.pop();
                    c.push(v2); c.push(v1); c.push(v3); c.push(v2); c.push(v1);
                    return true;
                }
                if (n < 4 || c.top(3).cat2()) return false;
                cb.dup2_x2();
                Ty v1 = c.pop();
                Ty v2 = c.pop();
                Ty v3 = c.pop();
                Ty v4 = c.pop();
                c.push(v2); c.push(v1); c.push(v4); c.push(v3); c.push(v2); c.push(v1);
                return true;
            }
            default: {
                if (n < 2 || c.top(0).cat2() || c.top(1).cat2()) return false;
                cb.swap();
                Ty v1 = c.pop();
                Ty v2 = c.pop();
                c.push(v1); c.push(v2);
                return true;
            }
        }
    }

    /** A conditional that consumes its operands and leaves one int, whatever is below on the stack. */
    private boolean condGadget(Ctx c) {
        CodeBuilder cb = c.cb;
        if (!c.has(1)) return false;
        Ty b = c.top(0);
        Label yes = cb.newLabel();
        Label end = cb.newLabel();
        if (b == Ty.I) {
            if (c.has(2) && c.top(1) == Ty.I && r.nextBoolean()) {
                cb.branch(IF2[r.nextInt(6)], yes);
                c.pop();
            } else {
                cb.branch(IF1[r.nextInt(6)], yes);
            }
            c.pop();
        } else if (b.ref()) {
            if (c.has(2) && c.top(1).ref() && r.nextBoolean()) {
                cb.branch(r.nextBoolean() ? Opcode.IF_ACMPEQ : Opcode.IF_ACMPNE, yes);
                c.pop();
            } else {
                cb.branch(r.nextBoolean() ? Opcode.IFNULL : Opcode.IFNONNULL, yes);
            }
            c.pop();
        } else {
            return false;
        }
        cb.loadConstant(r.nextInt(-5, 6));
        cb.goto_(end);
        cb.labelBinding(yes);
        cb.iload(pick(c.ints));
        cb.labelBinding(end);
        c.push(Ty.I);
        return true;
    }

    /** Push one reference of a random kind: null, a string constant, the string local, or an array. */
    private void pushRef(Ctx c) {
        CodeBuilder cb = c.cb;
        switch (r.nextInt(4)) {
            case 0: cb.aconst_null(); break;
            case 1: cb.loadConstant(MSGS[r.nextInt(MSGS.length)]); break;
            case 2: cb.aload(c.strSlot); break;
            default: cb.aload(pick(c.arrs.get(ARR[r.nextInt(ARR.length)]))); break;
        }
    }

    /**
     * Compare two references of independently chosen kinds with if_acmpeq / if_acmpne, so that
     * every pairing (array vs. string constant, string vs. string, null vs. anything, the same
     * array twice, ...) occurs often.  Leaves 0 or 1 on the stack.
     */
    private void refCompare(Ctx c) {
        CodeBuilder cb = c.cb;
        Label yes = cb.newLabel();
        Label end = cb.newLabel();
        pushRef(c);
        if (r.nextInt(5) == 0) cb.dup();
        else pushRef(c);
        cb.branch(r.nextBoolean() ? Opcode.IF_ACMPEQ : Opcode.IF_ACMPNE, yes);
        cb.iconst_0();
        cb.goto_(end);
        cb.labelBinding(yes);
        cb.iconst_1();
        cb.labelBinding(end);
        c.push(Ty.I);
    }

    private boolean arrayLoad(Ctx c) {
        CodeBuilder cb = c.cb;
        Ty t = ARR[r.nextInt(ARR.length)];
        cb.aload(pick(c.arrs.get(t)));
        pushIndex(c);
        switch (t) {
            case AI: cb.iaload(); break;
            case AJ: cb.laload(); break;
            case AF: cb.faload(); break;
            case AD: cb.daload(); break;
            case AB: case AZ: cb.baload(); break;
            case AC: cb.caload(); break;
            default: cb.saload(); break;
        }
        c.push(t.loaded());
        return true;
    }

    private boolean arrayStore(Ctx c) {
        CodeBuilder cb = c.cb;
        if (!c.has(1)) return false;
        Ty v = c.top(0);
        if (v == Ty.I) {
            Ty t = new Ty[] {Ty.AI, Ty.AB, Ty.AC, Ty.AS, Ty.AZ}[r.nextInt(5)];
            cb.aload(pick(c.arrs.get(t)));
            cb.swap();
            pushIndex(c);
            cb.swap();
            switch (t) {
                case AI: cb.iastore(); break;
                case AB: case AZ: cb.bastore(); break;
                case AC: cb.castore(); break;
                default: cb.sastore(); break;
            }
        } else if (v == Ty.J || v == Ty.D) {
            Ty at = v == Ty.J ? Ty.AJ : Ty.AD;
            if (r.nextBoolean()) {
                // value, array -> array, value -> array, value, index -> array, index, value
                cb.aload(pick(c.arrs.get(at)));
                cb.dup_x2();
                cb.pop();
                pushIndex(c);
                cb.dup_x2();
                cb.pop();
            } else if (v == Ty.J) {
                cb.lstore(c.tmpJ);
                cb.aload(pick(c.arrs.get(at)));
                pushIndex(c);
                cb.lload(c.tmpJ);
            } else {
                cb.dstore(c.tmpD);
                cb.aload(pick(c.arrs.get(at)));
                pushIndex(c);
                cb.dload(c.tmpD);
            }
            if (v == Ty.J) cb.lastore();
            else cb.dastore();
        } else if (v == Ty.F) {
            cb.aload(pick(c.arrs.get(Ty.AF)));
            cb.swap();
            pushIndex(c);
            cb.swap();
            cb.fastore();
        } else {
            return false;
        }
        c.pop();
        return true;
    }

    private boolean newArray(Ctx c) {
        CodeBuilder cb = c.cb;
        if (r.nextInt(4) != 0) return false;
        Ty t = ARR[r.nextInt(ARR.length)];
        pushInt(c);
        cb.bipush(15);
        cb.iand();
        if (r.nextInt(3) == 0) {
            cb.iconst_2();
            cb.isub();
        }
        cb.newarray(t.elem());
        c.push(t);
        return true;
    }

    private boolean call(Ctx c) {
        CodeBuilder cb = c.cb;
        if (!c.later.isEmpty() && r.nextBoolean()) {
            Sig s = c.later.get(r.nextInt(c.later.size()));
            for (Ty p : s.params()) {
                if (p == Ty.I) pushInt(c);
                else if (p == Ty.J) cb.lload(pick(c.longs));
                else if (p == Ty.F) cb.fload(pick(c.floats));
                else if (p == Ty.D) cb.dload(pick(c.doubles));
                else cb.aload(pick(c.arrs.get(p)));
            }
            cb.invokestatic(c.self, s.name(), s.desc());
            if (s.ret() != null) c.push(s.ret());
            return true;
        }
        if (libs.isEmpty()) return false;
        Lib l = libs.get(r.nextInt(libs.size()));
        MethodTypeDesc mt = l.mtd();
        for (ClassDesc p : mt.parameterList()) {
            switch (Ty.ofDesc(p.descriptorString())) {
                case J: cb.lload(pick(c.longs)); break;
                case F: cb.fload(pick(c.floats)); break;
                case D: cb.dload(pick(c.doubles)); break;
                default: pushInt(c); break;
            }
        }
        cb.invokestatic(l.owner(), l.name(), mt);
        c.push(Ty.ofDesc(mt.returnType().descriptorString()));
        return true;
    }

    // ---- classes --------------------------------------------------------------------

    private Sig randomSig(String name) {
        List<Ty> ps = new ArrayList<>();
        int n = r.nextInt(5);
        for (int i = 0; i < n; i++) {
            int k = r.nextInt(13);
            ps.add(k < 4 ? Ty.I : k < 6 ? Ty.J : k < 8 ? Ty.F : k < 10 ? Ty.D : ARR[r.nextInt(ARR.length)]);
        }
        int k = r.nextInt(16);
        Ty ret = k < 5 ? Ty.I : k < 8 ? Ty.J : k < 9 ? null : k < 11 ? Ty.F : k < 13 ? Ty.D : ARR[r.nextInt(ARR.length)];
        char narrow = "IIIIZZBCS".charAt(r.nextInt(9));
        return new Sig(name, ps, ret, narrow);
    }

    public record GenClass(String name, byte[] bytes, List<Sig> sigs) {}

    public GenClass genClass(int index) {
        String name = "gen.G" + index;
        ClassDesc self = ClassDesc.of(name);
        int n = 2 + r.nextInt(3);
        List<Sig> sigs = new ArrayList<>();
        for (int i = 0; i < n; i++) sigs.add(randomSig("m" + i));
        byte[] bytes = ClassFile.of().build(self, clb -> {
            clb.withFlags(ClassFile.ACC_PUBLIC | ClassFile.ACC_FINAL | ClassFile.ACC_SUPER);
            for (int i = 0; i < n; i++) {
                Sig s = sigs.get(i);
                List<Sig> later = sigs.subList(i + 1, n);
                clb.withMethodBody(s.name(), s.desc(), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC,
                    cb -> body(new Ctx(cb, s, later, self)));
            }
        });
        return new GenClass(name, bytes, sigs);
    }

    // ---- objects, by hand: what javac never emits ---------------------------------------

    private static final ClassDesc OBJ = ClassDesc.of("gen.Obj");
    private static final ClassDesc CD_Obj = java.lang.constant.ConstantDescs.CD_Object;
    private static final ClassDesc CD_Str = java.lang.constant.ConstantDescs.CD_String;
    private static final ClassDesc CD_I = java.lang.constant.ConstantDescs.CD_int;
    private static final MethodTypeDesc MT_V = MethodTypeDesc.ofDescriptor("()V");

    /** Name and descriptor of the methods of {@code gen.Obj}, in order. */
    private static final List<String[]> OBJ_METHODS = new ArrayList<>();

    private static void objMethod(java.lang.classfile.ClassBuilder clb, String name, String desc,
                                  java.util.function.Consumer<java.lang.classfile.CodeBuilder> body) {
        OBJ_METHODS.add(new String[] {name, desc});
        clb.withMethodBody(name, MethodTypeDesc.ofDescriptor(desc), ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC, body::accept);
    }

    /**
     * {@code gen.Obj}: single instructions of the object model in situations that verify but
     * that javac does not produce (or produces rarely): stores of out-of-range ints into
     * narrow fields, unbalanced monitors, null operands, array type tests, the store check,
     * array dimensions that are zero or negative.
     */
    private static byte[] objClass() {
        OBJ_METHODS.clear();
        return ClassFile.of().build(OBJ, clb -> {
            clb.withFlags(ClassFile.ACC_PUBLIC | ClassFile.ACC_FINAL | ClassFile.ACC_SUPER);
            String[][] narrow = {{"z", "Z"}, {"b", "B"}, {"c", "C"}, {"s", "S"}};
            for (String[] f : narrow) {
                clb.withField(f[0], ClassDesc.ofDescriptor(f[1]), 0);
                clb.withField("s" + f[0], ClassDesc.ofDescriptor(f[1]), ClassFile.ACC_STATIC);
            }
            clb.withField("i", CD_I, 0);
            clb.withField("r", CD_Obj, 0);
            clb.withMethodBody("<init>", MT_V, ClassFile.ACC_PUBLIC, cb -> cb.aload(0).invokespecial(CD_Obj, "<init>", MT_V).return_());
            for (String[] f : narrow) {
                ClassDesc ft = ClassDesc.ofDescriptor(f[1]);
                // the JVM narrows an int stored into a boolean, byte, char or short field
                objMethod(clb, "put_" + f[0], "(I)I", cb -> cb.new_(OBJ).dup().invokespecial(OBJ, "<init>", MT_V).astore(1)
                    .aload(1).iload(0).putfield(OBJ, f[0], ft).aload(1).getfield(OBJ, f[0], ft).ireturn());
                objMethod(clb, "putstatic_" + f[0], "(I)I", cb -> cb.iload(0).putstatic(OBJ, "s" + f[0], ft)
                    .getstatic(OBJ, "s" + f[0], ft).ireturn());
            }
            objMethod(clb, "fieldDefaults", "(I)I", cb -> cb.new_(OBJ).dup().invokespecial(OBJ, "<init>", MT_V).astore(1)
                .aload(1).getfield(OBJ, "i", CD_I).aload(1).getfield(OBJ, "z", ClassDesc.ofDescriptor("Z")).iadd()
                .aload(1).iload(0).putfield(OBJ, "i", CD_I).aload(1).getfield(OBJ, "i", CD_I).iadd()
                .aload(1).getfield(OBJ, "r", CD_Obj).instanceOf(CD_Obj).iadd().ireturn());
            // monitors
            objMethod(clb, "monitorExitUnowned", "(I)I", cb -> cb.new_(CD_Obj).dup().invokespecial(CD_Obj, "<init>", MT_V)
                .monitorexit().iload(0).ireturn());
            objMethod(clb, "monitorNested", "(I)I", cb -> cb.new_(CD_Obj).dup().invokespecial(CD_Obj, "<init>", MT_V).astore(1)
                .aload(1).monitorenter().aload(1).monitorenter().aload(1).monitorexit().aload(1).monitorexit().iload(0).ireturn());
            objMethod(clb, "monitorExitTwice", "(I)I", cb -> cb.new_(CD_Obj).dup().invokespecial(CD_Obj, "<init>", MT_V).astore(1)
                .aload(1).monitorenter().aload(1).monitorexit().aload(1).monitorexit().iload(0).ireturn());
            objMethod(clb, "monitorEnterNull", "(I)I", cb -> cb.aconst_null().monitorenter().iload(0).ireturn());
            objMethod(clb, "monitorExitNull", "(I)I", cb -> cb.aconst_null().monitorexit().iload(0).ireturn());
            // null operands
            objMethod(clb, "throwNull", "(I)I", cb -> cb.aconst_null().athrow());
            objMethod(clb, "castNull", "(I)I", cb -> cb.aconst_null().checkcast(CD_Str).astore(1).iload(0).ireturn());
            objMethod(clb, "instanceofNull", "(I)I", cb -> cb.aconst_null().instanceOf(CD_Str).ireturn());
            objMethod(clb, "lengthNull", "(I)I", cb -> cb.aconst_null().checkcast(CD_I.arrayType()).arraylength().ireturn());
            objMethod(clb, "getfieldNull", "(I)I", cb -> cb.aconst_null().checkcast(OBJ).getfield(OBJ, "i", CD_I).ireturn());
            objMethod(clb, "putfieldNull", "(I)I", cb -> cb.aconst_null().checkcast(OBJ).iload(0).putfield(OBJ, "i", CD_I).iload(0).ireturn());
            objMethod(clb, "invokeNull", "(I)I", cb -> cb.aconst_null().invokevirtual(CD_Obj, "hashCode", MethodTypeDesc.ofDescriptor("()I")).ireturn());
            // checkcast and instanceof on objects and arrays
            ClassDesc[] tests = {CD_Obj, ClassDesc.of("java.lang.Cloneable"), ClassDesc.of("java.io.Serializable"),
                CD_Obj.arrayType(), CD_Str.arrayType(), ClassDesc.of("java.lang.CharSequence").arrayType(),
                ClassDesc.of("java.lang.Comparable").arrayType(), CD_I.arrayType(), CD_I.arrayType().arrayType(),
                CD_Obj.arrayType().arrayType(), CD_Str, ClassDesc.of("java.lang.Number"), ClassDesc.of("java.lang.Comparable")};
            // the object under test, by number
            java.util.function.BiConsumer<java.lang.classfile.CodeBuilder, Integer> subject = (cb, k) -> {
                switch (k) {
                    case 0: cb.iconst_1().newarray(TypeKind.INT); break;
                    case 1: cb.iconst_1().anewarray(CD_Str); break;
                    case 2: cb.iconst_1().iconst_1().multianewarray(CD_I.arrayType().arrayType(), 2); break;
                    case 3: cb.iconst_1().anewarray(CD_Obj); break;
                    case 4: cb.ldc("text"); break;
                    case 5: cb.iconst_5().invokestatic(ClassDesc.of("java.lang.Integer"), "valueOf",
                        MethodTypeDesc.ofDescriptor("(I)Ljava/lang/Integer;")); break;
                    case 6: cb.iconst_1().anewarray(CD_Str.arrayType()); break;
                    default: cb.new_(OBJ).dup().invokespecial(OBJ, "<init>", MT_V); break;
                }
            };
            for (int k = 0; k < 8; k++) {
                final int kk = k;
                objMethod(clb, "instanceof_" + k, "(I)I", cb -> {
                    cb.iconst_0().istore(1);
                    for (int t = 0; t < tests.length; t++) {
                        subject.accept(cb, kk);
                        cb.instanceOf(tests[t]).loadConstant(1 << t).imul().iload(1).iadd().istore(1);
                    }
                    cb.iload(1).ireturn();
                });
                // checkcast to the type the argument selects: returns its number or throws
                objMethod(clb, "checkcast_" + k, "(I)I", cb -> {
                    java.lang.classfile.Label[] ls = new java.lang.classfile.Label[tests.length];
                    List<java.lang.classfile.instruction.SwitchCase> cases = new ArrayList<>();
                    for (int t = 0; t < tests.length; t++) {
                        ls[t] = cb.newLabel();
                        cases.add(java.lang.classfile.instruction.SwitchCase.of(t, ls[t]));
                    }
                    java.lang.classfile.Label dflt = cb.newLabel();
                    cb.iload(0).tableswitch(0, tests.length - 1, dflt, cases);
                    for (int t = 0; t < tests.length; t++) {
                        cb.labelBinding(ls[t]);
                        subject.accept(cb, kk);
                        cb.checkcast(tests[t]).pop().loadConstant(t).ireturn();
                    }
                    cb.labelBinding(dflt).iconst_m1().ireturn();
                });
            }
            // the array store check: the array is a String[] seen as an Object[]
            objMethod(clb, "storeCheck", "(I)I", cb -> {
                java.lang.classfile.Label str = cb.newLabel();
                java.lang.classfile.Label nul = cb.newLabel();
                java.lang.classfile.Label done = cb.newLabel();
                cb.iconst_2().anewarray(CD_Str).astore(1).aload(1).iconst_0();
                cb.iload(0).iconst_3().irem().dup().ifeq(str).iconst_1().if_icmpeq(nul);
                cb.iload(0).invokestatic(ClassDesc.of("java.lang.Integer"), "valueOf", MethodTypeDesc.ofDescriptor("(I)Ljava/lang/Integer;")).goto_(done);
                cb.labelBinding(str).pop().ldc("s").checkcast(CD_Obj).goto_(done);
                cb.labelBinding(nul).aconst_null();
                cb.labelBinding(done).aastore().aload(1).iconst_0().aaload().instanceOf(CD_Obj).iload(0).iadd().ireturn();
            });
            objMethod(clb, "storeCheckNested", "(I)I", cb -> cb.iconst_1().anewarray(CD_Obj.arrayType()).astore(1)
                .aload(1).iconst_0().iconst_1().anewarray(CD_Str).aastore()
                .aload(1).checkcast(CD_Obj.arrayType()).iconst_0().iload(0).newarray(TypeKind.INT).aastore().iload(0).ireturn());
            // array sizes
            objMethod(clb, "multi", "(II)I", cb -> cb.iload(0).iload(1).multianewarray(CD_I.arrayType().arrayType(), 2)
                .arraylength().ireturn());
            objMethod(clb, "multiInner", "(II)I", cb -> cb.iload(0).iload(1).multianewarray(CD_Obj.arrayType().arrayType(), 2)
                .iconst_0().aaload().arraylength().ireturn());
            objMethod(clb, "multiPartial", "(II)I", cb -> cb.iload(0).iload(1).multianewarray(CD_I.arrayType().arrayType().arrayType(), 2)
                .iconst_0().aaload().iconst_0().aaload().instanceOf(CD_Obj).ireturn());
            objMethod(clb, "anewarray", "(I)I", cb -> cb.iload(0).anewarray(CD_Str).arraylength().ireturn());
            objMethod(clb, "aaload", "(II)I", cb -> {
                java.lang.classfile.Label nn = cb.newLabel();
                cb.iload(0).bipush(7).iand().anewarray(CD_Obj).iload(1).aaload().ifnonnull(nn).iconst_1().ireturn();
                cb.labelBinding(nn).iconst_0().ireturn();
            });
            objMethod(clb, "aastore", "(II)I", cb -> cb.iload(0).bipush(7).iand().anewarray(CD_Obj).astore(2)
                .aload(2).iload(1).aload(2).aastore().aload(2).iload(1).aaload().checkcast(CD_Obj.arrayType()).arraylength().ireturn());
            // invokeinterface: an implementing class, a method of Object through an interface, a null
            // receiver, a receiver whose class does not implement the interface (the verifier
            // accepts any reference where an interface type is expected)
            ClassDesc cs = ClassDesc.of("java.lang.CharSequence");
            ClassDesc cmp = ClassDesc.of("java.lang.Comparable");
            MethodTypeDesc mtI = MethodTypeDesc.ofDescriptor("()I");
            MethodTypeDesc valueOf = MethodTypeDesc.ofDescriptor("(I)Ljava/lang/Integer;");
            objMethod(clb, "ifaceLength", "(I)I", cb -> cb.ldc("text").invokeinterface(cs, "length", mtI).iload(0).iadd().ireturn());
            objMethod(clb, "ifaceCompare", "(I)I", cb -> cb.iload(0).invokestatic(ClassDesc.of("java.lang.Integer"), "valueOf", valueOf)
                .iconst_5().invokestatic(ClassDesc.of("java.lang.Integer"), "valueOf", valueOf)
                .invokeinterface(cmp, "compareTo", MethodTypeDesc.ofDescriptor("(Ljava/lang/Object;)I")).ireturn());
            objMethod(clb, "ifaceObjectMethod", "(I)I", cb -> cb.ldc("text").invokeinterface(cs, "hashCode", mtI).ireturn());
            objMethod(clb, "ifaceNull", "(I)I", cb -> cb.aconst_null().invokeinterface(cs, "length", mtI).ireturn());
            objMethod(clb, "ifaceWrongClass", "(I)I", cb -> cb.new_(CD_Obj).dup().invokespecial(CD_Obj, "<init>", MT_V)
                .invokeinterface(cs, "length", mtI).ireturn());
            objMethod(clb, "ifaceWrongArg", "(I)I", cb -> cb.iload(0).invokestatic(ClassDesc.of("java.lang.Integer"), "valueOf", valueOf)
                .ldc("text").invokeinterface(cmp, "compareTo", MethodTypeDesc.ofDescriptor("(Ljava/lang/Object;)I")).ireturn());
            // Class objects and arrays as objects
            objMethod(clb, "classIdentity", "(I)I", cb -> {
                java.lang.classfile.Label a = cb.newLabel();
                java.lang.classfile.Label b = cb.newLabel();
                java.lang.classfile.Label c = cb.newLabel();
                cb.iconst_0().istore(1);
                cb.ldc(OBJ).ldc(OBJ).if_acmpne(a).iinc(1, 1).labelBinding(a);
                cb.ldc(CD_I.arrayType()).iconst_0().newarray(TypeKind.INT).invokevirtual(CD_Obj, "getClass",
                    MethodTypeDesc.ofDescriptor("()Ljava/lang/Class;")).if_acmpne(b).iinc(1, 2).labelBinding(b);
                cb.ldc(CD_Str).ldc(CD_Obj).if_acmpeq(c).iinc(1, 4).labelBinding(c);
                cb.iload(1).ireturn();
            });
            objMethod(clb, "arrayClone", "(I)I", cb -> cb.iload(0).bipush(7).iand().newarray(TypeKind.INT).astore(1)
                .aload(1).invokevirtual(CD_I.arrayType(), "clone", MethodTypeDesc.ofDescriptor("()Ljava/lang/Object;"))
                .checkcast(CD_I.arrayType()).arraylength().ireturn());
            objMethod(clb, "acmp", "(I)I", cb -> {
                java.lang.classfile.Label a = cb.newLabel();
                java.lang.classfile.Label b = cb.newLabel();
                cb.new_(CD_Obj).dup().invokespecial(CD_Obj, "<init>", MT_V).astore(1).iconst_0().istore(2);
                cb.aload(1).aload(1).if_acmpne(a).iinc(2, 1).labelBinding(a);
                cb.aload(1).new_(CD_Obj).dup().invokespecial(CD_Obj, "<init>", MT_V).if_acmpeq(b).iinc(2, 2).labelBinding(b);
                cb.iload(2).ireturn();
            });
        });
    }

    // ---- floating point, exhaustively on boundary values ------------------------------

    /**
     * One method of {@code gen.Fp}: a single floating-point instruction applied to the arguments, or
     * (if {@code op} is null) a call of the {@code java.lang.Math} method of that name.
     */
    private record FpOp(String name, String desc, Opcode op) {}

    private static final FpOp[] FP_OPS = {
        new FpOp("fadd", "(FF)F", Opcode.FADD), new FpOp("fsub", "(FF)F", Opcode.FSUB),
        new FpOp("fmul", "(FF)F", Opcode.FMUL), new FpOp("fdiv", "(FF)F", Opcode.FDIV),
        new FpOp("frem", "(FF)F", Opcode.FREM), new FpOp("fcmpl", "(FF)I", Opcode.FCMPL),
        new FpOp("fcmpg", "(FF)I", Opcode.FCMPG),
        new FpOp("dadd", "(DD)D", Opcode.DADD), new FpOp("dsub", "(DD)D", Opcode.DSUB),
        new FpOp("dmul", "(DD)D", Opcode.DMUL), new FpOp("ddiv", "(DD)D", Opcode.DDIV),
        new FpOp("drem", "(DD)D", Opcode.DREM), new FpOp("dcmpl", "(DD)I", Opcode.DCMPL),
        new FpOp("dcmpg", "(DD)I", Opcode.DCMPG),
        new FpOp("fneg", "(F)F", Opcode.FNEG), new FpOp("f2i", "(F)I", Opcode.F2I),
        new FpOp("f2l", "(F)J", Opcode.F2L), new FpOp("f2d", "(F)D", Opcode.F2D),
        new FpOp("dneg", "(D)D", Opcode.DNEG), new FpOp("d2i", "(D)I", Opcode.D2I),
        new FpOp("d2l", "(D)J", Opcode.D2L), new FpOp("d2f", "(D)F", Opcode.D2F),
        new FpOp("i2f", "(I)F", Opcode.I2F), new FpOp("i2d", "(I)D", Opcode.I2D),
        new FpOp("l2f", "(J)F", Opcode.L2F), new FpOp("l2d", "(J)D", Opcode.L2D),
        new FpOp("sqrt", "(D)D", null), new FpOp("floor", "(D)D", null), new FpOp("ceil", "(D)D", null),
        new FpOp("rint", "(D)D", null), new FpOp("round", "(D)J", null), new FpOp("round", "(F)I", null),
        new FpOp("abs", "(D)D", null), new FpOp("abs", "(F)F", null),
        new FpOp("fma", "(DDD)D", null), new FpOp("fma", "(FFF)F", null), new FpOp("pow", "(DD)D", null),
    };

    /** Name of the method of {@code gen.Fp} for an operation (overloads of Math methods get the descriptor's first letter). */
    private static String fpName(FpOp o) {
        return o.op() != null ? o.name() : o.name() + "_" + o.desc().charAt(1);
    }

    private static byte[] fpClass() {
        return ClassFile.of().build(ClassDesc.of("gen.Fp"), clb -> {
            clb.withFlags(ClassFile.ACC_PUBLIC | ClassFile.ACC_FINAL | ClassFile.ACC_SUPER);
            for (FpOp o : FP_OPS) {
                MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(o.desc());
                clb.withMethodBody(fpName(o), mt, ClassFile.ACC_PUBLIC | ClassFile.ACC_STATIC, cb -> {
                    int slot = 0;
                    for (ClassDesc p : mt.parameterList()) {
                        TypeKind tk = TypeKind.from(p);
                        cb.loadLocal(tk, slot);
                        slot += tk.slotSize();
                    }
                    if (o.op() != null) cb.with(fpInstr(o.op()));
                    else cb.invokestatic(ClassDesc.of("java.lang.Math"), o.name(), mt);
                    cb.return_(TypeKind.from(mt.returnType()));
                });
            }
        });
    }

    private static java.lang.classfile.Instruction fpInstr(Opcode op) {
        switch (op) {
            case F2I: case F2L: case F2D: case D2I: case D2L: case D2F: case I2F: case I2D: case L2F: case L2D:
                return java.lang.classfile.instruction.ConvertInstruction.of(op);
            default:
                return java.lang.classfile.instruction.OperatorInstruction.of(op);
        }
    }

    /**
     * Divisions whose correctly rounded result depends on the remainder being non-zero (a tiny
     * subnormal divided by a large one): found by exhaustive search, they pin down the "sticky"
     * bit of the model's division.
     */
    private static final int[][] FDIV_STICKY = {{1, 3976860}, {2, 5695118}, {1, 7933762}, {1, 6530401}};
    private static final long[][] DDIV_STICKY = {
        {1, 3960869208403007L}, {1, 3076987893274439L}, {1, 956295864414139L}, {1, 2878399692685712L},
        {1, 966901586331293L}, {1, 2273884591659213L}, {1, 2490998779106202L}};
    private static final long[] L2F = {
        (1L << 24) + 1, (1L << 24) + 2, (1L << 24) + 3, (1L << 25) + 2, (1L << 25) + 6, (1L << 53) + 1, (1L << 53) + 2,
        (1L << 53) + 3, (1L << 54) + 2, (1L << 54) + 6, -((1L << 24) + 1), -((1L << 53) + 1), (1L << 62) + (1L << 8),
        (1L << 62) + (1L << 9), Long.MAX_VALUE - 1, (1L << 40) + (1L << 16), (1L << 40) + (1L << 15), 0x7FFFFF8000000000L,
        0x7FFFFFC000000000L, 0x7FFFFFFFFFFFFC00L, 0x7FFFFFFFFFFFFE00L};

    /** The argument tuples for one floating-point operation. */
    private List<Object[]> fpArgs(String desc) {
        List<Object[]> out = new ArrayList<>();
        int[] fb = Harness.FBITS;
        long[] db = Harness.DBITS;
        switch (desc.substring(0, desc.indexOf(')') + 1)) {
            case "(DDD)":
                for (int i = 0; i < 4000; i++) {
                    out.add(new Object[] {Harness.genDouble(r, i % 97), Harness.genDouble(r, (i / 7) % 89), Harness.genDouble(r, (i / 3) % 83)});
                }
                for (int i = 0; i < 300; i++) {
                    // products that cancel against the addend almost exactly
                    double a = Harness.genDouble(r, 1000);
                    double b = Harness.genDouble(r, 1000);
                    out.add(new Object[] {a, b, -(a * b)});
                    out.add(new Object[] {a, b, Math.nextUp(-(a * b))});
                }
                break;
            case "(FFF)":
                for (int i = 0; i < 4000; i++) {
                    out.add(new Object[] {Harness.genFloat(r, i % 97), Harness.genFloat(r, (i / 7) % 89), Harness.genFloat(r, (i / 3) % 83)});
                }
                for (int i = 0; i < 300; i++) {
                    float a = Harness.genFloat(r, 1000);
                    float b = Harness.genFloat(r, 1000);
                    out.add(new Object[] {a, b, -(a * b)});
                    out.add(new Object[] {a, b, Math.nextUp(-(a * b))});
                }
                break;
            case "(FF)":
                for (int x : fb) for (int y : fb) out.add(new Object[] {Float.intBitsToFloat(x), Float.intBitsToFloat(y)});
                for (int[] p : FDIV_STICKY) out.add(new Object[] {Float.intBitsToFloat(p[0]), Float.intBitsToFloat(p[1])});
                for (int i = 0; i < 400; i++) {
                    // random pairs; a third of them subnormal over subnormal, where rounding is hardest
                    boolean sub = i % 3 == 0;
                    int x = sub ? r.nextInt(1, 1 << r.nextInt(1, 12)) : r.nextInt();
                    int y = sub ? r.nextInt(1 << 17, 1 << 23) : r.nextInt();
                    out.add(new Object[] {Float.intBitsToFloat(x), Float.intBitsToFloat(y)});
                }
                break;
            case "(DD)":
                for (long x : db) for (long y : db) out.add(new Object[] {Double.longBitsToDouble(x), Double.longBitsToDouble(y)});
                for (long[] p : DDIV_STICKY) out.add(new Object[] {Double.longBitsToDouble(p[0]), Double.longBitsToDouble(p[1])});
                // integer-valued pairs (the cases in which Math.pow is specified exactly)
                double[] bases = {-10, -3, -2, -1, 2, 3, 4, 5, 7, 8, 10, 16, 255, 1000, 1048576, 9007199254740992.0, 0.5, 0.25, -0.5, 1.5};
                double[] exps = {-1074, -1023, -64, -5, -3, -2, -1, 2, 3, 4, 5, 10, 12, 15, 16, 22, 31, 52, 53, 54, 63, 64, 100,
                    308, 1023, 1024, 2000, 0.5, -0.5, 1.5, 2.5};
                for (double x : bases) for (double y : exps) out.add(new Object[] {x, y});
                for (int i = 0; i < 400; i++) {
                    boolean sub = i % 3 == 0;
                    long x = sub ? r.nextLong(1, 1L << r.nextInt(1, 12)) : r.nextLong();
                    long y = sub ? r.nextLong(1L << 46, 1L << 52) : r.nextLong();
                    out.add(new Object[] {Double.longBitsToDouble(x), Double.longBitsToDouble(y)});
                }
                break;
            case "(F)":
                for (int x : fb) out.add(new Object[] {Float.intBitsToFloat(x)});
                for (int i = 0; i < 200; i++) out.add(new Object[] {Harness.genFloat(r, 1000)});
                break;
            case "(D)":
                for (long x : db) out.add(new Object[] {Double.longBitsToDouble(x)});
                for (int i = 0; i < 200; i++) out.add(new Object[] {Harness.genDouble(r, 1000)});
                break;
            case "(I)":
                for (int x : IC) out.add(new Object[] {x});
                for (long x : L2F) out.add(new Object[] {(int) x});
                for (int i = 0; i < 100; i++) out.add(new Object[] {r.nextInt()});
                break;
            default:
                for (long x : JC) out.add(new Object[] {x});
                for (long x : L2F) out.add(new Object[] {x});
                for (int i = 0; i < 100; i++) out.add(new Object[] {r.nextLong()});
                break;
        }
        return out;
    }

    // ---- driver ---------------------------------------------------------------------

    /**
     * Defines the generated classes in the application class loader, where the model has the
     * classes of a program: the JVM names the loader of a class in messages
     * ({@code ClassCastException}), and a loader of the generator's own would be named there.
     * (The JVM that runs this is started with {@code --add-opens java.base/java.lang=ALL-UNNAMED}.)
     * A class is defined after the classes it extends or implements: those that cannot be
     * defined yet are tried again.
     */
    private static ClassLoader defineInApplicationLoader(Map<String, byte[]> classes) {
        ClassLoader app = ClassLoader.getSystemClassLoader();
        try {
            java.lang.reflect.Method define = ClassLoader.class.getDeclaredMethod("defineClass", String.class, byte[].class, int.class, int.class);
            define.setAccessible(true);
            Map<String, byte[]> left = new java.util.LinkedHashMap<>(classes);
            while (!left.isEmpty()) {
                int before = left.size();
                Throwable last = null;
                for (var it = left.entrySet().iterator(); it.hasNext();) {
                    Map.Entry<String, byte[]> e = it.next();
                    try {
                        define.invoke(app, e.getKey(), e.getValue(), 0, e.getValue().length);
                        it.remove();
                    } catch (java.lang.reflect.InvocationTargetException x) {
                        if (!(x.getCause() instanceof NoClassDefFoundError)) throw new IllegalStateException(e.getKey(), x.getCause());
                        last = x.getCause();
                    }
                }
                if (left.size() == before) throw new IllegalStateException("classes that cannot be defined: " + left.keySet(), last);
            }
        } catch (ReflectiveOperationException e) {
            throw new IllegalStateException(e);
        }
        return app;
    }

    private Object genArg(Ty t, int k) {
        if (t == Ty.I) return r.nextInt(3) == 0 ? ic() : r.nextInt(-40, 41);
        if (t == Ty.J) return jc();
        if (t == Ty.F) return fc();
        if (t == Ty.D) return dc();
        if (k % 5 == 4) return null;            // every instruction on arrays must also meet null
        int len = k % 7 == 6 ? r.nextInt(0, 4) : (r.nextBoolean() ? 4 : 8) + r.nextInt(3);
        Class<?> comp = t == Ty.AI ? int.class : t == Ty.AJ ? long.class : t == Ty.AB ? byte.class
            : t == Ty.AC ? char.class : t == Ty.AS ? short.class : t == Ty.AF ? float.class
            : t == Ty.AD ? double.class : boolean.class;
        Object arr = java.lang.reflect.Array.newInstance(comp, len);
        for (int i = 0; i < len; i++) {
            if (comp == int.class) java.lang.reflect.Array.setInt(arr, i, ic());
            else if (comp == long.class) java.lang.reflect.Array.setLong(arr, i, jc());
            else if (comp == byte.class) java.lang.reflect.Array.setByte(arr, i, (byte) ic());
            else if (comp == char.class) java.lang.reflect.Array.setChar(arr, i, (char) ic());
            else if (comp == short.class) java.lang.reflect.Array.setShort(arr, i, (short) ic());
            else if (comp == float.class) java.lang.reflect.Array.setFloat(arr, i, fc());
            else if (comp == double.class) java.lang.reflect.Array.setDouble(arr, i, dc());
            else java.lang.reflect.Array.setBoolean(arr, i, r.nextBoolean());
        }
        return arr;
    }

    private static Class<?> cls(Ty t) {
        switch (t) {
            case I: return int.class;
            case J: return long.class;
            case F: return float.class;
            case D: return double.class;
            case AF: return float[].class;
            case AD: return double[].class;
            case AI: return int[].class;
            case AJ: return long[].class;
            case AB: return byte[].class;
            case AC: return char[].class;
            case AS: return short[].class;
            default: return boolean[].class;
        }
    }

    /** Generate {@code nClasses} classes, run them, and write the IR, the cases and the JVM's outcomes. */
    public void run(Path out, int nClasses, int inputsPerMethod) throws Exception {
        Files.createDirectories(out);
        Map<String, byte[]> bytes = new LinkedHashMap<>();
        List<GenClass> classes = new ArrayList<>();
        for (int i = 0; i < nClasses; i++) {
            GenClass g = genClass(i);
            List<?> errs = ClassFile.of().verify(g.bytes());
            if (!errs.isEmpty()) throw new IllegalStateException("generated class fails verification: " + errs.get(0));
            classes.add(g);
            bytes.put(g.name(), g.bytes());
        }
        bytes.put("gen.Fp", fpClass());
        bytes.put("gen.Obj", objClass());
        Transcriber t = new Transcriber();
        for (byte[] b : bytes.values()) t.classes.addSubjectBytes(b);
        t.transcribeAll();
        Analysis an = new Analysis(t);
        ClassLoader loader = defineInApplicationLoader(bytes);

        TreeMap<String, Integer> opCount = new TreeMap<>();
        long cases = 0;
        long skipped = 0;
        int notModelled = 0;
        try (PrintWriter iw = new PrintWriter(Files.newBufferedWriter(out.resolve("conf.ir"), StandardCharsets.UTF_8));
             PrintWriter cw = new PrintWriter(Files.newBufferedWriter(out.resolve("conf.cases"), StandardCharsets.UTF_8));
             PrintWriter ew = new PrintWriter(Files.newBufferedWriter(out.resolve("conf.expected"), StandardCharsets.UTF_8))) {
            iw.print(Emit.irText(an, "random conformance programs"));
            for (MethodIr m : an.program) {
                if (m == null) continue;
                for (Ins x : m.code) {
                    if (!m.fromJdk) opCount.merge(x.op.lname(), 1, Integer::sum);
                }
            }
            for (GenClass g : classes) {
                Class<?> k = Class.forName(g.name(), true, loader);
                for (Sig s : g.sigs()) {
                    String key = g.name().replace('.', '/') + "." + s.name() + ":" + s.desc().descriptorString();
                    MethodIr m = an.methods.get(key);
                    if (m == null || !m.inProgram || !an.locallyClean(m)) {
                        notModelled++;
                        continue;
                    }
                    Class<?>[] ps = new Class<?>[s.params().size()];
                    for (int i = 0; i < ps.length; i++) ps[i] = cls(s.params().get(i));
                    Method jm = k.getDeclaredMethod(s.name(), ps);
                    for (int c = 0; c < inputsPerMethod; c++) {
                        Object[] args = new Object[ps.length];
                        for (int i = 0; i < ps.length; i++) args[i] = genArg(s.params().get(i), c + i * 5);
                        Object[] shown = Harness.copyArgs(args);
                        String[] why = new String[1];
                        String outcome = Harness.run(jm, args, why);
                        if (outcome == null) {
                            skipped++;
                            continue;
                        }
                        String id = "g" + m.id + "_" + c;
                        cw.println("case " + id + " " + an.cls(m.owner) + " " + m.id + " 100000000");
                        for (int i = 0; i < ps.length; i++) cw.println(Harness.showArg(shown[i], ps[i]));
                        ew.println(id + " " + outcome);
                        cases++;
                    }
                }
            }
        }
        // the floating-point instructions on all pairs of boundary values
        try (PrintWriter cw = new PrintWriter(Files.newBufferedWriter(out.resolve("conf.cases"), StandardCharsets.UTF_8,
                 java.nio.file.StandardOpenOption.APPEND));
             PrintWriter ew = new PrintWriter(Files.newBufferedWriter(out.resolve("conf.expected"), StandardCharsets.UTF_8,
                 java.nio.file.StandardOpenOption.APPEND))) {
            Class<?> k = Class.forName("gen.Fp", true, loader);
            for (FpOp o : FP_OPS) {
                MethodIr m = an.methods.get("gen/Fp." + fpName(o) + ":" + o.desc());
                Method jm = null;
                for (Method x : k.getDeclaredMethods()) if (x.getName().equals(fpName(o))) jm = x;
                Class<?>[] ps = jm.getParameterTypes();
                int c = 0;
                for (Object[] args : fpArgs(o.desc())) {
                    String[] why = new String[1];
                    String outcome = Harness.run(jm, args, why);
                    String id = "fp_" + fpName(o) + "_" + (c++);
                    cw.println("case " + id + " " + an.cls(m.owner) + " " + m.id + " 1000");
                    for (int i = 0; i < ps.length; i++) cw.println(Harness.showArg(args[i], ps[i]));
                    ew.println(id + " " + outcome);
                    cases++;
                }
            }
        }
        // the hand-written object-model methods on a fixed list of arguments
        try (PrintWriter cw = new PrintWriter(Files.newBufferedWriter(out.resolve("conf.cases"), StandardCharsets.UTF_8,
                 java.nio.file.StandardOpenOption.APPEND));
             PrintWriter ew = new PrintWriter(Files.newBufferedWriter(out.resolve("conf.expected"), StandardCharsets.UTF_8,
                 java.nio.file.StandardOpenOption.APPEND))) {
            Class<?> k = Class.forName("gen.Obj", true, loader);
            int[] ints = {-129, -128, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 127, 128, 255, 256, 32767, 32768,
                65535, 65536, 65537, -32768, -32769, Integer.MAX_VALUE, Integer.MIN_VALUE};
            int[] dims = {-2, -1, 0, 1, 2, 3, 7, 8};
            for (String[] om : OBJ_METHODS) {
                MethodIr m = an.methods.get("gen/Obj." + om[0] + ":" + om[1]);
                Method jm = null;
                for (Method x : k.getDeclaredMethods()) if (x.getName().equals(om[0])) jm = x;
                List<Object[]> argsList = new ArrayList<>();
                if (om[1].equals("(I)I")) {
                    for (int v : ints) argsList.add(new Object[] {v});
                } else {
                    for (int v : dims) for (int w : dims) argsList.add(new Object[] {v, w});
                }
                int c = 0;
                for (Object[] args : argsList) {
                    String[] why = new String[1];
                    String outcome = Harness.run(jm, args, why);
                    if (outcome == null) continue;
                    String id = "obj_" + om[0] + "_" + (c++);
                    cw.println("case " + id + " " + an.cls(m.owner) + " " + m.id + " 100000");
                    for (Object a : args) cw.println("int " + a);
                    ew.println(id + " " + outcome);
                    cases++;
                }
            }
        }
        StringBuilder cov = new StringBuilder();
        for (Ir.Op op : Ir.Op.values()) {
            if (op == Ir.Op.unsupported) continue;
            cov.append(op.lname()).append('\t').append(opCount.getOrDefault(op.lname(), 0)).append('\n');
        }
        Files.writeString(out.resolve("conf.opcodes.tsv"), cov.toString());
        long missing = java.util.Arrays.stream(Ir.Op.values())
            .filter(op -> op != Ir.Op.unsupported && !opCount.containsKey(op.lname())).count();
        System.out.println("randgen: " + classes.size() + " classes, " + an.program.size() + " methods (incl. "
            + libs.size() + " usable JDK methods), " + cases + " cases, " + skipped + " skipped, " + notModelled
            + " methods not fully modelled, opcodes never generated: " + missing);
    }
}
