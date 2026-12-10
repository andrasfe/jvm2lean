package jvm2lean;

import java.lang.constant.ClassDesc;
import java.lang.constant.MethodTypeDesc;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;

import jvm2lean.Ir.HandlerIr;
import jvm2lean.Ir.Ins;
import jvm2lean.Ir.MethodIr;
import jvm2lean.Ir.Op;

/**
 * Lifts one method to a Lean transition system on typed block states, together with the
 * proof script that the bytecode simulates it block by block.
 *
 * <p>NOT trusted.  This class is a symbolic executor that prints what it believes
 * {@code JVM.stepInstr} and the driver in {@code JVM/Exec.lean} do; Lean then re-executes
 * the bytecode with the real semantics and checks that the two agree ({@code jvm_sim}).
 * A bug here makes a proof fail, it cannot make a wrong statement pass.
 */
public final class Lifter {

    public static final class LiftFailure extends Exception {
        private static final long serialVersionUID = 1L;

        public LiftFailure(String msg) {
            super(msg);
        }
    }

    /** Abstract type of a slot: int, long, float, double, reference, unusable, or unknown. */
    enum T { I, J, F, D, R, TOP, V }

    /** A symbolic value: a Lean term {@code e} of the Lean type that {@code t} stands for. */
    record SV(T t, String e) {
        String asValue() {
            switch (t) {
                case I: return "(Value.int " + e + ")";
                case J: return "(Value.long " + e + ")";
                case F: return "(Value.float " + e + ")";
                case D: return "(Value.double " + e + ")";
                case R: return "(Value.ref " + e + ")";
                case TOP: return "Value.top";
                default: return e;
            }
        }
    }

    static final SV TOPV = new SV(T.TOP, "Value.top");

    static String leanType(T t) {
        switch (t) {
            case I: return "I32";
            case J: return "I64";
            case F: return "F32";
            case D: return "F64";
            case R: return "Ref";
            default: return "Value";
        }
    }

    /** Slot type of a value of kind {@code k} (I, J, F, D, A). */
    static T typeOf(char k) {
        switch (k) {
            case 'I': return T.I;
            case 'J': return T.J;
            case 'F': return T.F;
            case 'D': return T.D;
            default: return T.R;
        }
    }

    // ---- lifted code as a tree ------------------------------------------------------

    sealed interface Node permits Halt, Jump, CallN, Init, Sys, Cond, Elim {}

    record Halt(String outcome) implements Node {}

    record Jump(int pc, SV[] locals, List<SV> stack, String heap) implements Node {}

    /** A call: {@code k} continues under the binders {@code x} (the result) and {@code hv} (the heap), {@code kx} under {@code ev}, {@code hx}. */
    record CallN(String target, List<String> args, String heap, char ret, int slack, String x, String hv, Node k,
        String ev, String hx, Node kx) implements Node {}

    /**
     * Class initialisation, then {@code body} under the heap binder {@code hv}; {@code kx}: what
     * happens to the exception {@code ev} (in heap {@code hx}) of a failed initialisation.
     */
    record Init(String cls, String heap, int slack, String hv, Node body, String ev, String hx, Node kx) implements Node {}

    /** An exception raised by the JVM; {@code kx} continues under {@code ev} (its address) and {@code hx}. */
    record Sys(String exn, String msg, String heap, int slack, String ev, String hx, Node kx) implements Node {}

    record Cond(String c, Node t, Node e) implements Node {}

    /** One argument of an eliminator: {@code (fun binders => body)}, or {@code (body)} if there are no binders. */
    record Arm(String binders, Node body) {}

    /** A heap eliminator: {@code head arm_1 ... arm_k}. */
    record Elim(String head, List<Arm> arms) implements Node {}

    /** Entry state of a basic block. */
    static final class BlockIn {
        T[] locals;
        List<T> stack;
    }

    record Param(String name, T t, boolean isLocal, int index) {}

    // ---- per-method state -----------------------------------------------------------

    private final MethodIr m;
    private final Ir.Ids ids;
    private final List<Ins> code;
    private final boolean[] leader;
    private final Map<Integer, BlockIn> in = new TreeMap<>();
    private final Map<Integer, Node> trees = new TreeMap<>();
    private final Map<Integer, List<Param>> params = new TreeMap<>();
    private int tmp;

    public Lifter(MethodIr m, Ir.Ids ids) {
        this(m, ids, 0);
    }

    /** Instructions that can throw, per straight-line piece, at each splitting level; and plain length. */
    private static final int[] SPLIT_HEAVY = {10, 4, 1};
    private static final int[] SPLIT_LEN = {Integer.MAX_VALUE, 40, 10};
    public static final int LEVELS = SPLIT_HEAVY.length;

    /**
     * @param level how finely straight-line code is cut into blocks.  A block's proof is one
     *     simplifier call whose cost grows with the number of nested heap eliminations, and its
     *     expressions grow with the block (values are not shared): cutting a long run into
     *     several blocks keeps both bounded.  Level 0 only cuts runs with more than 20
     *     instructions that can throw; higher levels are for methods whose expressions are
     *     still too large.
     */
    public Lifter(MethodIr m, Ir.Ids ids, int level) {
        this(m, ids, level, true);
    }

    private Lifter(MethodIr m, Ir.Ids ids, int level, boolean unused) {
        this.m = m;
        this.ids = ids;
        this.code = m.code;
        this.leader = new boolean[code.size() + 1];
        leader[0] = true;
        for (HandlerIr h : m.handlers) leader[h.target()] = true;
        for (int i = 0; i < code.size(); i++) {
            Ins x = code.get(i);
            if (x.isBranch()) leader[x.target] = true;
            if (x.isSwitch()) {
                leader[x.target] = true;
                for (int t : x.targets) leader[t] = true;
            }
            if (endsBlock(i)) leader[i + 1] = true;
        }
        // cut long straight-line runs
        int start = 0;
        while (start < code.size()) {
            int end = start + 1;
            while (end < code.size() && !leader[end]) end++;
            int heavy = 0;
            for (int i = start; i < end; i++) if (code.get(i).mayThrow()) heavy++;
            if (level > 0 || heavy > 2 * SPLIT_HEAVY[0]) {
                int h = 0;
                int len = 0;
                for (int i = start; i < end - 1; i++) {
                    len++;
                    if (code.get(i).mayThrow()) h++;
                    if (h >= SPLIT_HEAVY[level] || len >= SPLIT_LEN[level]) {
                        leader[i + 1] = true;
                        h = 0;
                        len = 0;
                    }
                }
            }
            start = end;
        }
    }

    /**
     * A block ends at a branch, switch or terminator, and at an instruction that can throw while
     * a handler of this method covers it: control may then continue in the handler, and a jump
     * must be the last thing a block does.
     */
    private boolean endsBlock(int i) {
        Ins x = code.get(i);
        return x.isBranch() || x.isSwitch() || x.endsFlow() || (x.mayThrow() && !m.covering(i).isEmpty());
    }

    private int blockEnd(int start) {
        int i = start;
        while (true) {
            if (endsBlock(i) || leader[i + 1]) return i + 1;
            i++;
            if (i >= code.size()) throw new IllegalStateException("fell off the end of the code");
        }
    }

    // ---- symbolic state -------------------------------------------------------------

    private final class Sym {
        int pc;
        int end;
        SV[] locals;
        ArrayList<SV> stack = new ArrayList<>();
        String heap = "h";

        SV pop() throws LiftFailure {
            if (stack.isEmpty()) throw new LiftFailure("operand stack underflow at " + pc);
            return stack.remove(stack.size() - 1);
        }

        SV pop(T want) throws LiftFailure {
            SV v = pop();
            if (v.t != want) throw new LiftFailure("expected " + want + " on the stack at " + pc + ", found " + v.t);
            return v;
        }

        void push(T t, String e) throws LiftFailure {
            if (e.length() > 6000) throw new LiftFailure("expression too large (sharing is not implemented)");
            stack.add(new SV(t, e));
        }

        void push(SV v) {
            stack.add(v);
        }

        SV peek(int fromTop) throws LiftFailure {
            if (stack.size() <= fromTop) throw new LiftFailure("operand stack underflow at " + pc);
            return stack.get(stack.size() - 1 - fromTop);
        }

        boolean cat2(SV v) throws LiftFailure {
            if (v.t == T.V || v.t == T.TOP) throw new LiftFailure("stack operation on a value of unknown category at " + pc);
            return v.t == T.J || v.t == T.D;
        }

        Jump jump(int target) {
            return new Jump(target, locals.clone(), new ArrayList<>(stack), heap);
        }

        /** Number of instructions of the block after the current one. */
        int slack() {
            return end - 1 - pc;
        }

        void setHeap(String h) throws LiftFailure {
            if (h.length() > 6000) throw new LiftFailure("heap expression too large (sharing is not implemented)");
            heap = h;
        }
    }

    private String fresh(String base) {
        return base + (++tmp) + "'";
    }

    // ---- exceptions -----------------------------------------------------------------

    /**
     * What happens to the exception object at address {@code e} in heap {@code heap}, thrown by
     * the instruction at {@code st.pc}: mirror of {@code JVM.catchAt}.
     */
    private Node dispatch(Sym st, String e, String heap) {
        Node acc = new Halt("(Outcome.threw " + e + " " + heap + ")");
        List<HandlerIr> hs = m.covering(st.pc);
        // a row after a catch-all row can never be chosen
        int last = hs.size();
        for (int i = 0; i < hs.size(); i++) {
            if (hs.get(i).catchType() == null) {
                last = i + 1;
                break;
            }
        }
        for (int i = last - 1; i >= 0; i--) {
            HandlerIr h = hs.get(i);
            Jump j = new Jump(h.target(), st.locals.clone(), List.of(new SV(T.R, "(Ref.addr " + e + ")")), heap);
            acc = h.catchType() == null ? j
                : new Cond("Program.catches P " + heap + " " + e + " " + ids.cls(h.catchType()), j, acc);
        }
        return acc;
    }

    /** The JVM raises an exception at the current instruction. */
    private Node sys(Sym st, String exn, String msg) {
        String ev = fresh("e");
        String hx = fresh("h");
        return new Sys(exn, msg, st.heap, st.slack(), ev, hx, dispatch(st, ev, hx));
    }

    private Node npe(Sym st) {
        return sys(st, "nullPointer", "SysMsg.none");
    }

    private static final Arm BAD = new Arm("o", new Halt("o"));

    // ---- symbolic execution of one block --------------------------------------------

    private Node exec(Sym st) throws LiftFailure {
        while (true) {
            if (st.pc >= st.end) return st.jump(st.pc);
            Ins x = code.get(st.pc);
            switch (x.op) {
                case nop: break;
                case aconst_null: st.push(T.R, "Ref.null"); break;
                case iconst: st.push(T.I, Ir.lit32((int) x.imm)); break;
                case lconst: st.push(T.J, Ir.lit64(x.imm)); break;
                case fconst: st.push(T.F, Ir.bits32((int) x.imm)); break;
                case dconst: st.push(T.D, Ir.bits64(x.imm)); break;
                case ldc_str: {
                    String s = Ir.leanString(x.s);
                    st.push(T.R, "(Ref.addr (Heap.intern " + st.heap + " " + s + ").1)");
                    st.setHeap("(Heap.intern " + st.heap + " " + s + ").2");
                    break;
                }
                case ldc_units: {
                    String s = Ir.leanUnits(x.s);
                    st.push(T.R, "(Ref.addr (Heap.internUnits " + st.heap + " " + s + ").1)");
                    st.setHeap("(Heap.internUnits " + st.heap + " " + s + ").2");
                    break;
                }
                case ldc_class: {
                    String t = leanTyTerm(x.ty);
                    st.push(T.R, "(Ref.addr (Heap.mirror P.classes " + st.heap + " " + t + ").1)");
                    st.setHeap("(Heap.mirror P.classes " + st.heap + " " + t + ").2");
                    break;
                }
                case iload: st.push(local(st, x.n, T.I)); break;
                case lload: st.push(local(st, x.n, T.J)); break;
                case fload: st.push(local(st, x.n, T.F)); break;
                case dload: st.push(local(st, x.n, T.D)); break;
                case aload: st.push(local(st, x.n, T.R)); break;
                case istore: st.locals[x.n] = st.pop(T.I); break;
                case lstore: st.locals[x.n] = st.pop(T.J); break;
                case fstore: st.locals[x.n] = st.pop(T.F); break;
                case dstore: st.locals[x.n] = st.pop(T.D); break;
                case astore: st.locals[x.n] = st.pop(T.R); break;
                case iinc: {
                    SV v = local(st, x.n, T.I);
                    st.locals[x.n] = new SV(T.I, "(" + v.e + " + " + Ir.lit32((int) x.imm) + ")");
                    break;
                }
                case pop: {
                    SV v = st.pop();
                    if (st.cat2(v)) throw new LiftFailure("pop of a category-2 value at " + st.pc);
                    break;
                }
                case pop2: {
                    SV v1 = st.pop();
                    if (!st.cat2(v1)) {
                        SV v2 = st.pop();
                        if (st.cat2(v2)) throw new LiftFailure("ill-typed pop2 at " + st.pc);
                    }
                    break;
                }
                case dup: {
                    SV v = st.peek(0);
                    if (st.cat2(v)) throw new LiftFailure("dup of a category-2 value at " + st.pc);
                    st.push(v);
                    break;
                }
                case dup_x1: {
                    SV v1 = st.pop();
                    SV v2 = st.pop();
                    if (st.cat2(v1) || st.cat2(v2)) throw new LiftFailure("ill-typed dup_x1 at " + st.pc);
                    st.push(v1); st.push(v2); st.push(v1);
                    break;
                }
                case dup_x2: {
                    SV v1 = st.pop();
                    SV v2 = st.pop();
                    if (st.cat2(v1)) throw new LiftFailure("ill-typed dup_x2 at " + st.pc);
                    if (st.cat2(v2)) {
                        st.push(v1); st.push(v2); st.push(v1);
                    } else {
                        SV v3 = st.pop();
                        if (st.cat2(v3)) throw new LiftFailure("ill-typed dup_x2 at " + st.pc);
                        st.push(v1); st.push(v3); st.push(v2); st.push(v1);
                    }
                    break;
                }
                case dup2: {
                    SV v1 = st.pop();
                    if (st.cat2(v1)) {
                        st.push(v1); st.push(v1);
                    } else {
                        SV v2 = st.pop();
                        if (st.cat2(v2)) throw new LiftFailure("ill-typed dup2 at " + st.pc);
                        st.push(v2); st.push(v1); st.push(v2); st.push(v1);
                    }
                    break;
                }
                case dup2_x1: {
                    SV v1 = st.pop();
                    SV v2 = st.pop();
                    if (st.cat2(v1)) {
                        if (st.cat2(v2)) throw new LiftFailure("ill-typed dup2_x1 at " + st.pc);
                        st.push(v1); st.push(v2); st.push(v1);
                    } else {
                        if (st.cat2(v2)) throw new LiftFailure("ill-typed dup2_x1 at " + st.pc);
                        SV v3 = st.pop();
                        if (st.cat2(v3)) throw new LiftFailure("ill-typed dup2_x1 at " + st.pc);
                        st.push(v2); st.push(v1); st.push(v3); st.push(v2); st.push(v1);
                    }
                    break;
                }
                case dup2_x2: {
                    SV v1 = st.pop();
                    SV v2 = st.pop();
                    if (st.cat2(v1)) {
                        if (st.cat2(v2)) {
                            st.push(v1); st.push(v2); st.push(v1);
                        } else {
                            SV v3 = st.pop();
                            if (st.cat2(v3)) throw new LiftFailure("ill-typed dup2_x2 at " + st.pc);
                            st.push(v1); st.push(v3); st.push(v2); st.push(v1);
                        }
                    } else {
                        if (st.cat2(v2)) throw new LiftFailure("ill-typed dup2_x2 at " + st.pc);
                        SV v3 = st.pop();
                        if (st.cat2(v3)) {
                            st.push(v2); st.push(v1); st.push(v3); st.push(v2); st.push(v1);
                        } else {
                            SV v4 = st.pop();
                            if (st.cat2(v4)) throw new LiftFailure("ill-typed dup2_x2 at " + st.pc);
                            st.push(v2); st.push(v1); st.push(v4); st.push(v3); st.push(v2); st.push(v1);
                        }
                    }
                    break;
                }
                case swap: {
                    SV v1 = st.pop();
                    SV v2 = st.pop();
                    if (st.cat2(v1) || st.cat2(v2)) throw new LiftFailure("ill-typed swap at " + st.pc);
                    st.push(v1); st.push(v2);
                    break;
                }
                case iadd: bin(st, T.I, T.I, T.I, "(%s + %s)"); break;
                case isub: bin(st, T.I, T.I, T.I, "(%s - %s)"); break;
                case imul: bin(st, T.I, T.I, T.I, "(%s * %s)"); break;
                case ineg: un(st, T.I, T.I, "(-%s)"); break;
                case ishl: bin(st, T.I, T.I, T.I, "(%s <<< (%s &&& 31#32))"); break;
                case ishr: bin(st, T.I, T.I, T.I, "(BitVec.sshiftRight %s (BitVec.toNat (%s &&& 31#32)))"); break;
                case iushr: bin(st, T.I, T.I, T.I, "(%s >>> (%s &&& 31#32))"); break;
                case iand: bin(st, T.I, T.I, T.I, "(%s &&& %s)"); break;
                case ior: bin(st, T.I, T.I, T.I, "(%s ||| %s)"); break;
                case ixor: bin(st, T.I, T.I, T.I, "(%s ^^^ %s)"); break;
                case ladd: bin(st, T.J, T.J, T.J, "(%s + %s)"); break;
                case lsub: bin(st, T.J, T.J, T.J, "(%s - %s)"); break;
                case lmul: bin(st, T.J, T.J, T.J, "(%s * %s)"); break;
                case lneg: un(st, T.J, T.J, "(-%s)"); break;
                case lshl: bin(st, T.J, T.I, T.J, "(%s <<< (%s &&& 63#32))"); break;
                case lshr: bin(st, T.J, T.I, T.J, "(BitVec.sshiftRight %s (BitVec.toNat (%s &&& 63#32)))"); break;
                case lushr: bin(st, T.J, T.I, T.J, "(%s >>> (%s &&& 63#32))"); break;
                case land: bin(st, T.J, T.J, T.J, "(%s &&& %s)"); break;
                case lor: bin(st, T.J, T.J, T.J, "(%s ||| %s)"); break;
                case lxor: bin(st, T.J, T.J, T.J, "(%s ^^^ %s)"); break;
                case i2l: un(st, T.I, T.J, "(BitVec.signExtend 64 %s)"); break;
                case l2i: un(st, T.J, T.I, "(BitVec.setWidth 32 %s)"); break;
                case i2b: un(st, T.I, T.I, "(BitVec.signExtend 32 (BitVec.setWidth 8 %s))"); break;
                case i2c: un(st, T.I, T.I, "(BitVec.setWidth 32 (BitVec.setWidth 16 %s))"); break;
                case i2s: un(st, T.I, T.I, "(BitVec.signExtend 32 (BitVec.setWidth 16 %s))"); break;
                case lcmp: bin(st, T.J, T.J, T.I, "(lcmpVal %s %s)"); break;
                case fadd: bin(st, T.F, T.F, T.F, "(F32.add %s %s)"); break;
                case fsub: bin(st, T.F, T.F, T.F, "(F32.sub %s %s)"); break;
                case fmul: bin(st, T.F, T.F, T.F, "(F32.mul %s %s)"); break;
                case fdiv: bin(st, T.F, T.F, T.F, "(F32.div %s %s)"); break;
                case frem: bin(st, T.F, T.F, T.F, "(F32.rem %s %s)"); break;
                case fneg: un(st, T.F, T.F, "(F32.neg %s)"); break;
                case dadd: bin(st, T.D, T.D, T.D, "(F64.add %s %s)"); break;
                case dsub: bin(st, T.D, T.D, T.D, "(F64.sub %s %s)"); break;
                case dmul: bin(st, T.D, T.D, T.D, "(F64.mul %s %s)"); break;
                case ddiv: bin(st, T.D, T.D, T.D, "(F64.div %s %s)"); break;
                case drem: bin(st, T.D, T.D, T.D, "(F64.rem %s %s)"); break;
                case dneg: un(st, T.D, T.D, "(F64.neg %s)"); break;
                case i2f: un(st, T.I, T.F, "(F32.ofI32 %s)"); break;
                case i2d: un(st, T.I, T.D, "(F64.ofI32 %s)"); break;
                case l2f: un(st, T.J, T.F, "(F32.ofI64 %s)"); break;
                case l2d: un(st, T.J, T.D, "(F64.ofI64 %s)"); break;
                case f2i: un(st, T.F, T.I, "(F32.toI32 %s)"); break;
                case f2l: un(st, T.F, T.J, "(F32.toI64 %s)"); break;
                case f2d: un(st, T.F, T.D, "(F32.toF64 %s)"); break;
                case d2i: un(st, T.D, T.I, "(F64.toI32 %s)"); break;
                case d2l: un(st, T.D, T.J, "(F64.toI64 %s)"); break;
                case d2f: un(st, T.D, T.F, "(F64.toF32 %s)"); break;
                case fcmpl: bin(st, T.F, T.F, T.I, "(F32.cmpl %s %s)"); break;
                case fcmpg: bin(st, T.F, T.F, T.I, "(F32.cmpg %s %s)"); break;
                case dcmpl: bin(st, T.D, T.D, T.I, "(F64.cmpl %s %s)"); break;
                case dcmpg: bin(st, T.D, T.D, T.I, "(F64.cmpg %s %s)"); break;
                case idiv: case irem: case ldiv: case lrem: {
                    boolean lng = x.op == Op.ldiv || x.op == Op.lrem;
                    T t = lng ? T.J : T.I;
                    SV b = st.pop(t);
                    SV a = st.pop(t);
                    String f = (x.op == Op.idiv || x.op == Op.ldiv) ? "BitVec.sdiv" : "BitVec.srem";
                    String zero = lng ? "0#64" : "0#32";
                    Node exn = sys(st, "arithmetic", "divZeroMsg");
                    st.push(t, "(" + f + " " + a.e + " " + b.e + ")");
                    st.pc++;
                    return new Cond("decide (" + b.e + " = " + zero + ")", exn, exec(st));
                }
                case if_: {
                    SV a = st.pop(T.I);
                    return branch(st, cond(x.s, a.e, "0#32"), x.target);
                }
                case if_icmp: {
                    SV b = st.pop(T.I);
                    SV a = st.pop(T.I);
                    return branch(st, cond(x.s, a.e, b.e), x.target);
                }
                case if_acmp: {
                    SV b = st.pop(T.R);
                    SV a = st.pop(T.R);
                    String e = "decide (" + a.e + " = " + b.e + ")";
                    return branch(st, x.flag ? e : "!" + e, x.target);
                }
                case ifnull: case ifnonnull: {
                    SV a = st.pop(T.R);
                    String e = "decide (" + a.e + " = Ref.null)";
                    return branch(st, x.op == Op.ifnull ? e : "!" + e, x.target);
                }
                case goto_: return st.jump(x.target);
                case tableswitch: case lookupswitch: {
                    SV v = st.pop(T.I);
                    Node acc = st.jump(x.target);
                    for (int k = x.keys.length - 1; k >= 0; k--) {
                        acc = new Cond("decide (" + v.e + " = " + Ir.lit32(x.keys[k]) + ")", st.jump(x.targets[k]), acc);
                    }
                    return acc;
                }
                case ireturn: {
                    SV v = st.pop(T.I);
                    return new Halt("(Outcome.returned (some (Value.int " + narrow(x.s, v.e) + ")) " + st.heap + ")");
                }
                case lreturn: return new Halt("(Outcome.returned (some " + st.pop(T.J).asValue() + ") " + st.heap + ")");
                case freturn: return new Halt("(Outcome.returned (some " + st.pop(T.F).asValue() + ") " + st.heap + ")");
                case dreturn: return new Halt("(Outcome.returned (some " + st.pop(T.D).asValue() + ") " + st.heap + ")");
                case areturn: return new Halt("(Outcome.returned (some " + st.pop(T.R).asValue() + ") " + st.heap + ")");
                case return_: return new Halt("(Outcome.returned none " + st.heap + ")");
                case getstatic: {
                    char k = Ir.kindOf(x.s);
                    int c = ids.cls(x.cls);
                    String hv = fresh("h");
                    String v = fresh("x");
                    String h0 = st.heap;
                    int slack = st.slack();
                    String ev = fresh("e");
                    String hx = fresh("h");
                    Node kx = dispatch(st, ev, hx);
                    st.heap = hv;
                    st.push(typeOf(k), v);
                    st.pc++;
                    Node rest = exec(st);
                    Node body = new Elim("Heap.withStatic " + hv + " " + c + " " + x.n + " " + retTy(k),
                        List.of(BAD, new Arm(v, rest)));
                    return new Init(String.valueOf(c), h0, slack, hv, body, ev, hx, kx);
                }
                case putstatic: {
                    SV v = st.pop(typeOf(Ir.kindOf(x.s)));
                    int c = ids.cls(x.cls);
                    String hv = fresh("h");
                    String vs = fresh("vs");
                    String h0 = st.heap;
                    int slack = st.slack();
                    String ev = fresh("e");
                    String hx = fresh("h");
                    Node kx = dispatch(st, ev, hx);
                    st.setHeap("(Heap.setStatics " + hv + " " + c + " (Array.setIfInBounds " + vs + " " + x.n + " "
                        + stored(x.s, v) + "))");
                    st.pc++;
                    Node rest = exec(st);
                    Node body = new Elim("Heap.withStatics " + hv + " " + c, List.of(BAD, new Arm(vs, rest)));
                    return new Init(String.valueOf(c), h0, slack, hv, body, ev, hx, kx);
                }
                case getfield: {
                    char k = Ir.kindOf(x.s);
                    SV r = st.pop(T.R);
                    String v = fresh("x");
                    Node onNull = npe(st);
                    String h0 = st.heap;
                    st.push(typeOf(k), v);
                    st.pc++;
                    Node rest = exec(st);
                    return new Elim("Heap.withField " + h0 + " " + r.e + " " + x.n + " " + retTy(k),
                        List.of(new Arm(null, onNull), BAD, new Arm(v, rest)));
                }
                case putfield: {
                    SV v = st.pop(typeOf(Ir.kindOf(x.s)));
                    SV r = st.pop(T.R);
                    String a = fresh("a");
                    String c = fresh("c");
                    String fs = fresh("fs");
                    Node onNull = npe(st);
                    String h0 = st.heap;
                    st.setHeap("(Heap.put " + h0 + " " + a + " (HeapObj.obj " + c + " (Array.setIfInBounds " + fs + " "
                        + x.n + " " + stored(x.s, v) + ")))");
                    st.pc++;
                    Node rest = exec(st);
                    return new Elim("Heap.withObj " + h0 + " " + r.e,
                        List.of(new Arm(null, onNull), BAD, new Arm(a + " " + c + " " + fs, rest)));
                }
                case invokestatic: case invokespecial: case invokevirtual: case invokeinterface: {
                    int n = x.n + (x.op == Op.invokestatic ? 0 : 1);
                    if (st.stack.size() < n) throw new LiftFailure("operand stack underflow at call " + st.pc);
                    List<String> args = new ArrayList<>();
                    for (SV a : st.stack.subList(st.stack.size() - n, st.stack.size())) {
                        if (a.t == T.TOP) throw new LiftFailure("unusable value passed as an argument at " + st.pc);
                        args.add(a.asValue());
                    }
                    for (int k = 0; k < n; k++) st.stack.remove(st.stack.size() - 1);
                    String target;
                    switch (x.op) {
                        case invokestatic: target = "Target.static " + ids.cls(x.cls) + " " + ids.method(x.callee); break;
                        case invokespecial: target = "Target.special " + ids.method(x.callee); break;
                        case invokevirtual: target = "Target.virtual " + ids.method(x.callee); break;
                        default: target = "Target.interface " + ids.cls(x.cls) + " " + ids.method(x.callee); break;
                    }
                    String binder = x.ret == 'V' ? "_" : fresh("r");
                    String hv = fresh("h");
                    String ev = fresh("e");
                    String hx = fresh("h");
                    String heapAtCall = st.heap;
                    int slack = st.slack();
                    Node kx = dispatch(st, ev, hx);
                    st.pc++;
                    if (x.ret != 'V') st.push(typeOf(x.ret), binder);
                    st.heap = hv;
                    Node k = exec(st);
                    return new CallN(target, args, heapAtCall, x.ret, slack, binder, hv, k, ev, hx, kx);
                }
                case new_: {
                    int c = ids.cls(x.cls);
                    String hv = fresh("h");
                    String h0 = st.heap;
                    int slack = st.slack();
                    String ev = fresh("e");
                    String hx = fresh("h");
                    Node kx = dispatch(st, ev, hx);
                    st.push(T.R, "(Ref.addr (Heap.size " + hv + "))");
                    st.setHeap("(Heap.alloc " + hv + " (HeapObj.obj " + c + " (Program.fieldsOf P " + c + ")))");
                    st.pc++;
                    return new Init(String.valueOf(c), h0, slack, hv, exec(st), ev, hx, kx);
                }
                case checkcast: {
                    SV r = st.peek(0);
                    if (r.t != T.R) throw new LiftFailure("checkcast of a non-reference at " + st.pc);
                    String ok = fresh("ok");
                    String h0 = st.heap;
                    Node cce = sys(st, "classCast", "(Heap.castMsgAt " + h0 + " P " + r.e + " " + leanTyTerm(x.ty) + ")");
                    st.pc++;
                    Node rest = exec(st);
                    return new Elim("Heap.withAssignable " + h0 + " P " + r.e + " " + leanTyTerm(x.ty) + " true",
                        List.of(BAD, new Arm(ok, new Cond(ok, rest, cce))));
                }
                case instanceof_: {
                    SV r = st.pop(T.R);
                    String ok = fresh("ok");
                    String h0 = st.heap;
                    st.push(T.I, "(bif " + ok + " then 1#32 else 0#32)");
                    st.pc++;
                    Node rest = exec(st);
                    return new Elim("Heap.withAssignable " + h0 + " P " + r.e + " " + leanTyTerm(x.ty) + " false",
                        List.of(BAD, new Arm(ok, rest)));
                }
                case athrow: {
                    SV r = st.pop(T.R);
                    String a = fresh("a");
                    return new Elim("Heap.withObj " + st.heap + " " + r.e,
                        List.of(new Arm(null, npe(st)), BAD, new Arm(a + " _ _", dispatch(st, a, st.heap))));
                }
                case monitorenter: {
                    SV r = st.pop(T.R);
                    Node exn = npe(st);
                    String a = fresh("a");
                    st.setHeap("(Heap.lock " + st.heap + " " + a + ")");
                    st.pc++;
                    return new Elim("Ref.withAddr " + r.e, List.of(new Arm(null, exn), new Arm(a, exec(st))));
                }
                case monitorexit: {
                    SV r = st.pop(T.R);
                    Node exn = npe(st);
                    Node imse = sys(st, "illegalMonitorState", "SysMsg.none");
                    String a = fresh("a");
                    String before = st.heap;
                    st.setHeap("(Heap.unlock " + before + " " + a + ")");
                    st.pc++;
                    return new Elim("Ref.withAddr " + r.e, List.of(new Arm(null, exn),
                        new Arm(a, new Cond("decide (Heap.lockCount " + before + " " + a + " = 0)", imse, exec(st)))));
                }
                case newarray: case newarray_long: case newarray_double: case anewarray: {
                    SV n = st.pop(T.I);
                    String obj;
                    if (x.op == Op.newarray) {
                        obj = "(HeapObj.iarr ElemKind." + x.s + " (Array.replicate (BitVec.toNat " + n.e + ") 0#32))";
                    } else if (x.op == Op.anewarray) {
                        obj = "(HeapObj.rarr " + leanTyTerm(x.ty) + " (Array.replicate (BitVec.toNat " + n.e + ") Ref.null))";
                    } else {
                        obj = "(HeapObj.larr " + (x.op == Op.newarray_double) + " (Array.replicate (BitVec.toNat " + n.e
                            + ") 0#64))";
                    }
                    Node exn = sys(st, "negativeArraySize", "(nasMsg " + n.e + ")");
                    st.push(T.R, "(Ref.addr (Heap.size " + st.heap + "))");
                    st.setHeap("(Heap.alloc " + st.heap + " " + obj + ")");
                    st.pc++;
                    return new Cond("BitVec.slt " + n.e + " 0#32", exn, exec(st));
                }
                case multianewarray: {
                    if (st.stack.size() < x.n) throw new LiftFailure("operand stack underflow at " + st.pc);
                    List<SV> counts = new ArrayList<>(st.stack.subList(st.stack.size() - x.n, st.stack.size()));
                    for (SV c : counts) if (c.t != T.I) throw new LiftFailure("non-int array dimension at " + st.pc);
                    for (int k = 0; k < x.n; k++) st.stack.remove(st.stack.size() - 1);
                    List<Node> exns = new ArrayList<>();
                    for (SV c : counts) exns.add(sys(st, "negativeArraySize", "(nasMsg " + c.e + ")"));
                    StringBuilder list = new StringBuilder("[");
                    for (int k = 0; k < counts.size(); k++) {
                        list.append(k == 0 ? "" : ", ").append("BitVec.toNat ").append(counts.get(k).e);
                    }
                    String am = "(Heap.allocMulti " + leanTyTerm(x.ty) + " " + list + "] " + st.heap + ")";
                    st.push(T.R, am + ".1");
                    st.setHeap(am + ".2");
                    st.pc++;
                    Node acc = exec(st);
                    for (int k = counts.size() - 1; k >= 0; k--) {
                        acc = new Cond("BitVec.slt " + counts.get(k).e + " 0#32", exns.get(k), acc);
                    }
                    return acc;
                }
                case arraylength: {
                    SV r = st.pop(T.R);
                    String nb = fresh("n");
                    Node onNull = npe(st);
                    String h0 = st.heap;
                    st.push(T.I, "(BitVec.ofNat 32 " + nb + ")");
                    st.pc++;
                    return new Elim("Heap.withArrLen " + h0 + " " + r.e, List.of(new Arm(null, onNull), BAD, new Arm(nb, exec(st))));
                }
                case iaload: case baload: case caload: case saload: case faload: {
                    SV i = st.pop(T.I);
                    SV r = st.pop(T.R);
                    String d = fresh("d");
                    Node onNull = npe(st);
                    Node oob = sys(st, "arrayIndex", "(aioobeMsg " + i.e + " (Array.size " + d + "))");
                    String h0 = st.heap;
                    st.push(x.op == Op.faload ? T.F : T.I, "(Array.getD " + d + " (BitVec.toNat " + i.e + ") 0#32)");
                    st.pc++;
                    Node rest = exec(st);
                    return new Elim("Heap.withIArr " + h0 + " " + r.e + " " + kindPred(x.op),
                        List.of(new Arm(null, onNull), BAD,
                            new Arm("_ _ " + d, new Cond("inBounds " + i.e + " (Array.size " + d + ")", rest, oob))));
                }
                case laload: case daload: {
                    SV i = st.pop(T.I);
                    SV r = st.pop(T.R);
                    String d = fresh("d");
                    Node onNull = npe(st);
                    Node oob = sys(st, "arrayIndex", "(aioobeMsg " + i.e + " (Array.size " + d + "))");
                    String h0 = st.heap;
                    st.push(x.op == Op.daload ? T.D : T.J, "(Array.getD " + d + " (BitVec.toNat " + i.e + ") 0#64)");
                    st.pc++;
                    Node rest = exec(st);
                    return new Elim("Heap.withLArr " + h0 + " " + r.e + " " + (x.op == Op.daload),
                        List.of(new Arm(null, onNull), BAD,
                            new Arm("_ " + d, new Cond("inBounds " + i.e + " (Array.size " + d + ")", rest, oob))));
                }
                case aaload: {
                    SV i = st.pop(T.I);
                    SV r = st.pop(T.R);
                    String d = fresh("d");
                    Node onNull = npe(st);
                    Node oob = sys(st, "arrayIndex", "(aioobeMsg " + i.e + " (Array.size " + d + "))");
                    String h0 = st.heap;
                    st.push(T.R, "(Array.getD " + d + " (BitVec.toNat " + i.e + ") Ref.null)");
                    st.pc++;
                    Node rest = exec(st);
                    return new Elim("Heap.withRArr " + h0 + " " + r.e,
                        List.of(new Arm(null, onNull), BAD,
                            new Arm("_ _ " + d, new Cond("inBounds " + i.e + " (Array.size " + d + ")", rest, oob))));
                }
                case iastore: case bastore: case castore: case sastore: case fastore: {
                    SV v = st.pop(x.op == Op.fastore ? T.F : T.I);
                    SV i = st.pop(T.I);
                    SV r = st.pop(T.R);
                    String a = fresh("a");
                    String k = fresh("k");
                    String d = fresh("d");
                    Node onNull = npe(st);
                    Node oob = sys(st, "arrayIndex", "(aioobeMsg " + i.e + " (Array.size " + d + "))");
                    String h0 = st.heap;
                    st.setHeap("(Heap.put " + h0 + " " + a + " (HeapObj.iarr " + k + " (Array.setIfInBounds " + d
                        + " (BitVec.toNat " + i.e + ") " + (x.op == Op.fastore ? v.e : "(storeNorm " + k + " " + v.e + ")") + ")))");
                    st.pc++;
                    Node rest = exec(st);
                    return new Elim("Heap.withIArr " + h0 + " " + r.e + " " + kindPred(x.op),
                        List.of(new Arm(null, onNull), BAD,
                            new Arm(a + " " + k + " " + d, new Cond("inBounds " + i.e + " (Array.size " + d + ")", rest, oob))));
                }
                case lastore: case dastore: {
                    boolean dbl = x.op == Op.dastore;
                    SV v = st.pop(dbl ? T.D : T.J);
                    SV i = st.pop(T.I);
                    SV r = st.pop(T.R);
                    String a = fresh("a");
                    String d = fresh("d");
                    Node onNull = npe(st);
                    Node oob = sys(st, "arrayIndex", "(aioobeMsg " + i.e + " (Array.size " + d + "))");
                    String h0 = st.heap;
                    st.setHeap("(Heap.put " + h0 + " " + a + " (HeapObj.larr " + dbl + " (Array.setIfInBounds " + d
                        + " (BitVec.toNat " + i.e + ") " + v.e + ")))");
                    st.pc++;
                    Node rest = exec(st);
                    return new Elim("Heap.withLArr " + h0 + " " + r.e + " " + dbl,
                        List.of(new Arm(null, onNull), BAD,
                            new Arm(a + " " + d, new Cond("inBounds " + i.e + " (Array.size " + d + ")", rest, oob))));
                }
                case aastore: {
                    SV v = st.pop(T.R);
                    SV i = st.pop(T.I);
                    SV r = st.pop(T.R);
                    String a = fresh("a");
                    String el = fresh("t");
                    String d = fresh("d");
                    String ok = fresh("ok");
                    Node onNull = npe(st);
                    Node oob = sys(st, "arrayIndex", "(aioobeMsg " + i.e + " (Array.size " + d + "))");
                    String h0 = st.heap;
                    Node ase = sys(st, "arrayStore", "(Heap.storeMsgAt " + h0 + " P " + v.e + ")");
                    st.setHeap("(Heap.put " + h0 + " " + a + " (HeapObj.rarr " + el + " (Array.setIfInBounds " + d
                        + " (BitVec.toNat " + i.e + ") " + v.e + ")))");
                    st.pc++;
                    Node rest = exec(st);
                    Node check = new Elim("Heap.withAssignable " + h0 + " P " + v.e + " " + el + " true",
                        List.of(BAD, new Arm(ok, new Cond(ok, rest, ase))));
                    return new Elim("Heap.withRArr " + h0 + " " + r.e,
                        List.of(new Arm(null, onNull), BAD,
                            new Arm(a + " " + el + " " + d, new Cond("inBounds " + i.e + " (Array.size " + d + ")", check, oob))));
                }
                case unsupported: return new Halt("(Outcome.unsupported " + Ir.leanString(x.s) + ")");
                default: throw new LiftFailure("no lifting rule for " + x.op);
            }
            st.pc++;
        }
    }

    /** A descriptor as an explicit Lean term of type {@code Ty}. */
    private String leanTyTerm(String desc) {
        char c = desc.charAt(0);
        if (c == '[') return "(Ty.arr " + leanTyTerm(desc.substring(1)) + ")";
        if (c == 'L') return "(Ty.cls " + ids.cls(desc.substring(1, desc.length() - 1)) + ")";
        if (c == 'J') return "Ty.long";
        if (c == 'D') return "Ty.double";
        return "(Ty.prim ElemKind." + Ir.elemKind(c) + ")";
    }

    private static String retTy(char k) {
        return Ir.leanRet(k).replace(".", "RetTy.");
    }

    /** Mirror of {@code FTy.store}: the value a field of kind letter {@code k} holds after storing {@code v}. */
    private static String stored(String k, SV v) {
        switch (k.charAt(0)) {
            case 'Z': return "(Value.int " + narrow("bool", v.e) + ")";
            case 'B': return "(Value.int " + narrow("byte", v.e) + ")";
            case 'C': return "(Value.int " + narrow("char", v.e) + ")";
            case 'S': return "(Value.int " + narrow("short", v.e) + ")";
            default: return v.asValue();
        }
    }

    /** Mirror of {@code storeNorm} for a known kind. */
    private static String narrow(String kind, String e) {
        switch (kind) {
            case "bool": return "(" + e + " &&& 1#32)";
            case "byte": return "(BitVec.signExtend 32 (BitVec.setWidth 8 " + e + "))";
            case "char": return "(BitVec.setWidth 32 (BitVec.setWidth 16 " + e + "))";
            case "short": return "(BitVec.signExtend 32 (BitVec.setWidth 16 " + e + "))";
            default: return e;
        }
    }

    private static String kindPred(Op op) {
        switch (op) {
            case iaload: case iastore: return "isIntKind";
            case baload: case bastore: return "isByteKind";
            case caload: case castore: return "isCharKind";
            case faload: case fastore: return "isFloatKind";
            default: return "isShortKind";
        }
    }

    private SV local(Sym st, int n, T want) throws LiftFailure {
        SV v = st.locals[n];
        if (v.t != want) throw new LiftFailure("local " + n + " has type " + v.t + ", expected " + want + " at " + st.pc);
        return v;
    }

    private void bin(Sym st, T ta, T tb, T tr, String fmt) throws LiftFailure {
        SV b = st.pop(tb);
        SV a = st.pop(ta);
        st.push(tr, String.format(fmt, a.e, b.e));
    }

    private void un(Sym st, T ta, T tr, String fmt) throws LiftFailure {
        SV a = st.pop(ta);
        st.push(tr, String.format(fmt, a.e));
    }

    /** Mirror of {@code Cond.eval}. */
    private static String cond(String c, String a, String b) {
        switch (c) {
            case "eq": return "decide (" + a + " = " + b + ")";
            case "ne": return "!decide (" + a + " = " + b + ")";
            case "lt": return "BitVec.slt " + a + " " + b;
            case "ge": return "BitVec.sle " + b + " " + a;
            case "gt": return "BitVec.slt " + b + " " + a;
            default: return "BitVec.sle " + a + " " + b;
        }
    }

    private Node branch(Sym st, String c, int target) {
        return new Cond(c, st.jump(target), st.jump(st.pc + 1));
    }

    // ---- dataflow over block entry types --------------------------------------------

    private static T join(T a, T b) {
        return a == b ? a : T.V;
    }

    private boolean flow(int target, SV[] locals, List<SV> stack) throws LiftFailure {
        BlockIn bi = in.get(target);
        if (bi == null) {
            bi = new BlockIn();
            bi.locals = new T[locals.length];
            for (int i = 0; i < locals.length; i++) bi.locals[i] = locals[i].t;
            bi.stack = new ArrayList<>();
            for (SV v : stack) bi.stack.add(v.t);
            in.put(target, bi);
            return true;
        }
        if (bi.stack.size() != stack.size()) throw new LiftFailure("operand stack height mismatch at " + target);
        boolean changed = false;
        for (int i = 0; i < locals.length; i++) {
            T j = join(bi.locals[i], locals[i].t);
            if (j != bi.locals[i]) {
                bi.locals[i] = j;
                changed = true;
            }
        }
        for (int i = 0; i < stack.size(); i++) {
            T j = join(bi.stack.get(i), stack.get(i).t);
            if (j != bi.stack.get(i)) {
                bi.stack.set(i, j);
                changed = true;
            }
        }
        return changed;
    }

    private void leaves(Node n, List<Jump> out) {
        switch (n) {
            case Halt h -> { }
            case Jump j -> out.add(j);
            case CallN c -> {
                leaves(c.k(), out);
                leaves(c.kx(), out);
            }
            case Init i -> {
                leaves(i.body(), out);
                leaves(i.kx(), out);
            }
            case Sys s -> leaves(s.kx(), out);
            case Cond c -> {
                leaves(c.t(), out);
                leaves(c.e(), out);
            }
            case Elim e -> {
                for (Arm a : e.arms()) leaves(a.body(), out);
            }
        }
    }

    private List<Param> paramsOf(int pc) {
        BlockIn bi = in.get(pc);
        List<Param> ps = new ArrayList<>();
        Set<String> used = new HashSet<>();
        for (int i = 0; i < bi.locals.length; i++) {
            if (bi.locals[i] == T.TOP) continue;
            ps.add(new Param(uniq(localName(i, pc), used), bi.locals[i], true, i));
        }
        for (int i = 0; i < bi.stack.size(); i++) {
            ps.add(new Param(uniq("s" + i, used), bi.stack.get(i), false, i));
        }
        return ps;
    }

    private static final Set<String> RESERVED = Set.of(
        "h", "n", "P", "o", "s", "fun", "end", "at", "from", "in", "do", "then", "else", "if", "open", "match",
        "with", "def", "theorem", "instance", "structure", "class", "where", "show", "have", "let", "import",
        "namespace", "section", "variable", "universe", "mutual", "private", "protected", "partial", "unsafe",
        "macro", "syntax", "notation", "prefix", "infix", "infixl", "infixr", "postfix", "deriving", "extends",
        "Type", "Prop", "Sort", "by", "calc", "for", "return", "try", "catch", "finally", "unless", "this",
        "true", "false", "inductive", "abbrev", "example", "axiom", "opaque", "export", "local", "set_option",
        "attribute", "nomatch", "nofun", "using", "termination_by", "decreasing_by", "omit", "include", "fix",
        "code", "method", "id", "step", "conc", "len", "sim", "St", "Heap", "Value", "Ref", "I32", "I64", "F32", "F64",
        "bif", "suffices", "obtain", "exists", "forall", "rec", "mut", "break", "continue", "elab", "public",
        "meta", "module", "noncomputable", "scoped", "register", "initialize", "builtin_initialize", "run_cmd",
        "print", "check", "eval", "reduce", "exit", "stop", "init_quot", "run_elab", "run_meta",
        "inBounds", "storeNorm", "lcmpVal", "isIntKind", "isByteKind", "isCharKind", "isShortKind", "isFloatKind",
        "decide", "some", "none", "correct", "not", "and", "or", "xor", "Program", "Target", "Ty", "RetTy",
        "Outcome", "AStep", "HeapObj", "SysExn", "SysMsg", "nasMsg", "aioobeMsg", "divZeroMsg", "handlers", "hnd",
        // every other name defined directly in the namespace JVM (generated text refers to them unqualified)
        "arrLoad", "arrStore", "badObj", "boolVal", "branch", "callStep", "catchAt", "clinitDone", "copyInRange",
        "copyWithin", "covering", "dbin", "dispatch", "dun", "entryFrame", "execStep", "fbin", "getLocal", "ibin",
        "initAll", "initStep", "intsOf", "invokeStep", "isLinkageOnly", "iun", "lbin", "lshift", "lun", "mkLocals",
        "nativeBody", "nativeCall", "negOr", "newArrayOf", "pairUnits", "primNamed", "propertyOf", "resolve", "run", "selectFor",
        "setLocal", "splitArgs", "stackOp", "stepInstr", "strBytes", "strCoder", "switchStep", "sysStep", "tableGet",
        "thenCall", "thenOk", "thenThrew", "utf16", "env", "boot");

    private String localName(int slot, int pc) {
        for (Ir.LocalName ln : m.localNames) {
            if (ln.slot() == slot && ln.start() <= pc && pc < ln.end()) {
                String nm = ln.name();
                if (nm.matches("[A-Za-z][A-Za-z0-9_]*") && !RESERVED.contains(nm) && !nm.matches("[ls][0-9]+")) return nm;
                if (nm.matches("[A-Za-z][A-Za-z0-9_]*")) return nm + "_";
            }
        }
        return "l" + slot;
    }

    private static String uniq(String nm, Set<String> used) {
        String x = nm;
        int k = 1;
        while (!used.add(x)) x = nm + "_" + (++k);
        return x;
    }

    private Sym symAt(int pc) {
        BlockIn bi = in.get(pc);
        List<Param> ps = paramsOf(pc);
        Sym st = new Sym();
        st.pc = pc;
        st.end = blockEnd(pc);
        st.locals = new SV[bi.locals.length];
        for (int i = 0; i < st.locals.length; i++) st.locals[i] = TOPV;
        SV[] stk = new SV[bi.stack.size()];
        for (Param p : ps) {
            SV v = new SV(p.t(), p.name());
            if (p.isLocal()) st.locals[p.index()] = v;
            else stk[p.index()] = v;
        }
        for (SV v : stk) st.stack.add(v);
        return st;
    }

    /** Kinds of the method's arguments in order (the receiver first for an instance method). */
    private List<Character> argKinds() {
        List<Character> ks = new ArrayList<>();
        if (!m.isStatic) ks.add('A');
        for (ClassDesc p : MethodTypeDesc.ofDescriptor(m.desc).parameterList()) ks.add(Ir.kindOf(p.descriptorString()));
        return ks;
    }

    /** Run the dataflow to a fixpoint, then build the final trees. */
    public void analyse() throws LiftFailure {
        if (code.isEmpty()) throw new LiftFailure("no code");
        SV[] entry = new SV[m.maxLocals];
        for (int i = 0; i < entry.length; i++) entry[i] = TOPV;
        int slot = 0;
        for (char k : argKinds()) {
            if (slot >= entry.length) throw new LiftFailure("parameter slot beyond maxLocals");
            entry[slot] = new SV(typeOf(k), "_");
            slot += k == 'J' || k == 'D' ? 2 : 1;
        }
        flow(0, entry, List.of());
        Deque<Integer> work = new ArrayDeque<>();
        Set<Integer> queued = new TreeSet<>();
        work.add(0);
        queued.add(0);
        int guard = 0;
        while (!work.isEmpty()) {
            if (++guard > 200_000) throw new LiftFailure("dataflow did not converge");
            int pc = work.poll();
            queued.remove(pc);
            tmp = 0;
            Node tree = exec(symAt(pc));
            trees.put(pc, tree);
            List<Jump> js = new ArrayList<>();
            leaves(tree, js);
            for (Jump j : js) {
                if (j.pc() >= code.size()) throw new LiftFailure("control falls off the end of the code");
                if (flow(j.pc(), j.locals(), j.stack()) && queued.add(j.pc())) work.add(j.pc());
            }
        }
        for (int pc : in.keySet()) {
            params.put(pc, paramsOf(pc));
            if (params.get(pc).size() > 60) throw new LiftFailure("block with more than 60 live slots");
        }
        // final trees (parameter names of the final entry types)
        for (int pc : in.keySet()) {
            tmp = 0;
            trees.put(pc, exec(symAt(pc)));
        }
    }

    public int blockCount() {
        return in.size();
    }

    // ---- printing -------------------------------------------------------------------

    /** Arguments passed to block {@code j.pc}, converted to that block's parameter types. */
    private String jumpArgs(Jump j) throws LiftFailure {
        StringBuilder sb = new StringBuilder();
        for (Param p : params.get(j.pc())) {
            SV v = p.isLocal() ? j.locals()[p.index()] : j.stack().get(p.index());
            sb.append(' ');
            if (p.t() == T.V) sb.append(v.asValue());
            else if (p.t() == v.t()) sb.append(v.e());
            else throw new LiftFailure("internal: type mismatch passing to block " + j.pc());
        }
        return sb.toString();
    }

    private String ctor(Jump j) throws LiftFailure {
        String a = jumpArgs(j);
        return a.isEmpty() ? "St.b" + j.pc() : "(St.b" + j.pc() + a + ")";
    }

    private void print(Node n, StringBuilder sb, String ind) throws LiftFailure {
        switch (n) {
            case Halt h -> sb.append(ind).append("AStep.halt ").append(h.outcome());
            case Jump j -> sb.append(ind).append("AStep.jump ").append(ctor(j)).append(' ').append(j.heap());
            case CallN c -> {
                sb.append(ind).append("AStep.call (").append(c.target()).append(") [")
                    .append(String.join(", ", c.args())).append("] ").append(c.heap()).append(' ')
                    .append(retTy(c.ret())).append(' ').append(c.slack()).append("\n").append(ind).append("  (fun ")
                    .append(c.x()).append(' ').append(c.hv()).append(" =>\n");
                print(c.k(), sb, ind + "    ");
                sb.append(")\n").append(ind).append("  (fun ").append(c.ev()).append(' ').append(c.hx()).append(" =>\n");
                print(c.kx(), sb, ind + "    ");
                sb.append(")");
            }
            case Init i -> {
                sb.append(ind).append("AStep.init ").append(i.cls()).append(' ').append(i.heap()).append(' ')
                    .append(i.slack()).append("\n").append(ind).append("  (fun ").append(i.hv()).append(" =>\n");
                print(i.body(), sb, ind + "    ");
                sb.append(")\n").append(ind).append("  (fun ").append(i.ev()).append(' ').append(i.hx()).append(" =>\n");
                print(i.kx(), sb, ind + "    ");
                sb.append(")");
            }
            case Sys s -> {
                sb.append(ind).append("AStep.sys SysExn.").append(s.exn()).append(' ').append(s.msg()).append(' ')
                    .append(s.heap()).append(' ').append(s.slack()).append(" (fun ").append(s.ev()).append(' ')
                    .append(s.hx()).append(" =>\n");
                print(s.kx(), sb, ind + "  ");
                sb.append(")");
            }
            case Cond c -> {
                sb.append(ind).append("bif ").append(c.c()).append(" then\n");
                print(c.t(), sb, ind + "  ");
                sb.append("\n").append(ind).append("else\n");
                print(c.e(), sb, ind + "  ");
            }
            case Elim e -> {
                sb.append(ind).append(e.head());
                for (Arm a : e.arms()) {
                    sb.append("\n").append(ind).append("  (");
                    if (a.binders() != null) sb.append("fun ").append(a.binders()).append(" =>");
                    sb.append("\n");
                    print(a.body(), sb, ind + "    ");
                    sb.append(")");
                }
            }
        }
    }

    private static String binders(List<Param> ps) {
        StringBuilder sb = new StringBuilder();
        int i = 0;
        while (i < ps.size()) {
            int j = i;
            StringBuilder names = new StringBuilder();
            while (j < ps.size() && ps.get(j).t() == ps.get(i).t()) {
                names.append(ps.get(j).name()).append(' ');
                j++;
            }
            sb.append(" (").append(names).append(": ").append(leanType(ps.get(i).t())).append(")");
            i = j;
        }
        return sb.toString();
    }

    private static String names(List<Param> ps) {
        StringBuilder sb = new StringBuilder();
        for (Param p : ps) sb.append(' ').append(p.name());
        return sb.toString();
    }

    private String frame(int pc) {
        BlockIn bi = in.get(pc);
        List<Param> ps = params.get(pc);
        String[] loc = new String[bi.locals.length];
        for (int i = 0; i < loc.length; i++) loc[i] = "Value.top";
        String[] stk = new String[bi.stack.size()];
        for (Param p : ps) {
            String v = new SV(p.t(), p.name()).asValue();
            if (p.isLocal()) loc[p.index()] = v;
            else stk[p.index()] = v;
        }
        StringBuilder sb = new StringBuilder("{ pc := " + pc + ", locals := [");
        sb.append(String.join(", ", loc)).append("], stack := [");
        for (int i = stk.length - 1; i >= 0; i--) {
            sb.append(stk[i]);
            if (i > 0) sb.append(", ");
        }
        return sb.append("] }").toString();
    }

    /** The method's parameters as Lean binders, and the entry block state built from them. */
    record Entry(List<Param> params, List<String> argVals, Jump start) {}

    public Entry entry() {
        List<Param> mps = new ArrayList<>();
        Set<String> usedNames = new HashSet<>();
        SV[] entry = new SV[m.maxLocals];
        for (int i = 0; i < entry.length; i++) entry[i] = TOPV;
        int slot = 0;
        for (char k : argKinds()) {
            T t = typeOf(k);
            String nm = uniq(localName(slot, 0), usedNames);
            mps.add(new Param(nm, t, true, slot));
            entry[slot] = new SV(t, nm);
            slot += k == 'J' || k == 'D' ? 2 : 1;
        }
        List<String> argVals = new ArrayList<>();
        for (Param p : mps) argVals.add(new SV(p.t(), p.name()).asValue());
        return new Entry(mps, argVals, new Jump(0, entry, List.of(), "h"));
    }

    /** Lean binders of the method parameters, e.g. {@code " (a b : I32)"}, their names and values. */
    public String entryBinders() {
        return binders(entry().params());
    }

    public String entryNames() {
        return names(entry().params());
    }

    public String entryValues() {
        return String.join(", ", entry().argVals());
    }

    public String entryState() throws LiftFailure {
        return ctor(entry().start());
    }

    /** The Lean text for this method: block states, lifted steps, simulation proofs, final theorem. */
    public String emit() throws LiftFailure {
        StringBuilder sb = new StringBuilder();
        Set<Integer> used = new TreeSet<>();
        for (int pc : in.keySet()) for (int i = pc; i < blockEnd(pc); i++) used.add(i);
        for (int i : used) {
            sb.append("theorem code_").append(i).append(" : method.code[").append(i).append("]? = some (")
                .append(code.get(i).lean(ids)).append(") := rfl\n");
        }
        // handler lookups: what `covering` gives at each instruction that can throw
        List<String> hnds = new ArrayList<>();
        if (m.handlers.isEmpty()) {
            sb.append("theorem hnd : ∀ pc, covering method.handlers pc = [] := fun _ => rfl\n");
        } else {
            for (int i : used) {
                if (!code.get(i).mayThrow()) continue;
                StringBuilder l = new StringBuilder("[");
                boolean first = true;
                for (HandlerIr h : m.covering(i)) {
                    if (!first) l.append(", ");
                    first = false;
                    l.append("(").append(h.catchType() == null ? "none" : "some " + ids.cls(h.catchType())).append(", ")
                        .append(h.target()).append(")");
                }
                sb.append("theorem hnd_").append(i).append(" : covering method.handlers ").append(i).append(" = ")
                    .append(l).append("] := rfl\n");
            }
        }
        sb.append("\n/-- Block states: one constructor per basic block, carrying the live slots. -/\n");
        sb.append("inductive St where\n");
        for (int pc : in.keySet()) sb.append("  | b").append(pc).append(binders(params.get(pc))).append("\n");
        sb.append("\n/-- The concrete JVM frame a block state stands for. -/\ndef conc : St → Frame\n");
        for (int pc : in.keySet()) {
            sb.append("  | .b").append(pc).append(names(params.get(pc))).append(" => ").append(frame(pc)).append("\n");
        }
        sb.append("\n");
        for (int pc : in.keySet()) {
            List<Param> ps = params.get(pc);
            sb.append("def step_b").append(pc).append(" (P : Program)").append(binders(ps)).append(" (h : Heap) : AStep St :=\n");
            print(trees.get(pc), sb, "  ");
            sb.append("\n\n");
        }
        sb.append("/-- The lifted method: what each block does. -/\ndef step (P : Program) : St → Heap → AStep St\n");
        for (int pc : in.keySet()) {
            String ns = names(params.get(pc));
            sb.append("  | .b").append(pc).append(ns).append(", h => step_b").append(pc).append(" P").append(ns).append(" h\n");
        }
        sb.append("\ndef len : St → Nat\n");
        for (int pc : in.keySet()) {
            sb.append("  | .b").append(pc);
            for (int k = 0; k < params.get(pc).size(); k++) sb.append(" _");
            sb.append(" => ").append(blockEnd(pc) - pc).append("\n");
        }
        sb.append("\n");
        for (int pc : in.keySet()) {
            List<Param> ps = params.get(pc);
            int len = blockEnd(pc) - pc;
            sb.append("theorem sim_b").append(pc).append(" (P : Program)").append(binders(ps))
                .append(" (h : Heap) (n : Nat) :\n    run P (n + ").append(len).append(") (.exec method ")
                .append(frame(pc)).append(" h) =\n      (step_b").append(pc).append(" P").append(names(ps))
                .append(" h).run P n method conc := by\n  jvm_sim [conc, step_b").append(pc);
            for (int i = pc; i < blockEnd(pc); i++) {
                sb.append(", code_").append(i);
                if (!m.handlers.isEmpty() && code.get(i).mayThrow()) sb.append(", hnd_").append(i);
            }
            if (m.handlers.isEmpty()) sb.append(", hnd");
            sb.append("]\n\n");
        }
        sb.append("theorem sim (P : Program) : BlockSim P method conc (step P) len := by\n  intro s h n\n  cases s with\n");
        for (int pc : in.keySet()) {
            String ns = names(params.get(pc));
            sb.append("  | b").append(pc).append(ns).append(" => exact sim_b").append(pc).append(" P").append(ns)
                .append(" h n\n");
        }
        sb.append("\ntheorem len_pos : ∀ s, 0 < len s := by\n  intro s; cases s <;> exact Nat.succ_pos _\n\n");

        Entry en = entry();
        sb.append("/-- **Equivalence.** Running the method's bytecode on these arguments terminates with outcome `o`\n")
            .append("    exactly when the lifted transition system, started in its entry block, does. -/\n");
        sb.append("theorem correct (P : Program)").append(binders(en.params()))
            .append(" (h : Heap) (o : Outcome) :\n    Terminates P method (entryFrame method [")
            .append(String.join(", ", en.argVals())).append("]) h o ↔ AReaches P (step P) ").append(ctor(en.start()))
            .append(" h o :=\n").append("  lift_entry len_pos (sim P) rfl h o\n");
        return sb.toString();
    }
}
