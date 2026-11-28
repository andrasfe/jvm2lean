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

import jvm2lean.Ir.Ins;
import jvm2lean.Ir.MethodIr;
import jvm2lean.Ir.Op;

/**
 * Lifts one method to a Lean transition system on typed block states, together with the
 * proof script that the bytecode simulates it block by block.
 *
 * <p>NOT trusted.  This class is a symbolic executor that prints what it believes
 * {@code JVM.stepInstr} does; Lean then re-executes the bytecode with the real semantics
 * and checks that the two agree ({@code jvm_sim}).  A bug here makes a proof fail, it
 * cannot make a wrong statement pass.
 */
public final class Lifter {

    public static final class LiftFailure extends Exception {
        private static final long serialVersionUID = 1L;

        public LiftFailure(String msg) {
            super(msg);
        }
    }

    /** Abstract type of a slot: int, long, float, double, reference, string constant, unusable, or unknown. */
    enum T { I, J, F, D, R, S, TOP, V }

    /** A symbolic value: a Lean term {@code e} of the Lean type that {@code t} stands for. */
    record SV(T t, String e) {
        String asValue() {
            switch (t) {
                case I: return "(Value.int " + e + ")";
                case J: return "(Value.long " + e + ")";
                case F: return "(Value.float " + e + ")";
                case D: return "(Value.double " + e + ")";
                case R: return "(Value.ref " + e + ")";
                case S: return "(Value.str " + e + ")";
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
            case S: return "String";
            default: return "Value";
        }
    }

    // ---- lifted code as a tree ------------------------------------------------------

    sealed interface Node permits Halt, Jump, CallN, Cond, Elim {}

    record Halt(String outcome) implements Node {}

    record Jump(int pc, SV[] locals, List<SV> stack, String heap) implements Node {}

    record CallN(String callee, List<String> args, List<SV> argSVs, String heap, char ret, String binder,
        Jump cont) implements Node {}

    record Cond(String c, Node t, Node e) implements Node {}

    /** A heap eliminator: {@code head (const_1) ... (const_k) (fun binders => body)}. */
    record Elim(String kind, String head, List<Node> consts, String binders, Node body) implements Node {}

    /** Entry state of a basic block. */
    static final class BlockIn {
        T[] locals;
        List<T> stack;
    }

    record Param(String name, T t, boolean isLocal, int index) {}

    // ---- per-method state -----------------------------------------------------------

    private final MethodIr m;
    private final Analysis an;
    private final List<Ins> code;
    private final boolean[] leader;
    private final Map<Integer, BlockIn> in = new TreeMap<>();
    private final Map<Integer, Node> trees = new TreeMap<>();
    private final Map<Integer, List<Param>> params = new TreeMap<>();
    private int tmp;

    public Lifter(MethodIr m, Analysis an) {
        this.m = m;
        this.an = an;
        this.code = m.code;
        this.leader = new boolean[code.size() + 1];
        leader[0] = true;
        for (int i = 0; i < code.size(); i++) {
            Ins x = code.get(i);
            if (x.isBranch()) leader[x.target] = true;
            if (x.isSwitch()) {
                leader[x.target] = true;
                for (int t : x.targets) leader[t] = true;
            }
            if (x.isBranch() || x.isSwitch() || x.endsFlow() || x.op == Op.invokestatic) leader[i + 1] = true;
        }
    }

    private int blockEnd(int start) {
        int i = start;
        while (true) {
            Ins x = code.get(i);
            if (x.isBranch() || x.isSwitch() || x.endsFlow() || x.op == Op.invokestatic) return i + 1;
            if (leader[i + 1]) return i + 1;
            i++;
            if (i >= code.size()) throw new IllegalStateException("fell off the end of the code");
        }
    }

    // ---- symbolic state -------------------------------------------------------------

    private final class Sym {
        int pc;
        SV[] locals;
        ArrayList<SV> stack = new ArrayList<>();
        String heap = "h";
        // knowledge about the object allocated last in this block (the `throw new X(..)` idiom)
        String freshRef;
        String freshBase;
        String freshCls;
        String freshMsg;     // null while uninitialised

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
    }

    private String fresh(String base) {
        return base + (++tmp) + "'";
    }

    // ---- symbolic execution of one block --------------------------------------------

    private Node exec(Sym st, int start, int end) throws LiftFailure {
        while (true) {
            if (st.pc >= end) return st.jump(st.pc);
            Ins x = code.get(st.pc);
            switch (x.op) {
                case nop: break;
                case aconst_null: st.push(T.R, "Ref.null"); break;
                case iconst: st.push(T.I, Ir.lit32((int) x.imm)); break;
                case lconst: st.push(T.J, Ir.lit64(x.imm)); break;
                case fconst: st.push(T.F, Ir.bits32((int) x.imm)); break;
                case dconst: st.push(T.D, Ir.bits64(x.imm)); break;
                case ldc_str: st.push(T.S, Ir.leanString(x.s)); break;
                case iload: st.push(local(st, x.n, T.I)); break;
                case lload: st.push(local(st, x.n, T.J)); break;
                case fload: st.push(local(st, x.n, T.F)); break;
                case dload: st.push(local(st, x.n, T.D)); break;
                case aload: {
                    SV v = st.locals[x.n];
                    if (v.t != T.R && v.t != T.S) throw new LiftFailure("aload of a non-reference at " + st.pc);
                    st.push(v);
                    break;
                }
                case istore: st.locals[x.n] = st.pop(T.I); break;
                case lstore: st.locals[x.n] = st.pop(T.J); break;
                case fstore: st.locals[x.n] = st.pop(T.F); break;
                case dstore: st.locals[x.n] = st.pop(T.D); break;
                case astore: {
                    SV v = st.pop();
                    if (v.t != T.R && v.t != T.S) throw new LiftFailure("astore of a non-reference at " + st.pc);
                    st.locals[x.n] = v;
                    break;
                }
                case iinc: {
                    SV v = local(st, x.n, T.I);
                    st.locals[x.n] = new SV(T.I, "(" + v.e + " + " + Ir.lit32((int) x.imm) + ")");
                    break;
                }
                case pop: {
                    SV v = st.pop();
                    if (st.cat2(v)) throw new LiftFailure("pop of a long at " + st.pc);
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
                    if (st.cat2(v)) throw new LiftFailure("dup of a long at " + st.pc);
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
                    Node exn = new Halt("(JExn.arithmetic.outcome " + st.heap + ")");
                    st.push(t, "(" + f + " " + a.e + " " + b.e + ")");
                    st.pc++;
                    return new Cond("decide (" + b.e + " = " + zero + ")", exn, exec(st, start, end));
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
                    SV b = st.pop();
                    SV a = st.pop();
                    String e;
                    if (a.t == T.R && b.t == T.R) e = "decide (" + a.e + " = " + b.e + ")";
                    else if (a.t == T.S && b.t == T.S) e = "decide (" + a.e + " = " + b.e + ")";
                    else if ((a.t == T.R && b.t == T.S) || (a.t == T.S && b.t == T.R)) e = "false";
                    else throw new LiftFailure("if_acmp on non-references at " + st.pc);
                    return branch(st, x.flag ? e : not(e), x.target);
                }
                case ifnull: case ifnonnull: {
                    SV a = st.pop();
                    String e;
                    if (a.t == T.R) e = "decide (" + a.e + " = Ref.null)";
                    else if (a.t == T.S) e = "false";
                    else throw new LiftFailure("null test on a non-reference at " + st.pc);
                    return branch(st, x.op == Op.ifnull ? e : not(e), x.target);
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
                case areturn: {
                    SV v = st.pop();
                    if (v.t != T.R && v.t != T.S) throw new LiftFailure("areturn of a non-reference at " + st.pc);
                    return new Halt("(Outcome.returned (some " + v.asValue() + ") " + st.heap + ")");
                }
                case return_: return new Halt("(Outcome.returned none " + st.heap + ")");
                case invokestatic: {
                    if (st.stack.size() < x.n) throw new LiftFailure("operand stack underflow at call " + st.pc);
                    List<String> args = new ArrayList<>();
                    List<SV> popped = new ArrayList<>(st.stack.subList(st.stack.size() - x.n, st.stack.size()));
                    for (SV a : popped) {
                        if (a.t == T.TOP) throw new LiftFailure("unusable value passed as an argument at " + st.pc);
                        args.add(a.asValue());
                    }
                    for (int k = 0; k < x.n; k++) st.stack.remove(st.stack.size() - 1);
                    String binder = x.ret == 'V' ? "_" : fresh("r");
                    String heapAtCall = st.heap;
                    st.pc++;
                    st.freshRef = null;
                    if (x.ret == 'I') st.push(T.I, binder);
                    else if (x.ret == 'J') st.push(T.J, binder);
                    else if (x.ret == 'F') st.push(T.F, binder);
                    else if (x.ret == 'D') st.push(T.D, binder);
                    else if (x.ret == 'A') st.push(T.R, binder);
                    // after the call the heap is whatever the callee left: a fresh variable bound by AStep.run
                    Jump cont = new Jump(st.pc, st.locals.clone(), new ArrayList<>(st.stack), null);
                    return new CallN(x.callee, args, popped, heapAtCall, x.ret, binder, cont);
                }
                case newarray: case newarray_long: case newarray_double: {
                    SV n = st.pop(T.I);
                    String obj = x.op != Op.newarray
                        ? "(HeapObj.larr " + (x.op == Op.newarray_double) + " (Array.replicate (BitVec.toNat " + n.e + ") 0#64))"
                        : "(HeapObj.iarr ElemKind." + x.s + " (Array.replicate (BitVec.toNat " + n.e + ") 0#32))";
                    Node exn = new Halt("(JExn.negativeArraySize.outcome " + st.heap + ")");
                    st.push(T.R, "(Ref.addr (Array.size " + st.heap + "))");
                    st.heap = "(Heap.alloc " + st.heap + " " + obj + ")";
                    st.freshRef = null;
                    st.pc++;
                    return new Cond("BitVec.slt " + n.e + " 0#32", exn, exec(st, start, end));
                }
                case arraylength: {
                    SV r = st.pop(T.R);
                    String nb = fresh("n");
                    String hd = "Heap.withArrLen " + st.heap + " " + r.e;
                    List<Node> consts = List.of(new Halt("(JExn.nullPointer.outcome " + st.heap + ")"), new Halt("Outcome.stuck"));
                    st.push(T.I, "(BitVec.ofNat 32 " + nb + ")");
                    st.pc++;
                    return new Elim("withArrLen", hd, consts, nb, exec(st, start, end));
                }
                case iaload: case baload: case caload: case saload: case faload: {
                    SV i = st.pop(T.I);
                    SV r = st.pop(T.R);
                    String d = fresh("d");
                    String hd = "Heap.withIArr " + st.heap + " " + r.e + " " + kindPred(x.op);
                    List<Node> consts = List.of(new Halt("(JExn.nullPointer.outcome " + st.heap + ")"), new Halt("Outcome.stuck"));
                    Node oob = new Halt("(JExn.arrayIndex.outcome " + st.heap + ")");
                    st.push(x.op == Op.faload ? T.F : T.I, "(Array.getD " + d + " (BitVec.toNat " + i.e + ") 0#32)");
                    st.pc++;
                    Node rest = exec(st, start, end);
                    return new Elim("withIArr", hd, consts, "_ _ " + d,
                        new Cond("inBounds " + i.e + " (Array.size " + d + ")", rest, oob));
                }
                case laload: case daload: {
                    SV i = st.pop(T.I);
                    SV r = st.pop(T.R);
                    String d = fresh("d");
                    String hd = "Heap.withLArr " + st.heap + " " + r.e + " " + (x.op == Op.daload);
                    List<Node> consts = List.of(new Halt("(JExn.nullPointer.outcome " + st.heap + ")"), new Halt("Outcome.stuck"));
                    Node oob = new Halt("(JExn.arrayIndex.outcome " + st.heap + ")");
                    st.push(x.op == Op.daload ? T.D : T.J, "(Array.getD " + d + " (BitVec.toNat " + i.e + ") 0#64)");
                    st.pc++;
                    Node rest = exec(st, start, end);
                    return new Elim("withLArr", hd, consts, "_ " + d,
                        new Cond("inBounds " + i.e + " (Array.size " + d + ")", rest, oob));
                }
                case iastore: case bastore: case castore: case sastore: case fastore: {
                    SV v = st.pop(x.op == Op.fastore ? T.F : T.I);
                    SV i = st.pop(T.I);
                    SV r = st.pop(T.R);
                    String a = fresh("a");
                    String k = fresh("k");
                    String d = fresh("d");
                    String h0 = st.heap;
                    String hd = "Heap.withIArr " + h0 + " " + r.e + " " + kindPred(x.op);
                    List<Node> consts = List.of(new Halt("(JExn.nullPointer.outcome " + h0 + ")"), new Halt("Outcome.stuck"));
                    Node oob = new Halt("(JExn.arrayIndex.outcome " + h0 + ")");
                    st.heap = "(Heap.put " + h0 + " " + a + " (HeapObj.iarr " + k + " (Array.setIfInBounds " + d
                        + " (BitVec.toNat " + i.e + ") " + (x.op == Op.fastore ? v.e : "(storeNorm " + k + " " + v.e + ")") + ")))";
                    st.freshRef = null;
                    st.pc++;
                    Node rest = exec(st, start, end);
                    return new Elim("withIArr", hd, consts, a + " " + k + " " + d,
                        new Cond("inBounds " + i.e + " (Array.size " + d + ")", rest, oob));
                }
                case lastore: case dastore: {
                    boolean dbl = x.op == Op.dastore;
                    SV v = st.pop(dbl ? T.D : T.J);
                    SV i = st.pop(T.I);
                    SV r = st.pop(T.R);
                    String a = fresh("a");
                    String d = fresh("d");
                    String h0 = st.heap;
                    String hd = "Heap.withLArr " + h0 + " " + r.e + " " + dbl;
                    List<Node> consts = List.of(new Halt("(JExn.nullPointer.outcome " + h0 + ")"), new Halt("Outcome.stuck"));
                    Node oob = new Halt("(JExn.arrayIndex.outcome " + h0 + ")");
                    st.heap = "(Heap.put " + h0 + " " + a + " (HeapObj.larr " + dbl + " (Array.setIfInBounds " + d
                        + " (BitVec.toNat " + i.e + ") " + v.e + ")))";
                    st.freshRef = null;
                    st.pc++;
                    Node rest = exec(st, start, end);
                    return new Elim("withLArr", hd, consts, a + " " + d,
                        new Cond("inBounds " + i.e + " (Array.size " + d + ")", rest, oob));
                }
                case new_exn: {
                    String ref = "(Ref.addr (Array.size " + st.heap + "))";
                    st.freshBase = st.heap;
                    st.freshRef = ref;
                    st.freshCls = Ir.leanString(x.s);
                    st.freshMsg = null;
                    st.push(T.R, ref);
                    st.heap = "(Heap.alloc " + st.heap + " (HeapObj.uninit " + st.freshCls + "))";
                    break;
                }
                case init_exn: {
                    String msg = "Msg.none";
                    if (x.flag) {
                        SV mv = st.pop();
                        if (mv.t == T.S) msg = "(Msg.some " + mv.e + ")";
                        else if (mv.t == T.R && mv.e.equals("Ref.null")) msg = "Msg.none";
                        else throw new LiftFailure("exception message is not a string constant at " + st.pc);
                    }
                    SV r = st.pop(T.R);
                    if (st.freshRef != null && st.freshRef.equals(r.e) && st.freshMsg == null) {
                        // `new C` followed by its constructor in the same block: reduces by Heap.withUninit_alloc
                        st.freshMsg = msg;
                        st.heap = "(Heap.alloc " + st.freshBase + " (HeapObj.exn " + st.freshCls + " " + msg + "))";
                        break;
                    }
                    String a = fresh("a");
                    String c = fresh("c");
                    String h0 = st.heap;
                    st.heap = "(Heap.put " + h0 + " " + a + " (HeapObj.exn " + c + " " + msg + "))";
                    st.freshRef = null;
                    st.pc++;
                    return new Elim("withUninit", "Heap.withUninit " + h0 + " " + r.e, List.of(new Halt("Outcome.stuck")),
                        a + " " + c, exec(st, start, end));
                }
                case athrow: {
                    SV r = st.pop(T.R);
                    if (st.freshRef != null && st.freshRef.equals(r.e) && st.freshMsg != null) {
                        return new Halt("(Outcome.threw { cls := " + st.freshCls + ", msg := " + st.freshMsg + " } " + st.heap + ")");
                    }
                    String e = fresh("e");
                    return new Elim("withExn", "Heap.withExn " + st.heap + " " + r.e,
                        List.of(new Halt("(JExn.nullPointer.outcome " + st.heap + ")"), new Halt("Outcome.stuck")),
                        e, new Halt("(Outcome.threw " + e + " " + st.heap + ")"));
                }
                case unsupported: return new Halt("(Outcome.unsupported " + Ir.leanString(x.s) + ")");
                default: throw new LiftFailure("no lifting rule for " + x.op);
            }
            st.pc++;
        }
    }

    /** Slot type of a value of descriptor kind {@code k} (see {@link Transcriber#argKind}). */
    static T typeOf(char k) {
        switch (k) {
            case 'I': return T.I;
            case 'J': return T.J;
            case 'F': return T.F;
            case 'D': return T.D;
            default: return T.R;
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

    private static String not(String e) {
        if (e.equals("false")) return "true";
        if (e.equals("true")) return "false";
        return "!" + e;
    }

    private Node branch(Sym st, String c, int target) {
        Jump taken = st.jump(target);
        Jump fall = st.jump(st.pc + 1);
        if (c.equals("true")) return taken;
        if (c.equals("false")) return fall;
        return new Cond(c, taken, fall);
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
            case CallN c -> out.add(c.cont());
            case Cond c -> {
                leaves(c.t(), out);
                leaves(c.e(), out);
            }
            case Elim e -> {
                for (Node k : e.consts()) leaves(k, out);
                leaves(e.body(), out);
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
        "inBounds", "storeNorm", "lcmpVal", "isIntKind", "isByteKind", "isCharKind", "isShortKind",
        "decide", "some", "none", "correct", "not", "and", "or", "xor");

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

    /** Run the dataflow to a fixpoint, then build the final trees. */
    public void analyse() throws LiftFailure {
        if (code.isEmpty()) throw new LiftFailure("no code");
        MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(m.desc);
        SV[] entry = new SV[m.maxLocals];
        for (int i = 0; i < entry.length; i++) entry[i] = TOPV;
        int slot = 0;
        for (ClassDesc p : mt.parameterList()) {
            char k = Transcriber.argKind(p);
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
            Node tree = exec(symAt(pc), pc, blockEnd(pc));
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
            trees.put(pc, exec(symAt(pc), pc, blockEnd(pc)));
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
                sb.append(ind).append("AStep.call ").append(an.idOf(c.callee())).append(" [")
                    .append(String.join(", ", c.args())).append("] ").append(c.heap()).append(' ')
                    .append(Ir.leanRet(c.ret()).replace(".", "RetTy.")).append(" (fun ").append(c.binder())
                    .append(" => ").append(ctor(c.cont())).append(")");
            }
            case Cond c -> {
                sb.append(ind).append("bif ").append(c.c()).append(" then\n");
                print(c.t(), sb, ind + "  ");
                sb.append("\n").append(ind).append("else\n");
                print(c.e(), sb, ind + "  ");
            }
            case Elim e -> {
                sb.append(ind).append(e.head());
                for (Node k : e.consts()) {
                    sb.append("\n").append(ind).append("  (");
                    StringBuilder inner = new StringBuilder();
                    print(k, inner, "");
                    sb.append(inner).append(")");
                }
                sb.append("\n").append(ind).append("  (fun ").append(e.binders()).append(" =>\n");
                print(e.body(), sb, ind + "    ");
                sb.append(")");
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

    // ---- closed forms for loop-free methods -----------------------------------------

    private void calls(Node n, List<CallN> out) {
        switch (n) {
            case Halt h -> { }
            case Jump j -> { }
            case CallN c -> out.add(c);
            case Cond c -> {
                calls(c.t(), out);
                calls(c.e(), out);
            }
            case Elim e -> {
                for (Node k : e.consts()) calls(k, out);
                calls(e.body(), out);
            }
        }
    }

    /** Keys of the methods called from reachable blocks, in a fixed order. */
    public List<String> callees() {
        java.util.LinkedHashSet<String> s = new java.util.LinkedHashSet<>();
        for (Node t : trees.values()) {
            List<CallN> cs = new ArrayList<>();
            calls(t, cs);
            for (CallN c : cs) s.add(c.callee());
        }
        return new ArrayList<>(s);
    }

    /** Blocks in an order where every block comes after all its successors, or null if there is a cycle. */
    private List<Integer> postorder() {
        List<Integer> order = new ArrayList<>();
        Map<Integer, Integer> state = new TreeMap<>();
        if (!dfs(0, state, order)) return null;
        return order;
    }

    private boolean dfs(int pc, Map<Integer, Integer> state, List<Integer> order) {
        Integer st = state.get(pc);
        if (st != null) return st == 2;
        state.put(pc, 1);
        List<Jump> js = new ArrayList<>();
        leaves(trees.get(pc), js);
        for (Jump j : js) if (!dfs(j.pc(), state, order)) return false;
        state.put(pc, 2);
        order.add(pc);
        return true;
    }

    /** Why this method has no closed form of its own (ignoring its callees), or null. */
    public String closedObstacle() {
        if (postorder() == null) return "has a loop";
        for (Node t : trees.values()) {
            List<CallN> cs = new ArrayList<>();
            calls(t, cs);
            for (CallN c : cs) {
                for (SV a : c.argSVs()) {
                    if (a.t() == T.S || a.t() == T.V || a.t() == T.TOP) return "passes a string or untyped value to a call";
                }
            }
        }
        return null;
    }

    private void printFn(Node n, StringBuilder sb, String ind, java.util.function.Function<String, String> leanName)
        throws LiftFailure {
        switch (n) {
            case Halt h -> sb.append(ind).append(h.outcome());
            case Jump j -> sb.append(ind).append("fn_b").append(j.pc()).append(jumpArgs(j)).append(' ').append(j.heap());
            case CallN c -> {
                String hv = "h" + c.binder().replace("_", "v");
                sb.append(ind).append("Outcome.andThen (").append(leanName.apply(c.callee())).append(".fn");
                for (SV a : c.argSVs()) sb.append(' ').append(a.e());
                sb.append(' ').append(c.heap()).append(") ").append(Ir.leanRet(c.ret()).replace(".", "RetTy."))
                    .append(" (fun ").append(c.binder()).append(' ').append(hv).append(" => fn_b").append(c.cont().pc())
                    .append(jumpArgs(c.cont())).append(' ').append(hv).append(")");
            }
            case Cond c -> {
                sb.append(ind).append("bif ").append(c.c()).append(" then\n");
                printFn(c.t(), sb, ind + "  ", leanName);
                sb.append("\n").append(ind).append("else\n");
                printFn(c.e(), sb, ind + "  ", leanName);
            }
            case Elim e -> {
                sb.append(ind).append(e.head());
                for (Node k : e.consts()) {
                    sb.append("\n").append(ind).append("  (");
                    StringBuilder inner = new StringBuilder();
                    printFn(k, inner, "", leanName);
                    sb.append(inner).append(")");
                }
                sb.append("\n").append(ind).append("  (fun ").append(e.binders()).append(" =>\n");
                printFn(e.body(), sb, ind + "    ", leanName);
                sb.append(")");
            }
        }
    }

    /** A proof term of {@code AStep.Reaches P step <lifted tree> <closed-form tree>} with the same shape. */
    private void printProof(Node n, StringBuilder sb, List<String> callees,
        java.util.function.Function<String, String> leanName) throws LiftFailure {
        switch (n) {
            case Halt h -> sb.append(".halt");
            case Jump j -> sb.append(".jump (fn_b").append(j.pc()).append("_ok P hd").append(jumpArgs(j)).append(' ')
                .append(j.heap()).append(")");
            case CallN c -> {
                String hv = "h" + c.binder().replace("_", "v");
                StringBuilder dep = new StringBuilder("hd.2");
                for (int i = 0; i < callees.indexOf(c.callee()); i++) dep.append(".2");
                dep.append(".1");
                sb.append(".call (").append(leanName.apply(c.callee())).append(".fn_ok P ").append(dep);
                for (SV a : c.argSVs()) sb.append(' ').append(a.e());
                sb.append(' ').append(c.heap()).append(") (fun ").append(c.binder()).append(' ').append(hv)
                    .append(" => fn_b").append(c.cont().pc()).append("_ok P hd").append(jumpArgs(c.cont())).append(' ')
                    .append(hv).append(")");
            }
            case Cond c -> {
                sb.append(".cond (");
                printProof(c.t(), sb, callees, leanName);
                sb.append(") (");
                printProof(c.e(), sb, callees, leanName);
                sb.append(")");
            }
            case Elim e -> {
                sb.append(".").append(e.kind());
                for (Node k : e.consts()) {
                    sb.append(" (");
                    printProof(k, sb, callees, leanName);
                    sb.append(")");
                }
                sb.append(" (fun ").append(e.binders()).append(" => ");
                printProof(e.body(), sb, callees, leanName);
                sb.append(")");
            }
        }
    }

    /**
     * Closed form: one total function per block (successors first), the function of the method,
     * and the proof that calling the method yields exactly that outcome.
     *
     * @param leanName maps a method key to its Lean namespace, e.g. {@code Gen.Foo.bar}
     */
    public String emitClosed(java.util.function.Function<String, String> leanName) throws LiftFailure {
        List<Integer> order = postorder();
        if (order == null) throw new LiftFailure("has a loop");
        List<String> cs = callees();
        StringBuilder sb = new StringBuilder();
        sb.append("/-- The methods this one calls are where its bytecode expects them. -/\n");
        sb.append("def Deps (P : Program) : Prop :=\n  P id = some method");
        for (String c : cs) sb.append(" ∧ ").append(leanName.apply(c)).append(".Deps P");
        sb.append(" ∧ True\n\n");
        for (int pc : order) {
            List<Param> ps = params.get(pc);
            sb.append("@[jvm_fn] def fn_b").append(pc).append(binders(ps)).append(" (h : Heap) : Outcome :=\n");
            printFn(trees.get(pc), sb, "  ", leanName);
            sb.append("\n\ntheorem fn_b").append(pc).append("_ok (P : Program) (hd : Deps P)").append(binders(ps))
                .append(" (h : Heap) :\n    AReaches P step ").append(ctorOf(pc)).append(" h (fn_b").append(pc)
                .append(names(ps)).append(" h) := by\n  apply AReaches.of_step\n  show AStep.Reaches P step (step_b")
                .append(pc).append(names(ps)).append(" h) (fn_b").append(pc).append(names(ps))
                .append(" h)\n  unfold step_b").append(pc).append(" fn_b").append(pc).append("\n  exact ");
            printProof(trees.get(pc), sb, cs, leanName);
            sb.append("\n\n");
        }
        Entry en = entry();
        sb.append("/-- The method as a total function of its arguments and the heap. -/\n");
        sb.append("@[jvm_fn] def fn").append(binders(en.params())).append(" (h : Heap) : Outcome :=\n  fn_b0")
            .append(jumpArgs(en.start())).append(" h\n\n");
        sb.append("/-- **Closed form.** Calling the method terminates, with outcome `fn args h`. -/\n");
        sb.append("theorem fn_ok (P : Program) (hd : Deps P)").append(binders(en.params()))
            .append(" (h : Heap) :\n    Calls P id [").append(String.join(", ", en.argVals())).append("] h (fn")
            .append(names(en.params())).append(" h) :=\n  (correct P hd.1").append(names(en.params()))
            .append(" h _).mpr (fn_b0_ok P hd").append(jumpArgs(en.start())).append(" h)\n");
        return sb.toString();
    }

    private String ctorOf(int pc) {
        String ns = names(params.get(pc));
        return ns.isEmpty() ? "St.b" + pc : "(St.b" + pc + ns + ")";
    }

    /** The method's parameters as Lean binders, and the entry block state built from them. */
    record Entry(List<Param> params, List<String> argVals, Jump start) {}

    public Entry entry() {
        MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(m.desc);
        List<Param> mps = new ArrayList<>();
        Set<String> usedNames = new HashSet<>();
        SV[] entry = new SV[m.maxLocals];
        for (int i = 0; i < entry.length; i++) entry[i] = TOPV;
        int slot = 0;
        for (ClassDesc p : mt.parameterList()) {
            char k = Transcriber.argKind(p);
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
            sb.append("theorem code_").append(i).append(" : code[").append(i).append("]? = some (")
                .append(code.get(i).lean(an::idOf)).append(") := rfl\n");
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
            sb.append("def step_b").append(pc).append(binders(ps)).append(" (h : Heap) : AStep St :=\n");
            print(trees.get(pc), sb, "  ");
            sb.append("\n\n");
        }
        sb.append("/-- The lifted method: what each block does. -/\ndef step : St → Heap → AStep St\n");
        for (int pc : in.keySet()) {
            String ns = names(params.get(pc));
            sb.append("  | .b").append(pc).append(ns).append(", h => step_b").append(pc).append(ns).append(" h\n");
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
                .append(" (h : Heap) (n : Nat) :\n    execFrom P (n + ").append(len).append(") code ")
                .append(frame(pc)).append(" h =\n      (step_b").append(pc).append(names(ps))
                .append(" h).run P n code conc := by\n  jvm_sim [conc, step_b").append(pc);
            for (int i = pc; i < blockEnd(pc); i++) sb.append(", code_").append(i);
            sb.append("]\n\n");
        }
        sb.append("theorem sim (P : Program) : BlockSim P code conc step len := by\n  intro s h n\n  cases s with\n");
        for (int pc : in.keySet()) {
            String ns = names(params.get(pc));
            sb.append("  | b").append(pc).append(ns).append(" => exact sim_b").append(pc).append(" P").append(ns)
                .append(" h n\n");
        }
        sb.append("\ntheorem len_pos : ∀ s, 0 < len s := by\n  intro s; cases s <;> exact Nat.succ_pos _\n\n");

        Entry en = entry();
        List<Param> mps = en.params();
        List<String> argVals = en.argVals();
        Jump start = en.start();
        sb.append("/-- **Equivalence.** Calling the method terminates with outcome `o` exactly when the lifted\n")
            .append("    transition system, started in its entry block, does. -/\n");
        sb.append("theorem correct (P : Program) (hP : P id = some method)").append(binders(mps))
            .append(" (h : Heap) (o : Outcome) :\n    Calls P id [").append(String.join(", ", argVals))
            .append("] h o ↔ AReaches P step ").append(ctor(start)).append(" h o :=\n")
            .append("  lift_calls len_pos (sim P) hP rfl rfl rfl h o\n");
        return sb.toString();
    }
}
