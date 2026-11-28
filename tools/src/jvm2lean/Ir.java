package jvm2lean;

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;

/**
 * Intermediate representation: one {@link Ins} per JVM instruction, mirroring the
 * constructors of {@code JVM.Instr} in Lean one to one.
 *
 * <p>TRUSTED (as far as the converter is trusted at all): the Lean rendering
 * ({@link Ins#lean}) and the text rendering ({@link Ins#text}) of an instruction must
 * denote the same {@code JVM.Instr}.  The differential tester checks this for every
 * transcribed method by comparing the compiled Lean definition with the parsed text.
 */
public final class Ir {
    private Ir() {}

    public enum Op {
        nop, aconst_null, iconst, lconst, fconst, dconst, ldc_str,
        iload, lload, fload, dload, aload, istore, lstore, fstore, dstore, astore, iinc,
        pop, pop2, dup, dup_x1, dup_x2, dup2, dup2_x1, dup2_x2, swap,
        iadd, isub, imul, idiv, irem, ineg, ishl, ishr, iushr, iand, ior, ixor,
        ladd, lsub, lmul, ldiv, lrem, lneg, lshl, lshr, lushr, land, lor, lxor,
        fadd, fsub, fmul, fdiv, frem, fneg, dadd, dsub, dmul, ddiv, drem, dneg,
        i2l, l2i, i2b, i2c, i2s, i2f, i2d, l2f, l2d, f2i, f2l, f2d, d2i, d2l, d2f,
        lcmp, fcmpl, fcmpg, dcmpl, dcmpg,
        if_, if_icmp, if_acmp, ifnull, ifnonnull, goto_,
        tableswitch, lookupswitch,
        ireturn, lreturn, freturn, dreturn, areturn, return_,
        invokestatic, newarray, newarray_long, newarray_double, arraylength,
        iaload, laload, faload, daload, baload, caload, saload,
        iastore, lastore, fastore, dastore, bastore, castore, sastore,
        new_exn, init_exn, athrow, unsupported;

        /** Name of the Lean constructor / text mnemonic. */
        public String lname() {
            return this == goto_ ? "goto" : name();
        }
    }

    public static final class Ins {
        public final Op op;
        /** Constant operand of iconst / lconst / iinc; bit pattern of fconst / dconst. */
        public long imm;
        /** Local slot (loads, stores, iinc) or argument count (invokestatic). */
        public int n;
        /** Branch target as an instruction index; default target of a switch. */
        public int target = -1;
        /** Condition (if_, if_icmp), element kind (newarray, ireturn), string (ldc_str), class (new_exn), reason (unsupported). */
        public String s;
        public int[] keys;
        public int[] targets;
        /** Key of the callee (invokestatic), resolved to a method id when emitting. */
        public String callee;
        /** Return kind at a call site: V, I, J, F, D or A. */
        public char ret;
        /** if_acmp: true for if_acmpeq; init_exn: true if the constructor takes a message. */
        public boolean flag;
        /** Unsupported only: coarse category, for the census. */
        public String category;
        /** Source line, if known (diagnostics only). */
        public int line = -1;

        public Ins(Op op) {
            this.op = op;
        }

        public static Ins of(Op op) {
            return new Ins(op);
        }

        public static Ins unsupported(String what, String category) {
            Ins i = new Ins(Op.unsupported);
            i.s = what;
            i.category = category;
            return i;
        }

        /** The instruction as a Lean term of type {@code JVM.Instr}. */
        public String lean(java.util.function.ToIntFunction<String> methodId) {
            String c = "." + op.lname();
            switch (op) {
                case iconst: return c + " " + lit32((int) imm);
                case lconst: return c + " " + lit64(imm);
                case fconst: return c + " " + bits32((int) imm);
                case dconst: return c + " " + bits64(imm);
                case ldc_str: return c + " " + leanString(s);
                case iload: case lload: case fload: case dload: case aload:
                case istore: case lstore: case fstore: case dstore: case astore:
                    return c + " " + n;
                case iinc: return c + " " + n + " " + lit32((int) imm);
                case if_: case if_icmp: return c + " ." + s + " " + target;
                case if_acmp: return c + " " + flag + " " + target;
                case ifnull: case ifnonnull: case goto_: return c + " " + target;
                case tableswitch: case lookupswitch: {
                    StringBuilder sb = new StringBuilder(c).append(" [");
                    for (int k = 0; k < keys.length; k++) {
                        if (k > 0) sb.append(", ");
                        sb.append("(").append(lit32(keys[k])).append(", ").append(targets[k]).append(")");
                    }
                    return sb.append("] ").append(target).toString();
                }
                case invokestatic:
                    return c + " " + methodId.applyAsInt(callee) + " " + n + " " + leanRet(ret);
                case newarray: case ireturn: return c + " ." + s;
                case new_exn: return c + " " + leanString(s);
                case init_exn: return c + " " + flag;
                case unsupported: return c + " " + leanString(s);
                default: return c;
            }
        }

        /** The instruction in the text format read by {@code Run/Text.lean}. */
        public String text(java.util.function.ToIntFunction<String> methodId) {
            String c = op.lname();
            switch (op) {
                case iconst: return c + " " + (int) imm;
                case lconst: case dconst: return c + " " + imm;
                case fconst: return c + " " + (int) imm;
                case ldc_str: return c + " " + hex(s);
                case iload: case lload: case fload: case dload: case aload:
                case istore: case lstore: case fstore: case dstore: case astore:
                    return c + " " + n;
                case iinc: return c + " " + n + " " + (int) imm;
                case if_: case if_icmp: return c + " " + s + " " + target;
                case if_acmp: return c + " " + (flag ? "eq" : "ne") + " " + target;
                case ifnull: case ifnonnull: case goto_: return c + " " + target;
                case tableswitch: case lookupswitch: {
                    StringBuilder sb = new StringBuilder(c).append(" ").append(target);
                    for (int k = 0; k < keys.length; k++) {
                        sb.append(" ").append(keys[k]).append(":").append(targets[k]);
                    }
                    return sb.toString();
                }
                case invokestatic:
                    return c + " " + methodId.applyAsInt(callee) + " " + n + " " + ret;
                case newarray: case ireturn: return c + " " + s;
                case new_exn: return c + " " + hex(s);
                case init_exn: return c + " " + (flag ? "1" : "0");
                case unsupported: return c + " " + hex(s);
                default: return c;
            }
        }

        /** True if control never falls through to the next instruction. */
        public boolean endsFlow() {
            switch (op) {
                case goto_: case tableswitch: case lookupswitch:
                case ireturn: case lreturn: case freturn: case dreturn: case areturn: case return_:
                case athrow: case unsupported:
                    return true;
                default:
                    return false;
            }
        }

        public boolean isBranch() {
            switch (op) {
                case if_: case if_icmp: case if_acmp: case ifnull: case ifnonnull: case goto_:
                    return true;
                default:
                    return false;
            }
        }

        public boolean isSwitch() {
            return op == Op.tableswitch || op == Op.lookupswitch;
        }
    }

    /** A transcribed method. */
    public static final class MethodIr {
        public final String owner;   // internal name, e.g. com/foo/Bar
        public final String name;
        public final String desc;
        public final boolean fromJdk;
        public boolean isStatic;
        /** A native method that the Lean model implements directly ({@code JVM.nativeCall}). */
        public boolean isNative;
        public int maxLocals;
        public final List<Ins> code = new ArrayList<>();
        /** Local variable names from the debug info: slot -> list of (startIdx, endIdx, name). */
        public final List<LocalName> localNames = new ArrayList<>();
        /** Why the method as a whole is not transcribed (null if it is). */
        public String skipReason;
        /** Classes with a static initialiser whose normal completion this method relies on. */
        public final Set<String> initAssumptions = new LinkedHashSet<>();
        public int id = -1;

        public MethodIr(String owner, String name, String desc, boolean fromJdk) {
            this.owner = owner;
            this.name = name;
            this.desc = desc;
            this.fromJdk = fromJdk;
        }

        public String key() {
            return owner + "." + name + ":" + desc;
        }

        /** The method in the text format read by {@code Run/Text.lean}. */
        public String text(java.util.function.ToIntFunction<String> methodId) {
            if (isNative) return "native " + id + " " + hex(key()) + "\n";
            StringBuilder sb = new StringBuilder("method " + id + " " + maxLocals + " " + hex(key()) + "\n");
            for (Ins x : code) sb.append(x.text(methodId)).append('\n');
            return sb.append("end\n").toString();
        }

        public boolean hasUnsupported() {
            for (Ins i : code) if (i.op == Op.unsupported) return true;
            return false;
        }

        public Set<String> callees() {
            Set<String> s = new LinkedHashSet<>();
            for (Ins i : code) if (i.op == Op.invokestatic) s.add(i.callee);
            return s;
        }
    }

    public record LocalName(int slot, int start, int end, String name) {}

    // ---- literals -------------------------------------------------------------------

    /** A Java int as a Lean {@code BitVec 32} literal. */
    public static String lit32(int v) {
        return v >= 0 ? v + "#32" : "(-" + (-(long) v) + "#32)";
    }

    /** A Java long as a Lean {@code BitVec 64} literal. */
    public static String lit64(long v) {
        if (v >= 0) return v + "#64";
        return "(-" + java.math.BigInteger.valueOf(v).negate() + "#64)";
    }

    /** A float bit pattern as a Lean {@code BitVec 32} literal (unsigned). */
    public static String bits32(int v) {
        return Integer.toUnsignedString(v) + "#32";
    }

    /** A double bit pattern as a Lean {@code BitVec 64} literal (unsigned). */
    public static String bits64(long v) {
        return Long.toUnsignedString(v) + "#64";
    }

    public static String leanRet(char r) {
        switch (r) {
            case 'V': return ".void";
            case 'I': return ".int";
            case 'J': return ".long";
            case 'F': return ".float";
            case 'D': return ".double";
            default: return ".ref";
        }
    }

    /** True if {@code s} is well-formed UTF-16 (no unpaired surrogate), i.e. a valid Lean string. */
    public static boolean wellFormed(String s) {
        for (int i = 0; i < s.length(); i++) {
            char ch = s.charAt(i);
            if (Character.isHighSurrogate(ch)) {
                if (i + 1 >= s.length() || !Character.isLowSurrogate(s.charAt(i + 1))) return false;
                i++;
            } else if (Character.isLowSurrogate(ch)) {
                return false;
            }
        }
        return true;
    }

    /** A Lean string literal denoting exactly {@code s}. */
    public static String leanString(String s) {
        StringBuilder sb = new StringBuilder("\"");
        s.codePoints().forEach(cp -> {
            if (cp == '"') sb.append("\\\"");
            else if (cp == '\\') sb.append("\\\\");
            else if (cp == '\n') sb.append("\\n");
            else if (cp == '\t') sb.append("\\t");
            else if (cp == '\r') sb.append("\\r");
            else if (cp < 0x20 || cp == 0x7f) sb.append(String.format("\\x%02x", cp));
            else if (cp < 0x7f) sb.append((char) cp);
            else if (cp <= 0xffff) sb.append(String.format("\\u%04x", cp));
            else sb.appendCodePoint(cp);
        });
        return sb.append('"').toString();
    }

    /** Lowercase hex of the UTF-8 bytes; "-" for the empty string. */
    public static String hex(String s) {
        if (s.isEmpty()) return "-";
        byte[] b = s.getBytes(StandardCharsets.UTF_8);
        StringBuilder sb = new StringBuilder(b.length * 2);
        for (byte x : b) sb.append(String.format("%02x", x & 0xff));
        return sb.toString();
    }
}
