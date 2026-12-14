package jvm2lean;

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.List;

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
        nop, aconst_null, iconst, lconst, fconst, dconst, ldc_str, ldc_units, ldc_class,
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
        getstatic, putstatic, getfield, putfield,
        invokestatic, invokespecial, invokevirtual, invokeinterface,
        new_, newarray, newarray_long, newarray_double, anewarray, multianewarray, arraylength,
        iaload, laload, faload, daload, aaload, baload, caload, saload,
        iastore, lastore, fastore, dastore, aastore, bastore, castore, sastore,
        athrow, checkcast, instanceof_, monitorenter, monitorexit, unsupported;

        /** Name of the Lean constructor / text mnemonic. */
        public String lname() {
            switch (this) {
                case goto_: return "goto";
                case new_: return "new";
                case instanceof_: return "instanceof";
                default: return name();
            }
        }
    }

    /** Resolves names to the ids of the program being emitted. */
    public interface Ids {
        int method(String key);

        int cls(String internalName);
    }

    public static final class Ins {
        public final Op op;
        /** Constant operand of iconst / lconst / iinc; bit pattern of fconst / dconst. */
        public long imm;
        /**
         * Local slot (loads, stores, iinc), argument count without receiver (invoke*), field index
         * (get/putfield, get/putstatic), number of dimensions (multianewarray).
         */
        public int n;
        /** Branch target as an instruction index; default target of a switch. */
        public int target = -1;
        /**
         * Condition (if_, if_icmp), element kind (newarray, ireturn), string (ldc_str), reason
         * (unsupported), field kind letter (get/put: one of Z B C S I J F D A).
         */
        public String s;
        public int[] keys;
        public int[] targets;
        /** Key of the method named by an invoke instruction. */
        public String callee;
        /** Class operand: new, get/putstatic (declaring class), invokestatic (declaring class), invokeinterface. */
        public String cls;
        /** Type operand as a field descriptor: ldc_class, anewarray (element type), multianewarray, checkcast, instanceof. */
        public String ty;
        /** Return kind at a call site: V, I, J, F, D or A. */
        public char ret;
        /** if_acmp: true for if_acmpeq. */
        public boolean flag;
        /** Unsupported only: coarse category, for the census. */
        public String category;
        /** Source line, if known (diagnostics only). */
        public int line = -1;
        /** The bytecode index of the instruction this one transcribes (-1: one the model adds). */
        public int bci = -1;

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
        public String lean(Ids ids) {
            String c = "." + op.lname();
            switch (op) {
                case iconst: return c + " " + lit32((int) imm);
                case lconst: return c + " " + lit64(imm);
                case fconst: return c + " " + bits32((int) imm);
                case dconst: return c + " " + bits64(imm);
                case ldc_str: return c + " " + leanString(s);
                case ldc_units: return c + " " + leanUnits(s);
                case ldc_class: case anewarray: case checkcast: case instanceof_: return c + " " + leanTy(ty, ids);
                case multianewarray: return c + " " + leanTy(ty, ids) + " " + n;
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
                case getstatic: return c + " " + ids.cls(cls) + " " + n + " " + leanRet(kindOf(s));
                case putstatic: return c + " " + ids.cls(cls) + " " + n + " " + leanFTy(s);
                case getfield: return c + " " + n + " " + leanRet(kindOf(s));
                case putfield: return c + " " + n + " " + leanFTy(s);
                case invokestatic:
                    return c + " " + ids.cls(cls) + " " + ids.method(callee) + " " + n + " " + leanRet(ret);
                case invokespecial: case invokevirtual:
                    return c + " " + ids.method(callee) + " " + n + " " + leanRet(ret);
                case invokeinterface:
                    return c + " " + ids.cls(cls) + " " + ids.method(callee) + " " + n + " " + leanRet(ret);
                case new_: return c + " " + ids.cls(cls);
                case newarray: case ireturn: return c + " ." + s;
                case unsupported: return c + " " + leanString(s);
                default: return c;
            }
        }

        /** The instruction in the text format read by {@code Run/Text.lean}. */
        public String text(Ids ids) {
            String c = op.lname();
            switch (op) {
                case iconst: return c + " " + (int) imm;
                case lconst: case dconst: return c + " " + imm;
                case fconst: return c + " " + (int) imm;
                case ldc_str: return c + " " + hex(s);
                case ldc_units: return c + " " + hexUnits(s);
                case ldc_class: case anewarray: case checkcast: case instanceof_: return c + " " + textTy(ty, ids);
                case multianewarray: return c + " " + textTy(ty, ids) + " " + n;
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
                case getstatic: return c + " " + ids.cls(cls) + " " + n + " " + kindOf(s);
                case putstatic: return c + " " + ids.cls(cls) + " " + n + " " + s;
                case getfield: return c + " " + n + " " + kindOf(s);
                case putfield: return c + " " + n + " " + s;
                case invokestatic:
                    return c + " " + ids.cls(cls) + " " + ids.method(callee) + " " + n + " " + ret;
                case invokespecial: case invokevirtual:
                    return c + " " + ids.method(callee) + " " + n + " " + ret;
                case invokeinterface:
                    return c + " " + ids.cls(cls) + " " + ids.method(callee) + " " + n + " " + ret;
                case new_: return c + " " + ids.cls(cls);
                case newarray: case ireturn: return c + " " + s;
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

        public boolean isInvoke() {
            return op == Op.invokestatic || op == Op.invokespecial || op == Op.invokevirtual || op == Op.invokeinterface;
        }

        public boolean isReturn() {
            switch (op) {
                case ireturn: case lreturn: case freturn: case dreturn: case areturn: case return_:
                    return true;
                default:
                    return false;
            }
        }

        /**
         * True if executing the instruction can make an exception appear in this frame: one the JVM
         * raises (mirror of the {@code .sys} results of {@code JVM.stepInstr}), {@code athrow}, or
         * one thrown by a callee.
         */
        public boolean mayThrow() {
            switch (op) {
                case idiv: case irem: case ldiv: case lrem:
                case iaload: case laload: case faload: case daload: case aaload: case baload: case caload: case saload:
                case iastore: case lastore: case fastore: case dastore: case aastore: case bastore: case castore:
                case sastore:
                case arraylength: case newarray: case newarray_long: case newarray_double: case anewarray:
                case multianewarray:
                case getfield: case putfield: case checkcast: case athrow: case monitorenter: case monitorexit:
                case invokestatic: case invokespecial: case invokevirtual: case invokeinterface:
                // (the initialisation of the class can fail: ExceptionInInitializerError, NoClassDefFoundError)
                case new_: case getstatic: case putstatic:
                    return true;
                default:
                    return false;
            }
        }
    }

    /** One row of an exception table, in instruction indices; {@code catchType == null} catches everything. */
    public record HandlerIr(int start, int stop, int target, String catchType) {}

    /** A transcribed method. */
    public static final class MethodIr {
        public final String owner;   // internal name, e.g. com/foo/Bar
        public final String name;
        public final String desc;
        public final boolean fromJdk;
        public boolean isStatic;
        public boolean isAbstract;
        public boolean isPrivate;
        /** No bytecode is transcribed: the Lean model decides ({@code JVM.nativeCall}). */
        public boolean isNative;
        /** {@link #isNative} and the Lean model implements it. */
        public boolean isModelled;
        public int maxLocals;
        public final List<Ins> code = new ArrayList<>();
        public final List<HandlerIr> handlers = new ArrayList<>();
        /** Local variable names from the debug info: slot -> list of (startIdx, endIdx, name). */
        public final List<LocalName> localNames = new ArrayList<>();
        /** True once the body has been transcribed (or the method is native): the method has a definition. */
        public boolean inProgram;
        public int id = -1;

        private final String key;

        public MethodIr(String owner, String name, String desc, boolean fromJdk) {
            this.owner = owner;
            this.name = name;
            this.desc = desc;
            this.fromJdk = fromJdk;
            this.key = owner + "." + name + ":" + desc;
        }

        public String key() {
            return key;
        }

        /** The method in the text format read by {@code Run/Text.lean}. */
        public String text(Ids ids) {
            if (isNative) return "native " + id + " " + hex(key()) + "\n";
            StringBuilder sb = new StringBuilder("method " + id + " " + maxLocals + " " + hex(key()) + "\n");
            for (Ins x : code) sb.append(x.text(ids)).append('\n');
            for (HandlerIr h : handlers) {
                sb.append("handler ").append(h.start()).append(' ').append(h.stop()).append(' ').append(h.target())
                    .append(' ').append(h.catchType() == null ? "-" : String.valueOf(ids.cls(h.catchType()))).append('\n');
            }
            return sb.append("end\n").toString();
        }

        /** The rows of the exception table that protect instruction {@code pc}, in table order. */
        public List<HandlerIr> covering(int pc) {
            List<HandlerIr> out = new ArrayList<>();
            for (HandlerIr h : handlers) if (h.start() <= pc && pc < h.stop()) out.add(h);
            return out;
        }

        public boolean hasUnsupported() {
            for (Ins i : code) if (i.op == Op.unsupported) return true;
            return false;
        }
    }

    public record LocalName(int slot, int start, int end, String name) {}

    // ---- kinds and types ------------------------------------------------------------

    /** Value kind (I, J, F, D, A; V for void) of a descriptor or of a field kind letter. */
    public static char kindOf(String desc) {
        switch (desc.charAt(0)) {
            case 'I': case 'Z': case 'B': case 'S': case 'C': return 'I';
            case 'J': return 'J';
            case 'F': return 'F';
            case 'D': return 'D';
            case 'V': return 'V';
            default: return 'A';
        }
    }

    /** Field kind letter (Z B C S I J F D A) of a field descriptor. */
    public static String fieldKind(String desc) {
        char c = desc.charAt(0);
        return c == 'L' || c == '[' ? "A" : String.valueOf(c);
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

    public static String leanFTy(String k) {
        switch (k.charAt(0)) {
            case 'Z': return ".bool";
            case 'B': return ".byte";
            case 'C': return ".char";
            case 'S': return ".short";
            case 'I': return ".int";
            case 'J': return ".long";
            case 'F': return ".float";
            case 'D': return ".double";
            default: return ".ref";
        }
    }

    /** The ElemKind constructor name of a primitive descriptor with 32-bit storage, or null. */
    public static String elemKind(char c) {
        switch (c) {
            case 'Z': return "bool";
            case 'B': return "byte";
            case 'C': return "char";
            case 'S': return "short";
            case 'I': return "int";
            case 'F': return "float";
            default: return null;
        }
    }

    /** A field descriptor as a Lean term of type {@code JVM.Ty} (parenthesised if compound). */
    public static String leanTy(String desc, Ids ids) {
        char c = desc.charAt(0);
        if (c == '[') return "(.arr " + leanTy(desc.substring(1), ids) + ")";
        if (c == 'L') return "(.cls " + ids.cls(desc.substring(1, desc.length() - 1)) + ")";
        if (c == 'J') return ".long";
        if (c == 'D') return ".double";
        if (c == 'V') return ".void";
        return "(.prim ." + elemKind(c) + ")";
    }

    /** The same for the text format: {@code [} prefixes, a primitive letter, or {@code L<class id>}. */
    public static String textTy(String desc, Ids ids) {
        char c = desc.charAt(0);
        if (c == '[') return "[" + textTy(desc.substring(1), ids);
        if (c == 'L') return "L" + ids.cls(desc.substring(1, desc.length() - 1));
        return String.valueOf(c);
    }

    /** The class named by a reference-type descriptor at its innermost level, or null (primitive element). */
    public static String baseClass(String desc) {
        int i = 0;
        while (desc.charAt(i) == '[') i++;
        return desc.charAt(i) == 'L' ? desc.substring(i + 1, desc.length() - 1) : null;
    }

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

    /** The UTF-16 code units of {@code s}, four hexadecimal digits each. */
    public static String hexUnits(String s) {
        StringBuilder sb = new StringBuilder(4 * s.length());
        for (int k = 0; k < s.length(); k++) sb.append(String.format("%04x", (int) s.charAt(k)));
        return sb.toString();
    }

    /**
     * The UTF-16 code units of {@code s} as a Lean list of numbers: read from a string literal
     * (a list literal of thousands of numbers is a term too deep for Lean to elaborate).
     */
    public static String leanUnits(String s) {
        return "(JVM.unitsOfHex \"" + hexUnits(s) + "\".toList)";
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
