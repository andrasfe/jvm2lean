package jvm2lean;

import java.lang.classfile.ClassFile;
import java.lang.classfile.CodeBuilder;
import java.lang.classfile.Label;
import java.lang.classfile.TypeKind;
import java.lang.classfile.instruction.InvokeDynamicInstruction;
import java.lang.constant.ClassDesc;
import java.lang.constant.ConstantDesc;
import java.lang.constant.ConstantDescs;
import java.lang.constant.DirectMethodHandleDesc;
import java.lang.constant.MethodTypeDesc;
import java.util.ArrayList;
import java.util.List;

/**
 * {@code invokedynamic} call sites of the standard bootstrap methods, as ordinary bytecode.
 *
 * <p>TRUSTED like the transcriber.  The JVM links such a call site by running a bootstrap
 * method of the JDK, which builds the behaviour at run time (for a lambda: it generates a
 * class).  The model has no run-time code generation; instead, each call site is replaced by
 * a call of a static method of a class generated here, whose bytecode does what the
 * bootstrap method's specification says:
 *
 * <ul>
 *   <li>{@code StringConcatFactory.makeConcatWithConstants / makeConcat}: the concatenation of
 *       the recipe's constants and the arguments, each converted as by {@code String.valueOf}
 *       (a {@code StringBuilder} chain, which is how javac compiled {@code +} before Java 9);
 *   <li>{@code LambdaMetafactory.metafactory / altMetafactory}: an object of a new class that
 *       implements the functional interface, holds the captured values, and forwards the
 *       interface method to the implementation method with the argument and return
 *       conversions the Javadoc of {@code LambdaMetafactory} prescribes.  This mirrors the
 *       class {@code InnerClassLambdaMetafactory} generates.  As in HotSpot, a lambda that
 *       captures nothing is created once per call site.
 * </ul>
 *
 * Call sites of other bootstrap methods stay unsupported.
 */
public final class Desugar {
    /** The static method that stands for a call site. */
    public record Site(String cls, String name, String desc, byte[] classBytes) {}

    public static final class Unsupported extends Exception {
        private static final long serialVersionUID = 1L;

        public Unsupported(String msg) {
            super(msg);
        }
    }

    private static final ClassDesc CD_SB = ClassDesc.of("java.lang.StringBuilder");
    private static final String LMF = "Ljava/lang/invoke/LambdaMetafactory;";
    private static final String SCF = "Ljava/lang/invoke/StringConcatFactory;";

    private Desugar() {}

    public static boolean handles(InvokeDynamicInstruction x) {
        String owner = x.bootstrapMethod().owner().descriptorString();
        return owner.equals(LMF) || owner.equals(SCF);
    }

    /** @param synthName internal name for the generated class */
    public static Site site(String synthName, InvokeDynamicInstruction x) throws Unsupported {
        String owner = x.bootstrapMethod().owner().descriptorString();
        String bsm = x.bootstrapMethod().methodName();
        if (owner.equals(SCF)) return concat(synthName, x, bsm);
        if (owner.equals(LMF)) return lambda(synthName, x, bsm);
        throw new Unsupported("bootstrap method " + bsm);
    }

    // ---- string concatenation -------------------------------------------------------

    private static Site concat(String synthName, InvokeDynamicInstruction x, String bsm) throws Unsupported {
        MethodTypeDesc type = x.typeSymbol();
        List<ConstantDesc> args = x.bootstrapArgs();
        String recipe;
        int constIdx = 0;
        if (bsm.equals("makeConcatWithConstants")) {
            if (args.isEmpty() || !(args.get(0) instanceof String r)) throw new Unsupported("string concatenation without a recipe");
            recipe = r;
            constIdx = 1;
        } else if (bsm.equals("makeConcat")) {
            recipe = "\u0001".repeat(type.parameterCount());
        } else {
            throw new Unsupported("bootstrap method " + bsm);
        }
        // constants of the recipe, as text
        List<String> consts = new ArrayList<>();
        for (int i = constIdx; i < args.size(); i++) {
            ConstantDesc c = args.get(i);
            if (c instanceof String || c instanceof Integer || c instanceof Long) consts.add(String.valueOf(c));
            else throw new Unsupported("string concatenation with a constant that is not a string or integer");
        }
        ClassDesc self = ClassDesc.ofInternalName(synthName);
        final String rec = recipe;
        byte[] bytes = ClassFile.of().build(self, clb -> {
            clb.withFlags(ClassFile.ACC_FINAL | ClassFile.ACC_SUPER | ClassFile.ACC_SYNTHETIC);
            clb.withMethodBody("concat", type, ClassFile.ACC_STATIC, cb -> {
                cb.new_(CD_SB).dup().invokespecial(CD_SB, "<init>", MethodTypeDesc.ofDescriptor("()V"));
                int[] slots = new int[type.parameterCount()];
                int slot = 0;
                for (int i = 0; i < slots.length; i++) {
                    slots[i] = slot;
                    slot += TypeKind.from(type.parameterType(i)).slotSize();
                }
                StringBuilder lit = new StringBuilder();
                int arg = 0;
                int con = 0;
                for (int i = 0; i < rec.length(); i++) {
                    char ch = rec.charAt(i);
                    if (ch == '\u0002') {
                        lit.append(consts.get(con++));
                    } else if (ch == '\u0001') {
                        appendLiteral(cb, lit);
                        ClassDesc p = type.parameterType(arg);
                        cb.loadLocal(TypeKind.from(p), slots[arg]);
                        cb.invokevirtual(CD_SB, "append", MethodTypeDesc.of(CD_SB, appendParam(p)));
                        arg++;
                    } else {
                        lit.append(ch);
                    }
                }
                appendLiteral(cb, lit);
                cb.invokevirtual(CD_SB, "toString", MethodTypeDesc.of(ConstantDescs.CD_String)).areturn();
            });
        });
        return new Site(synthName, "concat", type.descriptorString(), bytes);
    }

    private static void appendLiteral(CodeBuilder cb, StringBuilder lit) {
        if (lit.length() == 0) return;
        cb.ldc(lit.toString());
        cb.invokevirtual(CD_SB, "append", MethodTypeDesc.of(CD_SB, ConstantDescs.CD_String));
        lit.setLength(0);
    }

    /**
     * The {@code StringBuilder.append} overload that converts like {@code String.valueOf} for an
     * argument of this static type: every reference type other than String goes through
     * {@code String.valueOf(Object)} (so a {@code char[]} is NOT appended as characters).
     */
    private static ClassDesc appendParam(ClassDesc p) {
        String d = p.descriptorString();
        switch (d) {
            case "Z": return ConstantDescs.CD_boolean;
            case "C": return ConstantDescs.CD_char;
            case "B": case "S": case "I": return ConstantDescs.CD_int;
            case "J": return ConstantDescs.CD_long;
            case "F": return ConstantDescs.CD_float;
            case "D": return ConstantDescs.CD_double;
            case "Ljava/lang/String;": return ConstantDescs.CD_String;
            default: return ConstantDescs.CD_Object;
        }
    }

    // ---- lambdas and method references ----------------------------------------------

    private static final int FLAG_SERIALIZABLE = 1;
    private static final int FLAG_MARKERS = 2;
    private static final int FLAG_BRIDGES = 4;

    private static Site lambda(String synthName, InvokeDynamicInstruction x, String bsm) throws Unsupported {
        if (!bsm.equals("metafactory") && !bsm.equals("altMetafactory")) throw new Unsupported("bootstrap method " + bsm);
        MethodTypeDesc factory = x.typeSymbol();                 // (captured values) -> functional interface
        List<ConstantDesc> args = x.bootstrapArgs();
        if (args.size() < 3 || !(args.get(0) instanceof MethodTypeDesc sam)
            || !(args.get(1) instanceof DirectMethodHandleDesc impl) || !(args.get(2) instanceof MethodTypeDesc dyn)) {
            throw new Unsupported("lambda with unexpected bootstrap arguments");
        }
        String samName = x.name().stringValue();
        List<ClassDesc> ifaces = new ArrayList<>();
        ifaces.add(factory.returnType());
        List<MethodTypeDesc> methods = new ArrayList<>();
        methods.add(sam);
        if (bsm.equals("altMetafactory")) {
            int i = 3;
            int flags = (Integer) args.get(i++);
            if ((flags & FLAG_SERIALIZABLE) != 0) ifaces.add(ClassDesc.of("java.io.Serializable"));
            if ((flags & FLAG_MARKERS) != 0) {
                int n = (Integer) args.get(i++);
                for (int k = 0; k < n; k++) {
                    ClassDesc m = (ClassDesc) args.get(i++);
                    if (!ifaces.contains(m)) ifaces.add(m);
                }
            }
            if ((flags & FLAG_BRIDGES) != 0) {
                int n = (Integer) args.get(i++);
                for (int k = 0; k < n; k++) {
                    MethodTypeDesc b = (MethodTypeDesc) args.get(i++);
                    if (!methods.contains(b)) methods.add(b);
                }
            }
        }
        // the implementation as a method type that includes the receiver
        DirectMethodHandleDesc.Kind kind = impl.kind();
        MethodTypeDesc implDesc = impl.invocationType();          // receiver first for instance kinds; class for constructors
        ClassDesc implOwner = impl.owner();
        MethodTypeDesc implSig = MethodTypeDesc.ofDescriptor(impl.lookupDescriptor());
        boolean isNew = kind == DirectMethodHandleDesc.Kind.CONSTRUCTOR;
        switch (kind) {
            case STATIC: case INTERFACE_STATIC: case VIRTUAL: case INTERFACE_VIRTUAL: case SPECIAL:
            case INTERFACE_SPECIAL: case CONSTRUCTOR:
                break;
            default:
                throw new Unsupported("lambda implemented by a field access handle");
        }
        int captured = factory.parameterCount();
        ClassDesc self = ClassDesc.ofInternalName(synthName);
        MethodTypeDesc ctorType = MethodTypeDesc.of(ConstantDescs.CD_void, factory.parameterList());
        byte[] bytes = ClassFile.of().build(self, clb -> {
            clb.withFlags(ClassFile.ACC_FINAL | ClassFile.ACC_SUPER | ClassFile.ACC_SYNTHETIC);
            clb.withInterfaceSymbols(ifaces);
            for (int i = 0; i < captured; i++) {
                clb.withField("arg$" + (i + 1), factory.parameterType(i), ClassFile.ACC_PRIVATE | ClassFile.ACC_FINAL);
            }
            if (captured == 0) clb.withField("INSTANCE", self, ClassFile.ACC_PRIVATE | ClassFile.ACC_STATIC);
            clb.withMethodBody("<init>", ctorType, ClassFile.ACC_PRIVATE, cb -> {
                cb.aload(0).invokespecial(ConstantDescs.CD_Object, "<init>", MethodTypeDesc.ofDescriptor("()V"));
                int slot = 1;
                for (int i = 0; i < captured; i++) {
                    TypeKind tk = TypeKind.from(factory.parameterType(i));
                    cb.aload(0).loadLocal(tk, slot).putfield(self, "arg$" + (i + 1), factory.parameterType(i));
                    slot += tk.slotSize();
                }
                cb.return_();
            });
            clb.withMethodBody("make", factory, ClassFile.ACC_STATIC, cb -> {
                if (captured == 0) {
                    // a non-capturing lambda is one object per call site
                    Label have = cb.newLabel();
                    cb.getstatic(self, "INSTANCE", self).ifnonnull(have);
                    cb.new_(self).dup().invokespecial(self, "<init>", ctorType).putstatic(self, "INSTANCE", self);
                    cb.labelBinding(have);
                    cb.getstatic(self, "INSTANCE", self).areturn();
                } else {
                    cb.new_(self).dup();
                    int slot = 0;
                    for (int i = 0; i < captured; i++) {
                        TypeKind tk = TypeKind.from(factory.parameterType(i));
                        cb.loadLocal(tk, slot);
                        slot += tk.slotSize();
                    }
                    cb.invokespecial(self, "<init>", ctorType).areturn();
                }
            });
            for (MethodTypeDesc mt : methods) {
                clb.withMethodBody(samName, mt, ClassFile.ACC_PUBLIC, cb -> {
                    if (isNew) cb.new_(implOwner).dup();
                    for (int i = 0; i < captured; i++) {
                        cb.aload(0).getfield(self, "arg$" + (i + 1), factory.parameterType(i));
                    }
                    int slot = 1;
                    for (int i = 0; i < mt.parameterCount(); i++) {
                        ClassDesc p = mt.parameterType(i);
                        TypeKind tk = TypeKind.from(p);
                        cb.loadLocal(tk, slot);
                        slot += tk.slotSize();
                        // the implementation's parameter this value becomes (constructors have no receiver)
                        ClassDesc target = implDesc.parameterType(captured + i);
                        convert(cb, p, target, dyn.parameterType(i));
                    }
                    switch (kind) {
                        case STATIC: cb.invokestatic(implOwner, impl.methodName(), implSig); break;
                        case INTERFACE_STATIC: cb.invokestatic(implOwner, impl.methodName(), implSig, true); break;
                        case VIRTUAL: cb.invokevirtual(implOwner, impl.methodName(), implSig); break;
                        case INTERFACE_VIRTUAL: cb.invokeinterface(implOwner, impl.methodName(), implSig); break;
                        case SPECIAL: cb.invokespecial(implOwner, impl.methodName(), implSig); break;
                        case INTERFACE_SPECIAL: cb.invokespecial(implOwner, impl.methodName(), implSig, true); break;
                        default: cb.invokespecial(implOwner, "<init>", implSig); break;
                    }
                    ClassDesc implRet = isNew ? implOwner : implSig.returnType();
                    ClassDesc ret = mt.returnType();
                    if (ret.descriptorString().equals("V")) {
                        // a result of the implementation is discarded
                        int sz = implRet.descriptorString().equals("V") ? 0 : TypeKind.from(implRet).slotSize();
                        if (sz == 1) cb.pop();
                        if (sz == 2) cb.pop2();
                        cb.return_();
                    } else {
                        convert(cb, implRet, ret, ret);
                        cb.return_(TypeKind.from(ret));
                    }
                });
            }
        });
        return new Site(synthName, "make", factory.descriptorString(), bytes);
    }

    // ---- conversions (java.lang.invoke.TypeConvertingMethodAdapter.convertType) ---------

    private static boolean prim(ClassDesc d) {
        return d.isPrimitive();
    }

    /** Wrapper class of a primitive descriptor character. */
    private static String wrapperOf(char c) {
        switch (c) {
            case 'Z': return "java/lang/Boolean";
            case 'B': return "java/lang/Byte";
            case 'C': return "java/lang/Character";
            case 'S': return "java/lang/Short";
            case 'I': return "java/lang/Integer";
            case 'J': return "java/lang/Long";
            case 'F': return "java/lang/Float";
            case 'D': return "java/lang/Double";
            default: throw new IllegalArgumentException(String.valueOf(c));
        }
    }

    /** The primitive a wrapper class boxes, as a descriptor character, or 0. */
    private static char primOfWrapper(String internalName) {
        for (char c : "ZBCSIJFD".toCharArray()) if (wrapperOf(c).equals(internalName)) return c;
        return 0;
    }

    private static String primName(char c) {
        switch (c) {
            case 'Z': return "boolean";
            case 'B': return "byte";
            case 'C': return "char";
            case 'S': return "short";
            case 'I': return "int";
            case 'J': return "long";
            case 'F': return "float";
            default: return "double";
        }
    }

    private static String internal(ClassDesc d) {
        String s = d.descriptorString();
        return s.startsWith("L") ? s.substring(1, s.length() - 1) : s;
    }

    private static void box(CodeBuilder cb, char c) {
        cb.invokestatic(ClassDesc.ofInternalName(wrapperOf(c)), "valueOf",
            MethodTypeDesc.ofDescriptor("(" + c + ")L" + wrapperOf(c) + ";"));
    }

    /** {@code owner.<prim>Value()}: owner is a wrapper class or java/lang/Number. */
    private static void unbox(CodeBuilder cb, String owner, char c) {
        cb.invokevirtual(ClassDesc.ofInternalName(owner), primName(c) + "Value", MethodTypeDesc.ofDescriptor("()" + c));
    }

    /** Widening primitive conversion (JLS 5.1.2) between descriptor characters. */
    private static void widen(CodeBuilder cb, char from, char to) {
        if (from == to) return;
        char f = "BSCZ".indexOf(from) >= 0 ? 'I' : from;
        char t = "BSCZ".indexOf(to) >= 0 ? 'I' : to;
        if (f == t) return;
        if (f == 'I' && t == 'J') cb.i2l();
        else if (f == 'I' && t == 'F') cb.i2f();
        else if (f == 'I' && t == 'D') cb.i2d();
        else if (f == 'J' && t == 'F') cb.l2f();
        else if (f == 'J' && t == 'D') cb.l2d();
        else if (f == 'F' && t == 'D') cb.f2d();
        else throw new IllegalArgumentException("no widening from " + from + " to " + to);
    }

    private static void cast(CodeBuilder cb, String from, String to) {
        if (to.equals(from) || to.equals("java/lang/Object")) return;
        cb.checkcast(to.startsWith("[") ? ClassDesc.ofDescriptor(to) : ClassDesc.ofInternalName(to));
    }

    /**
     * Convert the value on top of the stack from type {@code arg} to type {@code target};
     * {@code functional} is the type the functional interface method is instantiated with.
     */
    private static void convert(CodeBuilder cb, ClassDesc arg, ClassDesc target, ClassDesc functional) {
        String dArg = arg.descriptorString();
        String dTarget = target.descriptorString();
        if (dArg.equals(dTarget) && dArg.equals(functional.descriptorString())) return;
        if (dArg.equals("V") || dTarget.equals("V")) return;
        if (prim(arg)) {
            char a = dArg.charAt(0);
            if (prim(target)) {
                widen(cb, a, dTarget.charAt(0));
            } else {
                char wt = primOfWrapper(internal(target));
                if (wt != 0) {
                    widen(cb, a, wt);
                    box(cb, wt);
                } else {
                    box(cb, a);
                    cast(cb, wrapperOf(a), internal(target));
                }
            }
        } else {
            String src;
            if (prim(functional)) {
                src = internal(arg);
            } else {
                src = internal(functional);
                cast(cb, internal(arg), src);
            }
            if (prim(target)) {
                char t = dTarget.charAt(0);
                char ws = primOfWrapper(src);
                if (ws != 0) {
                    if ("BSIJFD".indexOf(ws) >= 0) {
                        unbox(cb, wrapperOf(ws), t);
                    } else {
                        unbox(cb, wrapperOf(ws), ws);
                        widen(cb, ws, t);
                    }
                } else {
                    String mid = "BSIJFD".indexOf(t) >= 0 ? "java/lang/Number" : wrapperOf(t);
                    cast(cb, src, mid);
                    unbox(cb, mid, t);
                }
            } else {
                cast(cb, src, internal(target));
            }
        }
    }
}
