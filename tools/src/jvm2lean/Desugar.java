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
 *   <li>{@code ObjectMethods.bootstrap} (the {@code toString}, {@code hashCode} and
 *       {@code equals} of a record): what the method handles built by
 *       {@code java.lang.runtime.ObjectMethods} compute, in the same order of evaluation;
 *   <li>{@code SwitchBootstraps.typeSwitch / enumSwitch} (pattern {@code switch}): the JDK
 *       itself generates bytecode for these call sites
 *       ({@code SwitchBootstraps.generateTypeSwitchSkeleton}); the same bytecode is generated
 *       here, with the lazily resolved enum constants resolved in line.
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
    private static final String OM = "Ljava/lang/runtime/ObjectMethods;";
    private static final String SWB = "Ljava/lang/runtime/SwitchBootstraps;";

    private Desugar() {}

    public static boolean handles(InvokeDynamicInstruction x) {
        String owner = x.bootstrapMethod().owner().descriptorString();
        return owner.equals(LMF) || owner.equals(SCF) || owner.equals(OM) || owner.equals(SWB);
    }

    /**
     * @param synthName internal name for the generated class
     * @param simpleName what {@code Class.getSimpleName()} returns for a class (by internal name)
     */
    public static Site site(String synthName, InvokeDynamicInstruction x,
                            java.util.function.Function<String, String> simpleName) throws Unsupported {
        String owner = x.bootstrapMethod().owner().descriptorString();
        String bsm = x.bootstrapMethod().methodName();
        if (owner.equals(SCF)) return concat(synthName, x, bsm);
        if (owner.equals(LMF)) return lambda(synthName, x, bsm);
        if (owner.equals(OM)) return objectMethods(synthName, x, bsm, simpleName);
        if (owner.equals(SWB)) return switchSite(synthName, x, bsm);
        throw new Unsupported("bootstrap method " + bsm);
    }

    // ---- signature-polymorphic methods ---------------------------------------------

    private static final ClassDesc CD_MemberName = ClassDesc.of("java.lang.invoke.MemberName");
    private static final ClassDesc CD_MHN = ClassDesc.of("java.lang.invoke.MethodHandleNatives");

    /** Push the Class object of a type ({@code ldc} cannot name a primitive type). */
    private static void pushClass(CodeBuilder cb, ClassDesc t) {
        if (t.isPrimitive()) {
            String d = t.descriptorString();
            String w = d.equals("V") ? "java/lang/Void" : wrapperOf(d.charAt(0));
            cb.getstatic(ClassDesc.ofInternalName(w), "TYPE", ConstantDescs.CD_Class);
        } else {
            cb.ldc(t);
        }
    }

    /**
     * A call {@code invokevirtual owner.name:desc} of a signature-polymorphic method (JVMS
     * 2.9.3) of {@code VarHandle} or {@code MethodHandle}.  The JVM links such a call the
     * first time it runs (JVMS 5.4.3.3; HotSpot: {@code SystemDictionary::find_method_handle_invoker}):
     * it makes the {@code MethodType} of the descriptor ({@code MethodHandleNatives.findMethodHandleType}),
     * asks {@code MethodHandleNatives.linkMethod} for the method to call instead (a static
     * method, as a {@code MemberName}) and an extra last argument for it (the appendix), and
     * from then on calls that method with the receiver, the arguments and the appendix.
     * The generated class does the same; the call itself is the native method {@code $linked}
     * (the model: {@code JVM.callMember}).
     * <p>For a call of {@code VarHandle} that the JDK links to its generic invoker (no method of
     * {@code VarHandleGuards} has the shape of the call), what {@code linkMethod} answers is the
     * entry point of bytecode the JDK generates from a lambda form, which in the model is null
     * (the model generates no bytecode: tools/rt, java.lang.invoke.ModelHandles).  The call is
     * then that form, run by the JDK's interpreter of lambda forms on the receiver, the
     * arguments and the appendix ({@code ModelLinkers.varHandle}), the arguments boxed and the
     * result unboxed by their basic types as the JDK's interpreter entry points do.  (Whether
     * the call has been linked is then whether its {@code MethodType} has been kept.)
     */
    public static Site polymorphic(String synthName, String callerClass, String owner, String name, String desc) {
        ClassDesc self = ClassDesc.ofInternalName(synthName);
        ClassDesc recv = ClassDesc.ofInternalName(owner);
        MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(desc);
        MethodTypeDesc callType = mt.insertParameterTypes(0, recv);
        MethodTypeDesc linkedType = callType.insertParameterTypes(callType.parameterCount(), ConstantDescs.CD_Object, CD_MemberName);
        boolean generic = owner.equals("java/lang/invoke/VarHandle");
        byte[] bytes = ClassFile.of().build(self, clb -> {
            clb.withFlags(ClassFile.ACC_FINAL | ClassFile.ACC_SUPER | ClassFile.ACC_SYNTHETIC);
            clb.withField("LINKER", CD_MemberName, ClassFile.ACC_PRIVATE | ClassFile.ACC_STATIC);
            clb.withField("APPENDIX", ConstantDescs.CD_Object, ClassFile.ACC_PRIVATE | ClassFile.ACC_STATIC);
            if (generic) clb.withField("TYPE", ConstantDescs.CD_MethodType, ClassFile.ACC_PRIVATE | ClassFile.ACC_STATIC);
            clb.withMethod("$linked", linkedType, ClassFile.ACC_STATIC | ClassFile.ACC_NATIVE, mb -> { });
            clb.withMethodBody("call", callType, ClassFile.ACC_STATIC, cb -> {
                int tmp = 0;
                for (ClassDesc p : callType.parameterList()) tmp += TypeKind.from(p).slotSize();
                Label have = cb.newLabel();
                if (generic) cb.getstatic(self, "TYPE", ConstantDescs.CD_MethodType).ifnonnull(have);
                else cb.getstatic(self, "LINKER", CD_MemberName).ifnonnull(have);
                cb.iconst_1().anewarray(ConstantDescs.CD_Object).astore(tmp);
                cb.ldc(ClassDesc.ofInternalName(callerClass)).iconst_5().ldc(recv).ldc(name);
                pushClass(cb, mt.returnType());
                cb.loadConstant(mt.parameterCount()).anewarray(ConstantDescs.CD_Class);
                for (int i = 0; i < mt.parameterCount(); i++) {
                    cb.dup().loadConstant(i);
                    pushClass(cb, mt.parameterType(i));
                    cb.aastore();
                }
                cb.invokestatic(CD_MHN, "findMethodHandleType", MethodTypeDesc.of(ConstantDescs.CD_MethodType,
                    ConstantDescs.CD_Class, ConstantDescs.CD_Class.arrayType()));
                if (generic) cb.dup().astore(tmp + 1);
                cb.aload(tmp);
                cb.invokestatic(CD_MHN, "linkMethod", MethodTypeDesc.of(CD_MemberName, ConstantDescs.CD_Class,
                    ConstantDescs.CD_int, ConstantDescs.CD_Class, ConstantDescs.CD_String, ConstantDescs.CD_Object,
                    ConstantDescs.CD_Object.arrayType()));
                cb.putstatic(self, "LINKER", CD_MemberName);
                cb.aload(tmp).iconst_0().aaload().putstatic(self, "APPENDIX", ConstantDescs.CD_Object);
                if (generic) cb.aload(tmp + 1).putstatic(self, "TYPE", ConstantDescs.CD_MethodType);
                cb.labelBinding(have);
                if (generic) {
                    Label linked = cb.newLabel();
                    cb.getstatic(self, "LINKER", CD_MemberName).ifnonnull(linked);
                    genericCall(cb, self, callType, mt.returnType());
                    cb.labelBinding(linked);
                }
                int slot = 0;
                for (ClassDesc p : callType.parameterList()) {
                    TypeKind k = TypeKind.from(p);
                    cb.loadLocal(k, slot);
                    slot += k.slotSize();
                }
                cb.getstatic(self, "APPENDIX", ConstantDescs.CD_Object).getstatic(self, "LINKER", CD_MemberName);
                cb.invokestatic(self, "$linked", linkedType);
                cb.return_(TypeKind.from(mt.returnType()));
            });
        });
        return new Site(synthName, "call", callType.descriptorString(), bytes);
    }

    private static final ClassDesc CD_ModelLinkers = ClassDesc.of("java.lang.invoke.ModelLinkers");

    /** The call through the generic linker form (see {@link #polymorphic}): box the receiver,
     *  the arguments and the appendix, run the form, unbox the result and return it. */
    private static void genericCall(CodeBuilder cb, ClassDesc self, MethodTypeDesc callType, ClassDesc ret) {
        int n = callType.parameterCount();
        cb.getstatic(self, "TYPE", ConstantDescs.CD_MethodType);
        cb.loadConstant(n + 1).anewarray(ConstantDescs.CD_Object);
        int slot = 0;
        for (int i = 0; i < n; i++) {
            ClassDesc p = callType.parameterType(i);
            TypeKind k = TypeKind.from(p);
            cb.dup().loadConstant(i).loadLocal(k, slot);
            slot += k.slotSize();
            if (p.isPrimitive()) {
                char c = p.descriptorString().charAt(0);
                box(cb, "ZBCS".indexOf(c) >= 0 ? 'I' : c);   // (by the basic type)
            }
            cb.aastore();
        }
        cb.dup().loadConstant(n).getstatic(self, "APPENDIX", ConstantDescs.CD_Object).aastore();
        cb.invokestatic(CD_ModelLinkers, "varHandle", MethodTypeDesc.of(ConstantDescs.CD_Object,
            ConstantDescs.CD_MethodType, ConstantDescs.CD_Object.arrayType()));
        char r = ret.descriptorString().charAt(0);
        switch (r) {
            case 'V' -> { cb.pop(); cb.return_(); return; }
            case 'Z', 'B', 'C', 'S', 'I' -> {
                cb.invokestatic(CD_ModelLinkers, "toInt", MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_Object));
                if (r == 'Z') cb.iconst_1().iand();
                else if (r == 'B') cb.i2b();
                else if (r == 'C') cb.i2c();
                else if (r == 'S') cb.i2s();
            }
            case 'J', 'F', 'D' -> {
                cb.checkcast(ClassDesc.ofInternalName(wrapperOf(r)));
                unbox(cb, wrapperOf(r), r);
            }
            default -> {
                if (!ret.equals(ConstantDescs.CD_Object)) cb.checkcast(ret);
            }
        }
        cb.return_(TypeKind.from(ret));
    }

    private static final ClassDesc CD_MethodHandle = ClassDesc.of("java.lang.invoke.MethodHandle");
    private static final ClassDesc CD_Invokers = ClassDesc.of("java.lang.invoke.Invokers");

    /**
     * A call {@code invokevirtual MethodHandle.invokeExact:desc} or {@code MethodHandle.invoke:desc}
     * (JVMS 5.4.3.3, the linking of a signature-polymorphic method; javadoc of
     * {@code MethodHandle}).  In HotSpot the call is linked to an invoker the JDK makes for the
     * type of the call site, which does what the generated method does:
     * <ul>
     *   <li>the receiver must not be null;
     *   <li>the {@code MethodType} of the descriptor is made once
     *       ({@code MethodHandleNatives.findMethodHandleType});
     *   <li>{@code invokeExact}: the handle's type must be that type
     *       ({@code Invokers.checkExactType}, which raises the {@code WrongMethodTypeException});
     *       {@code invoke}: the handle is adapted to it ({@code Invokers.checkGenericType}: {@code asType});
     *   <li>the handle is called with the arguments as they are ({@code MethodHandle.invokeBasic},
     *       in the model {@code ModelHandles.basic*}: tools/rt).
     * </ul>
     */
    public static Site handleInvoke(String synthName, String name, String desc) {
        ClassDesc self = ClassDesc.ofInternalName(synthName);
        MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(desc);
        MethodTypeDesc callType = mt.insertParameterTypes(0, CD_MethodHandle);
        boolean exact = name.equals("invokeExact");
        byte[] bytes = ClassFile.of().build(self, clb -> {
            clb.withFlags(ClassFile.ACC_FINAL | ClassFile.ACC_SUPER | ClassFile.ACC_SYNTHETIC);
            clb.withField("TYPE", ConstantDescs.CD_MethodType, ClassFile.ACC_PRIVATE | ClassFile.ACC_STATIC);
            clb.withMethodBody("call", callType, ClassFile.ACC_STATIC, cb -> {
                Label have = cb.newLabel();
                cb.aload(0).invokevirtual(ConstantDescs.CD_Object, "getClass", MethodTypeDesc.of(ConstantDescs.CD_Class)).pop();
                cb.getstatic(self, "TYPE", ConstantDescs.CD_MethodType).ifnonnull(have);
                pushClass(cb, mt.returnType());
                cb.loadConstant(mt.parameterCount()).anewarray(ConstantDescs.CD_Class);
                for (int i = 0; i < mt.parameterCount(); i++) {
                    cb.dup().loadConstant(i);
                    pushClass(cb, mt.parameterType(i));
                    cb.aastore();
                }
                cb.invokestatic(CD_MHN, "findMethodHandleType", MethodTypeDesc.of(ConstantDescs.CD_MethodType,
                    ConstantDescs.CD_Class, ConstantDescs.CD_Class.arrayType()));
                cb.putstatic(self, "TYPE", ConstantDescs.CD_MethodType);
                cb.labelBinding(have);
                cb.aload(0).getstatic(self, "TYPE", ConstantDescs.CD_MethodType);
                if (exact) {
                    cb.invokestatic(CD_Invokers, "checkExactType",
                        MethodTypeDesc.of(ConstantDescs.CD_void, CD_MethodHandle, ConstantDescs.CD_MethodType));
                    cb.aload(0);
                } else {
                    cb.invokestatic(CD_Invokers, "checkGenericType",
                        MethodTypeDesc.of(CD_MethodHandle, CD_MethodHandle, ConstantDescs.CD_MethodType));
                }
                int slot = 1;
                for (ClassDesc p : mt.parameterList()) {
                    TypeKind k = TypeKind.from(p);
                    cb.loadLocal(k, slot);
                    slot += k.slotSize();
                }
                cb.invokevirtual(CD_MethodHandle, "invokeBasic", mt);
                cb.return_(TypeKind.from(mt.returnType()));
            });
        });
        return new Site(synthName, "call", callType.descriptorString(), bytes);
    }

    // ---- records: ObjectMethods.bootstrap -------------------------------------------

    private static final ClassDesc CD_Objects = ClassDesc.of("java.util.Objects");

    /** The static method {@code hashCode(T)} the JDK uses for a component of this type (ObjectMethods.hasher). */
    private static void hashOf(CodeBuilder cb, ClassDesc t) {
        String d = t.descriptorString();
        if (d.length() == 1) {
            ClassDesc w = ClassDesc.ofInternalName(wrapperOf(d.charAt(0)));
            cb.invokestatic(w, "hashCode", MethodTypeDesc.of(ConstantDescs.CD_int, t));
        } else {
            cb.invokestatic(CD_Objects, "hashCode", MethodTypeDesc.of(ConstantDescs.CD_int, ConstantDescs.CD_Object));
        }
    }

    private static Site objectMethods(String synthName, InvokeDynamicInstruction x, String bsm,
                                      java.util.function.Function<String, String> simpleName) throws Unsupported {
        if (!bsm.equals("bootstrap")) throw new Unsupported("bootstrap method " + bsm);
        List<ConstantDesc> args = x.bootstrapArgs();
        if (args.size() < 2 || !(args.get(0) instanceof ClassDesc rec) || !(args.get(1) instanceof String names)) {
            throw new Unsupported("record method with unexpected bootstrap arguments");
        }
        List<DirectMethodHandleDesc> getters = new ArrayList<>();
        for (int i = 2; i < args.size(); i++) {
            if (!(args.get(i) instanceof DirectMethodHandleDesc g) || g.kind() != DirectMethodHandleDesc.Kind.GETTER
                || !g.owner().equals(rec)) {
                throw new Unsupported("record method whose component accessor is not a field of the record");
            }
            getters.add(g);
        }
        String method = x.name().stringValue();
        MethodTypeDesc type = x.typeSymbol();
        ClassDesc self = ClassDesc.ofInternalName(synthName);
        ClassDesc CD_boolean = ConstantDescs.CD_boolean;
        switch (method) {
            case "equals": {
                if (!type.equals(MethodTypeDesc.of(CD_boolean, rec, ConstantDescs.CD_Object))) throw new Unsupported("record equals of an unexpected type");
                // ObjectMethods.makeEquals: this == o, or o is an instance of the record class and
                // the components are equal, compared from the last one to the first
                byte[] bytes = ClassFile.of().build(self, clb -> {
                    clb.withFlags(ClassFile.ACC_FINAL | ClassFile.ACC_SUPER | ClassFile.ACC_SYNTHETIC);
                    clb.withMethodBody("equals", type, ClassFile.ACC_STATIC, cb -> {
                        Label notSame = cb.newLabel();
                        Label isInst = cb.newLabel();
                        cb.aload(0).aload(1).if_acmpne(notSame).iconst_1().ireturn();
                        cb.labelBinding(notSame).aload(1).instanceOf(rec).ifne(isInst).iconst_0().ireturn();
                        cb.labelBinding(isInst).aload(1).checkcast(rec).astore(2);
                        for (int i = getters.size() - 1; i >= 0; i--) {
                            DirectMethodHandleDesc g = getters.get(i);
                            ClassDesc ft = ClassDesc.ofDescriptor(g.lookupDescriptor());
                            Label equal = cb.newLabel();
                            cb.aload(0).getfield(rec, g.methodName(), ft).aload(2).getfield(rec, g.methodName(), ft);
                            switch (ft.descriptorString()) {
                                case "Z": case "B": case "S": case "C": case "I": cb.if_icmpeq(equal); break;
                                case "J": cb.lcmp().ifeq(equal); break;
                                case "F":
                                    cb.invokestatic(ClassDesc.of("java.lang.Float"), "compare", MethodTypeDesc.ofDescriptor("(FF)I")).ifeq(equal);
                                    break;
                                case "D":
                                    cb.invokestatic(ClassDesc.of("java.lang.Double"), "compare", MethodTypeDesc.ofDescriptor("(DD)I")).ifeq(equal);
                                    break;
                                default:
                                    cb.invokestatic(CD_Objects, "equals", MethodTypeDesc.of(CD_boolean, ConstantDescs.CD_Object,
                                        ConstantDescs.CD_Object)).ifne(equal);
                                    break;
                            }
                            cb.iconst_0().ireturn().labelBinding(equal);
                        }
                        cb.iconst_1().ireturn();
                    });
                });
                return new Site(synthName, "equals", type.descriptorString(), bytes);
            }
            case "hashCode": {
                if (!type.equals(MethodTypeDesc.of(ConstantDescs.CD_int, rec))) throw new Unsupported("record hashCode of an unexpected type");
                // ObjectMethods.makeHashCode: 0, then for each component in order: 31 * result + hash
                byte[] bytes = ClassFile.of().build(self, clb -> {
                    clb.withFlags(ClassFile.ACC_FINAL | ClassFile.ACC_SUPER | ClassFile.ACC_SYNTHETIC);
                    clb.withMethodBody("hashCode", type, ClassFile.ACC_STATIC, cb -> {
                        cb.iconst_0();
                        for (DirectMethodHandleDesc g : getters) {
                            ClassDesc ft = ClassDesc.ofDescriptor(g.lookupDescriptor());
                            cb.bipush(31).imul().aload(0).getfield(rec, g.methodName(), ft);
                            hashOf(cb, ft);
                            cb.iadd();
                        }
                        cb.ireturn();
                    });
                });
                return new Site(synthName, "hashCode", type.descriptorString(), bytes);
            }
            case "toString": {
                if (!type.equals(MethodTypeDesc.of(ConstantDescs.CD_String, rec))) throw new Unsupported("record toString of an unexpected type");
                String[] nameList = names.isEmpty() ? new String[0] : names.split(";");
                if (nameList.length != getters.size()) throw new Unsupported("record toString: name list and accessor list do not match");
                String simple = simpleName.apply(rec.descriptorString().substring(1, rec.descriptorString().length() - 1));
                if (simple == null) throw new Unsupported("record class not available");
                // ObjectMethods.makeToString: the concatenation Simple[name1=v1, name2=v2] by
                // StringConcatFactory; for a record without components, one string made at link time
                StringBuilder recipe = new StringBuilder(simple).append('[');
                List<ClassDesc> types = new ArrayList<>();
                for (int i = 0; i < nameList.length; i++) {
                    recipe.append(nameList[i]).append('=').append('\u0001');
                    if (i != nameList.length - 1) recipe.append(", ");
                    types.add(ClassDesc.ofDescriptor(getters.get(i).lookupDescriptor()));
                }
                recipe.append(']');
                final String rcp = recipe.toString();
                byte[] bytes = ClassFile.of().build(self, clb -> {
                    clb.withFlags(ClassFile.ACC_FINAL | ClassFile.ACC_SUPER | ClassFile.ACC_SYNTHETIC);
                    if (getters.isEmpty()) clb.withField("CONSTANT", ConstantDescs.CD_String, ClassFile.ACC_PRIVATE | ClassFile.ACC_STATIC);
                    clb.withMethodBody("toString", type, ClassFile.ACC_STATIC, cb -> {
                        if (getters.isEmpty()) {
                            Label have = cb.newLabel();
                            cb.getstatic(self, "CONSTANT", ConstantDescs.CD_String).ifnonnull(have);
                            cb.new_(CD_SB).dup().invokespecial(CD_SB, "<init>", MethodTypeDesc.ofDescriptor("()V"));
                            cb.ldc(rcp).invokevirtual(CD_SB, "append", MethodTypeDesc.of(CD_SB, ConstantDescs.CD_String));
                            cb.invokevirtual(CD_SB, "toString", MethodTypeDesc.of(ConstantDescs.CD_String));
                            cb.putstatic(self, "CONSTANT", ConstantDescs.CD_String);
                            cb.labelBinding(have).getstatic(self, "CONSTANT", ConstantDescs.CD_String).areturn();
                        } else {
                            emitConcat(cb, rcp, List.of(), types,
                                i -> cb.aload(0).getfield(rec, getters.get(i).methodName(), types.get(i)));
                            cb.areturn();
                        }
                    });
                });
                return new Site(synthName, "toString", type.descriptorString(), bytes);
            }
            default:
                throw new Unsupported("record method " + method);
        }
    }

    // ---- pattern switch: SwitchBootstraps -------------------------------------------

    /** An enum constant used as a case label: {@code EnumDesc.of(ClassDesc, name)}. */
    private record EnumLabel(ClassDesc cls, String name) {}

    private static final ClassDesc CD_Enum = ClassDesc.of("java.lang.Enum");
    private static final ClassDesc CD_Number = ClassDesc.of("java.lang.Number");
    private static final ClassDesc CD_Character = ClassDesc.of("java.lang.Character");

    /** A dynamic constant {@code ClassDesc.of(name)} / {@code ClassDesc.ofDescriptor(d)} as javac writes it, or null. */
    private static ClassDesc classDescConstant(ConstantDesc c) {
        if (c instanceof ClassDesc cd) return cd;
        if (!(c instanceof java.lang.constant.DynamicConstantDesc<?> d)) return null;
        if (!d.bootstrapMethod().owner().descriptorString().equals("Ljava/lang/invoke/ConstantBootstraps;")
            || !d.bootstrapMethod().methodName().equals("invoke")) return null;
        ConstantDesc[] a = d.bootstrapArgs();
        if (a.length != 2 || !(a[0] instanceof DirectMethodHandleDesc mh) || !(a[1] instanceof String s)) return null;
        if (!mh.owner().descriptorString().equals("Ljava/lang/constant/ClassDesc;")) return null;
        try {
            if (mh.methodName().equals("of")) return ClassDesc.of(s);
            if (mh.methodName().equals("ofDescriptor")) return ClassDesc.ofDescriptor(s);
        } catch (IllegalArgumentException e) {
            return null;
        }
        return null;
    }

    /** A dynamic constant {@code EnumDesc.of(classDesc, name)} as javac writes it, or null. */
    private static EnumLabel enumLabel(ConstantDesc c) {
        if (!(c instanceof java.lang.constant.DynamicConstantDesc<?> d)) return null;
        if (!d.bootstrapMethod().owner().descriptorString().equals("Ljava/lang/invoke/ConstantBootstraps;")
            || !d.bootstrapMethod().methodName().equals("invoke")) return null;
        ConstantDesc[] a = d.bootstrapArgs();
        if (a.length != 3 || !(a[0] instanceof DirectMethodHandleDesc mh) || !(a[2] instanceof String name)) return null;
        if (!mh.owner().descriptorString().equals("Ljava/lang/Enum$EnumDesc;") || !mh.methodName().equals("of")) return null;
        ClassDesc cls = classDescConstant(a[1]);
        return cls == null || cls.isPrimitive() || cls.isArray() ? null : new EnumLabel(cls, name);
    }

    private static Site switchSite(String synthName, InvokeDynamicInstruction x, String bsm) throws Unsupported {
        MethodTypeDesc type = x.typeSymbol();
        if (type.parameterCount() != 2 || !type.returnType().descriptorString().equals("I")
            || !type.parameterType(1).descriptorString().equals("I")) {
            throw new Unsupported("pattern switch with an unexpected call-site type");
        }
        ClassDesc selector = type.parameterType(0);
        if (selector.descriptorString().equals("V")) throw new Unsupported("pattern switch on void");
        if (selector.isPrimitive() && !bsm.equals("typeSwitch")) throw new Unsupported("enum switch on a primitive type");
        List<Object> labels = new ArrayList<>();
        boolean constantsOnly = true;
        for (ConstantDesc c : x.bootstrapArgs()) {
            if (bsm.equals("enumSwitch")) {
                // SwitchBootstraps.convertEnumConstants
                if (c instanceof ClassDesc cd) {
                    if (!cd.equals(selector)) throw new Unsupported("enum switch with a class label that is not the enum class");
                    labels.add(cd);
                    constantsOnly = false;
                } else if (c instanceof String s) {
                    labels.add(new EnumLabel(selector, s));
                } else {
                    throw new Unsupported("enum switch with a label that is neither a name nor a class");
                }
            } else if (bsm.equals("typeSwitch")) {
                EnumLabel e = enumLabel(c);
                if (e != null) {
                    labels.add(e);
                } else if (c instanceof ClassDesc cd) {
                    if (cd.descriptorString().equals("V")) throw new Unsupported("pattern switch with the label void");
                    labels.add(cd);
                } else if (c instanceof String || c instanceof Integer || c instanceof Long || c instanceof Float || c instanceof Double) {
                    labels.add(c);
                } else if (c instanceof java.lang.constant.DynamicConstantDesc<?> d
                        && d.bootstrapMethod().owner().descriptorString().equals("Ljava/lang/invoke/ConstantBootstraps;")
                        && d.bootstrapMethod().methodName().equals("primitiveClass")
                        && d.constantName().length() == 1 && PRIMS.contains(d.constantName())) {
                    // (a primitive type as a label: the dynamic constant that is its Class object)
                    labels.add(ClassDesc.ofDescriptor(d.constantName()));
                } else if (c instanceof java.lang.constant.DynamicConstantDesc<?> d
                        && d.bootstrapMethod().owner().descriptorString().equals("Ljava/lang/invoke/ConstantBootstraps;")
                        && d.bootstrapMethod().methodName().equals("getStaticFinal") && d.bootstrapArgs().length == 0
                        && d.constantType().equals(ConstantDescs.CD_Boolean)
                        && (d.constantName().equals("TRUE") || d.constantName().equals("FALSE"))) {
                    // (true and false as labels: Boolean.TRUE and Boolean.FALSE)
                    labels.add(Boolean.valueOf(d.constantName().equals("TRUE")));
                } else {
                    throw new Unsupported("pattern switch with a label of an unexpected kind (a preview feature?)");
                }
            } else {
                throw new Unsupported("bootstrap method " + bsm);
            }
        }
        boolean mapped = bsm.equals("enumSwitch") && !labels.isEmpty() && constantsOnly;
        ClassDesc self = ClassDesc.ofInternalName(synthName);
        byte[] bytes = ClassFile.of().build(self, clb -> {
            clb.withFlags(ClassFile.ACC_FINAL | ClassFile.ACC_SUPER | ClassFile.ACC_SYNTHETIC);
            clb.withMethodBody("typeSwitch", type, ClassFile.ACC_STATIC, cb -> {
                if (mapped) {
                    // SwitchBootstraps.mappedEnumSwitch: null -> -1; from label 0: the first label named
                    // like the constant at the selector's ordinal; otherwise the general switch
                    Label nonNull = cb.newLabel();
                    Label general = cb.newLabel();
                    cb.aload(0).ifnonnull(nonNull).iconst_m1().ireturn();
                    cb.labelBinding(nonNull).iload(1).ifne(general);
                    ClassDesc jla = ClassDesc.of("jdk.internal.access.JavaLangAccess");
                    cb.invokestatic(ClassDesc.of("jdk.internal.access.SharedSecrets"), "getJavaLangAccess", MethodTypeDesc.of(jla));
                    cb.ldc(selector).invokeinterface(jla, "getEnumConstantsShared",
                        MethodTypeDesc.of(CD_Enum.arrayType(), ConstantDescs.CD_Class));
                    cb.aload(0).invokevirtual(CD_Enum, "ordinal", MethodTypeDesc.of(ConstantDescs.CD_int)).aaload();
                    cb.invokevirtual(CD_Enum, "name", MethodTypeDesc.of(ConstantDescs.CD_String)).astore(2);
                    for (int i = 0; i < labels.size(); i++) {
                        Label next = cb.newLabel();
                        cb.ldc(((EnumLabel) labels.get(i)).name()).aload(2);
                        cb.invokestatic(CD_Objects, "equals", MethodTypeDesc.of(ConstantDescs.CD_boolean, ConstantDescs.CD_Object,
                            ConstantDescs.CD_Object)).ifeq(next);
                        cb.loadConstant(i).ireturn().labelBinding(next);
                    }
                    cb.loadConstant(labels.size()).ireturn();
                    cb.labelBinding(general);
                }
                if (selector.isPrimitive()) {
                    // (SwitchBootstraps makes a method of (Object, int) and adapts it to the call
                    // site: the value arrives boxed.  Here the method is of the call site's type
                    // and boxes it itself.)
                    TypeKind k = TypeKind.from(selector);
                    ClassDesc w = WRAPPERS[primIndex(selector)];
                    cb.loadLocal(k, 0).invokestatic(w, "valueOf", MethodTypeDesc.of(w, selector)).astore(k.slotSize() + 1);
                    typeSwitch(cb, selector, labels, k.slotSize() + 1, k.slotSize(), k.slotSize() + 2);
                } else {
                    typeSwitch(cb, selector, labels, 0, 1, 2);
                }
            });
        });
        return new Site(synthName, "typeSwitch", type.descriptorString(), bytes);
    }

    // The primitive types and their wrappers, as sun.invoke.util.Wrapper has them.
    private static final String PRIMS = "ZBSCIJFD";
    private static final ClassDesc[] WRAPPERS = {
        ConstantDescs.CD_Boolean, ConstantDescs.CD_Byte, ConstantDescs.CD_Short, ConstantDescs.CD_Character,
        ConstantDescs.CD_Integer, ConstantDescs.CD_Long, ConstantDescs.CD_Float, ConstantDescs.CD_Double};
    // Wrapper.numericClass and Wrapper.superClasses: byte 1, char 2, short 4, int 8, long 16, float 32, double 64
    private static final int[] NUMERIC_CLASS = {0, 1, 4, 2, 8, 16, 32, 64};
    private static final int[] SUPER_CLASSES = {0, 1 | 4 | 8 | 16 | 32 | 64, 4 | 8 | 16 | 32 | 64, 2 | 8 | 16 | 32 | 64, 8 | 16 | 32 | 64, 16 | 32 | 64, 32 | 64, 64};

    /** The place of a primitive type in {@link #PRIMS}; -1 for any other type. */
    private static int primIndex(ClassDesc c) {
        return c.isPrimitive() ? PRIMS.indexOf(c.descriptorString()) : -1;
    }

    private static int wrapperIndex(ClassDesc c) {
        for (int i = 0; i < WRAPPERS.length; i++) if (WRAPPERS[i].equals(c)) return i;
        return -1;
    }

    /** Wrapper.asPrimitiveType: the primitive type of a wrapper class; any other type itself. */
    private static ClassDesc asPrimitive(ClassDesc c) {
        int w = wrapperIndex(c);
        return w < 0 ? c : ClassDesc.ofDescriptor(PRIMS.substring(w, w + 1));
    }

    /** SwitchBootstraps.unconditionalExactnessCheck. */
    private static boolean unconditionallyExact(ClassDesc selector, ClassDesc target) {
        int s = primIndex(selector), t = primIndex(target);
        if (s >= 0 && target.equals(WRAPPERS[s])) return true;
        if (selector.equals(target)) return true;
        if (s < 0 || t < 0) return false;
        boolean strictSubRange = (SUPER_CLASSES[s] & NUMERIC_CLASS[t]) != 0 && s != t;
        String st = selector.descriptorString() + target.descriptorString();
        return strictSubRange && !(st.equals("BC") || st.equals("IF") || st.equals("JD") || st.equals("JF"));
    }

    /** SwitchBootstraps.isNotValidPair (for a label that is a class). */
    private static boolean notValidPair(ClassDesc selector, ClassDesc label) {
        boolean boolLabel = label.descriptorString().equals("Z") || label.equals(ConstantDescs.CD_Boolean);
        boolean boolSelector = selector.descriptorString().equals("Z");
        return (boolSelector && !boolLabel) || (!boolSelector && selector.isPrimitive() && boolLabel);
    }

    private static final String[] PRIM_NAMES = {"Boolean", "Byte", "Short", "Char", "Int", "Long", "Float", "Double"};

    /**
     * Mirror of {@code SwitchBootstraps.generateTypeSwitchSkeleton}.  Locals: {@code sel} the
     * selector (an object: a primitive selector boxed), {@code idx} the restart index, {@code tmp}
     * free.
     */
    private static void typeSwitch(CodeBuilder cb, ClassDesc selector, List<Object> labels, int sel, int idx0, int tmp) {
        int n = labels.size();
        cb.iload(idx0).loadConstant(n + 1)
            .invokestatic(CD_Objects, "checkIndex", MethodTypeDesc.ofDescriptor("(II)I")).pop().aload(sel);
        Label nonNull = cb.newLabel();
        cb.ifnonnull(nonNull).iconst_m1().ireturn().labelBinding(nonNull);
        if (n == 0) {
            cb.loadConstant(0).ireturn();
            return;
        }
        cb.iload(idx0);
        Label dflt = cb.newLabel();
        Label[] caseTargets = new Label[n];
        Label[] caseNext = new Label[n];
        List<java.lang.classfile.instruction.SwitchCase> cases = new ArrayList<>();
        Object last = null;
        for (int idx = n - 1; idx >= 0; idx--) {
            Object cur = labels.get(idx);
            caseTargets[idx] = cb.newLabel();
            // a label equal to the next one fails when that one fails: skip past it
            caseNext[idx] = last == null ? dflt : last.equals(cur) ? caseNext[idx + 1] : caseTargets[idx + 1];
            last = cur;
        }
        for (int idx = 0; idx < n; idx++) cases.add(java.lang.classfile.instruction.SwitchCase.of(idx, caseTargets[idx]));
        cb.tableswitch(0, n - 1, dflt, cases);
        for (int idx = 0; idx < n; idx++) {
            Label next = caseNext[idx];
            Object label = labels.get(idx);
            cb.labelBinding(caseTargets[idx]);
            if (label instanceof ClassDesc cd) {
                if (notValidPair(selector, cd)) {
                    cb.goto_(next);
                    continue;
                } else if (unconditionallyExact(selector, cd)) {
                    // (the selector's own type, or one every value of it converts to exactly:
                    // always a match; the selector is not null)
                } else if (cd.isPrimitive()) {
                    ClassDesc from = asPrimitive(selector);
                    if (!selector.isPrimitive() && wrapperIndex(selector) < 0) {
                        // Object o: o instanceof float  <=>  o instanceof Float
                        cb.aload(sel).instanceOf(WRAPPERS[primIndex(cd)]).ifeq(next);
                    } else if (!unconditionallyExact(from, cd)) {
                        // int i or Integer i: i instanceof float  <=>  the conversion is exact
                        String f = from.descriptorString();
                        boolean wide = f.equals("J") || f.equals("F") || f.equals("D");
                        Label notNumber = cb.newLabel();
                        cb.aload(sel).instanceOf(CD_Number);
                        if (wide) cb.ifeq(next); else cb.ifeq(notNumber);
                        cb.aload(sel).checkcast(CD_Number);
                        if (f.equals("J")) {
                            cb.invokevirtual(CD_Number, "longValue", MethodTypeDesc.of(ConstantDescs.CD_long));
                        } else if (f.equals("F")) {
                            cb.invokevirtual(CD_Number, "floatValue", MethodTypeDesc.of(ConstantDescs.CD_float));
                        } else if (f.equals("D")) {
                            cb.invokevirtual(CD_Number, "doubleValue", MethodTypeDesc.of(ConstantDescs.CD_double));
                        } else {
                            Label compare = cb.newLabel();
                            cb.invokevirtual(CD_Number, "intValue", MethodTypeDesc.of(ConstantDescs.CD_int)).goto_(compare);
                            cb.labelBinding(notNumber).aload(sel).instanceOf(CD_Character).ifeq(next);
                            cb.aload(sel).checkcast(CD_Character).invokevirtual(CD_Character, "charValue", MethodTypeDesc.of(ConstantDescs.CD_char));
                            cb.labelBinding(compare);
                        }
                        // SwitchBootstraps.TypePairs: from byte, short and char as from int
                        int fromIdx = wide ? primIndex(from) : PRIMS.indexOf('I');
                        ClassDesc fromType = ClassDesc.ofDescriptor(PRIMS.substring(fromIdx, fromIdx + 1));
                        cb.invokestatic(ClassDesc.of("java.lang.runtime.ExactConversionsSupport"),
                            "is" + PRIM_NAMES[fromIdx] + "To" + PRIM_NAMES[primIndex(cd)] + "Exact",
                            MethodTypeDesc.of(ConstantDescs.CD_boolean, fromType)).ifeq(next);
                    }
                } else {
                    cb.aload(sel).instanceOf(cd).ifeq(next);
                }
            } else if (label instanceof EnumLabel e) {
                // SwitchBootstraps.ResolvedEnumLabels.test: an enum of the label's class that is the
                // constant Enum.valueOf finds under the label's name (none: no match)
                cb.aload(sel).instanceOf(CD_Enum).ifeq(next);
                cb.aload(sel).checkcast(CD_Enum).invokevirtual(CD_Enum, "getDeclaringClass", MethodTypeDesc.of(ConstantDescs.CD_Class));
                cb.ldc(e.cls()).if_acmpne(next);
                cb.trying(
                    b -> b.ldc(e.cls()).ldc(e.name()).invokestatic(CD_Enum, "valueOf",
                        MethodTypeDesc.of(CD_Enum, ConstantDescs.CD_Class, ConstantDescs.CD_String)).astore(tmp),
                    c -> c.catching(ClassDesc.of("java.lang.IllegalArgumentException"), h -> h.pop().goto_(next)));
                cb.aload(tmp).aload(sel).if_acmpne(next);
            } else if (label instanceof String s) {
                cb.ldc(s).aload(sel).invokevirtual(ConstantDescs.CD_Object, "equals",
                    MethodTypeDesc.of(ConstantDescs.CD_boolean, ConstantDescs.CD_Object)).ifeq(next);
            } else if (label instanceof Integer) {
                Label compare = cb.newLabel();
                Label notNumber = cb.newLabel();
                cb.aload(sel).instanceOf(CD_Number).ifeq(notNumber);
                cb.aload(sel).checkcast(CD_Number).invokevirtual(CD_Number, "intValue", MethodTypeDesc.of(ConstantDescs.CD_int)).goto_(compare);
                cb.labelBinding(notNumber).aload(sel).instanceOf(CD_Character).ifeq(next);
                cb.aload(sel).checkcast(CD_Character).invokevirtual(CD_Character, "charValue", MethodTypeDesc.of(ConstantDescs.CD_char));
                cb.labelBinding(compare).loadConstant((Integer) label).if_icmpne(next);
            } else {
                // a constant of long, float, double or boolean: equal to the boxed selector
                // (Long.equals, ...)
                ClassDesc w = label instanceof Long ? ConstantDescs.CD_Long : label instanceof Float ? ConstantDescs.CD_Float
                    : label instanceof Double ? ConstantDescs.CD_Double : ConstantDescs.CD_Boolean;
                if (label instanceof Boolean b) cb.loadConstant(b ? 1 : 0); else cb.loadConstant((ConstantDesc) label);
                cb.invokestatic(w, "valueOf", MethodTypeDesc.of(w, asPrimitive(w)));
                cb.aload(sel).invokevirtual(ConstantDescs.CD_Object, "equals",
                    MethodTypeDesc.of(ConstantDescs.CD_boolean, ConstantDescs.CD_Object)).ifeq(next);
            }
            cb.loadConstant(idx).ireturn();
        }
        cb.labelBinding(dflt).loadConstant(n).ireturn();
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
                int[] slots = new int[type.parameterCount()];
                int slot = 0;
                for (int i = 0; i < slots.length; i++) {
                    slots[i] = slot;
                    slot += TypeKind.from(type.parameterType(i)).slotSize();
                }
                emitConcat(cb, rec, consts, type.parameterList(),
                    i -> cb.loadLocal(TypeKind.from(type.parameterType(i)), slots[i]));
                cb.areturn();
            });
        });
        return new Site(synthName, "concat", type.descriptorString(), bytes);
    }

    /**
     * Leaves on the stack the string a {@code StringConcatFactory} recipe denotes: \u0001 stands
     * for the next argument ({@code load} pushes argument {@code i}), \u0002 for the next constant.
     */
    private static void emitConcat(CodeBuilder cb, String rec, List<String> consts, List<ClassDesc> types,
                                   java.util.function.IntConsumer load) {
        cb.new_(CD_SB).dup().invokespecial(CD_SB, "<init>", MethodTypeDesc.ofDescriptor("()V"));
        StringBuilder lit = new StringBuilder();
        int arg = 0;
        int con = 0;
        for (int i = 0; i < rec.length(); i++) {
            char ch = rec.charAt(i);
            if (ch == '\u0002') {
                lit.append(consts.get(con++));
            } else if (ch == '\u0001') {
                appendLiteral(cb, lit);
                load.accept(arg);
                cb.invokevirtual(CD_SB, "append", MethodTypeDesc.of(CD_SB, appendParam(types.get(arg))));
                arg++;
            } else {
                lit.append(ch);
            }
        }
        appendLiteral(cb, lit);
        cb.invokevirtual(CD_SB, "toString", MethodTypeDesc.of(ConstantDescs.CD_String));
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
