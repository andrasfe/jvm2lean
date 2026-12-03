package java.lang.invoke;

/**
 * A call of a {@code VarHandle} method that the JDK links to its generic invoker.  A JVM links
 * a signature-polymorphic call of {@code VarHandle} by asking {@code MethodHandleNatives.linkMethod}
 * (JVMS §5.4.3.3); the JDK answers with a method of {@code VarHandleGuards} if it has one for the
 * shape of the call, and otherwise with the entry point of the generic linker form it makes for
 * the call's type ({@code Invokers.varHandleInvokeLinkerMethod}: the bytecode the JDK generates
 * from that lambda form).  The model generates no bytecode (tools/rt: {@link ModelHandles}), so
 * that entry point is null; the call site (the converter: Desugar.polymorphic) then calls
 * {@link #varHandle}, which runs the same form with the JDK's interpreter of lambda forms.  This
 * class exists only in the model (scripts/build_tools.sh).
 *
 * <p>What you trust: as for {@link ModelHandles}, that the JDK's interpreter of a lambda form
 * computes what the bytecode the JDK generates from it computes.
 */
public final class ModelLinkers {
    private ModelLinkers() { }

    /**
     * The generic linker form for the call type {@code type} (the type of the call site without
     * the receiver), run on {@code args}: the {@code VarHandle}, the arguments boxed by their
     * basic types (an {@code int} for {@code boolean}, {@code byte}, {@code char}, {@code short}),
     * and the access descriptor (the appendix of the linking).  The result boxed by its basic
     * type (null for {@code void}).
     */
    public static Object varHandle(MethodType type, Object[] args) throws Throwable {
        // (linkMethod made the form and kept it with the basic type: Invokers.varHandleMethodGenericLinkerHandleForm)
        LambdaForm form = type.basicType().form().cachedLambdaForm(MethodTypeForm.LF_VH_GEN_LINKER);
        if (form == null) throw new InternalError("no generic linker form for " + type);
        return form.interpretWithArguments(args);
    }

    /** The {@code int} an interpreted form returns for a result of basic type {@code int}. */
    public static int toInt(Object o) {
        if (o instanceof Integer i) return i;
        if (o instanceof Boolean b) return b ? 1 : 0;
        if (o instanceof Character c) return c;
        if (o instanceof Byte b) return b;
        if (o instanceof Short s) return s;
        throw new InternalError("not an int: " + o);
    }
}
