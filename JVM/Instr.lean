/-
  JVM/Instr.lean — the modelled instruction set.

  TRUSTED.  One constructor per JVM mnemonic (JVMS §6.5), with these
  normalisations performed by the transcriber:
    * operands are resolved (`iconst_3`, `bipush 3`, `sipush 3`, `ldc 3` all become `iconst 3`);
    * branch targets are instruction indices instead of byte offsets;
    * `tableswitch` is given as explicit (key, target) pairs;
    * `invokestatic` carries the callee's method id, its argument count and return kind;
    * `ireturn` carries the declared return type of its method (`boolean`, `byte`, `char`,
      `short` or `int`), because JVMS §6.5 makes the returned value depend on it;
    * `fconst`/`dconst` carry the constant's bit pattern (a NaN constant: the canonical NaN);
    * `newarray` is split by storage: `newarray k` (32-bit kinds), `newarray_long`, `newarray_double`;
    * `new C` / `invokespecial C.<init>` appear only for the modelled exception classes
      (`new_exn`, `init_exn`).
  Every other instruction is transcribed as `unsupported` and executing it yields
  `Outcome.unsupported`.
-/
import JVM.Basic

namespace JVM

inductive Instr where
  | nop
  | aconst_null
  | iconst (v : I32)
  | lconst (v : I64)
  | fconst (v : F32)
  | dconst (v : F64)
  | ldc_str (s : String)
  | iload (n : Nat) | lload (n : Nat) | fload (n : Nat) | dload (n : Nat) | aload (n : Nat)
  | istore (n : Nat) | lstore (n : Nat) | fstore (n : Nat) | dstore (n : Nat) | astore (n : Nat)
  | iinc (n : Nat) (c : I32)
  | pop | pop2 | dup | dup_x1 | dup_x2 | dup2 | dup2_x1 | dup2_x2 | swap
  | iadd | isub | imul | idiv | irem | ineg
  | ishl | ishr | iushr | iand | ior | ixor
  | ladd | lsub | lmul | ldiv | lrem | lneg
  | lshl | lshr | lushr | land | lor | lxor
  | fadd | fsub | fmul | fdiv | frem | fneg
  | dadd | dsub | dmul | ddiv | drem | dneg
  | i2l | l2i | i2b | i2c | i2s
  | i2f | i2d | l2f | l2d | f2i | f2l | f2d | d2i | d2l | d2f
  | lcmp | fcmpl | fcmpg | dcmpl | dcmpg
  | if_ (c : Cond) (target : Nat)
  | if_icmp (c : Cond) (target : Nat)
  | if_acmp (eq : Bool) (target : Nat)
  | ifnull (target : Nat) | ifnonnull (target : Nat)
  | goto (target : Nat)
  | tableswitch (cases : List (I32 × Nat)) (default : Nat)
  | lookupswitch (cases : List (I32 × Nat)) (default : Nat)
  | ireturn (k : ElemKind) | lreturn | freturn | dreturn | areturn | return_
  | invokestatic (m : Nat) (nargs : Nat) (ret : RetTy)
  | newarray (k : ElemKind) | newarray_long | newarray_double
  | arraylength
  | iaload | laload | faload | daload | baload | caload | saload
  | iastore | lastore | fastore | dastore | bastore | castore | sastore
  | new_exn (cls : String)
  | init_exn (withMsg : Bool)
  | athrow
  | unsupported (what : String)
deriving DecidableEq, Repr, Inhabited

/-- A method. -/
structure Method where
  /-- `owner.name:descriptor`. Identifies a native method; otherwise for diagnostics only. -/
  name : String
  maxLocals : Nat
  code : Array Instr
  /-- A native method has no code: its behaviour is `JVM.nativeCall name` (see `JVM/Native.lean`). -/
  native : Bool := false
deriving Repr, Inhabited

/-- A program: method id ↦ method. -/
abbrev Program := Nat → Option Method

end JVM
