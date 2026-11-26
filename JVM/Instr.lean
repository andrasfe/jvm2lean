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
  | ldc_str (s : String)
  | iload (n : Nat) | lload (n : Nat) | aload (n : Nat)
  | istore (n : Nat) | lstore (n : Nat) | astore (n : Nat)
  | iinc (n : Nat) (c : I32)
  | pop | pop2 | dup | dup_x1 | dup_x2 | dup2 | dup2_x1 | dup2_x2 | swap
  | iadd | isub | imul | idiv | irem | ineg
  | ishl | ishr | iushr | iand | ior | ixor
  | ladd | lsub | lmul | ldiv | lrem | lneg
  | lshl | lshr | lushr | land | lor | lxor
  | i2l | l2i | i2b | i2c | i2s
  | lcmp
  | if_ (c : Cond) (target : Nat)
  | if_icmp (c : Cond) (target : Nat)
  | if_acmp (eq : Bool) (target : Nat)
  | ifnull (target : Nat) | ifnonnull (target : Nat)
  | goto (target : Nat)
  | tableswitch (cases : List (I32 × Nat)) (default : Nat)
  | lookupswitch (cases : List (I32 × Nat)) (default : Nat)
  | ireturn (k : ElemKind) | lreturn | areturn | return_
  | invokestatic (m : Nat) (nargs : Nat) (ret : RetTy)
  | newarray (k : ElemKind) | newarray_long
  | arraylength
  | iaload | laload | baload | caload | saload
  | iastore | lastore | bastore | castore | sastore
  | new_exn (cls : String)
  | init_exn (withMsg : Bool)
  | athrow
  | unsupported (what : String)
deriving DecidableEq, Repr, Inhabited

/-- A method body. -/
structure Method where
  /-- `owner.name:descriptor`, for diagnostics only. -/
  name : String
  maxLocals : Nat
  code : Array Instr
deriving Repr, Inhabited

/-- A program: method id ↦ method. -/
abbrev Program := Nat → Option Method

end JVM
