/-
  JVM/Basic.lean — values, heap and frames of the JVM model.

  This file is part of the TRUSTED base: everything proved about a Java method
  is a statement about these definitions.  Keep it small and literal.
-/
import JVM.Float

namespace JVM

/-- Java `int` (and `boolean`, `byte`, `short`, `char` on the operand stack): 32-bit two's complement. -/
abbrev I32 := BitVec 32
/-- Java `long`: 64-bit two's complement. -/
abbrev I64 := BitVec 64

/-- A reference: `null` or a heap address. -/
inductive Ref where
  | null
  | addr (a : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A JVM value as it appears in a local variable slot or on the operand stack.
    A `long` occupies ONE entry here (the JVMS "category 2" distinction is kept
    only where an instruction's behaviour depends on it: `pop2`, `dup2`, ...). -/
inductive Value where
  | int (v : I32)
  | long (v : I64)
  /-- A `float`, as its IEEE 754 bit pattern (see `JVM/Float.lean`). -/
  | float (v : F32)
  /-- A `double`, as its IEEE 754 bit pattern. Like a `long` it occupies one entry here. -/
  | double (v : F64)
  | ref (r : Ref)
  /-- An interned `String` constant produced by `ldc`. No string operation is modelled. -/
  | str (s : String)
  /-- An unusable slot: an unassigned local, or the second slot of a `long`. -/
  | top
deriving DecidableEq, Repr, Inhabited

/-- Component kind of an array with 32-bit storage: the kinds loaded as `int`, and `float`. -/
inductive ElemKind where
  | bool | byte | char | short | int | float
deriving DecidableEq, Repr, Inhabited

/-- Detail message of an exception. `unspecified` is used for exceptions raised by
    the JVM itself (e.g. division by zero): the JVMS does not fix their message. -/
inductive Msg where
  | unspecified
  | none
  | some (s : String)
deriving DecidableEq, Repr, Inhabited

/-- What we observe about a thrown exception: its class (internal name) and message. -/
structure Exn where
  cls : String
  msg : Msg
deriving DecidableEq, Repr, Inhabited

/-- A heap object. Arrays store `int`-like elements already normalised to `I32`
    (a `byte[]` element is sign-extended, a `char[]` element zero-extended, ...);
    a `float[]` stores bit patterns. `larr dbl` is a `long[]` (`dbl = false`) or a
    `double[]` (`dbl = true`, bit patterns). -/
inductive HeapObj where
  | iarr (k : ElemKind) (data : Array I32)
  | larr (dbl : Bool) (data : Array I64)
  /-- Result of `new C` before the constructor ran (C a modelled exception class). -/
  | uninit (cls : String)
  /-- An initialised exception object. -/
  | exn (cls : String) (msg : Msg)
deriving DecidableEq, Repr, Inhabited

/-- The heap: object at address `a` is `h[a]`. Allocation appends. -/
abbrev Heap := Array HeapObj

namespace Heap
/-- Allocate `o`; its address is `h.size`. -/
def alloc (h : Heap) (o : HeapObj) : Heap := h.push o
def get? (h : Heap) (a : Nat) : Option HeapObj := h[a]?
def put (h : Heap) (a : Nat) (o : HeapObj) : Heap := h.setIfInBounds a o
end Heap

/-- An activation record of one method. `pc` is an instruction index (not a byte offset). -/
structure Frame where
  pc : Nat
  locals : List Value
  stack : List Value
deriving DecidableEq, Repr, Inhabited

/-- Read local slot `n` (`top` if out of range). -/
def getLocal : List Value → Nat → Value
  | [], _ => .top
  | v :: _, 0 => v
  | _ :: vs, n+1 => getLocal vs n

/-- Write local slot `n` (no effect if out of range). -/
def setLocal : List Value → Nat → Value → List Value
  | [], _, _ => []
  | _ :: vs, 0, x => x :: vs
  | v :: vs, n+1, x => v :: setLocal vs n x

/-- How a method terminates. -/
inductive Outcome where
  /-- Normal return (`none` for `void`) with the final heap. -/
  | returned (v : Option Value) (h : Heap)
  /-- An exception left the method uncaught. -/
  | threw (e : Exn) (h : Heap)
  /-- Execution reached a Java/JDK feature outside this model. NOTHING is claimed
      about what the real JVM does from here on. -/
  | unsupported (what : String)
  /-- The state is ill-typed (cannot happen for bytecode accepted by the JVM verifier). -/
  | stuck
deriving DecidableEq, Repr, Inhabited

/-- Declared return type at a call site. -/
inductive RetTy where
  | void | int | long | float | double | ref
deriving DecidableEq, Repr, Inhabited

/-- Branch conditions of `if<cond>` / `if_icmp<cond>`. -/
inductive Cond where
  | eq | ne | lt | ge | gt | le
deriving DecidableEq, Repr, Inhabited

/-- Signed comparison `a <cond> b`. -/
def Cond.eval : Cond → I32 → I32 → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => !decide (a = b)
  | .lt, a, b => a.slt b
  | .ge, a, b => b.sle a
  | .gt, a, b => b.slt a
  | .le, a, b => a.sle b

end JVM
