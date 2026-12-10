/-
  JVM/Basic.lean — values, types, heap and frames of the JVM model.

  This file is part of the TRUSTED base: everything proved about a Java method
  is a statement about these definitions.  Keep it small and literal.
-/
import JVM.Float

namespace JVM

/-- Java `int` (and `boolean`, `byte`, `short`, `char` on the operand stack): 32-bit two's complement. -/
abbrev I32 := BitVec 32
/-- Java `long`: 64-bit two's complement. -/
abbrev I64 := BitVec 64

/-- `BitVec.ofNat 64 n` (by definition), computed with machine arithmetic: `BitVec.ofNat`
    raises 2 to the 64th power each time it is called, which is slow where it is called at
    every step (the scheduler's question to the environment). -/
@[inline] def u64 (n : Nat) : BitVec 64 := (UInt64.ofNat n).toBitVec

theorem u64_eq (n : Nat) : u64 n = BitVec.ofNat 64 n := rfl


/-- A reference: `null` or a heap address. -/
inductive Ref where
  | null
  | addr (a : Nat)
deriving DecidableEq, Repr, Inhabited

/-- A JVM value as it appears in a local variable slot, on the operand stack or in a field.
    A `long` or `double` occupies ONE entry here (the JVMS "category 2" distinction is kept
    only where an instruction's behaviour depends on it: `pop2`, `dup2`, ...). -/
inductive Value where
  | int (v : I32)
  | long (v : I64)
  /-- A `float`, as its IEEE 754 bit pattern (see `JVM/Float.lean`). -/
  | float (v : F32)
  /-- A `double`, as its IEEE 754 bit pattern. -/
  | double (v : F64)
  | ref (r : Ref)
  /-- An unusable slot: an unassigned local, or the second slot of a `long`/`double`. -/
  | top
deriving DecidableEq, Repr, Inhabited

/-- Component kind of an array with 32-bit storage: the kinds loaded as `int`, and `float`. -/
inductive ElemKind where
  | bool | byte | char | short | int | float
deriving DecidableEq, Repr, Inhabited

/-- A run-time type, as far as `checkcast`, `instanceof`, `aastore` and array creation need it.
    Classes and interfaces are identified by their id in the program's class table. -/
inductive Ty where
  | prim (k : ElemKind)
  | long
  | double
  /-- Only as the type a `java.lang.Class` object stands for (`void.class`). -/
  | void
  | cls (c : Nat)
  | arr (elem : Ty)
deriving DecidableEq, Repr, Inhabited

/-- A primitive type or `void` (the types whose `Class` object answers `isPrimitive()`). -/
def Ty.isPrimitive : Ty → Bool
  | .prim _ => true
  | .long => true
  | .double => true
  | .void => true
  | _ => false

/-- A heap object. Primitive arrays store elements already normalised to their storage type
    (a `byte[]` element is sign-extended to `I32`, a `char[]` element zero-extended, a
    `float[]` holds bit patterns; `larr dbl` is a `long[]` or, with `dbl = true`, a `double[]`). -/
inductive HeapObj where
  | iarr (k : ElemKind) (data : Array I32)
  | larr (dbl : Bool) (data : Array I64)
  /-- An array of references with component type `elem`. -/
  | rarr (elem : Ty) (data : Array Ref)
  /-- An instance of class `cls`; `fields` is laid out as the class table says (inherited fields first).
      A `java.lang.Class` object is such an instance too; the type it stands for is recorded in
      `Heap.mirrors`. -/
  | obj (cls : Nat) (fields : Array Value)
  /-- An object the model knows nothing about except its identity (for example the detail
      message of some exceptions raised by the JVM). Any use of its contents is unsupported. -/
  | opaque (what : String)
deriving DecidableEq, Repr, Inhabited

/-- A question the program has asked its environment (`Env` in `JVM/Native.lean`): its number
    (`Heap.asked` when it was asked; 0 for a fact of the environment, which has no number of its
    own), its kind, and what it is about — numbers (`Env.answer`) or a text (`Env.text`). -/
inductive Question where
  | num (k : Nat) (what : String) (args : List (BitVec 64))
  | text (k : Nat) (what : String) (arg : List Nat)
deriving DecidableEq, Repr, Inhabited

/-- The mutable state of the machine.
    * `objs`: the object at address `a` is `objs[a]`; allocation appends.
    * `statics`: static fields of the classes whose initialisation has started (class id ↦ values).
    * `strings`: interned `String` objects (UTF-16 contents ↦ address), JLS §3.10.5.
    * `mirrors`: `java.lang.Class` objects created so far (type ↦ address).
    * `named`: objects the JVM itself keeps track of (the current thread, class loaders,
      modules), by a name the model gives them.
    * `asked`: how many times the program has asked its environment for something the JVM
      specification leaves open (the time, an identity hash code, ...): each such question
      gets its own answer (see `Env` in `JVM/Native.lean`).
    * `out`: what has been written to the standard streams (file descriptor, bytes), newest first.
    * `log`: the questions asked of the environment, newest first.  The model never reads it: it
      is written by the helpers that ask (`Heap.answer`, ... in `JVM/Native.lean`) and read only
      by `runT` (`JVM/Trace.lean`), which states what a run asked (scripts/check_log.py keeps it so).
    * `locks`: how often the thread has entered each object's monitor without leaving it
      (address ↦ count; the model has one thread).
    * `done`: the classes whose initialisation has completed (JVMS §5.5: "fully
      initialized"), newest first; they count as started (`started`).  Such a class stays
      initialised: no step of the model takes a class off the list (the native methods cannot:
      the machine keeps the list across a native call, `NativeResult.keepDone`).
      JVM/Done.lean proves it. -/
structure Heap where
  objs : Array HeapObj := #[]
  statics : List (Nat × Array Value) := []
  strings : List (List Nat × Nat) := []
  mirrors : List (Ty × Nat) := []
  named : List (String × Nat) := []
  /-- The object of the JVM's current thread (none before the start-up has made it).  A field
      of its own: the machine with threads changes it at every switch. -/
  thread : Option Nat := none
  /-- The classes whose initialisation has failed (JVMS §5.5: they are in an erroneous
      state), each with what the JVM keeps of the failure (`java.lang.ModelInit.record`). -/
  failed : List (Nat × Nat) := []
  /-- The sockets: by descriptor, what is noted of each, by name (`JVM/Native.lean`,
      Sockets). -/
  socks : List (Nat × List (String × Nat)) := []
  /-- The time, in nanoseconds, that has passed while threads waited for time to pass
      (`Thread.sleep`, a wait or a park with a time-out that ended because the time was up):
      at least this much.  The clock is the environment's; it is told this number with
      every question about the time. -/
  waited : Nat := 0
  asked : Nat := 0
  out : List (Nat × List Nat) := []
  log : List Question := []
  locks : List (Nat × Nat) := []
  done : List Nat := []
deriving DecidableEq, Repr, Inhabited

namespace Heap
def empty : Heap := {}
/-- Number of objects; also the address of the next object allocated. -/
def size (h : Heap) : Nat := h.objs.size
/-- Allocate `o`; its address is `h.size`. -/
def alloc (h : Heap) (o : HeapObj) : Heap := { h with objs := h.objs.push o }
def get? (h : Heap) (a : Nat) : Option HeapObj := h.objs[a]?
def put (h : Heap) (a : Nat) (o : HeapObj) : Heap := { h with objs := h.objs.setIfInBounds a o }

/-- Static fields of class `c`, if its initialisation has started. -/
def staticsOf? (h : Heap) (c : Nat) : Option (Array Value) := h.statics.lookup c
/-- A wait that was to end when `waited` is `t` has ended because its time was up. -/
def waitedTo (h : Heap) (t : Nat) : Heap := bif decide (t ≤ h.waited) then h else { h with waited := t }
/-- Has the initialisation of class `c` started (JVMS §5.5)?  (Its static fields are there, or
    it has completed: then they are there too, but `done` says so on its own.) -/
def started (h : Heap) (c : Nat) : Bool := (h.staticsOf? c).isSome || h.done.contains c
/-- The initialisation of class `c` has completed. -/
def markDone (h : Heap) (c : Nat) : Heap := { h with done := c :: h.done }
/-- Has the initialisation of class `c` failed? -/
def initFailed (h : Heap) (c : Nat) : Bool := (h.failed.lookup c).isSome
/-- Replace the static fields of class `c`. -/
def setStatics (h : Heap) (c : Nat) (vs : Array Value) : Heap :=
  { h with statics := (c, vs) :: h.statics.filter (fun p => !decide (p.1 = c)) }
/-- How often the thread holds the monitor of the object at `a`. -/
def lockCount (h : Heap) (a : Nat) : Nat := (h.locks.lookup a).getD 0
/-- Enter the monitor of the object at `a` (JVMS §6.5 `monitorenter`: the entry count goes up). -/
def lock (h : Heap) (a : Nat) : Heap :=
  { h with locks := (a, h.lockCount a + 1) :: h.locks.filter (fun p => !decide (p.1 = a)) }
/-- Leave it once (`monitorexit`: the entry count goes down; at zero the monitor is free). -/
def unlock (h : Heap) (a : Nat) : Heap :=
  { h with locks := bif decide (h.lockCount a ≤ 1) then h.locks.filter (fun p => !decide (p.1 = a))
                    else (a, h.lockCount a - 1) :: h.locks.filter (fun p => !decide (p.1 = a)) }
/-- The type the `java.lang.Class` object at address `a` stands for. -/
def mirrorOf? (h : Heap) (a : Nat) : Option Ty :=
  (h.mirrors.find? fun p => decide (p.2 = a)).map fun p => p.1
/-- The object the JVM keeps under `name`; it is created as `o` when first asked for. -/
def singleton (h : Heap) (name : String) (o : HeapObj) : Nat × Heap :=
  match h.named.lookup name with
  | some a => (a, h)
  | none => (h.size, { h.alloc o with named := (name, h.size) :: h.named })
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
  /-- The exception object at address `a` left the method uncaught. -/
  | threw (a : Nat) (h : Heap)
  /-- Execution reached a Java/JDK feature outside this model. NOTHING is claimed
      about what the real JVM does from here on. -/
  | unsupported (what : String)
  /-- The state is ill-typed (cannot happen for bytecode accepted by the JVM verifier). -/
  | stuck
  /-- The JVM ended (`Runtime.halt`, to which `System.exit` comes after the shutdown hooks) with
      this exit status; `h` is the heap at that moment (what was written to the standard
      streams is part of it).  Nothing runs after it: no handler, no `finally`, no other thread. -/
  | exited (status : I32) (h : Heap)
deriving DecidableEq, Repr, Inhabited

/-- Kind of a value at a call boundary or read from a field (`void` only as a return type). -/
inductive RetTy where
  | void | int | long | float | double | ref
deriving DecidableEq, Repr, Inhabited

/-- Declared type of a field: decides how a value is checked and narrowed when stored. -/
inductive FTy where
  | bool | byte | char | short | int | long | float | double | ref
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

/-- Exceptions the JVM raises by itself (JVMS §6.5 "Run-time Exceptions", and native methods). -/
inductive SysExn where
  | arithmetic | nullPointer | arrayIndex | negativeArraySize | classCast | arrayStore
  | illegalMonitorState | cloneNotSupported
deriving DecidableEq, Repr, Inhabited

/-- Detail message the JVM gives such an exception: none, a known text, or a text the model does
    not reproduce (the exception then carries an `opaque` message object). -/
inductive SysMsg where
  | none
  | text (s : String)
  | opaque
deriving DecidableEq, Repr, Inhabited

end JVM
