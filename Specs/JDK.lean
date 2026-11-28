/-
  Specs/JDK.lean — what a few methods of the JDK do, proved from their bytecode.

  NOT trusted.  A specification of a subject method that calls `Math.abs` needs to know what
  `Math.abs` returns; here that is derived from the lifted form of the JDK's own bytecode.
  `java.lang.Math` has static state, so calling one of its methods first initialises the class
  (JVMS §5.5).  The lemmas are stated for heaps in which that has happened
  (`h.started java_lang_Math.cls`): the call then leaves the heap as it is.
-/
import Specs.Lib
import Gen.Facts.java_lang_Math

open JVM Gen SpecLib

namespace Specs.JDK
open Gen.java_lang_Math

/-- A heap in which `java.lang.Math` is initialised. -/
abbrev MathReady (h : Heap) : Prop := h.started java_lang_Math.cls = true

/-- `Math.abs(long)`: the argument, negated if it is negative (`Long.MIN_VALUE` stays). -/
theorem abs_long (env : Env) (a : I64) (h : Heap) (hs : MathReady h) :
    Calls (Prog env) java_lang_Math.cls «abs_J_J».id [.long a] h
      (.returned (some (.long (if a.slt 0#64 then -a else a))) h) := by
  rw [«abs_J_J».calls_iff env a h hs]
  cases hc : a.slt 0#64
  · simp only [AReaches, «abs_J_J».step, «abs_J_J».step_b0, sle_zero_lcmpVal, hc, Bool.not_false, Bool.cond_true,
      Bool.false_eq_true, ↓reduceIte]
    arun
  · simp only [AReaches, «abs_J_J».step, «abs_J_J».step_b0, sle_zero_lcmpVal, hc, Bool.not_true, Bool.cond_false,
      ↓reduceIte]
    arun

/-- `Math.abs(int)`: the argument, negated if it is negative (`Integer.MIN_VALUE` stays). -/
theorem abs_int (env : Env) (a : I32) (h : Heap) (hs : MathReady h) :
    Calls (Prog env) java_lang_Math.cls «abs_I_I».id [.int a] h
      (.returned (some (.int (bif BitVec.sle 0#32 a then a else -a))) h) := by
  rw [«abs_I_I».calls_iff env a h hs]
  cases hc : BitVec.sle 0#32 a
  · simp only [AReaches, «abs_I_I».step, «abs_I_I».step_b0, hc, Bool.cond_false]
    arun
  · simp only [AReaches, «abs_I_I».step, «abs_I_I».step_b0, hc, Bool.cond_true]
    arun

/-- A heap in which `java.lang.Math` is initialised and nothing else has happened (used for
    counterexamples). -/
def mathHeap : Heap := { statics := [(java_lang_Math.cls, #[])] }

theorem mathHeap_ready : MathReady mathHeap := rfl

end Specs.JDK
