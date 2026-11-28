/-
  Specs for `com.thealgorithms.maths.AbsoluteValue.getAbsValue(long)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_AbsoluteValue
import Specs.JDK

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_AbsoluteValue

namespace Specs.AbsoluteValue
open Specs.JDK

/-- What the bytecode computes (through the JDK's own `Math.abs(long)` bytecode):
    `x` if `x ≥ 0`, else `-x` in 64-bit two's-complement arithmetic. Heap unchanged.
    (In a heap in which `java.lang.Math` is initialised: the first call of `Math.abs`
    would initialise it.) -/
theorem returns (env : Env) (x : I64) (h : Heap) (hm : MathReady h) :
    Calls (Prog env) cls getAbsValue.id [.long x] h
      (.returned (some (.long (if x.slt 0#64 then -x else x))) h) := by
  rw [getAbsValue.calls_iff]
  simp only [AReaches, getAbsValue.step, getAbsValue.step_b0]
  exact .callRet (abs_long env x h hm) rfl .halt

/-- Evidence `AbsoluteValue.javadoc.return`: "@return The absolute value of the {@code number}". -/
def Claim : Prop :=
  ∀ (env : Env) (x : I64) (h : Heap), MathReady h → ∃ (r : I64) (h' : Heap),
    Calls (Prog env) cls getAbsValue.id [.long x] h (.returned (some (.long r)) h') ∧
    r.toInt = x.toInt.natAbs

/-- The claim holds for every argument except `Long.MIN_VALUE`. -/
theorem holds_except_min_value (env : Env) (x : I64) (h : Heap) (hm : MathReady h) (hx : x ≠ BitVec.intMin 64) :
    ∃ r : I64, Calls (Prog env) cls getAbsValue.id [.long x] h (.returned (some (.long r)) h) ∧
      r.toInt = x.toInt.natAbs := by
  refine ⟨_, returns env x h hm, ?_⟩
  cases hs : x.slt 0#64
  · have : 0 ≤ x.toInt := by
      have := hs; simp [BitVec.slt_eq_decide] at this; omega
    simp; omega
  · have : x.toInt < 0 := by
      have := hs; simp [BitVec.slt_eq_decide] at this; omega
    simp [BitVec.toInt_neg_of_ne_intMin hx]; omega

/-- Counterexample (reproduced on the JVM): `getAbsValue(Long.MIN_VALUE)` is negative. -/
theorem counterexample (env : Env) :
    Calls (Prog env) cls getAbsValue.id [.long (-9223372036854775808#64)] mathHeap
      (.returned (some (.long (-9223372036854775808#64))) mathHeap) :=
  returns env (-9223372036854775808#64) mathHeap mathHeap_ready

/-- The claim is false for `Long.MIN_VALUE`: the result is `Long.MIN_VALUE` itself. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, hr⟩ := hc env0 (-9223372036854775808#64) mathHeap mathHeap_ready
  have he := Runs.unique hcall (counterexample env0)
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  revert hr; decide

end Specs.AbsoluteValue
