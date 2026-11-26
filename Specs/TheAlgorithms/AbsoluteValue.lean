/-
  Specs for `com.thealgorithms.maths.AbsoluteValue.getAbsValue(long)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_AbsoluteValue

namespace Specs.AbsoluteValue

/-- What the bytecode computes (through the JDK's own `Math.abs(long)` bytecode):
    `x` if `x ≥ 0`, else `-x` in 64-bit two's-complement arithmetic. Heap unchanged. -/
theorem returns (x : I64) (h : Heap) :
    Calls Prog getAbsValue.id [.long x] h
      (.returned (some (.long (if x.slt 0#64 then -x else x))) h) := by
  have hc := getAbsValue.calls x h
  simp only [jvm_fn, sle_zero_lcmpVal] at hc
  cases hs : x.slt 0#64 <;> simpa [hs, Outcome.andThen, RetTy.proj] using hc

/-- Evidence `AbsoluteValue.javadoc.return`: "@return The absolute value of the {@code number}". -/
def Claim : Prop :=
  ∀ (x : I64) (h : Heap), ∃ (r : I64) (h' : Heap),
    Calls Prog getAbsValue.id [.long x] h (.returned (some (.long r)) h') ∧
    r.toInt = x.toInt.natAbs

/-- The claim holds for every argument except `Long.MIN_VALUE`. -/
theorem holds_except_min_value (x : I64) (h : Heap) (hx : x ≠ BitVec.intMin 64) :
    ∃ r : I64, Calls Prog getAbsValue.id [.long x] h (.returned (some (.long r)) h) ∧
      r.toInt = x.toInt.natAbs := by
  refine ⟨_, returns x h, ?_⟩
  cases hs : x.slt 0#64
  · have : 0 ≤ x.toInt := by
      have := hs; simp [BitVec.slt_eq_decide] at this; omega
    simp; omega
  · have : x.toInt < 0 := by
      have := hs; simp [BitVec.slt_eq_decide] at this; omega
    simp [BitVec.toInt_neg_of_ne_intMin hx]; omega

/-- Counterexample (reproduced on the JVM): `getAbsValue(Long.MIN_VALUE)` is negative. -/
theorem counterexample :
    Calls Prog getAbsValue.id [.long (-9223372036854775808#64)] #[]
      (.returned (some (.long (-9223372036854775808#64))) #[]) :=
  returns (-9223372036854775808#64) #[]

/-- The claim is false for `Long.MIN_VALUE`: the result is `Long.MIN_VALUE` itself. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, hr⟩ := hc (-9223372036854775808#64) #[]
  have he := Calls.unique hcall counterexample
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  revert hr; decide

end Specs.AbsoluteValue
