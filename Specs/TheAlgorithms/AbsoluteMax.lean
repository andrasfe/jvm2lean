/-
  Specs for `com.thealgorithms.maths.AbsoluteMax.getMaxValue(int...)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_AbsoluteMax

namespace Specs.AbsoluteMax

/-- Evidence `AbsoluteMax.javadoc.return`: "@return The absolute maximum value."
    (`AbsoluteMax.javadoc.summary`: "Finds the absolute maximum value among the given numbers.")
    Read as: for a non-empty array the result is one of its elements, and no element has a
    larger absolute value. -/
def Claim : Prop :=
  ∀ (xs : Array I32), 0 < xs.size →
    ∃ (r : I32) (h' : Heap),
      Calls Prog getMaxValue.id [.ref (.addr 0)] #[.iarr .int xs] (.returned (some (.int r)) h') ∧
      r ∈ xs ∧ ∀ x ∈ xs, x.toInt.natAbs ≤ r.toInt.natAbs

/-- Counterexample (reproduced on the JVM): `getMaxValue(Integer.MIN_VALUE, 1)` returns `1`,
    although `|Integer.MIN_VALUE| = 2^31` is larger.  (`Math.abs(Integer.MIN_VALUE)` is negative.) -/
theorem counterexample :
    Calls Prog getMaxValue.id [.ref (.addr 0)] #[.iarr .int #[-2147483648#32, 1#32]]
      (.returned (some (.int 1#32)) #[.iarr .int #[-2147483648#32, 1#32]]) :=
  calls_of_run 100000 (by decide +kernel)

/-- The claim is false when the array contains `Integer.MIN_VALUE`. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, _, hmax⟩ := hc #[-2147483648#32, 1#32] (by decide)
  have he := Calls.unique hcall counterexample
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  have := hmax (-2147483648#32) (by simp)
  revert this; decide

end Specs.AbsoluteMax
