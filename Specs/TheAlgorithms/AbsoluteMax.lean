/-
  Specs for `com.thealgorithms.maths.AbsoluteMax.getMaxValue(int...)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_AbsoluteMax

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_AbsoluteMax

namespace Specs.AbsoluteMax

set_option maxRecDepth 100000

/-- The heap that holds just the argument array (at address 0). -/
def arg (xs : Array I32) : Heap := { objs := #[.iarr .int xs] }

/-- Evidence `AbsoluteMax.javadoc.return`: "@return The absolute maximum value."
    (`AbsoluteMax.javadoc.summary`: "Finds the absolute maximum value among the given numbers.")
    Read as: for a non-empty array the result is one of its elements, and no element has a
    larger absolute value. -/
def Claim : Prop :=
  ∀ (env : Env) (xs : Array I32), 0 < xs.size →
    ∃ (r : I32) (h' : Heap),
      Calls (Prog env) cls getMaxValue.id [.ref (.addr 0)] (arg xs) (.returned (some (.int r)) h') ∧
      r ∈ xs ∧ ∀ x ∈ xs, x.toInt.natAbs ≤ r.toInt.natAbs

/-- Counterexample (reproduced on the JVM): `getMaxValue(Integer.MIN_VALUE, 1)` returns `1`,
    although `|Integer.MIN_VALUE| = 2^31` is larger.  (`Math.abs(Integer.MIN_VALUE)` is negative.)
    A run of the model, evaluated by the kernel; it holds in every environment. -/
theorem counterexample (env : Env) :
    ∃ h', Calls (Prog env) cls getMaxValue.id [.ref (.addr 0)] (arg #[-2147483648#32, 1#32])
      (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- The claim is false when the array contains `Integer.MIN_VALUE`. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, _, hmax⟩ := hc env0 #[-2147483648#32, 1#32] (by decide)
  obtain ⟨h'', hce⟩ := counterexample env0
  have he := Runs.unique hcall hce
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  have := hmax (-2147483648#32) (by simp)
  revert this; decide

end Specs.AbsoluteMax
