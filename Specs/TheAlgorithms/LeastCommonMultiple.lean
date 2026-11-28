/-
  Specs for `com.thealgorithms.maths.LeastCommonMultiple.lcm(int, int)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_LeastCommonMultiple

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_LeastCommonMultiple

namespace Specs.LeastCommonMultiple

set_option maxRecDepth 100000

/-- Evidence `LeastCommonMultiple.javadoc.return`:
    "@return The least common multiple of num1 and num2."
    Read for non-negative arguments (the least common multiple with 0 being 0). -/
def Claim : Prop :=
  ∀ (env : Env) (a b : I32) (h : Heap), 0 ≤ a.toInt → 0 ≤ b.toInt →
    ∃ (r : I32) (h' : Heap),
      Calls (Prog env) cls lcm.id [.int a, .int b] h (.returned (some (.int r)) h') ∧
      r.toInt = Nat.lcm a.toInt.toNat b.toInt.toNat

/-- Counterexample 1 (reproduced on the JVM): `lcm(2^30, 3)` returns `0`.
    The true value `3 * 2^30` does not fit in an `int`; the search wraps around and stops at 0.
    (A run of the model in the empty heap, evaluated by the kernel; it holds in every environment.) -/
theorem counterexample_overflow (env : Env) :
    Calls (Prog env) cls lcm.id [.int 1073741824#32, .int 3#32] {} (.returned (some (.int 0#32)) {}) :=
  calls_of_run 100000 (by kernel_rfl)

/-- Counterexample 2 (reproduced on the JVM): `lcm(5, 0)` throws an `ArithmeticException`
    (division by zero in `high % num2`) ... -/
theorem counterexample_zero_second (env : Env) :
    ∃ a h', Calls (Prog env) cls lcm.id [.int 5#32, .int 0#32] {} (.threw a h') ∧
      IsExn h' a java_lang_ArithmeticException.cls :=
  throws_of_run 100000 (by kernel_rfl)

/-- ... whereas with the arguments swapped, `lcm(0, 5)` returns `0`. -/
theorem zero_first_returns_zero (env : Env) :
    Calls (Prog env) cls lcm.id [.int 0#32, .int 5#32] {} (.returned (some (.int 0#32)) {}) :=
  calls_of_run 100000 (by kernel_rfl)

/-- The claim is false (overflow case). -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, hr⟩ := hc env0 1073741824#32 3#32 {} (by decide) (by decide)
  have he := Runs.unique hcall (counterexample_overflow env0)
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  revert hr; decide

/-- The claim is false also without any overflow: `lcm(5, 0)` does not return at all. -/
theorem claim_refuted_by_zero : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, _⟩ := hc env0 5#32 0#32 {} (by decide) (by decide)
  obtain ⟨a, h'', hthrow, _⟩ := counterexample_zero_second env0
  have he := Runs.unique hcall hthrow
  cases he

end Specs.LeastCommonMultiple
