/-
  Specs for `com.thealgorithms.maths.BinaryPow.binPow(int, int)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_BinaryPow

namespace Specs.BinaryPow

/-- Evidence `BinaryPow.javadoc.return`: "@return a^p", with
    `BinaryPow.javadoc.param_p`: "@param p the exponent - must be greater than 0". -/
def Claim : Prop :=
  ∀ (a p : I32) (h : Heap), 0 < p.toInt →
    ∃ (r : I32) (h' : Heap),
      Calls Prog binPow.id [.int a, .int p] h (.returned (some (.int r)) h') ∧
      r.toInt = a.toInt ^ p.toInt.toNat

/-- Counterexample (reproduced on the JVM): `binPow(2, 31)` is `Integer.MIN_VALUE`, not `2^31`. -/
theorem counterexample :
    Calls Prog binPow.id [.int 2#32, .int 31#32] #[]
      (.returned (some (.int (-2147483648#32))) #[]) :=
  calls_of_run 100000 (by decide +kernel)

/-- The claim is false whenever `a^p` does not fit in an `int`: the result wraps around. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, hr⟩ := hc 2#32 31#32 #[] (by decide)
  have he := Calls.unique hcall counterexample
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  revert hr; decide

end Specs.BinaryPow
