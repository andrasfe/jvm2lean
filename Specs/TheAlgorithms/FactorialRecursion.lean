/-
  Specs for `com.thealgorithms.recursion.FactorialRecursion.factorial(int)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts

open JVM Gen SpecLib
open Gen.com_thealgorithms_recursion_FactorialRecursion

namespace Specs.FactorialRecursion

/-- `n!` -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Evidence `FactorialRecursion.javadoc.return`: "@return The factorial of the number". -/
def Claim : Prop :=
  ∀ (n : I32) (h : Heap), 0 ≤ n.toInt →
    ∃ (r : I64) (h' : Heap),
      Calls Prog factorial.id [.int n] h (.returned (some (.long r)) h') ∧
      r.toInt = fact n.toInt.toNat

/-- Counterexample (reproduced on the JVM): `factorial(21)` is negative; `21!` needs 66 bits. -/
theorem counterexample :
    Calls Prog factorial.id [.int 21#32] #[]
      (.returned (some (.long (-4249290049419214848#64))) #[]) :=
  calls_of_run 100000 (by decide +kernel)

/-- The claim is false from `n = 21` on: the `long` multiplication overflows silently. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, hr⟩ := hc 21#32 #[] (by decide)
  have he := Calls.unique hcall counterexample
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  revert hr; decide

/-- All 21 runs for `n = 0, ..., 20` (in the empty heap), evaluated by the kernel:
    each returns exactly `n!`. -/
theorem runs_0_to_20 :
    ∀ k : Fin 21, returnsB (invoke Prog 100000 factorial.id [.int (BitVec.ofNat 32 k)] #[])
      (.long (BitVec.ofNat 64 (fact k))) = true := by
  decide +kernel

/-- The claim holds for `0 ≤ n ≤ 20` (stated for the empty heap). -/
theorem holds_up_to_20 (n : I32) (h0 : 0 ≤ n.toInt) (h20 : n.toInt ≤ 20) :
    ∃ (r : I64) (h' : Heap),
      Calls Prog factorial.id [.int n] #[] (.returned (some (.long r)) h') ∧
      r.toInt = fact n.toInt.toNat := by
  have hlt := n.isLt
  have hnat : n.toInt = (n.toNat : Int) := by
    have := BitVec.toInt_eq_toNat_cond n; split at this <;> omega
  have hk : n.toNat < 21 := by omega
  obtain ⟨h', hcall⟩ := returns_of_run 100000 (runs_0_to_20 ⟨n.toNat, hk⟩)
  refine ⟨_, h', by simpa using hcall, ?_⟩
  have hfin : ∀ k : Fin 21, (BitVec.ofNat 64 (fact k)).toInt = fact k := by decide +kernel
  have := hfin ⟨n.toNat, hk⟩
  simpa [hnat] using this

end Specs.FactorialRecursion
