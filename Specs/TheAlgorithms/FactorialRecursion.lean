/-
  Specs for `com.thealgorithms.recursion.FactorialRecursion.factorial(int)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_recursion_FactorialRecursion

open JVM Gen SpecLib
open Gen.com_thealgorithms_recursion_FactorialRecursion

namespace Specs.FactorialRecursion

/-- `n!` -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem signExtend_nonneg (n : I32) (hn : 0 ≤ n.toInt) : BitVec.signExtend 64 n = BitVec.ofNat 64 n.toNat := by
  have hm : n.msb = false := by rw [BitVec.msb_eq_toInt]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  have := n.isLt
  simp [BitVec.toNat_setWidth]

/-- **What the bytecode computes**, for every non-negative argument, in every heap and
    environment: `n!` reduced modulo `2^64` (the recursion multiplies `long`s). The heap is
    left unchanged. -/
theorem returns_factorial_mod (env : Env) : ∀ (k : Nat) (n : I32) (h : Heap), n.toNat = k → 0 ≤ n.toInt →
    Calls (Prog env) cls factorial.id [.int n] h (.returned (some (.long (BitVec.ofNat 64 (fact k)))) h) := by
  intro k
  induction k with
  | zero =>
    intro n h hk hn
    have h0 : n = 0#32 := BitVec.eq_of_toNat_eq (by simpa using hk)
    subst h0
    rw [factorial.calls_iff]
    simp only [AReaches, factorial.step, factorial.step_b0]
    arun
  | succ k ih =>
    intro n h hk hn
    have hlt := n.isLt
    have hnat : n.toInt = (n.toNat : Int) := toInt_eq_toNat n hn
    have hs : BitVec.sle 0#32 n = true := by simp [BitVec.sle_eq_decide]; omega
    have h0 : n ≠ 0#32 := by rintro rfl; simp at hk
    rw [factorial.calls_iff]
    simp only [AReaches, factorial.step, factorial.step_b0, hs, Bool.cond_true]
    apply ARun.jump
    simp only [factorial.step, factorial.step_b7, h0, decide_false, Bool.cond_false]
    apply ARun.jump
    by_cases h1 : n = 1#32
    · subst h1
      have hk0 : k = 0 := by simpa using hk.symm
      subst hk0
      simp only [factorial.step, factorial.step_b9]
      arun
    · simp only [factorial.step, factorial.step_b9, h1, decide_false, Bool.not_false, Bool.cond_true]
      apply ARun.jump
      have hsub : (n - 1#32).toNat = k := by
        rw [BitVec.toNat_sub]; simp; omega
      have hnlt := toNat_lt_of_nonneg n hn
      have hsubnn : 0 ≤ (n - 1#32).toInt := by
        rw [toInt_nonneg_of_lt (n - 1#32) (by omega)]; omega
      simp only [factorial.step, factorial.step_b14]
      refine .callRet (ih (n - 1#32) h hsub hsubnn) rfl ?_
      apply ARun.jump
      have hprod : BitVec.signExtend 64 n * BitVec.ofNat 64 (fact k) = BitVec.ofNat 64 (fact (k + 1)) := by
        rw [signExtend_nonneg n hn, ← BitVec.ofNat_mul, hk]; rfl
      simp only [factorial.step, factorial.step_b21, hprod]
      exact .halt

/-- Evidence `FactorialRecursion.javadoc.return`: "@return The factorial of the number". -/
def Claim : Prop :=
  ∀ (env : Env) (n : I32) (h : Heap), 0 ≤ n.toInt →
    ∃ (r : I64) (h' : Heap),
      Calls (Prog env) cls factorial.id [.int n] h (.returned (some (.long r)) h') ∧
      r.toInt = fact n.toInt.toNat

/-- Counterexample (reproduced on the JVM): `factorial(21)` is negative; `21!` needs 66 bits. -/
theorem counterexample (env : Env) :
    Calls (Prog env) cls factorial.id [.int 21#32] {}
      (.returned (some (.long (-4249290049419214848#64))) {}) := by
  have h := returns_factorial_mod env 21 21#32 {} rfl (by decide)
  have e : BitVec.ofNat 64 (fact 21) = -4249290049419214848#64 := by decide
  rwa [e] at h

/-- The claim is false from `n = 21` on: the `long` multiplication overflows silently. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, hr⟩ := hc env0 21#32 {} (by decide)
  have he := Runs.unique hcall (counterexample env0)
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  revert hr; decide

/-- The claim holds for `0 ≤ n ≤ 20`, in every heap and environment; the heap is unchanged. -/
theorem holds_up_to_20 (env : Env) (n : I32) (h : Heap) (h0 : 0 ≤ n.toInt) (h20 : n.toInt ≤ 20) :
    ∃ r : I64, Calls (Prog env) cls factorial.id [.int n] h (.returned (some (.long r)) h) ∧
      r.toInt = fact n.toInt.toNat := by
  have hlt := n.isLt
  have hnat : n.toInt = (n.toNat : Int) := toInt_eq_toNat n h0
  have hk : n.toNat < 21 := by omega
  refine ⟨_, returns_factorial_mod env n.toNat n h rfl h0, ?_⟩
  have hfin : ∀ k : Fin 21, (BitVec.ofNat 64 (fact k)).toInt = fact k := by decide +kernel
  have := hfin ⟨n.toNat, hk⟩
  simpa [hnat] using this

end Specs.FactorialRecursion
