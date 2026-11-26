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

/-! ### What the method does compute: `a^p` modulo `2^32` -/

theorem sq_pow (a : I32) (k : Nat) : (a * a) ^ k = a ^ (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [BitVec.pow_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, BitVec.pow_succ, BitVec.pow_succ,
      BitVec.mul_assoc]

/-- The loop (block `b2`): from `(a, p, res)` with `p ≥ 0` it returns `res * a^p`, wrapping. -/
theorem loop (n : Nat) : ∀ (a p res : I32) (h : Heap), p.toNat = n → 0 ≤ p.toInt →
    AReaches Prog binPow.step (.b2 a p res) h (.returned (some (.int (res * a ^ p.toNat))) h) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a p res h hn hp
    have hplt := toNat_lt_of_nonneg p hp
    have hpn := toInt_eq_toNat p hp
    by_cases h0 : p.toNat = 0
    · -- p = 0: leave the loop
      have hs : BitVec.sle p 0#32 = true := by simp [BitVec.sle_eq_decide]; omega
      refine .jump (s' := .b22 a p res) (h' := h) (by simp [binPow.step, binPow.step_b2, hs]) ?_
      refine .halt ?_
      simp [binPow.step, binPow.step_b22, h0]
    · have hs : BitVec.sle p 0#32 = false := by simp [BitVec.sle_eq_decide]; omega
      have hq : (p >>> (1#32 &&& 31#32)).toNat = p.toNat / 2 := by
        simp [Nat.shiftRight_eq_div_pow]
      have hqi : 0 ≤ (p >>> (1#32 &&& 31#32)).toInt := by
        have := toInt_nonneg_of_lt (p >>> (1#32 &&& 31#32)) (by omega); omega
      have hbit : ((p &&& 1#32) = 1#32) ↔ p.toNat % 2 = 1 := by
        constructor
        · intro hb
          have := congrArg BitVec.toNat hb
          simpa using this
        · intro hb
          apply BitVec.eq_of_toNat_eq
          simpa using hb
      by_cases hodd : p.toNat % 2 = 1
      · have hb : (p &&& 1#32) = 1#32 := hbit.mpr hodd
        have step := ih (p.toNat / 2) (by omega) (a * a) (p >>> (1#32 &&& 31#32)) (res * a) h hq hqi
        rw [hq, sq_pow] at step
        have e : res * a * a ^ (2 * (p.toNat / 2)) = res * a ^ p.toNat := by
          have : p.toNat = 2 * (p.toNat / 2) + 1 := by omega
          rw [this, BitVec.pow_succ, show (2 * (p.toNat / 2) + 1) / 2 = p.toNat / 2 by omega,
            BitVec.mul_assoc, BitVec.mul_comm a]
        rw [e] at step
        refine .jump (s' := .b4 a p res) (h' := h) (by simp [binPow.step, binPow.step_b2, hs]) ?_
        refine .jump (s' := .b9 a p res) (h' := h) (by simp [binPow.step, binPow.step_b4, hb]) ?_
        refine .jump (s' := .b13 a p (res * a)) (h' := h) (by simp [binPow.step, binPow.step_b9]) ?_
        exact .jump (s' := .b2 (a * a) (p >>> (1#32 &&& 31#32)) (res * a)) (h' := h)
          (by simp [binPow.step, binPow.step_b13]) step
      · have hb : ¬ (p &&& 1#32) = 1#32 := fun hb => hodd (hbit.mp hb)
        have step := ih (p.toNat / 2) (by omega) (a * a) (p >>> (1#32 &&& 31#32)) res h hq hqi
        rw [hq, sq_pow, show 2 * (p.toNat / 2) = p.toNat by omega] at step
        refine .jump (s' := .b4 a p res) (h' := h) (by simp [binPow.step, binPow.step_b2, hs]) ?_
        refine .jump (s' := .b13 a p res) (h' := h) (by simp [binPow.step, binPow.step_b4, hb]) ?_
        exact .jump (s' := .b2 (a * a) (p >>> (1#32 &&& 31#32)) res) (h' := h)
          (by simp [binPow.step, binPow.step_b13]) step

/-- **Verified for every base and every exponent `p ≥ 0`, in every heap:** the method returns
    `a^p` computed in 32-bit two's-complement arithmetic, i.e. `a^p` modulo `2^32`.
    So the documented result is right exactly when `a^p` fits in an `int`. -/
theorem returns_power_mod_2_32 (a p : I32) (h : Heap) (hp : 0 ≤ p.toInt) :
    Calls Prog binPow.id [.int a, .int p] h (.returned (some (.int (a ^ p.toNat))) h) := by
  rw [binPow.prog_correct]
  refine .jump (s' := .b2 a p 1#32) (h' := h) (by simp [binPow.step, binPow.step_b0]) ?_
  have := loop p.toNat a p 1#32 h rfl hp
  simpa using this

end Specs.BinaryPow
