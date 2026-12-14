/-
  Specs for `com.thealgorithms.maths.PowerOfFour.isPowerOfFour(int)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_PowerOfFour

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_PowerOfFour

namespace Specs.PowerOfFour

/-- `z` is a power of four. -/
def IsPow4 (z : Int) : Prop := ∃ k : Nat, z = 4 ^ k

/-- The mask `0x55555555` has the bits at even positions: a power of two below `2^31` meets it
    exactly when its exponent is even (31 cases, evaluated). -/
theorem mask_pow2 : ∀ k, k < 31 → ((BitVec.ofNat 32 (2 ^ k) &&& 1431655765#32 = 0#32) ↔ k % 2 = 1) := by
  decide

theorem four_pow (j : Nat) : (4 : Nat) ^ j = 2 ^ (2 * j) := by
  rw [Nat.pow_mul]

/-- A positive `int` is a power of four exactly when it is a power of two (`x & (x - 1) == 0`)
    whose bit is at an even position (`x & 0x55555555 != 0`). -/
theorem pow4_iff (x : I32) (hpos : 0 < x.toInt) :
    (x &&& (x - 1#32) = 0#32 ∧ ¬ (x &&& 1431655765#32 = 0#32)) ↔ IsPow4 x.toInt := by
  have h0 : x ≠ 0#32 := by rintro rfl; revert hpos; decide
  have hx : x.toInt = (x.toNat : Int) := toInt_eq_toNat x (by omega)
  have hlt := toNat_lt_of_nonneg x (by omega)
  rw [bv_and_pred_eq_zero_iff x h0]
  constructor
  · rintro ⟨⟨k, hk⟩, hm⟩
    have hk31 : k < 31 := by
      rcases Nat.lt_or_ge k 31 with h | h
      · exact h
      · have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
        omega
    have hxk : x = BitVec.ofNat 32 (2 ^ k) := by rw [← hk]; simp
    rw [hxk, mask_pow2 k hk31] at hm
    refine ⟨k / 2, ?_⟩
    rw [hx, hk, show (4 : Int) ^ (k / 2) = ((4 ^ (k / 2) : Nat) : Int) by simp, four_pow,
      show 2 * (k / 2) = k by omega]
  · rintro ⟨j, hj⟩
    have hj' : x.toNat = 2 ^ (2 * j) := by
      rw [← four_pow]; have : (x.toNat : Int) = ((4 ^ j : Nat) : Int) := by rw [← hx, hj]; simp
      exact Int.ofNat.inj this
    have hj31 : 2 * j < 31 := by
      rcases Nat.lt_or_ge (2 * j) 31 with h | h
      · exact h
      · have : 2 ^ 31 ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by decide) h
        omega
    refine ⟨⟨2 * j, hj'⟩, ?_⟩
    have hxk : x = BitVec.ofNat 32 (2 ^ (2 * j)) := by rw [← hj']; simp
    rw [hxk, mask_pow2 (2 * j) hj31]; omega

theorem not_pow4_of_nonpos {z : Int} (hz : z ≤ 0) : ¬ IsPow4 z := by
  rintro ⟨k, rfl⟩
  have : (0 : Int) < 4 ^ k := Int.pow_pos (by decide)
  omega

/-- Evidence `PowerOfFour.javadoc.return` ("@return true if the number is a power of four, false
    otherwise").  **Verified for every `int`, in every environment and every heap**: the method
    returns `true` exactly for the powers of four, and leaves the heap as it was. -/
theorem correct (env : Env) (x : I32) (h : Heap) :
    ∃ r : I32, Calls (Prog env) cls isPowerOfFour.id [.int x] h (.returned (some (.int r)) h) ∧
      (r = 1#32 ∨ r = 0#32) ∧ (r = 1#32 ↔ IsPow4 x.toInt) := by
  by_cases hpos : 0 < x.toInt
  · have hs : BitVec.slt 0#32 x = true := by simp [BitVec.slt_eq_decide]; omega
    have key := pow4_iff x hpos
    have n10 : decide ((1#32 : I32) = 0#32) = false := by decide
    have n00 : decide ((0#32 : I32) = 0#32) = true := by decide
    by_cases ha : x &&& (x - 1#32) = 0#32
    · by_cases hb : x &&& 1431655765#32 = 0#32
      · refine ⟨0#32, ?_, by simp, ?_⟩
        · rw [isPowerOfFour.calls_iff]
          astep [isPowerOfFour.step, isPowerOfFour.step_b0, hs]
          astep [isPowerOfFour.step, isPowerOfFour.step_b4, ha]
          astep [isPowerOfFour.step, isPowerOfFour.step_b10]
          astep [isPowerOfFour.step, isPowerOfFour.step_b13, hb]
          astep [isPowerOfFour.step, isPowerOfFour.step_b20]
          astep [isPowerOfFour.step, isPowerOfFour.step_b21, n10]
          astep [isPowerOfFour.step, isPowerOfFour.step_b24, n00]
          astep [isPowerOfFour.step, isPowerOfFour.step_b28]
          ahalt [isPowerOfFour.step, isPowerOfFour.step_b29]
        · simp only [show (0#32 : I32) ≠ 1#32 by decide, false_iff]
          intro hp; exact (key.mpr hp).2 hb
      · refine ⟨1#32, ?_, by simp, ?_⟩
        · rw [isPowerOfFour.calls_iff]
          astep [isPowerOfFour.step, isPowerOfFour.step_b0, hs]
          astep [isPowerOfFour.step, isPowerOfFour.step_b4, ha]
          astep [isPowerOfFour.step, isPowerOfFour.step_b10]
          astep [isPowerOfFour.step, isPowerOfFour.step_b13, hb]
          astep [isPowerOfFour.step, isPowerOfFour.step_b18]
          astep [isPowerOfFour.step, isPowerOfFour.step_b21, n10]
          astep [isPowerOfFour.step, isPowerOfFour.step_b24, n10]
          astep [isPowerOfFour.step, isPowerOfFour.step_b26]
          ahalt [isPowerOfFour.step, isPowerOfFour.step_b29]
        · simp only [true_iff]; exact key.mp ⟨ha, hb⟩
    · have hno : ¬ IsPow4 x.toInt := fun hp => ha (key.mpr hp).1
      have tail : ∀ s0, AReaches (Prog env) (isPowerOfFour.step (Prog env)) (.b21 x 0#32 s0) h
          (.returned (some (.int 0#32)) h) := by
        intro s0
        astep [isPowerOfFour.step, isPowerOfFour.step_b21, n00]
        astep [isPowerOfFour.step, isPowerOfFour.step_b28]
        ahalt [isPowerOfFour.step, isPowerOfFour.step_b29]
      refine ⟨0#32, ?_, by simp, ?_⟩
      · rw [isPowerOfFour.calls_iff]
        astep [isPowerOfFour.step, isPowerOfFour.step_b0, hs]
        astep [isPowerOfFour.step, isPowerOfFour.step_b4, ha]
        astep [isPowerOfFour.step, isPowerOfFour.step_b12]
        by_cases hb : x &&& 1431655765#32 = 0#32
        · astep [isPowerOfFour.step, isPowerOfFour.step_b13, hb]
          astep [isPowerOfFour.step, isPowerOfFour.step_b20]
          exact tail _
        · astep [isPowerOfFour.step, isPowerOfFour.step_b13, hb]
          astep [isPowerOfFour.step, isPowerOfFour.step_b18]
          exact tail _
      · simp only [show (0#32 : I32) ≠ 1#32 by decide, false_iff]; exact hno
  · have hs : BitVec.slt 0#32 x = false := by simp [BitVec.slt_eq_decide]; omega
    refine ⟨0#32, ?_, by simp, ?_⟩
    · rw [isPowerOfFour.calls_iff]
      simp only [AReaches, isPowerOfFour.step, isPowerOfFour.step_b0, isPowerOfFour.step_b2, hs, Bool.cond_false]
      arun
    · simp only [show (0#32 : I32) ≠ 1#32 by decide, false_iff]
      exact not_pow4_of_nonpos (by omega)

end Specs.PowerOfFour
