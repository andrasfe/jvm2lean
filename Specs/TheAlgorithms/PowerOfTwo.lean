/-
  Specs for the two "is it a power of two?" methods of the subject:
    com.thealgorithms.maths.PowerOfTwoOrNot.checkIfPowerOfTwoOrNot(int)
    com.thealgorithms.bitmanipulation.IsPowerTwo.isPowerTwo(int)
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_bitmanipulation_IsPowerTwo
import Gen.Facts.com_thealgorithms_maths_PowerOfTwoOrNot

open JVM Gen SpecLib

namespace Specs.PowerOfTwoOrNot
open Gen.com_thealgorithms_maths_PowerOfTwoOrNot

/-- What the bytecode computes: `number != 0 && (number & (number - 1)) == 0`, as 0 or 1. -/
theorem returns (env : Env) (x : I32) (h : Heap) :
    Calls (Prog env) cls checkIfPowerOfTwoOrNot.id [.int x] h
      (.returned (some (.int (if x ≠ 0#32 ∧ x &&& (x - 1#32) = 0#32 then 1#32 else 0#32))) h) := by
  rw [checkIfPowerOfTwoOrNot.calls_iff]
  by_cases h0 : x = 0#32
  · simp only [AReaches, checkIfPowerOfTwoOrNot.step, checkIfPowerOfTwoOrNot.step_b0, h0, decide_true,
      Bool.cond_true, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    arun
  · by_cases h1 : x &&& (x - 1#32) = 0#32
    · simp only [AReaches, checkIfPowerOfTwoOrNot.step, checkIfPowerOfTwoOrNot.step_b0, h0, decide_false,
        Bool.cond_false, ne_eq, not_false_eq_true, h1, and_self, ↓reduceIte]
      apply ARun.jump
      simp only [checkIfPowerOfTwoOrNot.step, checkIfPowerOfTwoOrNot.step_b2, h1, decide_true, Bool.not_true,
        Bool.cond_false]
      arun
    · simp only [AReaches, checkIfPowerOfTwoOrNot.step, checkIfPowerOfTwoOrNot.step_b0, h0, decide_false,
        Bool.cond_false, ne_eq, not_false_eq_true, h1, and_false, ↓reduceIte]
      apply ARun.jump
      simp only [checkIfPowerOfTwoOrNot.step, checkIfPowerOfTwoOrNot.step_b2, h1, decide_false, Bool.not_false,
        Bool.cond_true]
      arun

/-- **Exact behaviour.** The method answers `true` (1) precisely for the powers of two
    *and for `Integer.MIN_VALUE`*; otherwise `false` (0). Heap unchanged. -/
theorem characterisation (env : Env) (x : I32) (h : Heap) :
    ∃ r : I32, Calls (Prog env) cls checkIfPowerOfTwoOrNot.id [.int x] h (.returned (some (.int r)) h) ∧
      (r = 1#32 ∨ r = 0#32) ∧
      (r = 1#32 ↔ IsPow2 x.toInt ∨ x.toInt = -2147483648) := by
  refine ⟨_, returns env x h, ?_, ?_⟩
  · split <;> simp
  · by_cases h0 : x = 0#32
    · subst h0
      have : ¬ IsPow2 0 := not_isPow2_of_nonpos (by decide)
      simp [this]
    · rw [← toNat_pow2_iff, ← bv_and_pred_eq_zero_iff x h0]
      by_cases h1 : x &&& (x - 1#32) = 0#32 <;> simp [h0, h1]

/-- Evidence `PowerOfTwoOrNot.javadoc.return`:
    "@return {@code true} if given number is power of two, otherwise {@code false}". -/
def Claim : Prop :=
  ∀ (env : Env) (x : I32) (h : Heap), ∃ (r : I32) (h' : Heap),
    Calls (Prog env) cls checkIfPowerOfTwoOrNot.id [.int x] h (.returned (some (.int r)) h') ∧
    (r = 1#32 ↔ IsPow2 x.toInt)

/-- Counterexample (reproduced on the JVM): `checkIfPowerOfTwoOrNot(Integer.MIN_VALUE)` is `true`. -/
theorem counterexample (env : Env) :
    Calls (Prog env) cls checkIfPowerOfTwoOrNot.id [.int (-2147483648#32)] {} (.returned (some (.int 1#32)) {}) :=
  returns env (-2147483648#32) {}

/-- The claim is false: `-2^31` is reported as a power of two. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, hr⟩ := hc env0 (-2147483648#32) {}
  have he := Runs.unique hcall (counterexample env0)
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  exact not_isPow2_of_nonpos (by decide) (hr.mp rfl)

/-- The claim does hold for every argument other than `Integer.MIN_VALUE`. -/
theorem holds_except_min_value (env : Env) (x : I32) (h : Heap) (hx : x.toInt ≠ -2147483648) :
    ∃ r : I32, Calls (Prog env) cls checkIfPowerOfTwoOrNot.id [.int x] h (.returned (some (.int r)) h) ∧
      (r = 1#32 ↔ IsPow2 x.toInt) := by
  obtain ⟨r, hcall, _, hr⟩ := characterisation env x h
  exact ⟨r, hcall, by simpa [hx] using hr⟩

end Specs.PowerOfTwoOrNot

namespace Specs.IsPowerTwo
open Gen.com_thealgorithms_bitmanipulation_IsPowerTwo

/-- Evidence `IsPowerTwo.javadoc.return`: "@return true if the number is a power of two, false otherwise"
    (and `IsPowerTwo.javadoc.definition`: "... greater than zero and has exactly one '1' bit ...").

    **Verified for every `int`:** the method returns 1 exactly for the powers of two, 0 otherwise,
    in any heap, leaving the heap unchanged. -/
theorem correct (env : Env) (x : I32) (h : Heap) :
    ∃ r : I32, Calls (Prog env) cls isPowerTwo.id [.int x] h (.returned (some (.int r)) h) ∧
      (r = 1#32 ∨ r = 0#32) ∧ (r = 1#32 ↔ IsPow2 x.toInt) := by
  by_cases hpos : 0 < x.toInt
  · have hs : BitVec.slt 0#32 x = true := by simp [BitVec.slt_eq_decide]; omega
    have h0 : x ≠ 0#32 := by rintro rfl; revert hpos; decide
    have hmin : x.toInt ≠ -2147483648 := by omega
    by_cases h1 : x &&& (x - 1#32) = 0#32
    · refine ⟨1#32, ?_, by simp, ?_⟩
      · rw [isPowerTwo.calls_iff]
        simp only [AReaches, isPowerTwo.step, isPowerTwo.step_b0, hs, Bool.cond_true]
        apply ARun.jump
        simp only [isPowerTwo.step, isPowerTwo.step_b4, h1, decide_true, Bool.not_true, Bool.cond_false]
        arun
      · have := (toNat_pow2_iff x).mp ((bv_and_pred_eq_zero_iff x h0).mp h1)
        simpa [hmin] using this
    · refine ⟨0#32, ?_, by simp, ?_⟩
      · rw [isPowerTwo.calls_iff]
        simp only [AReaches, isPowerTwo.step, isPowerTwo.step_b0, hs, Bool.cond_true]
        apply ARun.jump
        simp only [isPowerTwo.step, isPowerTwo.step_b4, h1, decide_false, Bool.not_false, Bool.cond_true]
        arun
      · have hn : ¬ IsPow2 x.toInt := fun hp =>
          h1 ((bv_and_pred_eq_zero_iff x h0).mpr ((toNat_pow2_iff x).mpr (Or.inl hp)))
        simp [hn]
  · have hs : BitVec.slt 0#32 x = false := by simp [BitVec.slt_eq_decide]; omega
    refine ⟨0#32, ?_, by simp, ?_⟩
    · rw [isPowerTwo.calls_iff]
      simp only [AReaches, isPowerTwo.step, isPowerTwo.step_b0, hs, Bool.cond_false]
      arun
    · have hn : ¬ IsPow2 x.toInt := not_isPow2_of_nonpos (by omega)
      simp [hn]

end Specs.IsPowerTwo
