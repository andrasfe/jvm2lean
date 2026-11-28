/-
  Specs for `com.thealgorithms.maths.GCD.gcd(int, int)` — Euclid's algorithm with a loop.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_GCD

namespace Specs.GCD

/-- The loop of Euclid's algorithm (blocks `b17`/`b21`), by induction on the second argument. -/
theorem loop (n : Nat) : ∀ (a b : I32) (l2 : Value) (h : Heap), b.toNat = n → 0 ≤ a.toInt → 0 < b.toInt →
    ∃ r : I32, AReaches Prog gcd_II_I.step (.b17 a b l2) h (.returned (some (.int r)) h) ∧
      r.toNat = Nat.gcd a.toNat b.toNat := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a b l2 h hn ha hb
    have hb0 : b ≠ 0#32 := by rintro rfl; revert hb; decide
    have hbn := toInt_eq_toNat b (by omega)
    have hrem := srem_toNat a b ha (by omega)
    have hblt := toNat_lt_of_nonneg b (by omega)
    by_cases hz : a.srem b = 0#32
    · -- remainder 0: return b
      refine ⟨b, ?_, ?_⟩
      · refine .jump (s' := .b30 a b l2) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b17, hb0, hz]) ?_
        exact .halt (by simp [gcd_II_I.step, gcd_II_I.step_b30])
      · have : a.toNat % b.toNat = 0 := by rw [← hrem, hz]; rfl
        exact (Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero this)).symm
    · -- otherwise continue with (b, a % b)
      have hrpos : 0 < (a.srem b).toNat := by
        rcases Nat.eq_zero_or_pos (a.srem b).toNat with h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hz
        · exact h0
      have hrlt : (a.srem b).toNat < b.toNat := by rw [hrem]; exact Nat.mod_lt _ (by omega)
      have hr := toInt_nonneg_of_lt (a.srem b) (by omega)
      obtain ⟨r, hreach, hgcd⟩ := ih (a.srem b).toNat (by omega) b (a.srem b) (.int (a.srem b)) h rfl
        (by omega) (by omega)
      refine ⟨r, ?_, ?_⟩
      · refine .jump (s' := .b21 a b l2) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b17, hb0, hz]) ?_
        exact .jump (s' := .b17 b (a.srem b) (.int (a.srem b))) (h' := h)
          (by simp [gcd_II_I.step, gcd_II_I.step_b21, hb0]) hreach
      · rw [hgcd, hrem, Nat.gcd_comm a.toNat, Nat.gcd_rec b.toNat a.toNat, Nat.gcd_comm]

/-- Evidence `GCD.javadoc.class` ("The Greatest Common Divisor (GCD) of two or more integers is
    the largest positive integer that divides each of the integers without leaving a remainder")
    and `GCD.javadoc.return` ("@return gcd").

    **Verified for all non-negative arguments, in every heap:** the method terminates, leaves the
    heap unchanged and returns `gcd(num1, num2)` (with `gcd(0, 0) = 0`). -/
theorem gcd_correct (a b : I32) (h : Heap) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    ∃ r : I32, Calls Prog gcd_II_I.id [.int a, .int b] h (.returned (some (.int r)) h) ∧
      r.toNat = Nat.gcd a.toNat b.toNat := by
  have hs0 : BitVec.slt a 0#32 = false := by simp [BitVec.slt_eq_decide]; omega
  have hs2 : BitVec.sle 0#32 b = true := by simp [BitVec.sle_eq_decide]; omega
  -- the two blocks that check the signs
  have entry : ∀ o, AReaches Prog gcd_II_I.step (.b8 a b) h o → Calls Prog gcd_II_I.id [.int a, .int b] h o := by
    intro o hr
    rw [gcd_II_I.prog_correct]
    refine .jump (s' := .b2 a b) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b0, hs0]) ?_
    exact .jump (s' := .b8 a b) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b2, hs2]) hr
  -- `Math.abs(num1 - num2)` when one argument is zero
  have viaAbs : ∀ r : I32, (bif BitVec.sle 0#32 (a - b) then a - b else -(a - b)) = r →
      AReaches Prog gcd_II_I.step (.b12 a b) h (.returned (some (.int r)) h) := by
    intro r hr
    have habs := java_lang_Math.abs_I_I.calls (a - b) h
    simp only [jvm_fn] at habs
    have habs' : Calls Prog java_lang_Math.abs_I_I.id [.int (a - b)] h (.returned (some (.int r)) h) := by
      rw [← hr]; cases hc : BitVec.sle 0#32 (a - b) <;> simpa [hc] using habs
    refine .callRet (x := r)
      (rfl : gcd_II_I.step (.b12 a b) h = AStep.call java_lang_Math.abs_I_I.id [Value.int (a - b)] h RetTy.int (fun r1' => .b16 a b r1'))
      habs' rfl ?_
    exact .halt (by simp [gcd_II_I.step, gcd_II_I.step_b16])
  by_cases ha0 : a = 0#32
  · -- gcd(0, b) = b
    subst ha0
    refine ⟨b, entry _ ?_, by simp⟩
    refine .jump (s' := .b12 0#32 b) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b8]) (viaAbs b ?_)
    by_cases hb0 : b = 0#32
    · subst hb0; decide
    · have hbn := toInt_eq_toNat b hb
      have hblt := toNat_lt_of_nonneg b hb
      have hbpos : 0 < b.toNat := by
        rcases Nat.eq_zero_or_pos b.toNat with h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hb0
        · exact h0
      have hneg : (-b).toInt = -b.toInt :=
        BitVec.toInt_neg_of_ne_intMin (by rintro rfl; revert hb; decide)
      have hsle : BitVec.sle 0#32 (-b) = false := by simp [BitVec.sle_eq_decide, hneg]; omega
      simp [hsle]
  · by_cases hb0 : b = 0#32
    · -- gcd(a, 0) = a
      subst hb0
      refine ⟨a, entry _ ?_, by simp⟩
      refine .jump (s' := .b10 a 0#32) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b8, ha0]) ?_
      refine .jump (s' := .b12 a 0#32) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b10]) (viaAbs a ?_)
      have hsle : BitVec.sle 0#32 a = true := by simp [BitVec.sle_eq_decide]; omega
      simp [hsle]
    · -- both positive: Euclid's loop
      have hbn := toInt_eq_toNat b hb
      have hbpos : 0 < b.toNat := by
        rcases Nat.eq_zero_or_pos b.toNat with h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hb0
        · exact h0
      obtain ⟨r, hreach, hgcd⟩ := loop b.toNat a b .top h rfl ha (by omega)
      refine ⟨r, entry _ ?_, hgcd⟩
      refine .jump (s' := .b10 a b) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b8, ha0]) ?_
      exact .jump (s' := .b17 a b .top) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b10, hb0]) hreach

/-- Evidence `GCDTest.negative` (three `assertThrows(ArithmeticException.class, ...)` tests).

    **Verified for all arguments:** if either argument is negative the method throws an
    `ArithmeticException` without a message. -/
theorem gcd_negative_throws (a b : I32) (h : Heap) (hneg : a.toInt < 0 ∨ b.toInt < 0) :
    Calls Prog gcd_II_I.id [.int a, .int b] h
      (.threw { cls := "java/lang/ArithmeticException", msg := .none }
        (h.alloc (.exn "java/lang/ArithmeticException" .none))) := by
  rw [gcd_II_I.prog_correct]
  by_cases ha : a.toInt < 0
  · have hs0 : BitVec.slt a 0#32 = true := by simp [BitVec.slt_eq_decide]; omega
    refine .jump (s' := .b4 a b) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b0, hs0]) ?_
    exact .halt (by simp [gcd_II_I.step, gcd_II_I.step_b4])
  · have hs0 : BitVec.slt a 0#32 = false := by simp [BitVec.slt_eq_decide]; omega
    have hs2 : BitVec.sle 0#32 b = false := by simp [BitVec.sle_eq_decide]; omega
    refine .jump (s' := .b2 a b) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b0, hs0]) ?_
    refine .jump (s' := .b4 a b) (h' := h) (by simp [gcd_II_I.step, gcd_II_I.step_b2, hs2]) ?_
    exact .halt (by simp [gcd_II_I.step, gcd_II_I.step_b4])

end Specs.GCD
