/-
  Specs for `com.thealgorithms.maths.GCDRecursion.gcd(int, int)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Specs.JDK
import Specs.TheAlgorithms.Throws
import Gen.Facts.com_thealgorithms_maths_GCDRecursion

set_option maxRecDepth 100000

open JVM Gen SpecLib Specs.JDK
open Gen.com_thealgorithms_maths_GCDRecursion

namespace Specs.GCDRecursion

/-- Evidence `GCDRecursion.javadoc.return` ("get greatest common divisor ... @return gcd").
    **Verified for all non-negative arguments, in every environment and in every heap in which
    `java.lang.Math` is initialised** (the method calls `Math.abs` when an argument is 0): the
    method returns `gcd(a, b)` (`gcd(0, 0) = 0`) and leaves the heap as it was — by induction on
    the second argument, the recursive call `gcd(b, a % b)` being the method's own. -/
theorem gcd_correct (env : Env) (N : Nat) : ∀ (a b : I32) (h : Heap), MathReady h → 0 ≤ a.toInt → 0 ≤ b.toInt →
    b.toNat = N → ∃ r : I32, Calls (Prog env) cls gcd.id [.int a, .int b] h (.returned (some (.int r)) h) ∧
      r.toNat = Nat.gcd a.toNat b.toNat := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro a b h hm ha hb hN
    have hs0 : BitVec.slt a 0#32 = false := by simp [BitVec.slt_eq_decide]; omega
    have hs2 : BitVec.sle 0#32 b = true := by simp [BitVec.sle_eq_decide]; omega
    have entry : ∀ o, AReaches (Prog env) (gcd.step (Prog env)) (.b8 a b) h o → Calls (Prog env) cls gcd.id [.int a, .int b] h o := by
      intro o hr
      rw [gcd.calls_iff]
      astep [gcd.step, gcd.step_b0, hs0]
      astep [gcd.step, gcd.step_b2, hs2]
      exact hr
    -- `Math.abs(a - b)` when an argument is 0
    have viaAbs : ∀ r : I32, (bif BitVec.sle 0#32 (a - b) then a - b else -(a - b)) = r →
        AReaches (Prog env) (gcd.step (Prog env)) (.b12 a b) h (.returned (some (.int r)) h) := by
      intro r hr
      have habs := abs_int env (a - b) h hm
      rw [hr] at habs
      simp only [AReaches, gcd.step, gcd.step_b12]
      exact .callRet habs rfl .halt
    by_cases ha0 : a = 0#32
    · subst ha0
      refine ⟨b, entry _ ?_, by simp⟩
      astep [gcd.step, gcd.step_b8]
      refine viaAbs b ?_
      by_cases hb0 : b = 0#32
      · subst hb0; decide
      · have hneg : (-b).toInt = -b.toInt :=
          BitVec.toInt_neg_of_ne_intMin (by rintro rfl; revert hb; decide)
        have hsle : BitVec.sle 0#32 (-b) = false := by
          simp only [BitVec.sle_eq_decide, hneg]
          have : b.toInt ≠ 0 := fun e => hb0 (BitVec.eq_of_toInt_eq (by simpa using e))
          simp; omega
        simp [hsle]
    · by_cases hb0 : b = 0#32
      · subst hb0
        refine ⟨a, entry _ ?_, by simp⟩
        astep [gcd.step, gcd.step_b8, ha0]
        astep [gcd.step, gcd.step_b10]
        refine viaAbs a ?_
        have hsle : BitVec.sle 0#32 a = true := by simp [BitVec.sle_eq_decide]; omega
        simp [hsle]
      · have hbpos : 0 < b.toNat := by
          rcases Nat.eq_zero_or_pos b.toNat with e | e
          · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) hb0
          · exact e
        have hrem := srem_toNat a b ha hb
        by_cases hz : a.srem b = 0#32
        · refine ⟨b, entry _ ?_, ?_⟩
          · astep [gcd.step, gcd.step_b8, ha0]
            astep [gcd.step, gcd.step_b10, hb0]
            astep [gcd.step, gcd.step_b17, hb0, hz]
            ahalt [gcd.step, gcd.step_b21]
          · have : a.toNat % b.toNat = 0 := by rw [← hrem, hz]; rfl
            exact (Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero this)).symm
        · have hrlt : (a.srem b).toNat < b.toNat := by rw [hrem]; exact Nat.mod_lt _ (by omega)
          have hr0 := toInt_nonneg_of_lt (a.srem b) (by have := toNat_lt_of_nonneg b hb; omega)
          obtain ⟨r, hc, hg⟩ := ih (a.srem b).toNat (by omega) b (a.srem b) h hm hb (by omega) rfl
          refine ⟨r, entry _ ?_, ?_⟩
          · astep [gcd.step, gcd.step_b8, ha0]
            astep [gcd.step, gcd.step_b10, hb0]
            astep [gcd.step, gcd.step_b17, hb0, hz]
            simp only [gcd.step, gcd.step_b23, hb0, decide_false, Bool.cond_false]
            exact .callRet hc rfl .halt
          · rw [hg, hrem, Nat.gcd_comm a.toNat, Nat.gcd_rec b.toNat a.toNat, Nat.gcd_comm]

/-- If an argument is negative: `throw new ArithmeticException()`, for every heap in which the
    exception's class is ready. -/
theorem negative_throws (env : Env) (a b : I32) (h : Heap) (hneg : a.toInt < 0 ∨ b.toInt < 0)
    (hA : h.started java_lang_ArithmeticException.cls = true) (hT : Throws.ThrowableReady h) :
    ∃ e Y, Calls (Prog env) cls gcd.id [.int a, .int b] h (.threw e Y) ∧
      Throws.ThrewNew h Y java_lang_ArithmeticException.cls e .null := by
  have hT' : Throws.ThrowableReady (h.alloc (.obj 2173 ((Prog env).fieldsOf 2173))) := hT.of_statics rfl rfl
  obtain ⟨Y, hrun, fs', hY, hm, hother, -, -, -, -⟩ := Throws.arithInit_runs env hT'
    (by rw [Throws.arith_fields]; exact Specs.JDKString.get?_alloc_self _ _)
  have b4 : AReaches (Prog env) (gcd.step (Prog env)) (.b4 a b) h (.threw h.size Y) := by
    simp only [AReaches, gcd.step, gcd.step_b4]
    refine ARun.initOk (Specs.JDKString.init_of ⟨_, rfl⟩ hA) ?_
    refine ARun.callRet hrun rfl ?_
    simp only [Heap.withObj, hY]
    exact ARun.halt
  refine ⟨h.size, Y, ?_, fs', hY, hm, Nat.le_refl _, fun x hx => ?_⟩
  · rw [gcd.calls_iff]
    by_cases ha : a.toInt < 0
    · have hs0 : BitVec.slt a 0#32 = true := by simp [BitVec.slt_eq_decide]; omega
      astep [gcd.step, gcd.step_b0, hs0]
      exact b4
    · have hs0 : BitVec.slt a 0#32 = false := by simp [BitVec.slt_eq_decide]; omega
      have hs2 : BitVec.sle 0#32 b = false := by simp [BitVec.sle_eq_decide]; omega
      astep [gcd.step, gcd.step_b0, hs0]
      astep [gcd.step, gcd.step_b2, hs2]
      exact b4
  · rw [hother x (by rw [Specs.JDKString.size_alloc]; omega) (by omega), Specs.JDKString.get?_alloc_lt hx]

end Specs.GCDRecursion
