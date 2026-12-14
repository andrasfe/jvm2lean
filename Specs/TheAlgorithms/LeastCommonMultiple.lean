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

/-! ### Where the claim holds: positive arguments whose least common multiple is an `int` -/

theorem ofNat_toInt (H : Nat) (hH : H < 2 ^ 31) : (BitVec.ofNat 32 H).toInt = H := by
  rw [toInt_nonneg_of_lt _ (by simp; omega)]; simp; omega

theorem srem_ofNat (H : Nat) (x : I32) (hH : H < 2 ^ 31) (hx : 0 ≤ x.toInt) :
    (BitVec.srem (BitVec.ofNat 32 H) x = 0#32) ↔ H % x.toNat = 0 := by
  have := srem_toNat (BitVec.ofNat 32 H) x (by rw [ofNat_toInt H hH]; omega) hx
  rw [show (BitVec.ofNat 32 H).toNat = H by simp; omega] at this
  constructor
  · intro e; rw [e] at this; simp at this; omega
  · intro e; apply BitVec.eq_of_toNat_eq; rw [this, e]; rfl

/-- The search (blocks `b14` to `b27`), by induction on the multiples of `M` (the greater
    argument) still below the least common multiple `L`: from `high = j * M` it returns `L`. -/
theorem loop (Q : Program) (h : Heap) (a b : I32) (cmv : I32) (ha : 0 < a.toInt) (hb : 0 < b.toInt)
    (M : Nat) (hMa : a.toNat ∣ M ∨ b.toNat ∣ M) (hM : 0 < M)
    (hML : M ∣ Nat.lcm a.toNat b.toNat) (hL : Nat.lcm a.toNat b.toNat < 2 ^ 31) (n : Nat) :
    ∀ j, Nat.lcm a.toNat b.toNat / M - j = n → 1 ≤ j → j * M ≤ Nat.lcm a.toNat b.toNat →
    AReaches Q (lcm.step Q) (.b14 a b (BitVec.ofNat 32 (j * M)) (BitVec.ofNat 32 M) cmv) h
      (.returned (some (.int (BitVec.ofNat 32 (Nat.lcm a.toNat b.toNat)))) h) := by
  have hA := toInt_eq_toNat a (by omega)
  have hB := toInt_eq_toNat b (by omega)
  have ha0 : a ≠ 0#32 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0#32 := by rintro rfl; simp at hb
  have hLpos : 0 < Nat.lcm a.toNat b.toNat := Nat.lcm_pos (by omega) (by omega)
  obtain ⟨q, hq⟩ := hML
  induction n with
  | zero =>
    intro j hn hj hjL
    -- the last multiple: `L` itself, which both divide
    have hjq : j * M = Nat.lcm a.toNat b.toNat := by
      rw [hq] at hjL hn ⊢; rw [Nat.mul_div_cancel_left _ hM] at hn
      have : j ≤ q := Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm q]; exact hjL) hM
      rw [Nat.mul_comm]; congr 1; omega
    have h1 : BitVec.srem (BitVec.ofNat 32 (j * M)) a = 0#32 :=
      (srem_ofNat _ a (by omega) (by omega)).2 (by rw [hjq]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_lcm_left _ _))
    have h2 : BitVec.srem (BitVec.ofNat 32 (j * M)) b = 0#32 :=
      (srem_ofNat _ b (by omega) (by omega)).2 (by rw [hjq]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_lcm_right _ _))
    astep [lcm.step, lcm.step_b14, ha0]
    astep [lcm.step, lcm.step_b16, ha0, h1]
    astep [lcm.step, lcm.step_b20, hb0, h2]
    astep [lcm.step, lcm.step_b24]
    rw [hjq]
    ahalt [lcm.step, lcm.step_b32]
  | succ n ih =>
    intro j hn hj hjL
    have hlt : j * M < Nat.lcm a.toNat b.toNat := by
      rw [hq] at hn hjL ⊢; rw [Nat.mul_div_cancel_left _ hM] at hn
      rw [Nat.mul_comm M q]; exact Nat.mul_lt_mul_of_pos_right (by omega) hM
    have hnext : (j + 1) * M ≤ Nat.lcm a.toNat b.toNat := by
      rw [hq] at hlt ⊢; rw [Nat.mul_comm M q] at hlt ⊢
      have : j < q := Nat.lt_of_mul_lt_mul_right hlt
      exact Nat.mul_le_mul_right _ (by omega)
    have hadd : BitVec.ofNat 32 (j * M) + BitVec.ofNat 32 M = BitVec.ofNat 32 ((j + 1) * M) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul] <;> omega
    have hrec := ih (j + 1) (by omega) (by omega) hnext
    -- not both divide `j * M` (else `L` would divide it, and it is smaller)
    have hnot : ¬ (j * M % a.toNat = 0 ∧ j * M % b.toNat = 0) := by
      rintro ⟨e1, e2⟩
      have hd := Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero e1) (Nat.dvd_of_mod_eq_zero e2)
      have := Nat.le_of_dvd (by have := Nat.mul_le_mul_right M hj; omega) hd
      omega
    astep [lcm.step, lcm.step_b14, ha0]
    by_cases e1 : j * M % a.toNat = 0
    · have h1 : BitVec.srem (BitVec.ofNat 32 (j * M)) a = 0#32 := (srem_ofNat _ a (by omega) (by omega)).2 e1
      have h2 : BitVec.srem (BitVec.ofNat 32 (j * M)) b ≠ 0#32 := fun e =>
        hnot ⟨e1, (srem_ofNat _ b (by omega) (by omega)).1 e⟩
      astep [lcm.step, lcm.step_b16, ha0, h1]
      astep [lcm.step, lcm.step_b20, hb0, h2]
      astep [lcm.step, lcm.step_b27, hadd]
      exact hrec
    · have h1 : BitVec.srem (BitVec.ofNat 32 (j * M)) a ≠ 0#32 := fun e =>
        e1 ((srem_ofNat _ a (by omega) (by omega)).1 e)
      astep [lcm.step, lcm.step_b16, ha0, h1]
      astep [lcm.step, lcm.step_b27, hadd]
      exact hrec

/-- **The claim holds for positive arguments whose least common multiple fits in an `int`**,
    in every environment and every heap, which the method leaves as it was. -/
theorem holds_without_overflow (env : Env) (a b : I32) (h : Heap) (ha : 0 < a.toInt) (hb : 0 < b.toInt)
    (hL : Nat.lcm a.toNat b.toNat < 2 ^ 31) :
    Calls (Prog env) cls lcm.id [.int a, .int b] h
      (.returned (some (.int (BitVec.ofNat 32 (Nat.lcm a.toNat b.toNat)))) h) ∧
    (BitVec.ofNat 32 (Nat.lcm a.toNat b.toNat)).toInt = Nat.lcm a.toInt.toNat b.toInt.toNat := by
  have hA := toInt_eq_toNat a (by omega)
  have hB := toInt_eq_toNat b (by omega)
  refine ⟨?_, ?_⟩
  · rw [lcm.calls_iff]
    by_cases hab : a.toInt ≤ b.toInt
    · have hs : BitVec.sle a b = true := by simp [BitVec.sle_eq_decide, hab]
      astep [lcm.step, lcm.step_b0, hs]
      have hbv : b = BitVec.ofNat 32 (1 * b.toNat) := by simp
      have := loop (Prog env) h a b 0#32 ha hb b.toNat (Or.inr (Nat.dvd_refl _)) (by omega) (Nat.dvd_lcm_right _ _) hL
        _ 1 rfl (Nat.le_refl _) (by rw [Nat.one_mul]; exact Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_right _ _))
      rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      astep [lcm.step, lcm.step_b10]
      exact this
    · have hs : BitVec.sle a b = false := by simp [BitVec.sle_eq_decide]; omega
      astep [lcm.step, lcm.step_b0, hs]
      have := loop (Prog env) h a b 0#32 ha hb a.toNat (Or.inl (Nat.dvd_refl _)) (by omega) (Nat.dvd_lcm_left _ _) hL
        _ 1 rfl (Nat.le_refl _) (by rw [Nat.one_mul]; exact Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left _ _))
      rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      astep [lcm.step, lcm.step_b5]
      exact this
  · rw [ofNat_toInt _ hL]
    have e1 : a.toInt.toNat = a.toNat := by omega
    have e2 : b.toInt.toNat = b.toNat := by omega
    rw [e1, e2]

end Specs.LeastCommonMultiple
