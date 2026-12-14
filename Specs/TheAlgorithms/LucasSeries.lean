/-
  Specs for `com.thealgorithms.maths.LucasSeries`: `lucasSeries(int)` (a recursion) and
  `lucasSeriesIteration(int)` (a loop).
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Specs.TheAlgorithms.LeonardoNumber
import Gen.Facts.com_thealgorithms_maths_LucasSeries

set_option maxRecDepth 100000

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_LucasSeries
open Specs.LeonardoNumber (toInt_ofNat_small ofNat_sub)

namespace Specs.LucasSeries

/-- The Lucas numbers, from 1: `2, 1, 3, 4, 7, 11, ...` (`luc 0` is not one of them). -/
def luc : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | n + 3 => luc (n + 2) + luc (n + 1)

example : luc 6 = 11 := by decide

/-- **`lucasSeries(n)`, for every `n ≥ 1`, in every environment and every heap**: the `n`-th
    Lucas number in `int` arithmetic, the heap left as it was — by induction on `n`, its two
    recursive calls being the method's own. -/
theorem recursive_correct (env : Env) (N : Nat) : ∀ (n : I32) (h : Heap), 1 ≤ n.toInt → n.toNat = N →
    Calls (Prog env) cls lucasSeries.id [.int n] h (.returned (some (.int (BitVec.ofNat 32 (luc N)))) h) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro n h hn hN
    have hlt := toNat_lt_of_nonneg n (by omega)
    have hnI := toInt_eq_toNat n (by omega)
    have hs : BitVec.sle 1#32 n = true := by simp [BitVec.sle_eq_decide]; omega
    rw [lucasSeries.calls_iff]
    astep [lucasSeries.step, lucasSeries.step_b0, hs]
    match N, hN with
    | 0, hN => omega
    | 1, hN =>
      have h1 : n = 1#32 := BitVec.eq_of_toNat_eq (by rw [hN]; rfl)
      astep [lucasSeries.step, lucasSeries.step_b9, h1]
      ahalt [lucasSeries.step, lucasSeries.step_b12, luc]
    | 2, hN =>
      have h1 : n ≠ 1#32 := by intro e; rw [e] at hN; simp at hN
      have h2 : n = 2#32 := BitVec.eq_of_toNat_eq (by rw [hN]; rfl)
      astep [lucasSeries.step, lucasSeries.step_b9, h1]
      astep [lucasSeries.step, lucasSeries.step_b14, h2]
      ahalt [lucasSeries.step, lucasSeries.step_b17, luc]
    | M + 3, hN =>
      have h1 : n ≠ 1#32 := by intro e; rw [e] at hN; simp at hN
      have h2 : n ≠ 2#32 := by intro e; rw [e] at hN; simp at hN
      have hr1 := ih (M + 2) (by omega) (n - 1#32) h
        (by rw [toInt_nonneg_of_lt _ (by rw [ofNat_sub n 1 _ hN (by omega)]; simp; omega)]; rw [ofNat_sub n 1 _ hN (by omega)]; simp; omega)
        (by rw [ofNat_sub n 1 _ hN (by omega)]; simp; omega)
      have hr2 := ih (M + 1) (by omega) (n - 2#32) h
        (by rw [toInt_nonneg_of_lt _ (by rw [ofNat_sub n 2 _ hN (by omega)]; simp; omega)]; rw [ofNat_sub n 2 _ hN (by omega)]; simp; omega)
        (by rw [ofNat_sub n 2 _ hN (by omega)]; simp; omega)
      astep [lucasSeries.step, lucasSeries.step_b9, h1]
      astep [lucasSeries.step, lucasSeries.step_b14, h2]
      simp only [lucasSeries.step, lucasSeries.step_b19]
      refine ARun.callRet hr1 rfl ?_
      refine ARun.callRet hr2 rfl ?_
      rw [show BitVec.ofNat 32 (luc (M + 2)) + BitVec.ofNat 32 (luc (M + 1)) = BitVec.ofNat 32 (luc (M + 3)) by
        apply BitVec.eq_of_toNat_eq; simp [luc] <;> omega]
      exact ARun.halt

/-- The loop of the iterative version (blocks `b25`, `b28`), by induction on the steps left:
    with `previous = luc (i - 1)` and `current = luc i` it returns `luc N`. -/
theorem loop (Q : Program) (h : Heap) (n : I32) (N : Nat) (hN : n.toNat = N) (hn : 0 ≤ n.toInt)
    (m : Nat) : ∀ (i : Nat) (l4 : Value), N - i = m → 2 ≤ i → i ≤ N →
    AReaches Q (lucasSeriesIteration.step Q)
      (.b25 n (BitVec.ofNat 32 (luc (i - 1))) (BitVec.ofNat 32 (luc i)) (BitVec.ofNat 32 i) l4) h
      (.returned (some (.int (BitVec.ofNat 32 (luc N)))) h) := by
  have hnI := toInt_eq_toNat n hn
  have hlt := toNat_lt_of_nonneg n hn
  induction m with
  | zero =>
    intro i l4 hm hi hiN
    have hie : i = N := by omega
    subst hie
    have hs : BitVec.sle n (BitVec.ofNat 32 i) = true := by
      rw [← hN]; simp [BitVec.sle_eq_decide]
    astep [lucasSeriesIteration.step, lucasSeriesIteration.step_b25, hs]
    ahalt [lucasSeriesIteration.step, lucasSeriesIteration.step_b38]
  | succ m ih =>
    intro i l4 hm hi hiN
    have hs : BitVec.sle n (BitVec.ofNat 32 i) = false := by
      simp only [BitVec.sle_eq_decide, decide_eq_false_iff_not, toInt_ofNat_small i (by omega)]; omega
    have hrec := ih (i + 1) (.int (BitVec.ofNat 32 (luc (i - 1)) + BitVec.ofNat 32 (luc i)))
      (by omega) (by omega) (by omega)
    astep [lucasSeriesIteration.step, lucasSeriesIteration.step_b25, hs]
    have e1 : BitVec.ofNat 32 (luc (i - 1)) + BitVec.ofNat 32 (luc i) = BitVec.ofNat 32 (luc (i + 1)) := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      apply BitVec.eq_of_toNat_eq
      simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 + 1 = j + 3 by omega, luc]
      simp <;> omega
    have e2 : BitVec.ofNat 32 (luc i) = BitVec.ofNat 32 (luc (i + 1 - 1)) := by
      rw [show i + 1 - 1 = i by omega]
    have e3 : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    astep [lucasSeriesIteration.step, lucasSeriesIteration.step_b28]
    rw [e3, e1, e2]
    rw [e1] at hrec
    exact hrec

/-- **`lucasSeriesIteration(n)`, for every `n ≥ 1`, in every environment and every heap**: the
    `n`-th Lucas number in `int` arithmetic, the same as `lucasSeries(n)`, the heap left as it
    was. -/
theorem iterative_correct (env : Env) (n : I32) (h : Heap) (hn : 1 ≤ n.toInt) :
    Calls (Prog env) cls lucasSeriesIteration.id [.int n] h
      (.returned (some (.int (BitVec.ofNat 32 (luc n.toNat)))) h) := by
  have hnI := toInt_eq_toNat n (by omega)
  have hs : BitVec.sle 1#32 n = true := by simp [BitVec.sle_eq_decide]; omega
  rw [lucasSeriesIteration.calls_iff]
  astep [lucasSeriesIteration.step, lucasSeriesIteration.step_b0, hs]
  by_cases h1 : n.toNat = 1
  · have ho : n = 1#32 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
    astep [lucasSeriesIteration.step, lucasSeriesIteration.step_b9, ho]
    ahalt [lucasSeriesIteration.step, lucasSeriesIteration.step_b12, luc, BitVec.toNat_ofNat]
  · have ho : n ≠ 1#32 := by intro e; rw [e] at h1; simp at h1
    by_cases h2 : n.toNat = 2
    · have ht : n = 2#32 := BitVec.eq_of_toNat_eq (by rw [h2]; rfl)
      astep [lucasSeriesIteration.step, lucasSeriesIteration.step_b9, ho]
      astep [lucasSeriesIteration.step, lucasSeriesIteration.step_b14, ht]
      ahalt [lucasSeriesIteration.step, lucasSeriesIteration.step_b17, luc, BitVec.toNat_ofNat]
    · have ht : n ≠ 2#32 := by intro e; rw [e] at h2; simp at h2
      astep [lucasSeriesIteration.step, lucasSeriesIteration.step_b9, ho]
      astep [lucasSeriesIteration.step, lucasSeriesIteration.step_b14, ht]
      astep [lucasSeriesIteration.step, lucasSeriesIteration.step_b19]
      exact loop (Prog env) h n n.toNat rfl (by omega) _ 2 .top rfl (Nat.le_refl _) (by omega)

end Specs.LucasSeries
