/-
  Specs for `com.thealgorithms.maths.LeonardoNumber`: `leonardoNumber(int)` (a recursion) and
  `leonardoNumberIterative(int)` (a loop).
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_LeonardoNumber

set_option maxRecDepth 100000

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_LeonardoNumber

namespace Specs.LeonardoNumber

/-- The Leonardo numbers: `L(0) = L(1) = 1`, `L(n + 2) = L(n + 1) + L(n) + 1`. -/
def leo : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => leo (n + 1) + leo n + 1

example : leo 5 = 15 := by decide

theorem toInt_ofNat_small (i : Nat) (hi : i < 2 ^ 31) : (BitVec.ofNat 32 i).toInt = i := by
  rw [toInt_nonneg_of_lt _ (by simp; omega)]; simp; omega

theorem ofNat_sub (n : I32) (k N : Nat) (hn : n.toNat = N) (hk : k ≤ N) :
    n - BitVec.ofNat 32 k = BitVec.ofNat 32 (N - k) := by
  apply BitVec.eq_of_toNat_eq; simp [hn]; omega

/-- **`leonardoNumber(n)`, for every `n ≥ 0`, in every environment and every heap**: `L(n)` in
    `int` arithmetic (modulo `2^32`), the heap left as it was — by induction on `n`, its two
    recursive calls being the method's own. -/
theorem recursive_correct (env : Env) (N : Nat) : ∀ (n : I32) (h : Heap), 0 ≤ n.toInt → n.toNat = N →
    Calls (Prog env) cls leonardoNumber.id [.int n] h (.returned (some (.int (BitVec.ofNat 32 (leo N)))) h) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro n h hn hN
    have hlt := toNat_lt_of_nonneg n hn
    have hs : BitVec.sle 0#32 n = true := by simp [BitVec.sle_eq_decide]; omega
    rw [leonardoNumber.calls_iff]
    astep [leonardoNumber.step, leonardoNumber.step_b0, hs]
    match N, hN with
    | 0, hN =>
      have h0 : n = 0#32 := BitVec.eq_of_toNat_eq (by rw [hN]; rfl)
      astep [leonardoNumber.step, leonardoNumber.step_b8, h0]
      ahalt [leonardoNumber.step, leonardoNumber.step_b13, leo]
    | 1, hN =>
      have h0 : n ≠ 0#32 := by intro e; rw [e] at hN; simp at hN
      have h1 : n = 1#32 := BitVec.eq_of_toNat_eq (by rw [hN]; rfl)
      astep [leonardoNumber.step, leonardoNumber.step_b8, h0]
      astep [leonardoNumber.step, leonardoNumber.step_b10, h1]
      ahalt [leonardoNumber.step, leonardoNumber.step_b13, leo]
    | M + 2, hN =>
      have h0 : n ≠ 0#32 := by intro e; rw [e] at hN; simp at hN
      have h1 : n ≠ 1#32 := by intro e; rw [e] at hN; simp at hN
      have hr1 := ih (M + 1) (by omega) (n - 1#32) h
        (by rw [toInt_nonneg_of_lt _ (by rw [ofNat_sub n 1 _ hN (by omega)]; simp; omega)]; omega)
        (by rw [ofNat_sub n 1 _ hN (by omega)]; simp; omega)
      have hr2 := ih M (by omega) (n - 2#32) h
        (by rw [toInt_nonneg_of_lt _ (by rw [ofNat_sub n 2 _ hN (by omega)]; simp; omega)]; omega)
        (by rw [ofNat_sub n 2 _ hN (by omega)]; simp; omega)
      astep [leonardoNumber.step, leonardoNumber.step_b8, h0]
      astep [leonardoNumber.step, leonardoNumber.step_b10, h1]
      simp only [leonardoNumber.step, leonardoNumber.step_b15]
      refine ARun.callRet hr1 rfl ?_
      refine ARun.callRet hr2 rfl ?_
      rw [show BitVec.ofNat 32 (leo (M + 1)) + BitVec.ofNat 32 (leo M) + 1#32 = BitVec.ofNat 32 (leo (M + 2)) by
        apply BitVec.eq_of_toNat_eq; simp [leo] <;> omega]
      exact ARun.halt

/-- The loop of the iterative version (blocks `b21`, `b24`), by induction on the steps left:
    with `previous = L(i - 2)` and `current = L(i - 1)` (in `int` arithmetic) it returns `L(N)`. -/
theorem loop (Q : Program) (h : Heap) (n : I32) (N : Nat) (hN : n.toNat = N) (hn : 0 ≤ n.toInt) (hmax : N < 2147483647)
    (m : Nat) : ∀ (i : Nat) (l4 : Value), N + 1 - i = m → 2 ≤ i → i ≤ N + 1 →
    AReaches Q (leonardoNumberIterative.step Q)
      (.b21 n (BitVec.ofNat 32 (leo (i - 2))) (BitVec.ofNat 32 (leo (i - 1))) (BitVec.ofNat 32 i) l4) h
      (.returned (some (.int (BitVec.ofNat 32 (leo N)))) h) := by
  have hnI := toInt_eq_toNat n hn
  induction m with
  | zero =>
    intro i l4 hm hi hiN
    have hie : i = N + 1 := by omega
    subst hie
    have hs : BitVec.slt n (BitVec.ofNat 32 (N + 1)) = true := by
      simp only [BitVec.slt_eq_decide, decide_eq_true_eq, toInt_ofNat_small (N + 1) (by omega)]; omega
    astep [leonardoNumberIterative.step, leonardoNumberIterative.step_b21, hs]
    rw [show N + 1 - 1 = N by omega]
    ahalt [leonardoNumberIterative.step, leonardoNumberIterative.step_b36]
  | succ m ih =>
    intro i l4 hm hi hiN
    have hs : BitVec.slt n (BitVec.ofNat 32 i) = false := by
      simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not, toInt_ofNat_small i (by omega)]; omega
    have hrec := ih (i + 1) (.int (BitVec.ofNat 32 (leo (i - 1)) + BitVec.ofNat 32 (leo (i - 2)) + 1#32))
      (by omega) (by omega) (by omega)
    astep [leonardoNumberIterative.step, leonardoNumberIterative.step_b21, hs]
    have e1 : BitVec.ofNat 32 (leo (i - 1)) + BitVec.ofNat 32 (leo (i - 2)) + 1#32 = BitVec.ofNat 32 (leo (i + 1 - 1)) := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      apply BitVec.eq_of_toNat_eq
      simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega, show j + 2 + 1 - 1 = j + 2 by omega, leo]
      simp <;> omega
    have e2 : BitVec.ofNat 32 (leo (i - 1)) = BitVec.ofNat 32 (leo (i + 1 - 2)) := by
      rw [show i + 1 - 2 = i - 1 by omega]
    have e3 : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    astep [leonardoNumberIterative.step, leonardoNumberIterative.step_b24]
    rw [e3, e1, e2]
    rw [e1] at hrec
    exact hrec

/-- **`leonardoNumberIterative(n)`, for every `n` from 0 to `Integer.MAX_VALUE - 1`, in every
    environment and every heap**: `L(n)` in `int` arithmetic, the same as `leonardoNumber(n)`,
    the heap left as it was.  (For `Integer.MAX_VALUE` the loop `i <= n` never ends: `i`
    overflows.) -/
theorem iterative_correct (env : Env) (n : I32) (h : Heap) (hn : 0 ≤ n.toInt) (hmax : n.toInt < 2147483647) :
    Calls (Prog env) cls leonardoNumberIterative.id [.int n] h
      (.returned (some (.int (BitVec.ofNat 32 (leo n.toNat)))) h) := by
  have hnI := toInt_eq_toNat n hn
  have hs : BitVec.sle 0#32 n = true := by simp [BitVec.sle_eq_decide]; omega
  rw [leonardoNumberIterative.calls_iff]
  astep [leonardoNumberIterative.step, leonardoNumberIterative.step_b0, hs]
  by_cases h0 : n.toNat = 0
  · have hz : n = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
    astep [leonardoNumberIterative.step, leonardoNumberIterative.step_b8, hz]
    ahalt [leonardoNumberIterative.step, leonardoNumberIterative.step_b13, leo, BitVec.toNat_ofNat]
  · have hz : n ≠ 0#32 := by intro e; rw [e] at h0; simp at h0
    by_cases h1 : n.toNat = 1
    · have ho : n = 1#32 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
      astep [leonardoNumberIterative.step, leonardoNumberIterative.step_b8, hz]
      astep [leonardoNumberIterative.step, leonardoNumberIterative.step_b10, ho]
      ahalt [leonardoNumberIterative.step, leonardoNumberIterative.step_b13, leo, BitVec.toNat_ofNat]
    · have ho : n ≠ 1#32 := by intro e; rw [e] at h1; simp at h1
      astep [leonardoNumberIterative.step, leonardoNumberIterative.step_b8, hz]
      astep [leonardoNumberIterative.step, leonardoNumberIterative.step_b10, ho]
      astep [leonardoNumberIterative.step, leonardoNumberIterative.step_b15]
      exact loop (Prog env) h n n.toNat rfl hn (by omega) _ 2 .top rfl (Nat.le_refl _) (by omega)

end Specs.LeonardoNumber
