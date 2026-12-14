/-
  Specs for `com.thealgorithms.maths.DigitalRoot`: `single(int)` (the sum of the decimal
  digits, by recursion) and `digitalRoot(int)` (that sum taken again until one digit is left).
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Specs.TheAlgorithms.ReverseNumber
import Gen.Facts.com_thealgorithms_maths_DigitalRoot

set_option maxRecDepth 100000

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_DigitalRoot

namespace Specs.DigitalRoot

/-- The sum of the decimal digits of `n`. -/
def dsum (n : Nat) : Nat := if n ≤ 9 then n else n % 10 + dsum (n / 10)
termination_by n
decreasing_by omega

theorem dsum_small (n : Nat) (hn : n ≤ 9) : dsum n = n := by rw [dsum]; simp [hn]
theorem dsum_big (n : Nat) (hn : ¬ n ≤ 9) : dsum n = n % 10 + dsum (n / 10) := by rw [dsum]; simp [hn]

/-- The digits' sum is the number modulo 9, no greater than it, smaller from two digits on, and
    positive for a positive number. -/
theorem dsum_facts (n : Nat) : dsum n % 9 = n % 9 ∧ dsum n ≤ n ∧ (10 ≤ n → dsum n < n) ∧ (0 < n → 0 < dsum n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 9
    · rw [dsum_small n hn]; omega
    · rw [dsum_big n hn]
      obtain ⟨h1, h2, h3, h4⟩ := ih (n / 10) (by omega)
      generalize dsum (n / 10) = s at h1 h2 h3 h4
      refine ⟨by omega, by omega, fun _ => by omega, fun _ => by omega⟩

/-- The digital root: `0` for `0`, otherwise the digit from 1 to 9 that is `n` modulo 9. -/
def dr (n : Nat) : Nat := if n = 0 then 0 else 1 + (n - 1) % 9

/-- **`single(n)`, for every `n ≥ 0`, in every environment and every heap**: the sum of the
    decimal digits of `n`, the heap left as it was — by induction on `n`, the recursive call
    being the method's own. -/
theorem single_correct (env : Env) (N : Nat) : ∀ (n : I32) (h : Heap), 0 ≤ n.toInt → n.toNat = N →
    Calls (Prog env) cls single.id [.int n] h (.returned (some (.int (BitVec.ofNat 32 (dsum N)))) h) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro n h hn hN
    have hn' := toInt_eq_toNat n hn
    rw [single.calls_iff]
    by_cases h9 : N ≤ 9
    · have hs : BitVec.slt 9#32 n = false := by simp [BitVec.slt_eq_decide]; omega
      rw [dsum_small N h9]
      astep [single.step, single.step_b0, hs]
      have : n = BitVec.ofNat 32 N := by rw [← hN]; simp
      rw [← this]
      ahalt [single.step, single.step_b3]
    · have hs : BitVec.slt 9#32 n = true := by simp [BitVec.slt_eq_decide]; omega
      have hq := Specs.ReverseNumber.sdiv_toNat n 10#32 hn (by decide)
      have hrm := srem_toNat n 10#32 hn (by decide)
      have hqn : 0 ≤ (n.sdiv 10#32).toInt := by
        rw [toInt_nonneg_of_lt _ (by rw [hq]; have := toNat_lt_of_nonneg n hn; simp; omega)]; omega
      have hrec := ih (N / 10) (by omega) (n.sdiv 10#32) h hqn (by rw [hq, hN]; rfl)
      astep [single.step, single.step_b0, hs]
      simp only [single.step, single.step_b5, show decide ((10 : I32) = 0#32) = false by decide, Bool.cond_false]
      refine ARun.callRet hrec rfl ?_
      rw [dsum_big N h9, show n.srem 10#32 + BitVec.ofNat 32 (dsum (N / 10)) = BitVec.ofNat 32 (N % 10 + dsum (N / 10)) by
        apply BitVec.eq_of_toNat_eq; simp [hrm, hN]]
      exact ARun.halt

/-- **`digitalRoot(n)`, for every `n ≥ 0`, in every environment and every heap**: the digital
    root of `n` — `0` for `0`, otherwise `1 + (n - 1) % 9` — the heap left as it was. By
    induction on `n`: the sum of the digits is smaller (from two digits on) and the same modulo 9. -/
theorem digitalRoot_correct (env : Env) (N : Nat) : ∀ (n : I32) (h : Heap), 0 ≤ n.toInt → n.toNat = N →
    Calls (Prog env) cls digitalRoot.id [.int n] h (.returned (some (.int (BitVec.ofNat 32 (dr N)))) h) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro n h hn hN
    have hsg := single_correct env N n h hn hN
    obtain ⟨m9, hle, hlt, hpos⟩ := dsum_facts N
    have hNlt := toNat_lt_of_nonneg n hn
    rw [digitalRoot.calls_iff]
    simp only [AReaches, digitalRoot.step, digitalRoot.step_b0]
    refine ARun.callRet hsg rfl ?_
    have hS : (BitVec.ofNat 32 (dsum N)).toInt = dsum N := by
      rw [toInt_nonneg_of_lt _ (by simp; omega)]; simp; omega
    by_cases h9 : dsum N ≤ 9
    · have hs : BitVec.slt 9#32 (BitVec.ofNat 32 (dsum N)) = false := by
        simp only [BitVec.slt_eq_decide, hS]; simp; omega
      simp only [hs, Bool.cond_false]
      refine ARun.jump ?_
      simp only [digitalRoot.step, digitalRoot.step_b4]
      refine ARun.callRet hsg rfl ?_
      have : dsum N = dr N := by
        unfold dr; split
        · rename_i h0; rw [h0]; exact dsum_small 0 (by omega)
        · omega
      rw [this]
      exact ARun.halt
    · have hs : BitVec.slt 9#32 (BitVec.ofNat 32 (dsum N)) = true := by
        simp only [BitVec.slt_eq_decide, hS]; simp; omega
      simp only [hs, Bool.cond_true]
      refine ARun.jump ?_
      simp only [digitalRoot.step, digitalRoot.step_b7]
      refine ARun.callRet hsg rfl ?_
      have hN10 : 10 ≤ N := by
        rcases Nat.lt_or_ge N 10 with hc | hc
        · exact absurd (by rw [dsum_small N (by omega)]; omega) h9
        · exact hc
      have hrec := ih (dsum N) (hlt hN10) (BitVec.ofNat 32 (dsum N)) h (by rw [hS]; omega)
        (by simp; omega)
      refine ARun.callRet hrec rfl ?_
      have : dr (dsum N) = dr N := by
        unfold dr; split <;> split <;> omega
      rw [this]
      exact ARun.halt

end Specs.DigitalRoot
