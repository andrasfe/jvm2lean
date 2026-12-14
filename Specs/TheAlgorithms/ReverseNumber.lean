/-
  Specs for `com.thealgorithms.maths.ReverseNumber.reverseNumber(int)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_ReverseNumber

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_ReverseNumber

namespace Specs.ReverseNumber

set_option maxRecDepth 100000

/-- Reverse the decimal digits of `n`, at most `fuel` of them. -/
def revAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc => if n = 0 then acc else revAux fuel (n / 10) (acc * 10 + n % 10)

/-- The number obtained by writing the decimal digits of `n` in reverse order
    (an `int` has at most 10 digits). -/
def reverseDigits (n : Nat) : Nat := revAux 10 n 0

example : reverseDigits 7890 = 987 := by decide
example : reverseDigits 1000000009 = 9000000001 := by decide

/-- Evidence `ReverseNumber.javadoc.return`:
    "@return the number created by reversing the order of digits of the input number". -/
def Claim : Prop :=
  ∀ (env : Env) (n : I32) (h : Heap), 0 ≤ n.toInt →
    ∃ (r : I32) (h' : Heap),
      Calls (Prog env) cls reverseNumber.id [.int n] h (.returned (some (.int r)) h') ∧
      r.toInt = reverseDigits n.toInt.toNat

/-- Counterexample (reproduced on the JVM): `reverseNumber(1000000009)` returns `410065409`;
    the reversal `9000000001` does not fit in an `int`. -/
theorem counterexample (env : Env) :
    Calls (Prog env) cls reverseNumber.id [.int 1000000009#32] {} (.returned (some (.int 410065409#32)) {}) :=
  calls_of_run 100000 (by kernel_rfl)

/-- The claim is false when the reversed number overflows. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, hr⟩ := hc env0 1000000009#32 {} (by decide)
  have he := Runs.unique hcall (counterexample env0)
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  revert hr; decide

/-- On non-negative `int`s, Java's `/` is the quotient of the natural numbers. -/
theorem sdiv_toNat (a b : I32) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    (a.sdiv b).toNat = a.toNat / b.toNat := by
  have ma : a.msb = false := by rw [BitVec.msb_eq_toInt]; simp; omega
  have mb : b.msb = false := by rw [BitVec.msb_eq_toInt]; simp; omega
  simp [BitVec.sdiv, ma, mb]

/-- The loop (blocks `b9`/`b11`), by induction on the number of digits it may still take: from
    `number` (non-negative, below `10 ^ k`) and `result` (the reversal so far, `acc`, in `int`
    arithmetic) it returns `revAux k number acc` in `int` arithmetic, in any heap, which it
    leaves as it was. -/
theorem loop (Q : Program) (k : Nat) : ∀ (number result : I32) (acc : Nat) (h : Heap),
    0 ≤ number.toInt → number.toNat < 10 ^ k → result = BitVec.ofNat 32 acc →
    AReaches Q (reverseNumber.step Q) (.b9 number result) h
      (.returned (some (.int (BitVec.ofNat 32 (revAux k number.toNat acc)))) h) := by
  induction k with
  | zero =>
    intro number result acc h hn hk hr
    have h0 : number = 0#32 := BitVec.eq_of_toNat_eq (by simp at hk ⊢; omega)
    subst h0 hr
    astep [reverseNumber.step, reverseNumber.step_b9]
    ahalt [reverseNumber.step, reverseNumber.step_b26, revAux]
  | succ k ih =>
    intro number result acc h hn hk hr
    by_cases h0 : number = 0#32
    · subst h0 hr
      astep [reverseNumber.step, reverseNumber.step_b9]
      ahalt [reverseNumber.step, reverseNumber.step_b26, revAux]
    · have hpos : 0 < number.toNat := by
        rcases Nat.eq_zero_or_pos number.toNat with e | e
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) h0
        · exact e
      have hn' := toInt_eq_toNat number hn
      have hsle : BitVec.sle number 0#32 = false := by simp [BitVec.sle_eq_decide]; omega
      have hq := sdiv_toNat number 10#32 hn (by decide)
      have hm := srem_toNat number 10#32 hn (by decide)
      have hqn : 0 ≤ (number.sdiv 10#32).toInt := by
        rw [toInt_nonneg_of_lt _ (by rw [hq]; have := toNat_lt_of_nonneg number hn; simp; omega)]; omega
      have hres : result * 10#32 + number.srem 10#32 = BitVec.ofNat 32 (acc * 10 + number.toNat % 10) := by
        subst hr; apply BitVec.eq_of_toNat_eq; simp [hm]
      have hrec := ih (number.sdiv 10#32) (result * 10#32 + number.srem 10#32) (acc * 10 + number.toNat % 10) h hqn
        (by rw [hq]; simp; rw [Nat.pow_succ] at hk; omega) hres
      astep [reverseNumber.step, reverseNumber.step_b9, hsle]
      astep [reverseNumber.step, reverseNumber.step_b11]
      have hrv : revAux (k + 1) number.toNat acc = revAux k (number.sdiv 10#32).toNat (acc * 10 + number.toNat % 10) := by
        rw [hq]; simp [revAux, show number.toNat ≠ 0 by omega]
      rw [hrv]; exact hrec

/-- **Verified for every non-negative argument, in every environment and every heap**: the
    method returns the reversal of the argument's decimal digits in `int` arithmetic — the
    reversal modulo `2^32` — and leaves the heap as it was. -/
theorem returns_reversal_mod (env : Env) (n : I32) (h : Heap) (hn : 0 ≤ n.toInt) :
    Calls (Prog env) cls reverseNumber.id [.int n] h
      (.returned (some (.int (BitVec.ofNat 32 (reverseDigits n.toNat)))) h) := by
  rw [reverseNumber.calls_iff]
  have hs : BitVec.sle 0#32 n = true := by simp [BitVec.sle_eq_decide]; omega
  astep [reverseNumber.step, reverseNumber.step_b0, hs]
  astep [reverseNumber.step, reverseNumber.step_b7]
  exact loop (Prog env) 10 n 0#32 0 h hn (by have := toNat_lt_of_nonneg n hn; omega) rfl

/-- The claim holds whenever the reversal fits in an `int` (it is below `2^31`). -/
theorem holds_without_overflow (env : Env) (n : I32) (h : Heap) (hn : 0 ≤ n.toInt)
    (hb : reverseDigits n.toNat < 2 ^ 31) :
    ∃ r : I32, Calls (Prog env) cls reverseNumber.id [.int n] h (.returned (some (.int r)) h) ∧
      r.toInt = reverseDigits n.toInt.toNat := by
  refine ⟨_, returns_reversal_mod env n h hn, ?_⟩
  rw [toInt_nonneg_of_lt _ (by simp; omega)]
  have : n.toInt.toNat = n.toNat := by rw [toInt_eq_toNat n hn]; simp
  rw [this]; simp; omega

end Specs.ReverseNumber
