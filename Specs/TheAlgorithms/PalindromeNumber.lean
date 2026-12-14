/-
  Specs for `com.thealgorithms.maths.PalindromeNumber.isPalindrome(int)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Specs.TheAlgorithms.Throws
import Specs.TheAlgorithms.ReverseNumber
import Gen.Facts.com_thealgorithms_maths_PalindromeNumber

set_option maxRecDepth 100000

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_PalindromeNumber

namespace Specs.PalindromeNumber

/-- `acc` followed by the decimal digits of `n` in reverse order. -/
def revAll (n acc : Nat) : Nat := if n = 0 then acc else revAll (n / 10) (acc * 10 + n % 10)
termination_by n
decreasing_by omega

/-- The number whose decimal digits are those of `n` in reverse order. -/
def rev (n : Nat) : Nat := revAll n 0

/-- Reversing keeps the sum of the digits, so the number modulo 9. -/
theorem revAll_mod9 (n : Nat) : ∀ acc, revAll n acc % 9 = (acc + n) % 9 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc
    rw [revAll]; split
    · subst_vars; simp
    · rw [ih (n / 10) (by omega)]; omega

/-- A number of at most `k` digits reversed after `acc` is below `(acc + 1) * 10^k`. -/
theorem revAll_lt (k : Nat) : ∀ n acc, n < 10 ^ k → revAll n acc < (acc + 1) * 10 ^ k := by
  induction k with
  | zero => intro n acc hn; simp at hn; subst hn; rw [revAll]; simp
  | succ k ih =>
    intro n acc hn
    rw [revAll]; split
    · have : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have := Nat.mul_le_mul_left (acc + 1) this; omega
    · have h1 := ih (n / 10) (acc * 10 + n % 10) (by rw [Nat.pow_succ] at hn; omega)
      have h2 : (acc * 10 + n % 10 + 1) * 10 ^ k ≤ (acc + 1) * 10 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (10 ^ k) (show acc * 10 + n % 10 + 1 ≤ (acc + 1) * 10 by omega)
      omega

/-! The arithmetic of `wrapped_rev_eq`, in steps small enough for `omega`. -/

theorem mod32_eq (R N : Nat) (h32 : R % 4294967296 = N % 4294967296) (hN : N < 2147483648) : R % 4294967296 = N := by
  rw [Nat.mod_eq_of_lt (show N < 4294967296 by omega)] at h32; exact h32
theorem of_mod32 (R N : Nat) (hm : R % 4294967296 = N) : ∃ q, R = N + 4294967296 * q :=
  ⟨R / 4294967296, by have := Nat.mod_add_div R 4294967296; omega⟩
theorem wraps_le_two (N q : Nat) (hlt : N + 4294967296 * q < 10000000000) : q ≤ 2 := by omega
theorem wraps_cases (q : Nat) (hq : q ≤ 2) : q = 0 ∨ q = 1 ∨ q = 2 := by omega
theorem not_once (N : Nat) (h9 : (N + 4294967296 * 1) % 9 = N % 9) : False := by omega
theorem not_twice (N : Nat) (h9 : (N + 4294967296 * 2) % 9 = N % 9) : False := by omega

/-- A number below `10^10` that agrees with a non-negative `int` `N` modulo `2^32` and modulo 9
    is `N`: it differs from it by `0`, `2^32` or `2 * 2^32`, and `2^32` is `4` modulo 9. -/
theorem eq_of_mods (R N : Nat) (h32 : R % 4294967296 = N % 4294967296) (h9 : R % 9 = N % 9) (hlt : R < 10000000000)
    (hN : N < 2147483648) : R = N := by
  obtain ⟨q, rfl⟩ := of_mod32 R N (mod32_eq R N h32 hN)
  rcases wraps_cases q (wraps_le_two N q hlt) with rfl | rfl | rfl
  · simp
  · exact (not_once N h9).elim
  · exact (not_twice N h9).elim

/-- **In `int` arithmetic the reversal of a non-negative `int` equals it only if it truly
    does**: the reversal is below `10^10`, so it differs from its value modulo `2^32` by `0`,
    `2^32` or `2 * 2^32`; it equals the number modulo 9 (the same digits), and `2^32` and
    `2 * 2^32` are not multiples of 9. -/
theorem wrapped_rev_eq (N : Nat) (hN : N < 2 ^ 31) : BitVec.ofNat 32 (rev N) = BitVec.ofNat 32 N ↔ rev N = N := by
  have hlt : revAll N 0 < 10000000000 := by
    have h1 := revAll_lt 10 N 0 (Nat.lt_of_lt_of_le hN (by decide))
    rw [show (0 + 1) * 10 ^ 10 = 10000000000 by decide] at h1; exact h1
  have h9 : revAll N 0 % 9 = N % 9 := by have := revAll_mod9 N 0; rw [Nat.zero_add] at this; exact this
  have hN' : N < 2147483648 := by rw [show (2 : Nat) ^ 31 = 2147483648 by decide] at hN; exact hN
  unfold rev
  generalize revAll N 0 = R at hlt h9 ⊢
  constructor
  · intro e
    have h32 := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.reducePow] at h32
    exact eq_of_mods R N h32 h9 hlt hN'
  · intro e; rw [e]

/-- The loop (blocks `b11`, `b13`), by induction on what is left of the number: it ends with
    `reverseNumber` the reversal in `int` arithmetic (`R`) and returns whether that is `number`. -/
theorem loop (Q : Program) (h : Heap) (number : I32) (m : Nat) : ∀ (copy rv R : I32) (acc : Nat) (l3 : Value),
    0 ≤ copy.toInt → copy.toNat = m → rv = BitVec.ofNat 32 acc → R = BitVec.ofNat 32 (revAll m acc) →
    AReaches Q (isPalindrome.step Q) (.b11 number copy rv l3) h
      (.returned (some (.int (bif decide (number = R) then 1#32 else 0#32))) h) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro copy rv R acc l3 hc hm hr hR
    by_cases h0 : m = 0
    · have hz : copy = 0#32 := BitVec.eq_of_toNat_eq (by rw [hm, h0]; rfl)
      have hRr : R = rv := by rw [hR, hr, revAll]; simp [h0]
      subst hz
      rw [hRr]
      astep [isPalindrome.step, isPalindrome.step_b11]
      by_cases he : number = rv
      · astep [isPalindrome.step, isPalindrome.step_b28, he]
        astep [isPalindrome.step, isPalindrome.step_b31]
        ahalt [isPalindrome.step, isPalindrome.step_b34]
      · astep [isPalindrome.step, isPalindrome.step_b28, he]
        astep [isPalindrome.step, isPalindrome.step_b33]
        ahalt [isPalindrome.step, isPalindrome.step_b34]
    · have hnz : copy ≠ 0#32 := by intro e; apply h0; rw [← hm, e]; rfl
      have hq := Specs.ReverseNumber.sdiv_toNat copy 10#32 hc (by decide)
      have hrm := srem_toNat copy 10#32 hc (by decide)
      have hqn : 0 ≤ (copy.sdiv 10#32).toInt := by
        rw [toInt_nonneg_of_lt _ (by rw [hq]; have := toNat_lt_of_nonneg copy hc; simp; omega)]; omega
      have hres : rv * 10#32 + copy.srem 10#32 = BitVec.ofNat 32 (acc * 10 + m % 10) := by
        subst hr; apply BitVec.eq_of_toNat_eq; simp [hrm, hm]
      have hrv : revAll m acc = revAll (m / 10) (acc * 10 + m % 10) := by rw [revAll]; simp [h0]
      have hrec := ih (m / 10) (by omega) (copy.sdiv 10#32) (rv * 10#32 + copy.srem 10#32) R (acc * 10 + m % 10)
        (.int (copy.srem 10#32)) hqn (by rw [hq, hm]; rfl) hres (by rw [hR, hrv])
      astep [isPalindrome.step, isPalindrome.step_b11, hnz]
      astep [isPalindrome.step, isPalindrome.step_b13]
      exact hrec

/-- Evidence `PalindromeNumber.javadoc.return` ("@return {@code true} if {@code n} is palindrome
    number, otherwise {@code false}").  **Verified for every non-negative `int`, in every
    environment and every heap**: the method returns `true` exactly when the number's decimal
    digits read the same in reverse — the reversal is computed in `int` arithmetic and may
    overflow, but it equals the number only when the true reversal does (`wrapped_rev_eq`) —
    and leaves the heap as it was. -/
theorem returns_palindrome (env : Env) (n : I32) (h : Heap) (hn : 0 ≤ n.toInt) :
    Calls (Prog env) cls isPalindrome.id [.int n] h
      (.returned (some (.int (bif decide (rev n.toNat = n.toNat) then 1#32 else 0#32))) h) := by
  rw [isPalindrome.calls_iff]
  have hs : BitVec.sle 0#32 n = true := by simp [BitVec.sle_eq_decide]; omega
  astep [isPalindrome.step, isPalindrome.step_b0, hs]
  astep [isPalindrome.step, isPalindrome.step_b7]
  have hlp := loop (Prog env) h n n.toNat n 0#32 (BitVec.ofNat 32 (rev n.toNat)) 0 .top hn rfl rfl rfl
  have hN := toNat_lt_of_nonneg n hn
  have hnN : BitVec.ofNat 32 n.toNat = n := by simp
  have e1 : (n = BitVec.ofNat 32 (rev n.toNat)) ↔ rev n.toNat = n.toNat := by
    rw [← wrapped_rev_eq _ hN, hnN]; exact ⟨fun e => e.symm, fun e => e.symm⟩
  have key : decide (n = BitVec.ofNat 32 (rev n.toNat)) = decide (rev n.toNat = n.toNat) := decide_eq_decide.mpr e1
  rw [key] at hlp
  exact hlp

/-- Evidence `PalindromeNumberTest.negative` (`assertThrows(IllegalArgumentException.class, ...
    isPalindrome(-1))` with the message "Input parameter must not be negative!"), for every negative argument:
    the method throws a new `IllegalArgumentException` whose message is that interned string, in
    every environment and in every heap in which the exception's class is ready; the objects
    there were are left as they were. -/
theorem negative_throws (env : Env) (n : I32) (h : Heap) (hn : n.toInt < 0)
    (hI : h.started java_lang_IllegalArgumentException.cls = true) (hT : Throws.ThrowableReady h) :
    ∃ e Y, Calls (Prog env) cls isPalindrome.id [.int n] h (.threw e Y) ∧
      Throws.ThrewNew h Y java_lang_IllegalArgumentException.cls e
        (.addr ((h.alloc (.obj 2232 ((Prog env).fieldsOf 2232))).intern "Input parameter must not be negative!").1) := by
  let H1 := h.alloc (.obj 2232 ((Prog env).fieldsOf 2232))
  obtain ⟨hs1, hd1, hsz1, hg1⟩ := Throws.intern_facts' H1 "Input parameter must not be negative!"
  have hT' : Throws.ThrowableReady (H1.intern "Input parameter must not be negative!").2 := hT.of_statics hs1 hd1
  have hb : (H1.intern "Input parameter must not be negative!").2.get? h.size = some (.obj 2232 Throws.fresh) := by
    rw [hg1 _ (by simp [H1, Specs.JDKString.size_alloc])]
    simp only [H1]; rw [Throws.illegalArg_fields]; exact Specs.JDKString.get?_alloc_self _ _
  obtain ⟨Y, hrun, fs', hY, hm, hother, -, -, -, -⟩ := Throws.illegalArgInit_runs env hT' hb
    (.addr (H1.intern "Input parameter must not be negative!").1)
  have hs : BitVec.sle 0#32 n = false := by simp [BitVec.sle_eq_decide]; omega
  refine ⟨h.size, Y, ?_, fs', hY, hm, Nat.le_refl _, fun x hx => ?_⟩
  · rw [isPalindrome.calls_iff]
    astep [isPalindrome.step, isPalindrome.step_b0, hs]
    simp only [isPalindrome.step, isPalindrome.step_b2]
    refine ARun.initOk (Specs.JDKString.init_of ⟨_, rfl⟩ hI) ?_
    refine ARun.callRet hrun rfl ?_
    simp only [Heap.withObj, hY]
    exact ARun.halt
  · have hx1 : x < H1.size := by simp [H1, Specs.JDKString.size_alloc]; omega
    rw [hother x (by omega) (by omega), hg1 x hx1]
    simp only [H1]; rw [Specs.JDKString.get?_alloc_lt hx]

end Specs.PalindromeNumber
