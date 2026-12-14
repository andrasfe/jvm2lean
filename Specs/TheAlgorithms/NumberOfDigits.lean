/-
  Specs for `com.thealgorithms.maths.NumberOfDigits`: `numberOfDigits(int)` (a loop) and
  `numberOfDigitsRecursion(int)` (a recursion).
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_NumberOfDigits

set_option maxRecDepth 100000

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_NumberOfDigits

namespace Specs.NumberOfDigits

/-- The number of decimal digits of `n` (one for `0`). -/
def ndigits (n : Nat) : Nat := if n < 10 then 1 else 1 + ndigits (n / 10)
termination_by n
decreasing_by omega

theorem ndigits_le_pow (k : Nat) : ∀ n, n < 10 ^ k → ndigits n ≤ max 1 k := by
  induction k with
  | zero => intro n hn; rw [ndigits]; simp at hn; simp [hn]
  | succ k ih =>
    intro n hn
    rw [ndigits]; split
    · omega
    · have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with e | e
        · subst e; simp at hn; omega
        · exact e
      have := ih (n / 10) (by rw [Nat.pow_succ] at hn; omega)
      omega

theorem ndigits_le (n : Nat) (hn : n < 10 ^ 10) : ndigits n ≤ 10 := by
  have := ndigits_le_pow 10 n hn; omega

/-- Java's `/ 10` on an `int`: the quotient truncated toward zero, so its absolute value is the
    absolute value's quotient. -/
theorem natAbs_sdiv10 (x : I32) : (x.sdiv 10#32).toInt.natAbs = x.toInt.natAbs / 10 := by
  rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr (by decide)), Int.natAbs_tdiv]
  rfl

theorem eq_zero_of_natAbs (x : I32) (hx : x.toInt.natAbs = 0) : x = 0#32 := by
  apply BitVec.eq_of_toInt_eq; simp; omega

theorem ne_zero_of_natAbs (x : I32) (hx : x.toInt.natAbs ≠ 0) : x ≠ 0#32 := by
  rintro rfl; simp at hx

/-- The loop (block `b2`), by induction on the absolute value of `number`: with `digits`
    counted so far it returns `digits` plus the number of digits of `number`, in any heap,
    which it leaves as it was. -/
theorem loop (Q : Program) (h : Heap) (m : Nat) : ∀ (number digits : I32), number.toInt.natAbs = m →
    AReaches Q (numberOfDigits.step Q) (.b2 number digits) h
      (.returned (some (.int (digits + BitVec.ofNat 32 (ndigits m)))) h) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro number digits hm
    have hq := natAbs_sdiv10 number
    rw [hm] at hq
    by_cases hlt : m < 10
    · have hz : number.sdiv 10#32 = 0#32 := eq_zero_of_natAbs _ (by rw [hq]; omega)
      have hnd : ndigits m = 1 := by rw [ndigits]; simp [hlt]
      astep [numberOfDigits.step, numberOfDigits.step_b2, hz, show decide ((10 : I32) = 0#32) = false by decide]
      ahalt [numberOfDigits.step, numberOfDigits.step_b9, hnd]
    · have hz : number.sdiv 10#32 ≠ 0#32 := ne_zero_of_natAbs _ (by rw [hq]; omega)
      have hnd : ndigits m = 1 + ndigits (m / 10) := by rw [ndigits]; simp [hlt]
      have hrec := ih (m / 10) (by omega) (number.sdiv 10#32) (digits + 1#32) hq
      astep [numberOfDigits.step, numberOfDigits.step_b2, hz, show decide ((10 : I32) = 0#32) = false by decide]
      rw [hnd, show digits + BitVec.ofNat 32 (1 + ndigits (m / 10)) = digits + 1#32 + BitVec.ofNat 32 (ndigits (m / 10)) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega]
      exact hrec

/-- Evidence `NumberOfDigits.javadoc.return` ("@return number of digits of given number").
    **Verified for every `int`, in every environment and every heap**: `numberOfDigits(n)`
    returns the number of decimal digits of `|n|` (`1` for `0`; `Integer.MIN_VALUE` included)
    and leaves the heap as it was. -/
theorem returns_digits (env : Env) (n : I32) (h : Heap) :
    Calls (Prog env) cls numberOfDigits.id [.int n] h
      (.returned (some (.int (BitVec.ofNat 32 (ndigits n.toInt.natAbs)))) h) := by
  rw [numberOfDigits.calls_iff]
  astep [numberOfDigits.step, numberOfDigits.step_b0]
  have := loop (Prog env) h n.toInt.natAbs n 0#32 rfl
  rw [BitVec.zero_add] at this
  exact this

/-- ... and as a number: between 1 and 10. -/
theorem digits_bounds (n : I32) : 1 ≤ ndigits n.toInt.natAbs ∧ ndigits n.toInt.natAbs ≤ 10 := by
  refine ⟨by rw [ndigits]; split <;> omega, ndigits_le _ ?_⟩
  have h1 := @BitVec.toInt_lt 32 n
  have h2 := @BitVec.le_toInt 32 n
  simp at h1 h2; omega

/-- Evidence `NumberOfDigits.javadoc.recursion` ("@return number of digits of given number", of
    the version using recursion).  **Verified for every `int`, in every environment and every
    heap**: `numberOfDigitsRecursion(n)` returns the same as `numberOfDigits(n)`, the number of
    decimal digits of `|n|`, and leaves the heap as it was — by induction on `|n|`, the
    recursive call being the method's own. -/
theorem recursion_returns_digits (env : Env) (m : Nat) : ∀ (n : I32) (h : Heap), n.toInt.natAbs = m →
    Calls (Prog env) cls numberOfDigitsRecursion.id [.int n] h
      (.returned (some (.int (BitVec.ofNat 32 (ndigits m)))) h) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n h hm
    have hq := natAbs_sdiv10 n
    rw [hm] at hq
    rw [numberOfDigitsRecursion.calls_iff]
    by_cases hlt : m < 10
    · have hz : n.sdiv 10#32 = 0#32 := eq_zero_of_natAbs _ (by rw [hq]; omega)
      have hnd : ndigits m = 1 := by rw [ndigits]; simp [hlt]
      astep [numberOfDigitsRecursion.step, numberOfDigitsRecursion.step_b0, hz, show decide ((10 : I32) = 0#32) = false by decide]
      astep [numberOfDigitsRecursion.step, numberOfDigitsRecursion.step_b4]
      ahalt [numberOfDigitsRecursion.step, numberOfDigitsRecursion.step_b12, hnd]
    · have hz : n.sdiv 10#32 ≠ 0#32 := ne_zero_of_natAbs _ (by rw [hq]; omega)
      have hnd : ndigits m = 1 + ndigits (m / 10) := by rw [ndigits]; simp [hlt]
      have hrec := ih (m / 10) (by omega) (n.sdiv 10#32) h hq
      astep [numberOfDigitsRecursion.step, numberOfDigitsRecursion.step_b0, hz, show decide ((10 : I32) = 0#32) = false by decide]
      simp only [numberOfDigitsRecursion.step, numberOfDigitsRecursion.step_b6, show decide ((10 : I32) = 0#32) = false by decide,
        Bool.cond_false]
      refine ARun.callRet hrec rfl ?_
      refine ARun.jump ?_
      simp only [numberOfDigitsRecursion.step, numberOfDigitsRecursion.step_b12]
      rw [hnd, show BitVec.ofNat 32 (1 + ndigits (m / 10)) = 1#32 + BitVec.ofNat 32 (ndigits (m / 10)) by
        apply BitVec.eq_of_toNat_eq; simp <;> omega]
      exact ARun.halt

/-- `numberOfDigitsFaster(100)`: a run evaluated by the kernel. -/
theorem faster_100 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 100#32] {} (.returned (some (.int 3#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(-100)`: a run evaluated by the kernel. -/
theorem faster_neg100 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-100#32)] {} (.returned (some (.int 3#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(0)`: a run evaluated by the kernel. -/
theorem faster_0 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 0#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(12)`: a run evaluated by the kernel. -/
theorem faster_12 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 12#32] {} (.returned (some (.int 2#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(-12)`: a run evaluated by the kernel. -/
theorem faster_neg12 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-12#32)] {} (.returned (some (.int 2#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(123)`: a run evaluated by the kernel. -/
theorem faster_123 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 123#32] {} (.returned (some (.int 3#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(-123)`: a run evaluated by the kernel. -/
theorem faster_neg123 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-123#32)] {} (.returned (some (.int 3#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(1234)`: a run evaluated by the kernel. -/
theorem faster_1234 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 1234#32] {} (.returned (some (.int 4#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(-1234)`: a run evaluated by the kernel. -/
theorem faster_neg1234 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-1234#32)] {} (.returned (some (.int 4#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(12345)`: a run evaluated by the kernel. -/
theorem faster_12345 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 12345#32] {} (.returned (some (.int 5#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(-12345)`: a run evaluated by the kernel. -/
theorem faster_neg12345 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-12345#32)] {} (.returned (some (.int 5#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(123456)`: a run evaluated by the kernel. -/
theorem faster_123456 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 123456#32] {} (.returned (some (.int 6#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(-123456)`: a run evaluated by the kernel. -/
theorem faster_neg123456 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-123456#32)] {} (.returned (some (.int 6#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(1234567)`: a run evaluated by the kernel. -/
theorem faster_1234567 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 1234567#32] {} (.returned (some (.int 7#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(-1234567)`: a run evaluated by the kernel. -/
theorem faster_neg1234567 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-1234567#32)] {} (.returned (some (.int 7#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(12345678)`: a run evaluated by the kernel. -/
theorem faster_12345678 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 12345678#32] {} (.returned (some (.int 8#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(-12345678)`: a run evaluated by the kernel. -/
theorem faster_neg12345678 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-12345678#32)] {} (.returned (some (.int 8#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(123456789)`: a run evaluated by the kernel. -/
theorem faster_123456789 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 123456789#32] {} (.returned (some (.int 9#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(-123456789)`: a run evaluated by the kernel. -/
theorem faster_neg123456789 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-123456789#32)] {} (.returned (some (.int 9#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(987654321)`: a run evaluated by the kernel. -/
theorem faster_987654321 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 987654321#32] {} (.returned (some (.int 9#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `numberOfDigitsFaster(-987654321)`: a run evaluated by the kernel. -/
theorem faster_neg987654321 (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-987654321#32)] {} (.returned (some (.int 9#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- Evidence `NumberOfDigitsTest.cases` (the test applies each version to each number and to its
    negation and expects the number of digits): `numberOfDigitsFaster` — `(number + "").length()`,
    a string concatenation — on each of the test's numbers and their negations, runs of the
    model from the empty heap evaluated by the kernel, in every environment. -/
theorem faster_tests (env : Env) :
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 100#32] {} (.returned (some (.int 3#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-100#32)] {} (.returned (some (.int 3#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 0#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 12#32] {} (.returned (some (.int 2#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-12#32)] {} (.returned (some (.int 2#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 123#32] {} (.returned (some (.int 3#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-123#32)] {} (.returned (some (.int 3#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 1234#32] {} (.returned (some (.int 4#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-1234#32)] {} (.returned (some (.int 4#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 12345#32] {} (.returned (some (.int 5#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-12345#32)] {} (.returned (some (.int 5#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 123456#32] {} (.returned (some (.int 6#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-123456#32)] {} (.returned (some (.int 6#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 1234567#32] {} (.returned (some (.int 7#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-1234567#32)] {} (.returned (some (.int 7#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 12345678#32] {} (.returned (some (.int 8#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-12345678#32)] {} (.returned (some (.int 8#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 123456789#32] {} (.returned (some (.int 9#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-123456789#32)] {} (.returned (some (.int 9#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int 987654321#32] {} (.returned (some (.int 9#32)) h')) ∧
    (∃ h', Calls (Prog env) cls numberOfDigitsFaster.id [.int (-987654321#32)] {} (.returned (some (.int 9#32)) h')) :=
  ⟨faster_100 env, faster_neg100 env, faster_0 env, faster_12 env, faster_neg12 env, faster_123 env, faster_neg123 env, faster_1234 env, faster_neg1234 env, faster_12345 env, faster_neg12345 env, faster_123456 env, faster_neg123456 env, faster_1234567 env, faster_neg1234567 env, faster_12345678 env, faster_neg12345678 env, faster_123456789 env, faster_neg123456789 env, faster_987654321 env, faster_neg987654321 env⟩

/-- Evidence `NumberOfDigitsTest.cases`: `numberOfDigitsFast(0)` is `1` (a run of the model from
    the empty heap evaluated by the kernel, in every environment).  For other numbers the
    method takes `Math.log10`, whose result is the environment's (within one ulp of the true
    logarithm): the model does not state it. -/
theorem fast_zero (env : Env) :
    ∃ h', Calls (Prog env) cls numberOfDigitsFast.id [.int 0#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

end Specs.NumberOfDigits
