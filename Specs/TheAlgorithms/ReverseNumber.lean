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

end Specs.ReverseNumber
