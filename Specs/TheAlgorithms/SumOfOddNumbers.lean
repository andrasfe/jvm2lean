/-
  Specs for `com.thealgorithms.maths.SumOfOddNumbers`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_SumOfOddNumbers

namespace Specs.SumOfOddNumbers

/-- `1 + 3 + ... + (2n - 1)`: the sum of the first `n` odd numbers. -/
def sumFirstOdd : Nat → Nat
  | 0 => 0
  | n + 1 => sumFirstOdd n + (2 * n + 1)

theorem sumFirstOdd_eq (n : Nat) : sumFirstOdd n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFirstOdd n + (2 * n + 1) = (n + 1) * (n + 1)
    rw [ih, Nat.mul_add, Nat.add_mul]; omega

/-- What the bytecode does for a non-negative argument: it returns `n * n` in 32-bit
    two's-complement arithmetic, in any heap, without changing the heap. -/
theorem returns_square (n : I32) (h : Heap) (hn : 0 ≤ n.toInt) :
    Calls Prog sumOfFirstNOddNumbers.id [.int n] h (.returned (some (.int (n * n))) h) := by
  have hc := sumOfFirstNOddNumbers.calls n h
  simp only [jvm_fn] at hc
  have hs : BitVec.sle 0#32 n = true := by simp [BitVec.sle_eq_decide]; omega
  simpa [hs] using hc

/-- Evidence `SumOfOddNumbers.javadoc.return`: "@return sum of the first n odd numbers".
    The claim, read literally: for every `n ≥ 0` the returned `int` is that sum. -/
def Claim : Prop :=
  ∀ (n : I32) (h : Heap), 0 ≤ n.toInt →
    ∃ (r : I32) (h' : Heap),
      Calls Prog sumOfFirstNOddNumbers.id [.int n] h (.returned (some (.int r)) h') ∧
      r.toInt = sumFirstOdd n.toInt.toNat

/-- The claim holds as long as `n * n` fits in an `int`, i.e. for `0 ≤ n ≤ 46340`. -/
theorem holds_without_overflow (n : I32) (h : Heap) (hn : 0 ≤ n.toInt) (hb : n.toInt ≤ 46340) :
    ∃ r : I32, Calls Prog sumOfFirstNOddNumbers.id [.int n] h (.returned (some (.int r)) h) ∧
      r.toInt = sumFirstOdd n.toInt.toNat := by
  refine ⟨n * n, returns_square n h hn, ?_⟩
  have h1 : n.toInt * n.toInt ≤ 46340 * 46340 := Int.mul_le_mul hb hb hn (by omega)
  have h0 : 0 ≤ n.toInt * n.toInt := Int.mul_nonneg hn hn
  have hk : ((n.toInt.toNat : Nat) : Int) = n.toInt := Int.toNat_of_nonneg hn
  rw [sumFirstOdd_eq, BitVec.toInt_mul, Int.natCast_mul, hk]
  apply Int.bmod_eq_of_le <;> omega

/-- Counterexample (reproduced on the JVM): `sumOfFirstNOddNumbers(46341)` is negative. -/
theorem counterexample :
    Calls Prog sumOfFirstNOddNumbers.id [.int 46341#32] #[]
      (.returned (some (.int (-2147479015#32))) #[]) :=
  returns_square 46341#32 #[] (by decide)

/-- The literal claim is false: from `n = 46341` on the product overflows silently. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, hr⟩ := hc 46341#32 #[] (by decide)
  have he := Calls.unique hcall counterexample
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  rw [sumFirstOdd_eq] at hr
  revert hr; decide

/-- Evidence `SumOfOddNumbersTest.negative`: a negative argument is rejected with an
    `IllegalArgumentException` carrying the message from the source. -/
theorem negative_throws (n : I32) (h : Heap) (hn : n.toInt < 0) :
    Calls Prog sumOfFirstNOddNumbers.id [.int n] h
      (.threw { cls := "java/lang/IllegalArgumentException", msg := .some "n must be non-negative." }
        (h.alloc (.exn "java/lang/IllegalArgumentException" (.some "n must be non-negative.")))) := by
  have hc := sumOfFirstNOddNumbers.calls n h
  simp only [jvm_fn] at hc
  have hs : BitVec.sle 0#32 n = false := by simp [BitVec.sle_eq_decide]; omega
  simpa [hs] using hc

end Specs.SumOfOddNumbers
