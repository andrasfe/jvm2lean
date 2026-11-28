/-
  Specs for `com.thealgorithms.maths.SumOfOddNumbers`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_SumOfOddNumbers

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
theorem returns_square (env : Env) (n : I32) (h : Heap) (hn : 0 ≤ n.toInt) :
    Calls (Prog env) cls sumOfFirstNOddNumbers.id [.int n] h (.returned (some (.int (n * n))) h) := by
  rw [sumOfFirstNOddNumbers.calls_iff]
  have hs : BitVec.sle 0#32 n = true := by simp [BitVec.sle_eq_decide]; omega
  simp only [AReaches, sumOfFirstNOddNumbers.step, sumOfFirstNOddNumbers.step_b0, hs, Bool.cond_true]
  exact .jump .halt

/-- Evidence `SumOfOddNumbers.javadoc.return`: "@return sum of the first n odd numbers".
    The claim, read literally: for every `n ≥ 0` the returned `int` is that sum. -/
def Claim : Prop :=
  ∀ (env : Env) (n : I32) (h : Heap), 0 ≤ n.toInt →
    ∃ (r : I32) (h' : Heap),
      Calls (Prog env) cls sumOfFirstNOddNumbers.id [.int n] h (.returned (some (.int r)) h') ∧
      r.toInt = sumFirstOdd n.toInt.toNat

/-- The claim holds as long as `n * n` fits in an `int`, i.e. for `0 ≤ n ≤ 46340`. -/
theorem holds_without_overflow (env : Env) (n : I32) (h : Heap) (hn : 0 ≤ n.toInt) (hb : n.toInt ≤ 46340) :
    ∃ r : I32, Calls (Prog env) cls sumOfFirstNOddNumbers.id [.int n] h (.returned (some (.int r)) h) ∧
      r.toInt = sumFirstOdd n.toInt.toNat := by
  refine ⟨n * n, returns_square env n h hn, ?_⟩
  have h1 : n.toInt * n.toInt ≤ 46340 * 46340 := Int.mul_le_mul hb hb hn (by omega)
  have h0 : 0 ≤ n.toInt * n.toInt := Int.mul_nonneg hn hn
  have hk : ((n.toInt.toNat : Nat) : Int) = n.toInt := Int.toNat_of_nonneg hn
  rw [sumFirstOdd_eq, BitVec.toInt_mul, Int.natCast_mul, hk]
  apply Int.bmod_eq_of_le <;> omega

/-- Counterexample (reproduced on the JVM): `sumOfFirstNOddNumbers(46341)` is negative. -/
theorem counterexample (env : Env) :
    Calls (Prog env) cls sumOfFirstNOddNumbers.id [.int 46341#32] {}
      (.returned (some (.int (-2147479015#32))) {}) :=
  returns_square env 46341#32 {} (by decide)

/-- The literal claim is false: from `n = 46341` on the product overflows silently. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, hr⟩ := hc env0 46341#32 {} (by decide)
  have he := Runs.unique hcall (counterexample env0)
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  rw [sumFirstOdd_eq] at hr
  revert hr; decide

/-- A negative argument takes the method to the statement
    `throw new IllegalArgumentException("n must be non-negative.")` (block `b2`), in the heap
    it was called in. -/
theorem negative_reaches_throw (env : Env) (n : I32) (h : Heap) (hn : n.toInt < 0) (o : Outcome) :
    Calls (Prog env) cls sumOfFirstNOddNumbers.id [.int n] h o ↔
      AReaches (Prog env) (sumOfFirstNOddNumbers.step (Prog env)) (.b2 n) h o := by
  rw [sumOfFirstNOddNumbers.calls_iff]
  have hs : BitVec.sle 0#32 n = false := by simp [BitVec.sle_eq_decide]; omega
  constructor
  · intro hr
    simp only [AReaches, sumOfFirstNOddNumbers.step, sumOfFirstNOddNumbers.step_b0, hs, Bool.cond_false] at hr
    cases hr with
    | jump hj => exact hj
  · intro hr
    simp only [AReaches, sumOfFirstNOddNumbers.step, sumOfFirstNOddNumbers.step_b0, hs, Bool.cond_false]
    exact .jump hr

set_option maxRecDepth 100000 in
/-- Evidence `SumOfOddNumbersTest.negative`
    (`assertThrows(IllegalArgumentException.class, () -> SumOfOddNumbers.sumOfFirstNOddNumbers(-1))`):
    the call of the test throws an `IllegalArgumentException` — a run of the model from the
    empty heap, evaluated by the kernel, in every environment. -/
theorem negative_throws (env : Env) :
    ∃ a h', Calls (Prog env) cls sumOfFirstNOddNumbers.id [.int (-1#32)] {} (.threw a h') ∧
      IsExn h' a java_lang_IllegalArgumentException.cls :=
  throws_of_run 100000 (by kernel_rfl)

end Specs.SumOfOddNumbers
