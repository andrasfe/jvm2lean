/-
  Specs for `com.thealgorithms.maths.SumOfOddNumbers`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_SumOfOddNumbers
import Specs.TheAlgorithms.Throws

set_option maxRecDepth 100000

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

/-- Evidence `SumOfOddNumbers.negative` (the cited test), for every input: **a negative argument
    makes the method throw a new `IllegalArgumentException`** whose message is the interned
    string "n must be non-negative.", in every environment and in every heap in which
    `IllegalArgumentException` is initialised and `Throwable`'s statics are as its initialiser
    leaves them; the objects there were are left as they were. -/
theorem negative_throws_all (env : Env) (n : I32) (h : Heap) (hn : n.toInt < 0)
    (hI : h.started java_lang_IllegalArgumentException.cls = true) (hT : Throws.ThrowableReady h) :
    ∃ e Y, Calls (Prog env) cls sumOfFirstNOddNumbers.id [.int n] h (.threw e Y) ∧
      Throws.ThrewNew h Y java_lang_IllegalArgumentException.cls e
        (.addr ((h.alloc (.obj 2232 ((Prog env).fieldsOf 2232))).intern "n must be non-negative.").1) := by
  let H1 := h.alloc (.obj 2232 ((Prog env).fieldsOf 2232))
  obtain ⟨hs1, hd1, hsz1, hg1⟩ := Throws.intern_facts' H1 "n must be non-negative."
  have hT' : Throws.ThrowableReady (H1.intern "n must be non-negative.").2 := hT.of_statics hs1 hd1
  have ha : (H1.intern "n must be non-negative.").2.get? h.size = some (.obj 2232 Throws.fresh) := by
    rw [hg1 _ (by simp [H1, Specs.JDKString.size_alloc])]
    simp only [H1]; rw [Throws.illegalArg_fields]; exact Specs.JDKString.get?_alloc_self _ _
  obtain ⟨Y, hrun, fs', hY, hm, hother, -, -, -, -⟩ := Throws.illegalArgInit_runs env hT' ha
    (.addr (H1.intern "n must be non-negative.").1)
  refine ⟨h.size, Y, (negative_reaches_throw env n h hn _).2 ?_, fs', hY, hm, Nat.le_refl _, fun x hx => ?_⟩
  · simp only [AReaches, sumOfFirstNOddNumbers.step, sumOfFirstNOddNumbers.step_b2]
    refine ARun.initOk (Specs.JDKString.init_of ⟨_, rfl⟩ hI) ?_
    refine ARun.callRet hrun rfl ?_
    simp only [Heap.withObj, hY]
    exact ARun.halt
  · have hx1 : x < H1.size := by simp [H1, Specs.JDKString.size_alloc]; omega
    rw [hother x (by omega) (by omega), hg1 x hx1]
    simp only [H1]; rw [Specs.JDKString.get?_alloc_lt hx]

end Specs.SumOfOddNumbers
