/-
  Specs for `com.thealgorithms.maths.AbsoluteMax.getMaxValue(int...)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_AbsoluteMax
import Specs.JDK
import Specs.TheAlgorithms.Throws

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_AbsoluteMax
open Specs.JDK

namespace Specs.AbsoluteMax

set_option maxRecDepth 100000

/-- The heap that holds just the argument array (at address 0). -/
def arg (xs : Array I32) : Heap := { objs := #[.iarr .int xs] }

/-- Evidence `AbsoluteMax.javadoc.return`: "@return The absolute maximum value."
    (`AbsoluteMax.javadoc.summary`: "Finds the absolute maximum value among the given numbers.")
    Read as: for a non-empty array the result is one of its elements, and no element has a
    larger absolute value. -/
def Claim : Prop :=
  ∀ (env : Env) (xs : Array I32), 0 < xs.size →
    ∃ (r : I32) (h' : Heap),
      Calls (Prog env) cls getMaxValue.id [.ref (.addr 0)] (arg xs) (.returned (some (.int r)) h') ∧
      r ∈ xs ∧ ∀ x ∈ xs, x.toInt.natAbs ≤ r.toInt.natAbs

/-- Counterexample (reproduced on the JVM): `getMaxValue(Integer.MIN_VALUE, 1)` returns `1`,
    although `|Integer.MIN_VALUE| = 2^31` is larger.  (`Math.abs(Integer.MIN_VALUE)` is negative.)
    A run of the model, evaluated by the kernel; it holds in every environment. -/
theorem counterexample (env : Env) :
    ∃ h', Calls (Prog env) cls getMaxValue.id [.ref (.addr 0)] (arg #[-2147483648#32, 1#32])
      (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- The claim is false when the array contains `Integer.MIN_VALUE`. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, _, hmax⟩ := hc env0 #[-2147483648#32, 1#32] (by decide)
  obtain ⟨h'', hce⟩ := counterexample env0
  have he := Runs.unique hcall hce
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  have := hmax (-2147483648#32) (by simp)
  revert this; decide

/-! ### What the method computes, for every array and heap -/

/-- `Math.abs(int)`: `Integer.MIN_VALUE` stays negative. -/
def jabs (x : I32) : I32 := bif BitVec.sle 0#32 x then x else -x

/-- The order the loop keeps: `x` comes before `y` if its `Math.abs` is greater, or the same and
    `x` is greater (`Math.abs(numbers[i]) > Math.abs(absMax) || (... == ... && numbers[i] > absMax)`). -/
def Better (x y : I32) : Prop :=
  (jabs y).toInt < (jabs x).toInt ∨ ((jabs x).toInt = (jabs y).toInt ∧ y.toInt < x.toInt)

/-- What the loop keeps: `m` is one of the first `i` elements and none of them comes before it. -/
def Best (d : Array I32) (i : Nat) (m : I32) : Prop :=
  (∃ k, k < i ∧ d.getD k 0#32 = m) ∧ ∀ k, k < i → ¬ Better (d.getD k 0#32) m

theorem toInt_ofNat_small (i : Nat) (hi : i < 2 ^ 31) : (BitVec.ofNat 32 i).toInt = i := by
  rw [toInt_nonneg_of_lt _ (by simp; omega)]; simp; omega

theorem sle_ofNat (i j : Nat) (hi : i < 2 ^ 31) (hj : j < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 i) (BitVec.ofNat 32 j) = decide (i ≤ j) := by
  rw [BitVec.sle_eq_decide, toInt_ofNat_small i hi, toInt_ofNat_small j hj]; simp

/-- The loop, by induction on the elements it has still to look at. -/
theorem loop (env : Env) (h : Heap) (hm : MathReady h) (a : Nat) (d : Array I32) (ha : h.get? a = some (.iarr .int d))
    (hsz : d.size < 2 ^ 31) (n : Nat) : ∀ (i : Nat) (m : I32), d.size - i = n → i ≤ d.size → Best d i m →
    ∃ r, AReaches (Prog env) (getMaxValue.step (Prog env)) (.b16 (.addr a) m (BitVec.ofNat 32 i)) h
      (.returned (some (.int r)) h) ∧ Best d d.size r := by
  induction n with
  | zero =>
    intro i m hn hi hb
    have hie : i = d.size := by omega
    subst hie
    refine ⟨m, ?_, hb⟩
    astep [getMaxValue.step, getMaxValue.step_b16, Heap.withArrLen, ha, sle_ofNat _ _ hsz hsz,
      show decide (d.size ≤ d.size) = true by simp]
    ahalt [getMaxValue.step, getMaxValue.step_b45]
  | succ n ih =>
    intro i m hn hi hb
    have hlt : i < d.size := by omega
    have hsle : BitVec.sle (BitVec.ofNat 32 d.size) (BitVec.ofNat 32 i) = false := by
      rw [sle_ofNat _ _ hsz (by omega)]; simp; omega
    have hin : inBounds (BitVec.ofNat 32 i) d.size = true := by
      simp only [inBounds, BitVec.slt_eq_decide, toInt_ofNat_small i (by omega)]
      simp [Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega)]; omega
    have hnext : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    have hidx : (BitVec.ofNat 32 i).toNat = i := by simp <;> omega
    let x := d.getD i 0#32
    have habsx := abs_int env x h hm
    have habsm := abs_int env m h hm
    -- the element taken (`b39`) or passed over (`b43`)
    have take : Better x m → ∃ r, AReaches (Prog env) (getMaxValue.step (Prog env)) (.b39 (.addr a) m (BitVec.ofNat 32 i)) h
        (.returned (some (.int r)) h) ∧ Best d d.size r := by
      intro hbx
      obtain ⟨r, hr, hrb⟩ := ih (i + 1) x (by omega) (by omega)
        ⟨⟨i, by omega, rfl⟩, fun k hk hbk => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
          · apply hb.2 k hk; unfold Better at *; omega
          · subst hk; change Better x x at hbk; unfold Better at hbk; omega⟩
      refine ⟨r, ?_, hrb⟩
      astep [getMaxValue.step, getMaxValue.step_b39, Heap.withIArr, ha, isIntKind, hin, hidx]
      astep [getMaxValue.step, getMaxValue.step_b43, hnext]
      exact hr
    have skip : ¬ Better x m → ∃ r, AReaches (Prog env) (getMaxValue.step (Prog env)) (.b43 (.addr a) m (BitVec.ofNat 32 i)) h
        (.returned (some (.int r)) h) ∧ Best d d.size r := by
      intro hbx
      obtain ⟨r, hr, hrb⟩ := ih (i + 1) m (by omega) (by omega)
        ⟨let ⟨k, hk, e⟩ := hb.1; ⟨k, by omega, e⟩, fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
          · exact hb.2 k hk
          · subst hk; exact hbx⟩
      refine ⟨r, ?_, hrb⟩
      astep [getMaxValue.step, getMaxValue.step_b43, hnext]
      exact hr
    have h20 : ∀ o, AReaches (Prog env) (getMaxValue.step (Prog env)) (.b20 (.addr a) m (BitVec.ofNat 32 i)) h o →
        AReaches (Prog env) (getMaxValue.step (Prog env)) (.b16 (.addr a) m (BitVec.ofNat 32 i)) h o := by
      intro o hr
      astep [getMaxValue.step, getMaxValue.step_b16, Heap.withArrLen, ha, hsle]
      exact hr
    by_cases hgt : (jabs m).toInt < (jabs x).toInt
    · obtain ⟨r, hr, hrb⟩ := take (Or.inl hgt)
      refine ⟨r, h20 _ ?_, hrb⟩
      simp only [AReaches, getMaxValue.step, getMaxValue.step_b20, Heap.withIArr, ha, isIntKind, hin, hidx, Bool.cond_true]
      refine ARun.callRet habsx rfl ?_
      refine ARun.callRet habsm rfl ?_
      have hs : BitVec.slt (bif BitVec.sle 0#32 m then m else -m) (bif BitVec.sle 0#32 x then x else -x) = true := by
        simp only [BitVec.slt_eq_decide, decide_eq_true_eq]; exact hgt
      simp only [hs, Bool.cond_true]
      exact ARun.jump hr
    · have hs20 : BitVec.slt (bif BitVec.sle 0#32 m then m else -m) (bif BitVec.sle 0#32 x then x else -x) = false := by
        simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not]; exact hgt
      have h27 : ∀ o, AReaches (Prog env) (getMaxValue.step (Prog env)) (.b27 (.addr a) m (BitVec.ofNat 32 i)) h o →
          AReaches (Prog env) (getMaxValue.step (Prog env)) (.b20 (.addr a) m (BitVec.ofNat 32 i)) h o := by
        intro o hr
        simp only [AReaches, getMaxValue.step, getMaxValue.step_b20, Heap.withIArr, ha, isIntKind, hin, hidx, Bool.cond_true]
        refine ARun.callRet habsx rfl ?_
        refine ARun.callRet habsm rfl ?_
        simp only [hs20, Bool.cond_false]
        exact ARun.jump hr
      by_cases heq : (jabs x).toInt = (jabs m).toInt
      · have he : (bif BitVec.sle 0#32 x then x else -x) = (bif BitVec.sle 0#32 m then m else -m) :=
          BitVec.eq_of_toInt_eq heq
        have h34 : ∀ o, AReaches (Prog env) (getMaxValue.step (Prog env)) (.b34 (.addr a) m (BitVec.ofNat 32 i)) h o →
            AReaches (Prog env) (getMaxValue.step (Prog env)) (.b27 (.addr a) m (BitVec.ofNat 32 i)) h o := by
          intro o hr
          simp only [AReaches, getMaxValue.step, getMaxValue.step_b27, Heap.withIArr, ha, isIntKind, hin, hidx, Bool.cond_true]
          refine ARun.callRet habsx rfl ?_
          refine ARun.callRet habsm rfl ?_
          simp only [he, decide_true, Bool.not_true, Bool.cond_false]
          exact ARun.jump hr
        by_cases hxm : m.toInt < x.toInt
        · obtain ⟨r, hr, hrb⟩ := take (Or.inr ⟨heq, hxm⟩)
          refine ⟨r, h20 _ (h27 _ (h34 _ ?_)), hrb⟩
          astep [getMaxValue.step, getMaxValue.step_b34, Heap.withIArr, ha, isIntKind, hin, hidx,
            show BitVec.sle (d.getD i 0#32) m = false by
              simp only [BitVec.sle_eq_decide, decide_eq_false_iff_not]; exact (by omega : ¬ (x.toInt ≤ m.toInt))]
          exact hr
        · obtain ⟨r, hr, hrb⟩ := skip (by unfold Better; omega)
          refine ⟨r, h20 _ (h27 _ (h34 _ ?_)), hrb⟩
          astep [getMaxValue.step, getMaxValue.step_b34, Heap.withIArr, ha, isIntKind, hin, hidx,
            show BitVec.sle (d.getD i 0#32) m = true by
              simp only [BitVec.sle_eq_decide, decide_eq_true_eq]; exact (by omega : x.toInt ≤ m.toInt)]
          exact hr
      · have hne : (bif BitVec.sle 0#32 x then x else -x) ≠ (bif BitVec.sle 0#32 m then m else -m) := by
          intro e; exact heq (congrArg BitVec.toInt e)
        obtain ⟨r, hr, hrb⟩ := skip (by unfold Better; omega)
        refine ⟨r, h20 _ (h27 _ ?_), hrb⟩
        simp only [AReaches, getMaxValue.step, getMaxValue.step_b27, Heap.withIArr, ha, isIntKind, hin, hidx, Bool.cond_true]
        refine ARun.callRet habsx rfl ?_
        refine ARun.callRet habsm rfl ?_
        simp only [hne, decide_false, Bool.not_false, Bool.cond_true]
        exact ARun.jump hr

/-- **For every non-empty `int` array, in every environment and in every heap in which
    `java.lang.Math` is initialised**: the method returns one of the elements, and no element
    comes before it — none has a greater `Math.abs`, nor the same and is greater; the heap is
    left as it was.  (`Math.abs(Integer.MIN_VALUE)` is negative: that is the counterexample.) -/
theorem returns_best (env : Env) (h : Heap) (hm : MathReady h) (a : Nat) (d : Array I32)
    (ha : h.get? a = some (.iarr .int d)) (hne : 0 < d.size) (hsz : d.size < 2 ^ 31) :
    ∃ r : I32, Calls (Prog env) cls getMaxValue.id [.ref (.addr a)] h (.returned (some (.int r)) h) ∧ Best d d.size r := by
  have hn0 : (BitVec.ofNat 32 d.size = 0#32) = False := by
    simp only [eq_iff_iff, iff_false]; intro e
    have := congrArg BitVec.toNat e; simp at this; omega
  have hin : inBounds 0#32 d.size = true := by simp [inBounds]; omega
  obtain ⟨r, hr, hrb⟩ := loop env h hm a d ha hsz (d.size - 1) 1 (d.getD 0 0#32) (by omega) (by omega)
    ⟨⟨0, by omega, rfl⟩, fun k hk => by rw [show k = 0 by omega]; unfold Better; omega⟩
  refine ⟨r, ?_, hrb⟩
  rw [getMaxValue.calls_iff]
  astep [getMaxValue.step, getMaxValue.step_b0, show decide (Ref.addr a = Ref.null) = false by simp]
  astep [getMaxValue.step, getMaxValue.step_b2, Heap.withArrLen, ha, hn0]
  astep [getMaxValue.step, getMaxValue.step_b10, Heap.withIArr, ha, isIntKind, hin]
  exact hr

/-- `Math.abs` is the absolute value but at `Integer.MIN_VALUE`. -/
theorem jabs_toInt (x : I32) (hx : x ≠ -2147483648#32) : (jabs x).toInt = x.toInt.natAbs := by
  unfold jabs
  cases hc : BitVec.sle 0#32 x
  · simp only [Bool.cond_false]
    have hneg : x.toInt < 0 := by simp [BitVec.sle_eq_decide] at hc; omega
    rw [BitVec.toInt_neg_of_ne_intMin (by intro e; exact hx (by rw [e]; rfl))]; omega
  · simp only [Bool.cond_true]
    have : 0 ≤ x.toInt := by simp [BitVec.sle_eq_decide] at hc; omega
    omega

/-- Evidence `AbsoluteMax.javadoc.return`. **The claim holds for every array without
    `Integer.MIN_VALUE`**, in every environment and in every heap in which `java.lang.Math` is
    initialised: the result is one of the elements and none has a larger absolute value. -/
theorem holds_without_min_value (env : Env) (h : Heap) (hm : MathReady h) (a : Nat) (d : Array I32)
    (ha : h.get? a = some (.iarr .int d)) (hne : 0 < d.size) (hsz : d.size < 2 ^ 31)
    (hmin : ∀ k, k < d.size → d.getD k 0#32 ≠ -2147483648#32) :
    ∃ r : I32, Calls (Prog env) cls getMaxValue.id [.ref (.addr a)] h (.returned (some (.int r)) h) ∧
      (∃ k, k < d.size ∧ d.getD k 0#32 = r) ∧ ∀ k, k < d.size → (d.getD k 0#32).toInt.natAbs ≤ r.toInt.natAbs := by
  obtain ⟨r, hc, ⟨k0, hk0, hr⟩, hb⟩ := returns_best env h hm a d ha hne hsz
  refine ⟨r, hc, ⟨k0, hk0, hr⟩, fun k hk => ?_⟩
  have h1 := jabs_toInt _ (hmin k hk)
  have h2 := jabs_toInt r (by rw [← hr]; exact hmin k0 hk0)
  have := hb k hk
  unfold Better at this
  omega

/-- The statement `throw new IllegalArgumentException("Numbers array cannot be empty or null")` (block `b5`),
    for every heap in which the exception's class is ready. -/
theorem b5_throws (env : Env) (numbers : Ref) (h : Heap)
    (hI : h.started java_lang_IllegalArgumentException.cls = true) (hT : Throws.ThrowableReady h) :
    ∃ e Y, AReaches (Prog env) (getMaxValue.step (Prog env)) (.b5 numbers) h (.threw e Y) ∧
      Throws.ThrewNew h Y java_lang_IllegalArgumentException.cls e
        (.addr ((h.alloc (.obj 2232 ((Prog env).fieldsOf 2232))).intern "Numbers array cannot be empty or null").1) := by
  let H1 := h.alloc (.obj 2232 ((Prog env).fieldsOf 2232))
  obtain ⟨hs1, hd1, hsz1, hg1⟩ := Throws.intern_facts' H1 "Numbers array cannot be empty or null"
  have hT' : Throws.ThrowableReady (H1.intern "Numbers array cannot be empty or null").2 := hT.of_statics hs1 hd1
  have hb : (H1.intern "Numbers array cannot be empty or null").2.get? h.size = some (.obj 2232 Throws.fresh) := by
    rw [hg1 _ (by simp [H1, Specs.JDKString.size_alloc])]
    simp only [H1]; rw [Throws.illegalArg_fields]; exact Specs.JDKString.get?_alloc_self _ _
  obtain ⟨Y, hrun, fs', hY, hm, hother, -, -, -, -⟩ := Throws.illegalArgInit_runs env hT' hb
    (.addr (H1.intern "Numbers array cannot be empty or null").1)
  refine ⟨h.size, Y, ?_, fs', hY, hm, Nat.le_refl _, fun x hx => ?_⟩
  · simp only [AReaches, getMaxValue.step, getMaxValue.step_b5]
    refine ARun.initOk (Specs.JDKString.init_of ⟨_, rfl⟩ hI) ?_
    refine ARun.callRet hrun rfl ?_
    simp only [Heap.withObj, hY]
    exact ARun.halt
  · have hx1 : x < H1.size := by simp [H1, Specs.JDKString.size_alloc]; omega
    rw [hother x (by omega) (by omega), hg1 x hx1]
    simp only [H1]; rw [Specs.JDKString.get?_alloc_lt hx]

/-- Evidence `AbsoluteMax.javadoc.throws` ("@throws IllegalArgumentException If the input array is
    empty or null"), for every heap: `null` and an empty `int` array make the method throw a new
    `IllegalArgumentException` whose message is the interned "Numbers array cannot be empty or null", in
    every environment and in every heap in which the exception's class is ready. -/
theorem empty_or_null_throws (env : Env) (h : Heap)
    (hI : h.started java_lang_IllegalArgumentException.cls = true) (hT : Throws.ThrowableReady h) :
    (∃ e Y, Calls (Prog env) cls getMaxValue.id [.ref .null] h (.threw e Y) ∧
      Throws.ThrewNew h Y java_lang_IllegalArgumentException.cls e
        (.addr ((h.alloc (.obj 2232 ((Prog env).fieldsOf 2232))).intern "Numbers array cannot be empty or null").1)) ∧
    ∀ a, h.get? a = some (.iarr .int #[]) →
    (∃ e Y, Calls (Prog env) cls getMaxValue.id [.ref (.addr a)] h (.threw e Y) ∧
      Throws.ThrewNew h Y java_lang_IllegalArgumentException.cls e
        (.addr ((h.alloc (.obj 2232 ((Prog env).fieldsOf 2232))).intern "Numbers array cannot be empty or null").1)) := by
  constructor
  · obtain ⟨e, Y, hr, hY⟩ := b5_throws env .null h hI hT
    refine ⟨e, Y, ?_, hY⟩
    rw [getMaxValue.calls_iff]
    astep [getMaxValue.step, getMaxValue.step_b0]
    exact hr
  · intro a ha
    obtain ⟨e, Y, hr, hY⟩ := b5_throws env (.addr a) h hI hT
    refine ⟨e, Y, ?_, hY⟩
    rw [getMaxValue.calls_iff]
    astep [getMaxValue.step, getMaxValue.step_b0, show decide (Ref.addr a = Ref.null) = false by simp]
    astep [getMaxValue.step, getMaxValue.step_b2, Heap.withArrLen, ha]
    exact hr

end Specs.AbsoluteMax
