/-
  Specs for `com.thealgorithms.maths.FindMax.findMax(int[])`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Specs.TheAlgorithms.Throws
import Gen.Facts.com_thealgorithms_maths_FindMax

set_option maxRecDepth 100000

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_FindMax

namespace Specs.FindMax

/-- An `int` below `2^31` as a natural number. -/
theorem toInt_ofNat_small (i : Nat) (hi : i < 2 ^ 31) : (BitVec.ofNat 32 i).toInt = i := by
  rw [toInt_nonneg_of_lt _ (by simp; omega)]; simp; omega

theorem sle_ofNat (i j : Nat) (hi : i < 2 ^ 31) (hj : j < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 i) (BitVec.ofNat 32 j) = decide (i ≤ j) := by
  rw [BitVec.sle_eq_decide, toInt_ofNat_small i hi, toInt_ofNat_small j hj]; simp

/-- What the loop (blocks `b16` to `b28`) keeps: `max` is one of the first `i` elements and
    none of them is greater. -/
def MaxOf (d : Array I32) (i : Nat) (max : I32) : Prop :=
  (∃ k, k < i ∧ d.getD k 0#32 = max) ∧ ∀ k, k < i → (d.getD k 0#32).toInt ≤ max.toInt

/-- The loop, by induction on the elements it has still to look at: from `i` (at least 1, at
    most the length) with `max` the greatest of the first `i` elements, it returns the greatest
    of all, in any heap, which it leaves as it was. -/
theorem loop (Q : Program) (h : Heap) (a : Nat) (d : Array I32) (ha : h.get? a = some (.iarr .int d))
    (hsz : d.size < 2 ^ 31) (m : Nat) : ∀ (i : Nat) (max : I32), d.size - i = m → i ≤ d.size → MaxOf d i max →
    ∃ r, AReaches Q (findMax.step Q) (.b16 (.addr a) (BitVec.ofNat 32 d.size) max (BitVec.ofNat 32 i)) h
      (.returned (some (.int r)) h) ∧ MaxOf d d.size r := by
  induction m with
  | zero =>
    intro i max hm hi hmax
    have hie : i = d.size := by omega
    subst hie
    refine ⟨max, ?_, hmax⟩
    astep [findMax.step, findMax.step_b16, sle_ofNat _ _ hsz hsz, show decide (d.size ≤ d.size) = true by simp]
    ahalt [findMax.step, findMax.step_b30]
  | succ m ih =>
    intro i max hm hi hmax
    have hlt : i < d.size := by omega
    have hsle : BitVec.sle (BitVec.ofNat 32 d.size) (BitVec.ofNat 32 i) = false := by
      rw [sle_ofNat _ _ hsz (by omega)]; simp; omega
    have hin : inBounds (BitVec.ofNat 32 i) d.size = true := by
      simp only [inBounds, BitVec.slt_eq_decide, toInt_ofNat_small i (by omega)]
      simp [Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega)]; omega
    have hnext : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    have hidx : (BitVec.ofNat 32 i).toNat = i := by simp <;> omega
    by_cases hc : (d.getD i 0#32).toInt ≤ max.toInt
    · -- not greater: `max` stays
      have hs : BitVec.sle (d.getD i 0#32) max = true := by simp only [BitVec.sle_eq_decide, decide_eq_true_eq]; exact hc
      obtain ⟨r, hr, hrm⟩ := ih (i + 1) max (by omega) (by omega)
        ⟨let ⟨k, hk, e⟩ := hmax.1; ⟨k, by omega, e⟩, fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
          · exact hmax.2 k hk
          · subst hk; exact hc⟩
      refine ⟨r, ?_, hrm⟩
      astep [findMax.step, findMax.step_b16, hsle]
      astep [findMax.step, findMax.step_b19, Heap.withIArr, ha, isIntKind, hin, hidx, hs]
      astep [findMax.step, findMax.step_b28, hnext]
      exact hr
    · -- greater: the element is the new `max`
      have hs : BitVec.sle (d.getD i 0#32) max = false := by simp only [BitVec.sle_eq_decide, decide_eq_false_iff_not]; exact hc
      obtain ⟨r, hr, hrm⟩ := ih (i + 1) (d.getD i 0#32) (by omega) (by omega)
        ⟨⟨i, by omega, rfl⟩, fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
          · exact Int.le_trans (hmax.2 k hk) (by omega)
          · subst hk; exact Int.le_refl _⟩
      refine ⟨r, ?_, hrm⟩
      astep [findMax.step, findMax.step_b16, hsle]
      astep [findMax.step, findMax.step_b19, Heap.withIArr, ha, isIntKind, hin, hidx, hs]
      astep [findMax.step, findMax.step_b24, Heap.withIArr, ha, isIntKind, hin, hidx]
      astep [findMax.step, findMax.step_b28, hnext]
      exact hr

/-- Evidence `FindMax.javadoc.return` ("@return the maximum value stored in the input array").
    **Verified for every non-empty `int` array, in every environment and every heap**: the
    method returns one of the array's elements, and none of them is greater; the heap is left
    as it was. -/
theorem returns_max (env : Env) (h : Heap) (a : Nat) (d : Array I32) (ha : h.get? a = some (.iarr .int d))
    (hne : 0 < d.size) (hsz : d.size < 2 ^ 31) :
    ∃ r : I32, Calls (Prog env) cls findMax.id [.ref (.addr a)] h (.returned (some (.int r)) h) ∧
      (∃ k, k < d.size ∧ d.getD k 0#32 = r) ∧ ∀ k, k < d.size → (d.getD k 0#32).toInt ≤ r.toInt := by
  have hn0 : (BitVec.ofNat 32 d.size = 0#32) = False := by
    simp only [eq_iff_iff, iff_false]; intro e
    have := congrArg BitVec.toNat e; simp at this; omega
  have hin : inBounds 0#32 d.size = true := by simp [inBounds]; omega
  obtain ⟨r, hr, hrm⟩ := loop (Prog env) h a d ha hsz (d.size - 1) 1 (d.getD 0 0#32) (by omega) (by omega)
    ⟨⟨0, by omega, rfl⟩, fun k hk => by rw [show k = 0 by omega]; exact Int.le_refl _⟩
  refine ⟨r, ?_, hrm⟩
  rw [findMax.calls_iff]
  astep [findMax.step, findMax.step_b0, Heap.withArrLen, ha, hn0]
  astep [findMax.step, findMax.step_b10, Heap.withIArr, ha, isIntKind, hin]
  exact hr

/-- Evidence `FindMax.javadoc.exception` ("@exception IllegalArgumentException input array is
    empty"), for every heap: **an empty `int` array makes the method throw a new
    `IllegalArgumentException`** whose message is the interned string "Array must be
    non-empty.", in every environment and in every heap in which `IllegalArgumentException` is
    initialised and `Throwable`'s statics are as its initialiser leaves them; the objects there
    were are left as they were. -/
theorem empty_throws (env : Env) (h : Heap) (a : Nat) (ha : h.get? a = some (.iarr .int #[]))
    (hI : h.started java_lang_IllegalArgumentException.cls = true) (hT : Throws.ThrowableReady h) :
    ∃ e Y, Calls (Prog env) cls findMax.id [.ref (.addr a)] h (.threw e Y) ∧
      Throws.ThrewNew h Y java_lang_IllegalArgumentException.cls e
        (.addr ((h.alloc (.obj 2232 ((Prog env).fieldsOf 2232))).intern "Array must be non-empty.").1) := by
  let H1 := h.alloc (.obj 2232 ((Prog env).fieldsOf 2232))
  obtain ⟨hs1, hd1, hsz1, hg1⟩ := Throws.intern_facts' H1 "Array must be non-empty."
  have hT' : Throws.ThrowableReady (H1.intern "Array must be non-empty.").2 := hT.of_statics hs1 hd1
  have hb : (H1.intern "Array must be non-empty.").2.get? h.size = some (.obj 2232 Throws.fresh) := by
    rw [hg1 _ (by simp [H1, Specs.JDKString.size_alloc])]
    simp only [H1]; rw [Throws.illegalArg_fields]; exact Specs.JDKString.get?_alloc_self _ _
  obtain ⟨Y, hrun, fs', hY, hm, hother, -, -, -, -⟩ := Throws.illegalArgInit_runs env hT' hb
    (.addr (H1.intern "Array must be non-empty.").1)
  refine ⟨h.size, Y, ?_, fs', hY, hm, Nat.le_refl _, fun x hx => ?_⟩
  · rw [findMax.calls_iff]
    astep [findMax.step, findMax.step_b0, Heap.withArrLen, ha]
    simp only [findMax.step, findMax.step_b5]
    refine ARun.initOk (Specs.JDKString.init_of ⟨_, rfl⟩ hI) ?_
    refine ARun.callRet hrun rfl ?_
    simp only [Heap.withObj, hY]
    exact ARun.halt
  · have hx1 : x < H1.size := by simp [H1, Specs.JDKString.size_alloc]; omega
    rw [hother x (by omega) (by omega), hg1 x hx1]
    simp only [H1]; rw [Specs.JDKString.get?_alloc_lt hx]

end Specs.FindMax
