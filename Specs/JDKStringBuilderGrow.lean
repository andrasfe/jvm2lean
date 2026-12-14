import Specs.JDKStringBuilder
import Gen.Facts.jdk_internal_util_ArraysSupport
import Gen.Facts.java_util_Arrays
import Gen.Facts.java_lang_AbstractStringBuilder
import Gen.Facts.java_lang_Math

/-!
# A `StringBuilder` that grows

`Specs/JDKStringBuilder.lean` has a builder whose array is the one `new StringBuilder()` makes
(16 bytes) and appends that fit in it. Here the array has any length (`SBC`), and `append(c)`
on a full builder grows it as the JDK does: `ensureCapacityNewCoder` asks `newCapacity` for
`ArraysSupport.newLength(len, 1, len + 2)` — twice the length, plus 2 — and copies the bytes
into a new array of that length (`Arrays.copyOf`).
-/

set_option maxRecDepth 100000

namespace Specs.JDKString

open JVM Gen SpecLib

/-- What growing a builder uses besides `SBProg`: `ensureCapacityNewCoder`, `newCapacity`,
    `ArraysSupport.newLength`, `Arrays.copyOf(byte[], int)` and `Math.max`, at the ids of Gen,
    and the class `ArraysSupport`. -/
structure SBGrowProg (Q : Program) : Prop extends SBProg Q where
  arraysSupport : ∃ C, Q.classes 5452 = some C
  ensureCap : Q.methods java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».id =
    some java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».method
  newCap : Q.methods java_lang_AbstractStringBuilder.«newCapacity».id =
    some java_lang_AbstractStringBuilder.«newCapacity».method
  newLength : Q.methods jdk_internal_util_ArraysSupport.«newLength».id =
    some jdk_internal_util_ArraysSupport.«newLength».method
  copyOf : Q.methods java_util_Arrays.«copyOf_ABI_AB».id = some java_util_Arrays.«copyOf_ABI_AB».method
  max : Q.methods java_lang_Math.«max_II_I».id = some java_lang_Math.«max_II_I».method
  clone : Q.methods java_lang_Object.«clone».id = some java_lang_Object.«clone».method
  cloneSel : Q.select Cls.object 9331 = some 9331

/-- Gen's program grows builders as the JDK does. -/
theorem sbGrowProg_gen (env : Env) : SBGrowProg (Prog env) where
  toSBProg := sbProg_gen env
  arraysSupport := ⟨_, rfl⟩
  ensureCap := rfl
  newCap := rfl
  newLength := rfl
  copyOf := rfl
  max := rfl
  clone := rfl
  cloneSel := rfl

/-- What growing needs initialised besides `SBReady`: `ArraysSupport`, and the assertions of
    `AbstractStringBuilder` off (its `$assertionsDisabled`, static 1, not 0). -/
structure SBGrowReady (h : Heap) : Prop extends SBReady h where
  support : h.started 5452 = true
  noAssert : ∃ ws D, h.staticsOf? 2169 = some ws ∧ ws[1]? = some (.int D) ∧ D ≠ 0#32

theorem SBGrowReady.of_statics {h h' : Heap} (hr : SBGrowReady h) (e : h'.statics = h.statics) (ed : h'.done = h.done) :
    SBGrowReady h' := by
  have hs : ∀ c, h'.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, e]
  have hst : ∀ c, h'.started c = h.started c := fun c => by simp [Heap.started, hs, ed]
  obtain ⟨ws, D, hw, hw1, hD⟩ := hr.noAssert
  exact ⟨hr.toSBReady.of_statics e ed, by rw [hst]; exact hr.support, ⟨ws, D, by rw [hs]; exact hw, hw1, hD⟩⟩

/-- `Math.max(int, int)` once `Math` is initialised. -/
theorem max_int {Q : Program} (hQ : SBGrowProg Q) (a b : I32) {h : Heap} (hs : h.started 2251 = true) :
    Calls Q 2251 java_lang_Math.«max_II_I».id [.int a, .int b] h
      (.returned (some (.int (bif BitVec.slt a b then b else a))) h) := by
  rw [java_lang_Math.«max_II_I».calls_iff_of Q a b h (glue hQ.max hQ.math hs)]
  cases hc : BitVec.slt a b
  · simp only [AReaches, java_lang_Math.«max_II_I».step, java_lang_Math.«max_II_I».step_b0, hc, Bool.cond_false]
    arun
  · simp only [AReaches, java_lang_Math.«max_II_I».step, java_lang_Math.«max_II_I».step_b0, hc, Bool.cond_true]
    arun

/-- The longest array a builder grows to here: `ArraysSupport.SOFT_MAX_ARRAY_LENGTH`. -/
abbrev softMax : Nat := 2147483639

theorem toInt_small {n : Nat} (hn : n < 2 ^ 31) : (BitVec.ofNat 32 n).toInt = n := toInt_ofNat_small hn

/-- `ArraysSupport.newLength(len, 1, len + 2)`: `2 * len + 2`, when that is at most `softMax`. -/
theorem newLength_calls {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBGrowReady h) (L : Nat)
    (hL : 2 * L + 2 ≤ softMax) :
    Calls Q 5452 jdk_internal_util_ArraysSupport.«newLength».id
      [.int (BitVec.ofNat 32 L), .int 1#32, .int (BitVec.ofNat 32 L + 2#32)] h
      (.returned (some (.int (BitVec.ofNat 32 (2 * L + 2)))) h) := by
  have hL' : 2 * L + 2 ≤ 2147483639 := hL
  rw [jdk_internal_util_ArraysSupport.«newLength».calls_iff_of Q _ _ _ h (glue hQ.newLength hQ.arraysSupport hr.support)]
  simp only [AReaches, jdk_internal_util_ArraysSupport.«newLength».step, jdk_internal_util_ArraysSupport.«newLength».step_b0]
  refine ARun.callRet (max_int hQ _ _ hr.math) rfl ?_
  have e2 : BitVec.ofNat 32 L + 2#32 = BitVec.ofNat 32 (L + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have hlt : BitVec.slt (1#32 : I32) (BitVec.ofNat 32 (L + 2)) = true := by
    simp only [BitVec.slt_eq_decide, toInt_small (show L + 2 < 2 ^ 31 by omega)]; simp; omega
  have e3 : BitVec.ofNat 32 L + BitVec.ofNat 32 (L + 2) = BitVec.ofNat 32 (2 * L + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have hpos : BitVec.sle (BitVec.ofNat 32 (2 * L + 2)) 0#32 = false := by
    simp only [BitVec.sle_eq_decide, toInt_small (show 2 * L + 2 < 2 ^ 31 by omega)]; simp; omega
  have hsm : BitVec.slt (2147483639#32 : I32) (BitVec.ofNat 32 (2 * L + 2)) = false := by
    simp only [BitVec.slt_eq_decide, toInt_small (show 2 * L + 2 < 2 ^ 31 by omega)]
    simp only [show (2147483639#32 : I32).toInt = 2147483639 by decide]; simp; omega
  simp only [e2, hlt, Bool.cond_true, e3, hpos, Bool.cond_false]
  refine ARun.jump ?_
  simp only [jdk_internal_util_ArraysSupport.«newLength».step, jdk_internal_util_ArraysSupport.«newLength».step_b9, hsm,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [jdk_internal_util_ArraysSupport.«newLength».step, jdk_internal_util_ArraysSupport.«newLength».step_b12]
  exact ARun.halt

/-- `newCapacity(value, LATIN1, len + 1)` of an array of `len` bytes: `2 * len + 2`. -/
theorem newCapacity_calls {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBGrowReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (hL : 2 * data.size + 2 ≤ softMax) :
    Calls Q 2169 java_lang_AbstractStringBuilder.«newCapacity».id
      [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 (data.size + 1))] h
      (.returned (some (.int (BitVec.ofNat 32 (2 * data.size + 2)))) h) := by
  have hL' : 2 * data.size + 2 ≤ 2147483639 := hL
  rw [java_lang_AbstractStringBuilder.«newCapacity».calls_iff_of Q _ _ _ h (glue hQ.newCap hQ.abstractStringBuilder hr.asb)]
  simp only [AReaches, java_lang_AbstractStringBuilder.«newCapacity».step, java_lang_AbstractStringBuilder.«newCapacity».step_b0,
    Heap.withArrLen, harr]
  have hz : ((0#32 : I32) &&& 31#32) = 0#32 := by decide
  have e1 : (BitVec.ofNat 32 (data.size + 1) <<< ((0#32 : I32) &&& 31#32)) - BitVec.ofNat 32 data.size = 1#32 := by
    rw [hz]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; try omega
  have e2 : BitVec.ofNat 32 data.size + (2#32 <<< ((0#32 : I32) &&& 31#32)) = BitVec.ofNat 32 data.size + 2#32 := by
    rw [hz]; rfl
  rw [e1, e2]
  refine ARun.callRet (newLength_calls hQ hr data.size hL) rfl ?_
  have hne : decide (BitVec.ofNat 32 (2 * data.size + 2) = 2147483647#32) = false := by
    apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
  simp only [hne, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_AbstractStringBuilder.«newCapacity».step, java_lang_AbstractStringBuilder.«newCapacity».step_b28, hz]
  have : BitVec.sshiftRight (BitVec.ofNat 32 (2 * data.size + 2)) (BitVec.toNat (0#32 : I32)) = BitVec.ofNat 32 (2 * data.size + 2) := by
    simp
  rw [this]
  exact ARun.halt

/-- `needsNewBuffer(value, LATIN1, n, LATIN1)`, for an array of any length: no while `n` fits,
    yes for one more. -/
theorem needsNewBuffer_any {Q : Program} (hQ : SBProg Q) {h : Heap} (hr : SBReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (hsz : data.size < 2 ^ 30) (n : Nat) (hn : n ≤ data.size + 1) :
    Calls Q 2169 java_lang_AbstractStringBuilder.«needsNewBuffer».id
      [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 n), .int 0#32] h
      (.returned (some (.int (bif decide (data.size < n) then 1#32 else 0#32))) h) := by
  rw [java_lang_AbstractStringBuilder.«needsNewBuffer».calls_iff_of Q _ _ _ _ h (glue hQ.needsNewBuffer hQ.abstractStringBuilder hr.asb)]
  simp only [AReaches, java_lang_AbstractStringBuilder.«needsNewBuffer».step,
    java_lang_AbstractStringBuilder.«needsNewBuffer».step_b0, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  have hz : ((0#32 : I32) &&& 63#32) = 0#32 := by decide
  have toL : ∀ k : Nat, k < 2 ^ 31 → BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
    intro k hk
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide), toInt_ofNat_small hk]
    rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
  have hnl : BitVec.signExtend 64 (BitVec.ofNat 32 n) <<< ((0#32 : I32) &&& 63#32) = BitVec.ofNat 64 n := by
    rw [hz, BitVec.shiftLeft_eq', show (0#32 : I32).toNat = 0 from rfl, BitVec.shiftLeft_zero]; exact toL n (by omega)
  have i64 : ∀ k : Nat, k < 2 ^ 31 → (BitVec.ofNat 64 k).toInt = k := by
    intro k hk; rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
  have hsv := toL data.size (by omega)
  by_cases hg : data.size < n
  · have hlc : BitVec.slt 0#32 (lcmpVal (BitVec.ofNat 64 n) (BitVec.ofNat 64 data.size)) = true := by
      unfold lcmpVal
      have h1 : (BitVec.ofNat 64 n).slt (BitVec.ofNat 64 data.size) = false := by
        simp only [BitVec.slt_eq_decide, i64 n (by omega), i64 data.size (by omega)]; simp; omega
      have h2 : decide (BitVec.ofNat 64 n = BitVec.ofNat 64 data.size) = false := by
        apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
      simp [h1, h2]
    simp only [java_lang_AbstractStringBuilder.«needsNewBuffer».step, java_lang_AbstractStringBuilder.«needsNewBuffer».step_b8,
      Heap.withArrLen, harr, hnl, hsv, hlc, Bool.cond_true, hg, decide_true]
    refine ARun.jump ?_
    simp only [java_lang_AbstractStringBuilder.«needsNewBuffer».step, java_lang_AbstractStringBuilder.«needsNewBuffer».step_b18]
    refine ARun.jump ?_
    simp only [java_lang_AbstractStringBuilder.«needsNewBuffer».step, java_lang_AbstractStringBuilder.«needsNewBuffer».step_b21]
    exact ARun.halt
  · have hlc : BitVec.slt 0#32 (lcmpVal (BitVec.ofNat 64 n) (BitVec.ofNat 64 data.size)) = false := by
      unfold lcmpVal
      by_cases hl : n < data.size
      · have : (BitVec.ofNat 64 n).slt (BitVec.ofNat 64 data.size) = true := by
          simp only [BitVec.slt_eq_decide, i64 n (by omega), i64 data.size (by omega)]; simp; omega
        simp [this]
      · have hn16 : n = data.size := by omega
        subst hn16
        have : (BitVec.ofNat 64 data.size).slt (BitVec.ofNat 64 data.size) = false := by simp [BitVec.slt_eq_decide]
        simp [this]
    have hl0 : BitVec.sle (lcmpVal 0#64 (BitVec.ofNat 64 n)) 0#32 = true := by
      unfold lcmpVal
      by_cases h0 : n = 0
      · subst h0; decide
      · have : (0#64 : I64).slt (BitVec.ofNat 64 n) = true := by
          have h0i : (0#64 : I64).toInt = 0 := by decide
          simp only [BitVec.slt_eq_decide, i64 n (by omega), h0i]; simp; omega
        simp [this]
    simp only [java_lang_AbstractStringBuilder.«needsNewBuffer».step, java_lang_AbstractStringBuilder.«needsNewBuffer».step_b8,
      Heap.withArrLen, harr, hnl, hsv, hlc, Bool.cond_false, hg, decide_false]
    refine ARun.jump ?_
    simp only [java_lang_AbstractStringBuilder.«needsNewBuffer».step, java_lang_AbstractStringBuilder.«needsNewBuffer».step_b14,
      hl0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_AbstractStringBuilder.«needsNewBuffer».step, java_lang_AbstractStringBuilder.«needsNewBuffer».step_b20]
    refine ARun.jump ?_
    simp only [java_lang_AbstractStringBuilder.«needsNewBuffer».step, java_lang_AbstractStringBuilder.«needsNewBuffer».step_b21]
    exact ARun.halt

/-- The heap after `Arrays.copyOf(value, N)` of the array at `va` (`data`, shorter than `N`). -/
abbrev copiedOf (h : Heap) (data : Array I32) (N : Nat) : Heap :=
  (h.alloc (.iarr .byte (Array.replicate N 0#32))).put h.size
    (.iarr .byte (copyWithin data 0 (Array.replicate N 0#32) 0 data.size))

/-- `Arrays.copyOf(value, N)` of a byte array shorter than `N`: a new array of `N` bytes (at the
    heap's end) that begins with them. -/
theorem copyOf_calls {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (N : Nat) (hN : data.size < N) (hN2 : N < 2 ^ 31) :
    Calls Q 3424 java_util_Arrays.«copyOf_ABI_AB».id [.ref (.addr va), .int (BitVec.ofNat 32 N)] h
      (.returned (some (.ref (.addr h.size))) (copiedOf h data N)) := by
  rw [java_util_Arrays.«copyOf_ABI_AB».calls_iff_of Q _ _ h (glue hQ.copyOf hQ.arrays hr.arrays)]
  have hnn : (BitVec.ofNat 32 N).toNat = N := by simp [BitVec.toNat_ofNat]; omega
  have hne : decide (BitVec.ofNat 32 N = BitVec.ofNat 32 data.size) = false := by
    apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
  simp only [AReaches, java_util_Arrays.«copyOf_ABI_AB».step, java_util_Arrays.«copyOf_ABI_AB».step_b0,
    Heap.withArrLen, harr, hne, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  have hslt : BitVec.slt (BitVec.ofNat 32 N) 0#32 = false := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small hN2]
  have g1 : (h.alloc (.iarr .byte (Array.replicate (BitVec.toNat (BitVec.ofNat 32 N)) 0#32))).get? va =
      some (.iarr .byte data) := by rw [get?_alloc_lt (get?_lt harr)]; exact harr
  simp only [java_util_Arrays.«copyOf_ABI_AB».step, java_util_Arrays.«copyOf_ABI_AB».step_b8, hslt, Bool.cond_false,
    Heap.withArrLen, g1]
  have hm := min_int hQ.toSBProg (BitVec.ofNat 32 data.size) (BitVec.ofNat 32 N)
    (h := h.alloc (.iarr .byte (Array.replicate (BitVec.toNat (BitVec.ofNat 32 N)) 0#32))) hr.math
  have hmin : BitVec.slt (BitVec.ofNat 32 N) (BitVec.ofNat 32 data.size) = false := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small hN2, toInt_ofNat_small (show data.size < 2 ^ 31 by omega)]; omega
  simp only [hmin, Bool.cond_false] at hm
  refine ARun.callRet hm rfl ?_
  simp only [hnn] at *
  have hsys : (h.alloc (.iarr .byte (Array.replicate N 0#32))).started 2322 = true := hr.system
  have hc := arraycopy_runs hQ.toSBProg hsys g1 (get?_alloc_self h _) data.size (by omega) (by simp; omega) (by omega)
  refine ARun.callRet (rv := none) hc rfl ?_
  exact ARun.halt

/-- `ensureCapacityNewCoder(value, LATIN1, len, len + 1, LATIN1)` on a full array of `len`
    bytes: a new array of `2 * len + 2` bytes that begins with them (`copiedOf`). -/
theorem ensureCapacity_grow {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBGrowReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (hL : 2 * data.size + 2 ≤ softMax) :
    Calls Q 2169 java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».id
      [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 data.size), .int (BitVec.ofNat 32 data.size + 1#32), .int 0#32] h
      (.returned (some (.ref (.addr h.size))) (copiedOf h data (2 * data.size + 2))) := by
  have hL' : 2 * data.size + 2 ≤ 2147483639 := hL
  obtain ⟨ws, D, hw, hw1, hD⟩ := hr.noAssert
  rw [java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».calls_iff_of Q _ _ _ _ _ h
    (glue hQ.ensureCap hQ.abstractStringBuilder hr.asb)]
  simp only [AReaches, java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b0]
  refine ARun.initOk (init_of hQ.abstractStringBuilder hr.asb) ?_
  simp only [Heap.withStatic, Heap.withStatics, hw, hw1, RetTy.proj, show (!decide (D = 0#32)) = true by simp [hD],
    Bool.cond_true]
  refine ARun.jump ?_
  have hz : ((0#32 : I32) &&& 31#32) = 0#32 := by decide
  have e1 : BitVec.ofNat 32 data.size + 1#32 = BitVec.ofNat 32 (data.size + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have hsh : BitVec.sshiftRight (BitVec.ofNat 32 data.size) (BitVec.toNat ((0#32 : I32) &&& 31#32)) = BitVec.ofNat 32 data.size := by
    rw [hz]; simp
  have e2 : BitVec.ofNat 32 (data.size + 1) - BitVec.ofNat 32 data.size = 1#32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; try omega
  simp only [java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b13, Heap.withArrLen, harr, e1, hsh, e2,
    show BitVec.slt (0#32 : I32) 1#32 = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b26]
  refine ARun.callRet (newCapacity_calls hQ hr harr hL) rfl ?_
  refine ARun.jump ?_
  simp only [java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b30]
  refine ARun.initOk (init_of hQ.abstractStringBuilder hr.asb) ?_
  simp only [Heap.withStatic, Heap.withStatics, hw, hw1, RetTy.proj, show (!decide (D = 0#32)) = true by simp [hD],
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b41, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  have hle : BitVec.sle (BitVec.ofNat 32 (2 * data.size + 2)) (BitVec.ofNat 32 data.size) = false := by
    simp only [BitVec.sle_eq_decide, toInt_small (show 2 * data.size + 2 < 2 ^ 31 by omega),
      toInt_small (show data.size < 2 ^ 31 by omega)]; simp; omega
  simp only [java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b44, hle, Bool.cond_false]
  refine ARun.jump ?_
  have hsl : BitVec.ofNat 32 (2 * data.size + 2) <<< ((0#32 : I32) &&& 31#32) = BitVec.ofNat 32 (2 * data.size + 2) := by
    rw [hz]; simp
  simp only [java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b47, hsl]
  refine ARun.callRet (copyOf_calls hQ hr.toSBReady harr (2 * data.size + 2) (by omega) (by omega)) rfl ?_
  refine ARun.jump ?_
  simp only [java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b53]
  exact ARun.halt

theorem cw_size {α : Type} (src dst : Array α) (len : Nat) : (copyWithin src 0 dst 0 len).size = dst.size := by
  unfold copyWithin; exact copyStep_size src dst (List.range len)

/-- **A builder of `LATIN1` characters `cs` whose array has `cap` bytes** (`cs` fits in it). -/
structure SBC (h : Heap) (b va : Nat) (cs : List Nat) (cap : Nat) : Prop where
  obj : ∃ fs : Array Value, h.get? b = some (.obj 2314 fs) ∧ fs.size = 4 ∧ fs[0]? = some (.ref (.addr va)) ∧
    fs[1]? = some (.int 0#32) ∧ fs[3]? = some (.int (BitVec.ofNat 32 cs.length))
  arr : ∃ data : Array I32, h.get? va = some (.iarr .byte data) ∧ data.size = cap ∧
    ∀ (i : Nat) (hi : i < cs.length), data[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i])))
  fits : cs.length ≤ cap
  small : cap ≤ softMax
  chars : ∀ c ∈ cs, c < 256
  ne : b ≠ va

/-- The builder of `SB` is one of capacity 16. -/
theorem SB.toSBC {h : Heap} {b va : Nat} {cs : List Nat} (hsb : SB h b va cs) : SBC h b va cs 16 := by
  obtain ⟨data, harr, h16, hdata⟩ := hsb.arr
  exact ⟨hsb.obj, ⟨data, harr, h16, hdata⟩, by have := hsb.short; omega, by decide, hsb.chars, hsb.ne⟩

/-- The capacity after `append(c)` to a builder of `n` characters and capacity `cap`. -/
def capAfter (n cap : Nat) : Nat := if n < cap then cap else 2 * cap + 2

/-- **`append(c)`** of a `LATIN1` character to a builder of any capacity: with room, the
    character goes into its array; on a full builder, the array is first replaced by one of
    `2 * cap + 2` bytes (at the heap's end) that begins with the old one. The builder holds one
    character more; below the heap's old end only the builder and its old array may change. -/
theorem sbc_append {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBGrowReady h) {b va cap : Nat} {cs : List Nat}
    (hsb : SBC h b va cs cap) (c : Nat) (hc : c < 256) (hgrow : 2 * cap + 2 ≤ softMax) :
    ∃ h' va', Runs Q (.invoke (.virtual 9730) [.ref (.addr b), .int (BitVec.ofNat 32 c)] h)
        (.returned (some (.ref (.addr b))) h') ∧ SBC h' b va' (cs ++ [c]) (capAfter cs.length cap) ∧
      (va' = va ∨ h.size ≤ va') ∧ h.size ≤ h'.size ∧ (∀ a, a < h.size → a ≠ b → a ≠ va → h'.get? a = h.get? a) ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  have hgrow' : 2 * cap + 2 ≤ 2147483639 := hgrow
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  obtain ⟨data, harr, hcap, hdata⟩ := hsb.arr
  have hbs := get?_lt hobj
  have hvs := get?_lt harr
  have hfits := hsb.fits
  have hn : (BitVec.ofNat 32 cs.length).toNat = cs.length := by simp [BitVec.toNat_ofNat]; omega
  have e1 : BitVec.ofNat 32 cs.length + 1#32 = BitVec.ofNat 32 (cs.length + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
  have e2 : BitVec.signExtend 32 (BitVec.setWidth 8 ((0#32 : I32) ||| 0#32)) = 0#32 := by decide
  have hnb := needsNewBuffer_any hQ.toSBProg hr.toSBReady harr (by omega) (cs.length + 1) (by omega)
  have pre : ∀ (st : java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».St) (h' : Heap),
      (bif decide ((bif decide (data.size < cs.length + 1) then (1#32 : I32) else 0#32) = 0#32) then
          java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».St.b40 (.addr b) (BitVec.ofNat 32 c) 0#32
            (BitVec.ofNat 32 cs.length) (.addr va) 0#32
         else .b23 (.addr b) (BitVec.ofNat 32 c) 0#32 (BitVec.ofNat 32 cs.length) (.addr va) 0#32) = st →
      AReaches Q (java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step Q) st h
        (.returned (some (.ref (.addr b))) h') →
      Runs Q (.invoke (.virtual 9730) [.ref (.addr b), .int (BitVec.ofNat 32 c)] h) (.returned (some (.ref (.addr b))) h') := by
    intro st h' hst hrest
    refine runs_virtual_of_select hobj hQ.sbAppendSel hQ.sbAppend rfl
      ((java_lang_StringBuilder.«append_C_Ljava_lang_StringBuilder».correct Q _ _ _ _).2 ?_)
    simp only [AReaches, java_lang_StringBuilder.«append_C_Ljava_lang_StringBuilder».step,
      java_lang_StringBuilder.«append_C_Ljava_lang_StringBuilder».step_b0]
    refine ARun.callRet (rv := some (.ref (.addr b))) ?_ rfl ARun.halt
    refine runs_special hQ.asbAppend rfl
      ((java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».correct Q _ _ _ _).2 ?_)
    simp only [AReaches, java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
      java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b0, Heap.withField, Heap.withObj,
      hobj, hf0, hf1, hf3, RetTy.proj]
    refine ARun.callRet (coderFromChar_calls hQ.toSBProg hr.toSBReady c hc) rfl ?_
    rw [e1, e2]
    refine ARun.callRet hnb rfl ?_
    cases hd : decide ((bif decide (data.size < cs.length + 1) then (1#32 : I32) else 0#32) = 0#32) <;>
      simp only [hd, Bool.cond_true, Bool.cond_false] at hst ⊢ <;> subst hst <;> exact ARun.jump hrest
  by_cases hroom : cs.length < cap
  · -- with room
    have g1 : (h.put va (.iarr .byte (data.setIfInBounds (BitVec.toNat (BitVec.ofNat 32 cs.length)) (byteOfChar c)))).get? b =
        some (.obj 2314 fs) := by rw [get?_put_ne hsb.ne]; exact hobj
    refine ⟨appended h b va fs data cs.length c, va, pre _ _ rfl ?_, ?_, Or.inl rfl, by simp [appended, size_put], ?_, rfl, rfl, rfl, rfl⟩
    · have hf : decide (data.size < cs.length + 1) = false := by simp; omega
      simp only [hf, Bool.cond_false, decide_true, Bool.cond_true]
      simp only [AReaches, java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
        java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b40]
      refine ARun.callRet (isLatin1B_calls hQ.toSBProg hr.toSBReady) rfl ?_
      have hne : decide ((1#32 : I32) = 0#32) = false := by decide
      simp only [hne, Bool.cond_false]
      refine ARun.jump ?_
      have hb : inBounds (BitVec.ofNat 32 cs.length) data.size = true := by
        simp only [inBounds, BitVec.slt_eq_decide, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq]
        have hz : (0#32 : I32).toInt = 0 := by decide
        constructor
        · rw [toInt_ofNat_small (show cs.length < 2 ^ 31 by omega)]; omega
        · rw [hn]; omega
      simp only [java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
        java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b43, Heap.withIArr, harr,
        isByteKind, Bool.cond_true, hb]
      refine ARun.jump ?_
      simp only [java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
        java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b55, Heap.withObj]
      rw [g1]
      exact ARun.halt
    · simp only [capAfter, hroom, ite_true]
      refine ⟨⟨fs.setIfInBounds 3 (.int (BitVec.ofNat 32 cs.length + 1#32)), ?_, ?_, ?_, ?_, ?_⟩,
        ⟨data.setIfInBounds cs.length (byteOfChar c), ?_, ?_, ?_⟩, ?_, hsb.small, ?_, hsb.ne⟩
      · exact get?_put_self (by rw [size_put]; exact hbs)
      · simp [hfs4]
      · rw [Array.getElem?_setIfInBounds]; simp [hf0]
      · rw [Array.getElem?_setIfInBounds]; simp [hf1]
      · rw [Array.getElem?_setIfInBounds]; simp [hfs4]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
      · simp only [appended]; rw [get?_put_ne (Ne.symm hsb.ne), hn]; exact get?_put_self hvs
      · simp [hcap]
      · intro i hi
        simp only [List.length_append, List.length_cons, List.length_nil] at hi
        rw [Array.getElem?_setIfInBounds]
        by_cases hin : i = cs.length
        · subst hin
          have hlt : cs.length < data.size := by omega
          simp [hlt, byteOfChar, storeNorm, setWidth_signExtend8]
        · have hi' : i < cs.length := by omega
          simp only [show cs.length ≠ i from fun e => hin e.symm, ite_false]
          rw [hdata i hi', List.getElem_append_left hi']
      · simp; omega
      · intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | rfl
        · exact hsb.chars x hx
        · exact hc
    · intro a _ hab hav
      simp only [appended]; rw [get?_put_ne hab, get?_put_ne hav]
  · -- full: the array grows
    have hL : cs.length = data.size := by omega
    have hcp : cap = data.size := hcap.symm
    subst hcp
    have hbA : b ≠ h.size := by omega
    have hvA : va ≠ h.size := by omega
    obtain ⟨dataC, edC⟩ : ∃ y, y = copyWithin data 0 (Array.replicate (2 * data.size + 2) 0#32) 0 data.size := ⟨_, rfl⟩
    have hCs : dataC.size = 2 * data.size + 2 := by rw [edC, cw_size]; simp
    obtain ⟨fs1, e1f⟩ : ∃ y, y = fs.setIfInBounds 0 (.ref (.addr h.size)) := ⟨_, rfl⟩
    obtain ⟨fs2, e2f⟩ : ∃ y, y = fs1.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 (0#32 : I32)))) := ⟨_, rfl⟩
    obtain ⟨H1, eH1⟩ : ∃ y, y = copiedOf h data (2 * data.size + 2) := ⟨_, rfl⟩
    have sH1 : H1.size = h.size + 1 := by rw [eH1, copiedOf, size_put, size_alloc]
    have kH1 : ∀ a, a < h.size → H1.get? a = h.get? a := fun a ha => by
      rw [eH1, copiedOf, get?_put_ne (by omega), get?_alloc_lt ha]
    have H1A : H1.get? h.size = some (.iarr .byte dataC) := by
      rw [eH1, copiedOf, get?_put_self (by rw [size_alloc]; omega), edC]
    obtain ⟨H3, eH3⟩ : ∃ y, y = (H1.put b (.obj 2314 fs1)).put b (.obj 2314 fs2) := ⟨_, rfl⟩
    obtain ⟨H5, eH5⟩ : ∃ y, y = (H3.put h.size (.iarr .byte (dataC.setIfInBounds (BitVec.toNat (BitVec.ofNat 32 cs.length))
        (byteOfChar c)))).put b (.obj 2314 (fs2.setIfInBounds 3 (.int (BitVec.ofNat 32 cs.length + 1#32)))) := ⟨_, rfl⟩
    have H1b : H1.get? b = some (.obj 2314 fs) := by rw [kH1 b hbs]; exact hobj
    have H3b : H3.get? b = some (.obj 2314 fs2) := by rw [eH3]; exact get?_put_self (by rw [size_put, sH1]; omega)
    have H3A : H3.get? h.size = some (.iarr .byte dataC) := by rw [eH3, get?_put_ne (Ne.symm hbA), get?_put_ne (Ne.symm hbA)]; exact H1A
    have stH3 : H3.statics = h.statics := by rw [eH3, eH1]; rfl
    have dnH3 : H3.done = h.done := by rw [eH3, eH1]; rfl
    refine ⟨H5, h.size, pre _ _ rfl ?_, ?_, Or.inr (Nat.le_refl _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hf : decide (data.size < cs.length + 1) = true := by simp; omega
      simp only [hf, Bool.cond_true, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
      simp only [AReaches, java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
        java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b23]
      have hg := ensureCapacity_grow hQ hr harr (by omega)
      rw [← eH1, ← hL] at hg
      refine ARun.callRet hg rfl ?_
      simp only [Heap.withObj, H1b]
      rw [← e1f]
      simp only [get?_put_self (show b < H1.size by rw [sH1]; omega)]
      rw [← e2f, ← eH3]
      refine ARun.jump ?_
      simp only [java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
        java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b40]
      refine ARun.callRet (isLatin1B_calls hQ.toSBProg (hr.toSBReady.of_statics stH3 dnH3)) rfl ?_
      simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
      refine ARun.jump ?_
      have hb : inBounds (BitVec.ofNat 32 cs.length) dataC.size = true := by
        simp only [inBounds, BitVec.slt_eq_decide, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq]
        have hz : (0#32 : I32).toInt = 0 := by decide
        constructor
        · rw [toInt_ofNat_small (show cs.length < 2 ^ 31 by omega)]; omega
        · rw [hn]; omega
      simp only [java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
        java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b43, Heap.withIArr, H3A,
        isByteKind, Bool.cond_true, hb]
      refine ARun.jump ?_
      simp only [java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
        java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b55, Heap.withObj]
      rw [get?_put_ne hbA, H3b, eH5]
      exact ARun.halt
    · simp only [capAfter, show ¬ cs.length < data.size by omega, ite_false]
      have H5b : H5.get? b = some (.obj 2314 (fs2.setIfInBounds 3 (.int (BitVec.ofNat 32 cs.length + 1#32)))) := by
        rw [eH5]; exact get?_put_self (by rw [size_put, eH3, size_put, size_put, sH1]; omega)
      have H5A : H5.get? h.size = some (.iarr .byte (dataC.setIfInBounds cs.length (byteOfChar c))) := by
        rw [eH5, get?_put_ne (Ne.symm hbA), hn]; exact get?_put_self (by rw [eH3, size_put, size_put, sH1]; omega)
      have f2 : fs2.size = 4 := by rw [e2f, e1f]; simp [hfs4]
      refine ⟨⟨fs2.setIfInBounds 3 (.int (BitVec.ofNat 32 cs.length + 1#32)), H5b, by simp [f2], ?_, ?_, ?_⟩,
        ⟨dataC.setIfInBounds cs.length (byteOfChar c), H5A, by simp [hCs], ?_⟩, by simp; omega, hgrow, ?_, hbA⟩
      · rw [Array.getElem?_setIfInBounds, e2f, e1f]; simp [hfs4]
      · rw [Array.getElem?_setIfInBounds, e2f, e1f]; simp [hfs4]
      · rw [Array.getElem?_setIfInBounds]; simp [f2]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
      · intro i hi
        simp only [List.length_append, List.length_cons, List.length_nil] at hi
        rw [Array.getElem?_setIfInBounds]
        by_cases hin : i = cs.length
        · subst hin
          simp [show cs.length < dataC.size by omega, byteOfChar, storeNorm, setWidth_signExtend8]
        · have hi' : i < cs.length := by omega
          simp only [show cs.length ≠ i from fun e => hin e.symm, ite_false]
          rw [edC, copyWithin_getElem? _ _ _ _ (by omega) (by simp; omega), ite_eq_left (show i < data.size by omega),
            hdata i hi', List.getElem_append_left hi']
      · intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | rfl
        · exact hsb.chars x hx
        · exact hc
    · rw [eH5, size_put, size_put, eH3, size_put, size_put, sH1]; omega
    · intro a ha hab hav
      rw [eH5, get?_put_ne hab, get?_put_ne (by omega), eH3, get?_put_ne hab, get?_put_ne hab, kH1 a ha]
    · rw [eH5]; exact stH3
    · rw [eH5]; exact dnH3
    · rw [eH5, eH3, eH1]; rfl
    · rw [eH5, eH3, eH1]; rfl

/-- `length()` of a builder, called virtually (as `StringBuilder.length` or `AbstractStringBuilder.length`). -/
theorem sbc_length {Q : Program} (hQ : SBProg Q) {h : Heap} {b va cap : Nat} {cs : List Nat} (hsb : SBC h b va cs cap) (g : Nat)
    (hg : Q.select 2314 g = some 9767) :
    Runs Q (.invoke (.virtual g) [.ref (.addr b)] h) (.returned (some (.int (BitVec.ofNat 32 cs.length))) h) := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  refine runs_virtual_of_select hobj hg hQ.sbLength rfl
    ((java_lang_StringBuilder.«length».correct Q _ _ _).2 ?_)
  simp only [AReaches, java_lang_StringBuilder.«length».step, java_lang_StringBuilder.«length».step_b0]
  refine ARun.callRet (rv := some (.int (BitVec.ofNat 32 cs.length))) ?_ rfl ARun.halt
  refine runs_special hQ.asbLength rfl
    ((java_lang_AbstractStringBuilder.«length».correct Q _ _ _).2 ?_)
  simp only [AReaches, java_lang_AbstractStringBuilder.«length».step, java_lang_AbstractStringBuilder.«length».step_b0,
    Heap.withField, Heap.withObj, hobj, hf3, RetTy.proj]
  exact ARun.halt


/-- A getter of a builder (`getValue`, `isLatin1()`) called virtually: the inherited method's body. -/
theorem sbc_getValue {Q : Program} (hQ : SBProg Q) {h : Heap} {b va cap : Nat} {cs : List Nat} (hsb : SBC h b va cs cap) :
    Runs Q (.invoke (.virtual 8276) [.ref (.addr b)] h) (.returned (some (.ref (.addr va))) h) := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  refine runs_virtual_of_select hobj hQ.getValueSel hQ.getValue rfl
    ((java_lang_AbstractStringBuilder.«getValue».correct Q _ _ _).2 ?_)
  simp only [AReaches, java_lang_AbstractStringBuilder.«getValue».step, java_lang_AbstractStringBuilder.«getValue».step_b0,
    Heap.withField, Heap.withObj, hobj, hf0, RetTy.proj]
  exact ARun.halt

theorem sbc_isLatin1 {Q : Program} (hQ : SBProg Q) {h : Heap} (hr : SBReady h) {b va cap : Nat} {cs : List Nat} (hsb : SBC h b va cs cap) :
    Runs Q (.invoke (.virtual 8285) [.ref (.addr b)] h) (.returned (some (.int 1#32)) h) := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  refine runs_virtual_of_select hobj hQ.asbIsLatin1Sel hQ.asbIsLatin1 rfl
    ((java_lang_AbstractStringBuilder.«isLatin1__Z».correct Q _ _ _).2 ?_)
  simp only [AReaches, java_lang_AbstractStringBuilder.«isLatin1__Z».step, java_lang_AbstractStringBuilder.«isLatin1__Z».step_b0,
    Heap.withField, Heap.withObj, hobj, hf1, RetTy.proj]
  refine ARun.callRet (isLatin1B_calls hQ hr) rfl ?_
  exact ARun.halt


/-- `Arrays.copyOfRange(value, 0, n)` of the array of a builder, `n` below its length: a new array with the first `n` bytes. -/
theorem copyOfRange_any {Q : Program} (hQ : SBProg Q) {h : Heap} (hr : SBReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (n : Nat) (hn : n < data.size) (hsz : data.size < 2 ^ 31) :
    Calls Q 3424 java_util_Arrays.«copyOfRange_ABII_AB».id [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 n)] h
      (.returned (some (.ref (.addr h.size)))
        ((h.alloc (.iarr .byte (Array.replicate n 0#32))).put h.size
          (.iarr .byte (copyWithin data 0 (Array.replicate n 0#32) 0 n)))) := by
  rw [java_util_Arrays.«copyOfRange_ABII_AB».calls_iff_of Q _ _ _ h (glue hQ.copyOfRange hQ.arrays hr.arrays)]
  have hnn : (BitVec.ofNat 32 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
  simp only [AReaches, java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b0,
    decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  have hne : decide (BitVec.ofNat 32 n = BitVec.ofNat 32 data.size) = false := by
    apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
  simp only [java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b2,
    Heap.withArrLen, harr, hne, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  have hsle : BitVec.sle 0#32 (BitVec.ofNat 32 n - 0#32) = true := by
    simp [BitVec.sle_eq_decide, toInt_ofNat_small (show n < 2 ^ 31 by omega)]
  simp only [java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b10, hsle,
    Bool.cond_true]
  refine ARun.jump ?_
  have hslt : BitVec.slt (BitVec.ofNat 32 n - 0#32) 0#32 = false := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show n < 2 ^ 31 by omega)]
  have g1 : (h.alloc (.iarr .byte (Array.replicate (BitVec.toNat (BitVec.ofNat 32 n - 0#32)) 0#32))).get? va =
      some (.iarr .byte data) := by rw [get?_alloc_lt (get?_lt harr)]; exact harr
  simp only [java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b30, hslt,
    Bool.cond_false, Heap.withArrLen, g1]
  have hm := min_int hQ (BitVec.ofNat 32 data.size - 0#32) (BitVec.ofNat 32 n - 0#32)
    (h := h.alloc (.iarr .byte (Array.replicate (BitVec.toNat (BitVec.ofNat 32 n - 0#32)) 0#32))) hr.math
  have hmin : BitVec.slt (BitVec.ofNat 32 n - 0#32) (BitVec.ofNat 32 data.size - 0#32) = true := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show n < 2 ^ 31 by omega), toInt_ofNat_small hsz]; omega
  simp only [hmin, Bool.cond_true] at hm
  refine ARun.callRet hm rfl ?_
  simp only [BitVec.sub_zero, hnn] at *
  have hsys : (h.alloc (.iarr .byte (Array.replicate n 0#32))).started 2322 = true := hr.system
  have hc := arraycopy_runs hQ hsys g1 (get?_alloc_self h _) n (by omega) (by simp) (by omega)
  refine ARun.callRet (rv := none) hc rfl ?_
  exact ARun.halt



/-- **`toString()`** of a builder of any capacity with 1 or more `LATIN1` characters and room for one more: a new string, at `h.size`, with
    those characters, in a new array at `h.size + 1`; the rest of the heap as it was. -/
theorem sbc_toString {Q : Program} (hQ : SBProg Q) {h : Heap} (hr : SBReady h) {b va cap : Nat} {cs : List Nat} (hsb : SBC h b va cs cap)
    (hne : cs ≠ []) (hroom : cs.length < cap) :
    ∃ h' data', Runs Q (.invoke (.virtual 9779) [.ref (.addr b)] h) (.returned (some (.ref (.addr h.size))) h') ∧
      StrFields h' h.size (h.size + 1) 0#32 data' ∧ fieldUnits 0#32 data' = cs ∧ Frame h h' h.size ∧
      h'.size = h.size + 2 ∧
      ∀ (i : Nat) (hi : i < cs.length), data'[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i]))) := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  obtain ⟨data, harr, hcap, hdata⟩ := hsb.arr
  have hbs := get?_lt hobj
  have hvs := get?_lt harr
  have hlen : 0 < cs.length := List.length_pos_iff.mpr hne
  have hshort := hsb.small
  have hsm : cap ≤ 2147483639 := hsb.small
  let n := cs.length
  have hsbA : SBC (h.alloc (.obj 1 strZero)) b va cs cap := by
    refine ⟨⟨fs, by rw [get?_alloc_lt hbs]; exact hobj, hfs4, hf0, hf1, hf3⟩,
      ⟨data, by rw [get?_alloc_lt hvs]; exact harr, hcap, hdata⟩, hsb.fits, hsb.small, hsb.chars, hsb.ne⟩
  have hrA : SBReady (h.alloc (.obj 1 strZero)) := hr.of_statics rfl rfl
  have hs0 : (h.alloc (.obj 1 strZero)).get? h.size = some (.obj 1 strZero) := get?_alloc_self _ _
  -- the heap after the store of the coder
  let h1 := (h.alloc (.obj 1 strZero)).put h.size
    (.obj 1 (strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)))))
  have hs1 : h1.size = h.size + 1 := by simp [h1, size_put, size_alloc]
  have harr1 : h1.get? va = some (.iarr .byte data) := by
    rw [get?_put_ne (by omega), get?_alloc_lt hvs]; exact harr
  have hr1 : SBReady h1 := hr.of_statics rfl rfl
  have hc := copyOfRange_any hQ hr1 harr1 n (by omega) (by omega)
  rw [hs1] at hc
  refine ⟨sbString h data n, copyWithin data 0 (Array.replicate n 0#32) 0 n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_virtual_of_select hobj hQ.sbToStringSel hQ.sbToString rfl
      ((java_lang_StringBuilder.«toString».correct Q _ _ _).2 ?_)
    simp only [AReaches, java_lang_StringBuilder.«toString».step, java_lang_StringBuilder.«toString».step_b0]
    refine ARun.callRet (sbc_length hQ hsb 9767 hQ.sbLengthSel) rfl ?_
    have hn0 : decide (BitVec.ofNat 32 cs.length = 0#32) = false := by
      apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
    simp only [hn0, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_StringBuilder.«toString».step, java_lang_StringBuilder.«toString».step_b5]
    refine ARun.initOk (init_of hQ.string hr.str.started1) ?_
    rw [show Q.fieldsOf 1 = strZero from hQ.strFields]
    refine ARun.callRet (rv := none) ?_ rfl ARun.halt
    refine runs_special hQ.strNew rfl
      ((java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».correct Q _ _ _ _ _).2 ?_)
    simp only [AReaches, java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step,
      java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step_b0]
    refine ARun.callRet (object_init hQ _ h.size 1 _ hs0 (Or.inl rfl)) rfl ?_
    refine ARun.callRet (sbc_getValue hQ hsbA) rfl ?_
    refine ARun.callRet (sbc_length hQ hsbA 8287 hQ.asbLengthSel) rfl ?_
    refine ARun.callRet (sbc_isLatin1 hQ hrA hsbA) rfl ?_
    have hne1 : decide ((1#32 : I32) = 0#32) = false := by decide
    simp only [hne1, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step,
      java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step_b11, Heap.withObj, hs0]
    refine ARun.callRet hc rfl ?_
    have hs2 : ((h1.alloc (.iarr .byte (Array.replicate n 0#32))).put (h.size + 1)
        (.iarr .byte (copyWithin data 0 (Array.replicate n 0#32) 0 n))).get? h.size =
        some (.obj 1 (strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32))))) := by
      rw [get?_put_ne (by omega), get?_alloc_lt (by omega)]
      exact get?_put_self (by rw [size_alloc]; omega)
    simp only [hs2]
    refine ARun.jump ?_
    simp only [java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step,
      java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step_b50, sbString, hs1]
    exact ARun.halt
  · have hcs : (copyWithin data 0 (Array.replicate n 0#32) 0 n).size = n := by
      unfold copyWithin; rw [foldl_size _ (fun acc j => by split <;> simp)]; simp
    refine ⟨⟨(strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)))).setIfInBounds 0
      (.ref (.addr (h.size + 1))), ?_, ?_, ?_⟩, ?_, Or.inl rfl, by rw [hcs]; omega, fun e => absurd e (by decide)⟩
    · exact get?_put_self (by simp [size_put, size_alloc]; omega)
    · simp
    · simp
    · simp only [sbString]
      rw [get?_put_ne (by omega)]
      exact get?_put_self (by simp [size_put, size_alloc])
  · simp only [fieldUnits, decide_true, Bool.cond_true]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, Array.getElem?_toList, copyWithin_getElem? _ _ _ _ (by omega) (by simp)]
    by_cases hi : i < n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), hdata i hi, List.getElem?_eq_getElem hi]
      simp only [Option.map_some]
      rw [byte_char _ (hsb.chars _ (List.getElem_mem hi))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi), List.getElem?_eq_none (by omega)]
      simp; omega
  · have hb0 : h.size ≤ (h.alloc (.obj 1 strZero)).size := by rw [size_alloc]; omega
    have hb1 : h.size ≤ h1.size := by omega
    exact (((Frame.alloc h _ (Nat.le_refl _)).trans (Frame.put _ h.size _ (Nat.le_refl _))).trans
      ((Frame.alloc h1 _ hb1).trans (Frame.put _ (h.size + 1) _ (by omega)))).trans (Frame.put _ h.size _ (Nat.le_refl _))
  · simp [sbString, size_put, size_alloc]
  · intro i hi
    rw [copyWithin_getElem? _ _ _ _ (by omega) (by simp), ite_eq_left_of_eq_true _ _ (eq_true hi), hdata i hi]


/-- The model's `Object.clone` of a byte array, by kernel evaluation: a copy at the heap's end. -/
theorem nativeCall_clone (env : Env) (R : Meta) (P : ClassTable) (h : Heap) (a : Nat) :
    nativeCall env R P "java/lang/Object.clone:()Ljava/lang/Object;" [.ref (.addr a)] h =
    NativeResult.keepDone (match h.get? a with
     | some (.iarr k d) => .ret (some (.ref (.addr h.size))) (h.alloc (.iarr k d))
     | some (.larr b d) => .ret (some (.ref (.addr h.size))) (h.alloc (.larr b d))
     | some (.rarr e d) => .ret (some (.ref (.addr h.size))) (h.alloc (.rarr e d))
     | some (.obj c fs) =>
       bif P.isSub c Cls.cloneable then
         bif R.finalizes c then
           (match R.classNamed "java/lang/ref/ModelRefs" with
            | some mr =>
              (match R.declared mr "cloned:(Ljava/lang/Object;)Ljava/lang/Object;" with
               | some g => .call (.static mr g) [.ref (.addr h.size)] (h.alloc (.obj c fs))
               | none => .fail (.unsupported "a copy of an object with a finalizer (the model's class for it is not part of the program)"))
            | none => .fail (.unsupported "a copy of an object with a finalizer (the model's class for it is not part of the program)"))
         else .ret (some (.ref (.addr h.size))) (h.alloc (.obj c fs))
       else .sys .cloneNotSupported (P.storeMsg (.cls c)) h
     | o => .fail (badObj o) : NativeResult) h := by
  kernel_rfl

/-- `clone()` of a byte array (a virtual call, which `Object` answers with its native): a copy
    at the heap's end. -/
theorem clone_bytes_runs {Q : Program} (hQ : SBGrowProg Q) {h : Heap} {a : Nat} {d : Array I32}
    (ha : h.get? a = some (.iarr .byte d)) :
    Runs Q (.invoke (.virtual 9331) [.ref (.addr a)] h) (.returned (some (.ref (.addr h.size))) (h.alloc (.iarr .byte d))) := by
  refine ⟨1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve, Heap.dispatchClass, ha, selectFor, hQ.cloneSel, thenOk]
  rw [show Q.methods 9331 = some java_lang_Object.«clone».method from hQ.clone]
  simp only [java_lang_Object.«clone».method, Bool.cond_true]
  obtain ⟨env, R, hnat⟩ := hQ.native
  rw [hnat, nativeCall_clone]
  simp [ha, NativeResult.keepDone]
  rfl

/-- `Arrays.copyOfRange(value, 0, n)` of a byte array of exactly `n` bytes: its `clone()`. -/
theorem copyOfRange_full {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (hsz : data.size < 2 ^ 31) :
    Calls Q 3424 java_util_Arrays.«copyOfRange_ABII_AB».id [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 data.size)] h
      (.returned (some (.ref (.addr h.size))) (h.alloc (.iarr .byte data))) := by
  rw [java_util_Arrays.«copyOfRange_ABII_AB».calls_iff_of Q _ _ _ h (glue hQ.copyOfRange hQ.arrays hr.arrays)]
  simp only [AReaches, java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b0,
    decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b2,
    Heap.withArrLen, harr, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b6]
  refine ARun.callRet (clone_bytes_runs hQ harr) rfl ?_
  simp only [Heap.withAssignable, Heap.tyOf?, get?_alloc_self,
    show Q.subTy (.arr (.prim .byte)) (.arr (.prim .byte)) = true by simp [Program.subTy, ClassTable.subTy], Bool.cond_true]
  exact ARun.halt

/-- **`toString()`** of a full builder (as many characters as its array has bytes): a new string, at `h.size`, with
    those characters, in a new array at `h.size + 1`; the rest of the heap as it was. -/
theorem sbc_toString_full {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBReady h) {b va cap : Nat} {cs : List Nat} (hsb : SBC h b va cs cap)
    (hne : cs ≠ []) (hfull : cs.length = cap) :
    ∃ h' data', Runs Q (.invoke (.virtual 9779) [.ref (.addr b)] h) (.returned (some (.ref (.addr h.size))) h') ∧
      StrFields h' h.size (h.size + 1) 0#32 data' ∧ fieldUnits 0#32 data' = cs ∧ Frame h h' h.size ∧
      h'.size = h.size + 2 ∧
      ∀ (i : Nat) (hi : i < cs.length), data'[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i]))) := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  obtain ⟨data, harr, hcap, hdata⟩ := hsb.arr
  have hbs := get?_lt hobj
  have hvs := get?_lt harr
  have hlen : 0 < cs.length := List.length_pos_iff.mpr hne
  have hshort := hsb.small
  have hsm : cap ≤ 2147483639 := hsb.small
  let n := cs.length
  have hsbA : SBC (h.alloc (.obj 1 strZero)) b va cs cap := by
    refine ⟨⟨fs, by rw [get?_alloc_lt hbs]; exact hobj, hfs4, hf0, hf1, hf3⟩,
      ⟨data, by rw [get?_alloc_lt hvs]; exact harr, hcap, hdata⟩, hsb.fits, hsb.small, hsb.chars, hsb.ne⟩
  have hrA : SBReady (h.alloc (.obj 1 strZero)) := hr.of_statics rfl rfl
  have hs0 : (h.alloc (.obj 1 strZero)).get? h.size = some (.obj 1 strZero) := get?_alloc_self _ _
  -- the heap after the store of the coder
  let h1 := (h.alloc (.obj 1 strZero)).put h.size
    (.obj 1 (strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)))))
  have hs1 : h1.size = h.size + 1 := by simp [h1, size_put, size_alloc]
  have harr1 : h1.get? va = some (.iarr .byte data) := by
    rw [get?_put_ne (by omega), get?_alloc_lt hvs]; exact harr
  have hr1 : SBReady h1 := hr.of_statics rfl rfl
  have hc := copyOfRange_full hQ hr1 harr1 (by omega)
  rw [show data.size = n by omega] at hc
  rw [hs1] at hc
  refine ⟨(h1.alloc (.iarr .byte data)).put h.size (.obj 1 ((strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)))).setIfInBounds 0
    (.ref (.addr (h.size + 1))))), data, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_virtual_of_select hobj hQ.toSBProg.sbToStringSel hQ.toSBProg.sbToString rfl
      ((java_lang_StringBuilder.«toString».correct Q _ _ _).2 ?_)
    simp only [AReaches, java_lang_StringBuilder.«toString».step, java_lang_StringBuilder.«toString».step_b0]
    refine ARun.callRet (sbc_length hQ.toSBProg hsb 9767 hQ.toSBProg.sbLengthSel) rfl ?_
    have hn0 : decide (BitVec.ofNat 32 cs.length = 0#32) = false := by
      apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
    simp only [hn0, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_StringBuilder.«toString».step, java_lang_StringBuilder.«toString».step_b5]
    refine ARun.initOk (init_of hQ.toSBProg.string hr.str.started1) ?_
    rw [show Q.fieldsOf 1 = strZero from hQ.toSBProg.strFields]
    refine ARun.callRet (rv := none) ?_ rfl ARun.halt
    refine runs_special hQ.toSBProg.strNew rfl
      ((java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».correct Q _ _ _ _ _).2 ?_)
    simp only [AReaches, java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step,
      java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step_b0]
    refine ARun.callRet (object_init hQ.toSBProg _ h.size 1 _ hs0 (Or.inl rfl)) rfl ?_
    refine ARun.callRet (sbc_getValue hQ.toSBProg hsbA) rfl ?_
    refine ARun.callRet (sbc_length hQ.toSBProg hsbA 8287 hQ.toSBProg.asbLengthSel) rfl ?_
    refine ARun.callRet (sbc_isLatin1 hQ.toSBProg hrA hsbA) rfl ?_
    have hne1 : decide ((1#32 : I32) = 0#32) = false := by decide
    simp only [hne1, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step,
      java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step_b11, Heap.withObj, hs0]
    refine ARun.callRet hc rfl ?_
    have hs2 : (h1.alloc (.iarr .byte data)).get? h.size =
        some (.obj 1 (strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32))))) := by
      rw [get?_alloc_lt (by omega)]
      exact get?_put_self (by rw [size_alloc]; omega)
    simp only [hs2]
    refine ARun.jump ?_
    simp only [java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step,
      java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step_b50, hs1]
    exact ARun.halt
  · refine ⟨⟨(strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)))).setIfInBounds 0
      (.ref (.addr (h.size + 1))), ?_, ?_, ?_⟩, ?_, Or.inl rfl, by omega, fun e => absurd e (by decide)⟩
    · exact get?_put_self (by simp [size_put, size_alloc]; omega)
    · simp
    · simp
    · rw [get?_put_ne (by omega), ← hs1]
      exact get?_alloc_self _ _
  · simp only [fieldUnits, decide_true, Bool.cond_true]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, Array.getElem?_toList]
    by_cases hi : i < n
    · rw [hdata i hi, List.getElem?_eq_getElem hi]
      simp only [Option.map_some]
      rw [byte_char _ (hsb.chars _ (List.getElem_mem hi))]
    · rw [Array.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      simp
  · have hb0 : h.size ≤ (h.alloc (.obj 1 strZero)).size := by rw [size_alloc]; omega
    have hb1 : h.size ≤ h1.size := by omega
    exact (((Frame.alloc h _ (Nat.le_refl _)).trans (Frame.put _ h.size _ (Nat.le_refl _))).trans
      (Frame.alloc h1 _ hb1)).trans (Frame.put _ h.size _ (Nat.le_refl _))
  · simp [h1, size_put, size_alloc]
  · intro i hi
    exact hdata i hi


end Specs.JDKString
