/-
  Specs/JDKSubstring.lean — `String.substring` of a `LATIN1` string (issue #16, stage 2).

  NOT trusted.  The JDK's HTTP/1.1 parser takes the status code of a status line with
  `statusLine.substring(9, 12)`.  Here, from the lifted bytecode of the pinned JDK
  (`String.substring`, `String.checkBoundsBeginEnd`, `Preconditions.checkFromToIndex`,
  `StringLatin1.newString`, `Arrays.copyOfRange`, `String(byte[], byte)` — `LIFT_LIB` in
  scripts/subject.lock) and the model's `System.arraycopy`: `System.arraycopy` and
  `Arrays.copyOfRange` of a byte array from any index (`arraycopy_from`, `copyOfRange_from`), and
  `substring(b, e)` of a `LATIN1` string, `b < e ≤ length` and not the whole string, is a new `LATIN1` string of the
  bytes from `b` to `e` (`substring_runs`).  In any program with the JDK's bytecode at these ids
  (`SubProg`).
-/
import Specs.JDKStartsWith

open JVM Gen SpecLib

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.JDKSubstring
open Specs.JDKString

/-- `System.arraycopy` of `n` bytes of one byte array from index `f` into the start of another. -/
theorem arraycopy_from {Q : Program} (hQ : SBProg Q) {h : Heap} (hsys : h.started 2322 = true) {s d : Nat} {a1 a2 : Array I32}
    (hs : h.get? s = some (.iarr .byte a1)) (hd : h.get? d = some (.iarr .byte a2)) (f n : Nat)
    (hn1 : f + n ≤ a1.size) (hn2 : n ≤ a2.size) (hsmall : a1.size < 2 ^ 31) :
    Runs Q (.invoke (.static 2322 9952) [.ref (.addr s), .int (BitVec.ofNat 32 f), .ref (.addr d), .int 0#32,
        .int (BitVec.ofNat 32 n)] h)
      (.returned none (h.put d (.iarr .byte (copyWithin a1 f a2 0 n)))) := by
  have hi := init_of hQ.system hsys
  obtain ⟨k, hk⟩ := hi
  refine ⟨k + 1 + 1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve]
  rw [run_mono_le Q hk (by omega)]
  simp only [thenOk]
  rw [show Q.methods 9952 = some java_lang_System.«arraycopy».method from hQ.arraycopy]
  simp only [java_lang_System.«arraycopy».method, Bool.cond_true]
  obtain ⟨env, R, hnat⟩ := hQ.native
  rw [hnat, nativeCall_arraycopy]
  have hnn : (BitVec.ofNat 32 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
  have hff : (BitVec.ofNat 32 f).toNat = f := by simp [BitVec.toNat_ofNat]; omega
  have hr : copyInRange (BitVec.ofNat 32 f) 0#32 (BitVec.ofNat 32 n) a1.size a2.size = true := by
    simp only [copyInRange, hnn, hff]
    have h1 : (BitVec.ofNat 32 n).slt 0#32 = false := by
      simp [BitVec.slt_eq_decide, toInt_ofNat_small (show n < 2 ^ 31 by omega)]
    have h2 : (BitVec.ofNat 32 f).slt 0#32 = false := by
      simp [BitVec.slt_eq_decide, toInt_ofNat_small (show f < 2 ^ 31 by omega)]
    simp [h1, h2]; omega
  simp [hs, hd, hr, hnn, hff, NativeResult.keepDone]
  rfl

/-- The array `copyOfRange` makes of the bytes `data` from `f` to `t`. -/
abbrev ranged (data : Array I32) (f t : Nat) : Array I32 := copyWithin data f (Array.replicate (t - f) 0#32) 0 (t - f)

/-- **`Arrays.copyOfRange(a, f, t)`** of a byte array, `f ≤ t ≤ a.length`, not the whole of it:
    a new array (at the heap's end) of the bytes from `f` to `t`. -/
theorem copyOfRange_from {Q : Program} (hQ : SBProg Q) {h : Heap} (hr : SBReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (hsize : data.size < 2 ^ 31) (f t : Nat) (hft : f ≤ t)
    (ht : t ≤ data.size) (hnot : f ≠ 0 ∨ t ≠ data.size) :
    Calls Q 3424 java_util_Arrays.«copyOfRange_ABII_AB».id
      [.ref (.addr va), .int (BitVec.ofNat 32 f), .int (BitVec.ofNat 32 t)] h
      (.returned (some (.ref (.addr h.size)))
        ((h.alloc (.iarr .byte (Array.replicate (t - f) 0#32))).put h.size (.iarr .byte (ranged data f t)))) := by
  rw [java_util_Arrays.«copyOfRange_ABII_AB».calls_iff_of Q _ _ _ h (glue hQ.copyOfRange hQ.arrays hr.arrays)]
  have hfN : (BitVec.ofNat 32 f).toNat = f := by simp [BitVec.toNat_ofNat]; omega
  have htN : (BitVec.ofNat 32 t).toNat = t := by simp [BitVec.toNat_ofNat]; omega
  have hsub : BitVec.ofNat 32 t - BitVec.ofNat 32 f = BitVec.ofNat 32 (t - f) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
  -- (the first branch: not the whole array, so no clone)
  have hb10 : ARun Q (java_util_Arrays.«copyOfRange_ABII_AB».step Q)
      (java_util_Arrays.«copyOfRange_ABII_AB».step Q (.b10 (.addr va) (BitVec.ofNat 32 f) (BitVec.ofNat 32 t)) h)
      (.returned (some (.ref (.addr h.size)))
        ((h.alloc (.iarr .byte (Array.replicate (t - f) 0#32))).put h.size (.iarr .byte (ranged data f t)))) := by
    have hsle : BitVec.sle 0#32 (BitVec.ofNat 32 t - BitVec.ofNat 32 f) = true := by
      rw [hsub]; simp [BitVec.sle_eq_decide, toInt_ofNat_small (show t - f < 2 ^ 31 by omega)]
    simp only [java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b10, hsle,
      Bool.cond_true]
    refine ARun.jump ?_
    have hslt : BitVec.slt (BitVec.ofNat 32 (t - f)) 0#32 = false := by
      simp [BitVec.slt_eq_decide, toInt_ofNat_small (show t - f < 2 ^ 31 by omega)]
    have hlenN : (BitVec.ofNat 32 (t - f)).toNat = t - f := by simp [BitVec.toNat_ofNat]; omega
    have g1 : (h.alloc (.iarr .byte (Array.replicate (t - f) 0#32))).get? va = some (.iarr .byte data) := by
      rw [get?_alloc_lt (get?_lt harr)]; exact harr
    simp only [java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b30, hslt,
      Bool.cond_false, hsub, hslt, hlenN, Heap.withArrLen, g1]
    have hm := min_int hQ (BitVec.ofNat 32 data.size - BitVec.ofNat 32 f) (BitVec.ofNat 32 (t - f))
      (h := h.alloc (.iarr .byte (Array.replicate (t - f) 0#32))) hr.math
    have hsub2 : BitVec.ofNat 32 data.size - BitVec.ofNat 32 f = BitVec.ofNat 32 (data.size - f) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
    have hmin : BitVec.slt (BitVec.ofNat 32 (t - f)) (BitVec.ofNat 32 (data.size - f)) =
        decide (t - f < data.size - f) := by
      rw [Specs.JDKBuffer.slt_ofNat _ _ (by omega) (by omega)]
    rw [hsub2, hmin] at hm
    rw [hsub2]
    refine ARun.callRet hm rfl ?_
    have hval : (bif decide (t - f < data.size - f) then BitVec.ofNat 32 (t - f) else BitVec.ofNat 32 (data.size - f)) =
        BitVec.ofNat 32 (t - f) := by
      by_cases hlt : t - f < data.size - f
      · simp [hlt]
      · simp [hlt]; congr 1; omega
    rw [hval]
    have hsys : (h.alloc (.iarr .byte (Array.replicate (t - f) 0#32))).started 2322 = true := hr.system
    have hc := arraycopy_from hQ hsys g1 (get?_alloc_self h _) f (t - f) (by omega) (by simp) hsize
    refine ARun.callRet (rv := none) hc rfl ?_
    exact ARun.halt
  by_cases hf0 : f = 0
  · subst hf0
    have htn : t ≠ data.size := by omega
    have hne : decide (BitVec.ofNat 32 t = BitVec.ofNat 32 data.size) = false := by
      apply decide_eq_false; intro he; exact htn (ofNat32_inj (by omega) (by omega) he)
    simp only [AReaches, java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b0,
      show BitVec.ofNat 32 0 = 0#32 from rfl, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b2,
      Heap.withArrLen, harr, hne, Bool.not_false, Bool.cond_true]
    exact ARun.jump hb10
  · have hne : decide (BitVec.ofNat 32 f = 0#32) = false := by
      apply decide_eq_false; intro he; exact hf0 (ofNat32_inj (by omega) (by omega) he)
    simp only [AReaches, java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b0,
      hne, Bool.not_false, Bool.cond_true]
    exact ARun.jump hb10

/-- The program has the JDK's `substring` and what it calls at their ids, besides its builder
    (`SBProg`: `Arrays.copyOfRange`, `System.arraycopy`, `Object.<init>`). -/
structure SubProg (Q : Program) : Prop extends SBProg Q where
  substring : Q.methods java_lang_String.«substring_II_Ljava_lang_String».id = some java_lang_String.«substring_II_Ljava_lang_String».method
  substringSel : Q.select 1 java_lang_String.«substring_II_Ljava_lang_String».id = some java_lang_String.«substring_II_Ljava_lang_String».id
  checkBounds : Q.methods java_lang_String.«checkBoundsBeginEnd».id = some java_lang_String.«checkBoundsBeginEnd».method
  checkFromTo : Q.methods jdk_internal_util_Preconditions.«checkFromToIndex».id = some jdk_internal_util_Preconditions.«checkFromToIndex».method
  newString : Q.methods java_lang_StringLatin1.«newString».id = some java_lang_StringLatin1.«newString».method
  ctor : Q.methods java_lang_String.«new_ABB_V».id = some java_lang_String.«new_ABB_V».method

theorem subProg_gen (env : Env) : SubProg (Prog env) := by
  constructor
  case toSBProg => exact sbProg_gen env
  all_goals first | rfl | exact ⟨_, rfl⟩

/-- `Preconditions.checkFromToIndex(b, e, n, f)` for `0 ≤ b ≤ e ≤ n`: `b`. -/
theorem checkFromTo_calls {Q : Program} (hQ : SubProg Q) {h : Heap} (hr : StringReady h) (b e n : Nat) (f : Ref)
    (hbe : b ≤ e) (hen : e ≤ n) (hn : n < 2 ^ 31) :
    Calls Q 5466 jdk_internal_util_Preconditions.«checkFromToIndex».id [.int (BitVec.ofNat 32 b), .int (BitVec.ofNat 32 e), .int (BitVec.ofNat 32 n), .ref f] h
      (.returned (some (.int (BitVec.ofNat 32 b))) h) := by
  rw [jdk_internal_util_Preconditions.«checkFromToIndex».calls_iff_of Q _ _ _ _ h (glue hQ.checkFromTo hQ.preconditions hr.started5466)]
  have h1 : BitVec.slt (BitVec.ofNat 32 b) 0#32 = false := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show b < 2 ^ 31 by omega)]
  simp only [AReaches, jdk_internal_util_Preconditions.«checkFromToIndex».step, jdk_internal_util_Preconditions.«checkFromToIndex».step_b0, h1, Bool.cond_false]
  refine ARun.jump ?_
  simp only [jdk_internal_util_Preconditions.«checkFromToIndex».step, jdk_internal_util_Preconditions.«checkFromToIndex».step_b2, Specs.JDKBuffer.slt_ofNat e b (by omega) (by omega),
    show decide (e < b) = false by simp; omega, Bool.cond_false]
  refine ARun.jump ?_
  simp only [jdk_internal_util_Preconditions.«checkFromToIndex».step, jdk_internal_util_Preconditions.«checkFromToIndex».step_b5, Specs.JDKBuffer.sle_ofNat' e n (by omega) (by omega),
    show decide (e ≤ n) = true by simp; omega, Bool.cond_true]
  refine ARun.jump ?_
  simp only [jdk_internal_util_Preconditions.«checkFromToIndex».step, jdk_internal_util_Preconditions.«checkFromToIndex».step_b14]
  exact ARun.halt

/-- `String.checkBoundsBeginEnd(b, e, n)` for `0 ≤ b ≤ e ≤ n`: returns. -/
theorem checkBounds_calls {Q : Program} (hQ : SubProg Q) {h : Heap} (hr : StringReady h) (b e n : Nat)
    (hbe : b ≤ e) (hen : e ≤ n) (hn : n < 2 ^ 31) :
    Calls Q 1 java_lang_String.«checkBoundsBeginEnd».id [.int (BitVec.ofNat 32 b), .int (BitVec.ofNat 32 e), .int (BitVec.ofNat 32 n)] h
      (.returned none h) := by
  rw [java_lang_String.«checkBoundsBeginEnd».calls_iff_of Q _ _ _ h (glue hQ.checkBounds hQ.string hr.started1)]
  obtain ⟨vs, f, hvs, hf0⟩ := hr.pre
  simp only [AReaches, java_lang_String.«checkBoundsBeginEnd».step, java_lang_String.«checkBoundsBeginEnd».step_b0]
  refine ARun.initOk (init_of hQ.preconditions hr.started5466) ?_
  simp only [Heap.withStatic, Heap.withStatics, hvs, hf0, RetTy.proj]
  exact ARun.callRet (checkFromTo_calls hQ hr b e n f hbe hen hn) rfl ARun.halt

theorem copyWithin_size {α : Type} (src : Array α) (sp : Nat) (dst : Array α) (dp len : Nat) :
    (copyWithin src sp dst dp len).size = dst.size := by
  unfold copyWithin
  apply foldl_size
  intro acc i
  split <;> simp

/-- The string object after `String(value, coder)` on fields `fs`. -/
abbrev made (fs : Array Value) (v : Ref) : Array Value :=
  (fs.setIfInBounds 0 (.ref v)).setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 (0#32 : I32))))

/-- `String(value, LATIN1)` on a new string object: its fields `value` and `coder`. -/
theorem ctor_runs {Q : Program} (hQ : SubProg Q) {H : Heap} {a : Nat} {fs : Array Value}
    (hobj : H.get? a = some (.obj 1 fs)) (v : Ref) :
    Runs Q (.invoke (.special java_lang_String.«new_ABB_V».id) [.ref (.addr a), .ref v, .int 0#32] H)
      (.returned none ((H.put a (.obj 1 (fs.setIfInBounds 0 (.ref v)))).put a (.obj 1 (made fs v)))) := by
  refine runs_special hQ.ctor rfl ((java_lang_String.«new_ABB_V».correct Q _ _ _ H _).2 ?_)
  simp only [AReaches, java_lang_String.«new_ABB_V».step, java_lang_String.«new_ABB_V».step_b0]
  refine ARun.callRet (hQ.objInit H a 1 fs hobj (Or.inl rfl)) rfl ?_
  have g : (H.put a (.obj 1 (fs.setIfInBounds 0 (.ref v)))).get? a = some (.obj 1 (fs.setIfInBounds 0 (.ref v))) :=
    get?_put_self (get?_lt hobj)
  simp only [Heap.withObj, hobj, g]
  exact ARun.halt

/-- A string object that has not computed its hash code yet (`hash` and `hashIsZero` 0), as a
    new string is. -/
def Unhashed (h : Heap) (a : Nat) : Prop :=
  ∃ fs, h.get? a = some (.obj 1 fs) ∧ fs[2]? = some (.int 0#32) ∧ fs[3]? = some (.int 0#32)

/-- **`StringLatin1.newString(value, f, n)`** for `n ≥ 1`, not the whole array: a new `LATIN1`
    string (at the heap's end, its array next) of the bytes from `f` to `f + n`. -/
theorem newString_calls {Q : Program} (hQ : SubProg Q) {h : Heap} (hr : SBReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (hsize : data.size < 2 ^ 31) (f n : Nat) (hn : 1 ≤ n)
    (hfn : f + n ≤ data.size) (hnot : f ≠ 0 ∨ f + n ≠ data.size) :
    ∃ h', Calls Q 2318 java_lang_StringLatin1.«newString».id [.ref (.addr va), .int (BitVec.ofNat 32 f), .int (BitVec.ofNat 32 n)] h
        (.returned (some (.ref (.addr h.size))) h') ∧
      StrFields h' h.size (h.size + 1) 0#32 (ranged data f (f + n)) ∧ Frame h h' h.size ∧ h'.size = h.size + 2 ∧
      Unhashed h' h.size := by
  let h1 := h.alloc (.obj 1 (Q.fieldsOf 1))
  have hr1 : SBReady h1 := hr.of_statics rfl rfl
  have harr1 : h1.get? va = some (.iarr .byte data) := by rw [get?_alloc_lt (get?_lt harr)]; exact harr
  have hc := copyOfRange_from hQ.toSBProg hr1 harr1 hsize f (f + n) (by omega) hfn hnot
  let h2 := (h1.alloc (.iarr .byte (Array.replicate (f + n - f) 0#32))).put h1.size (.iarr .byte (ranged data f (f + n)))
  have hs1 : h1.size = h.size + 1 := size_alloc h _
  have hobj2 : h2.get? h.size = some (.obj 1 (Q.fieldsOf 1)) := by
    simp only [h2]; rw [get?_put_ne (by omega), get?_alloc_lt (by omega)]; exact get?_alloc_self h _
  have hct := ctor_runs hQ hobj2 (.addr h1.size)
  have hput : ((h2.put h.size (.obj 1 ((Q.fieldsOf 1).setIfInBounds 0 (.ref (.addr h1.size))))).put h.size
      (.obj 1 (made (Q.fieldsOf 1) (.addr h1.size)))).get? h.size = some (.obj 1 (made (Q.fieldsOf 1) (.addr h1.size))) :=
    get?_put_self (by rw [size_put]; exact get?_lt hobj2)
  have hun : Unhashed ((h2.put h.size (.obj 1 ((Q.fieldsOf 1).setIfInBounds 0 (.ref (.addr h1.size))))).put h.size
      (.obj 1 (made (Q.fieldsOf 1) (.addr h1.size)))) h.size :=
    ⟨_, hput, by rw [hQ.strFields]; rfl, by rw [hQ.strFields]; rfl⟩
  have hsz : ((h2.put h.size (.obj 1 ((Q.fieldsOf 1).setIfInBounds 0 (.ref (.addr h1.size))))).put h.size
      (.obj 1 (made (Q.fieldsOf 1) (.addr h1.size)))).size = h.size + 2 := by
    simp [h2, h1, size_put, size_alloc]
  refine ⟨(h2.put h.size (.obj 1 ((Q.fieldsOf 1).setIfInBounds 0 (.ref (.addr h1.size))))).put h.size
    (.obj 1 (made (Q.fieldsOf 1) (.addr h1.size))), ?_, ?_, ?_, hsz, hun⟩
  · rw [java_lang_StringLatin1.«newString».calls_iff_of Q _ _ _ h (glue hQ.newString hQ.stringLatin1 hr.str.latin1)]
    have hnz : decide (BitVec.ofNat 32 n = 0#32) = false := by
      apply decide_eq_false; intro he; have := ofNat32_inj (by omega) (by omega) he; omega
    simp only [AReaches, java_lang_StringLatin1.«newString».step, java_lang_StringLatin1.«newString».step_b0, hnz, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_StringLatin1.«newString».step, java_lang_StringLatin1.«newString».step_b4]
    refine ARun.initOk (init_of hQ.string hr.str.started1) ?_
    rw [Specs.JDKBuffer.ofNat_add]
    refine ARun.callRet hc rfl ?_
    refine ARun.callRet (rv := none) hct rfl ?_
    exact ARun.halt
  · have hfs := hQ.strFields
    refine ⟨⟨made (Q.fieldsOf 1) (.addr h1.size), get?_put_self ?_, ?_, ?_⟩, ?_, Or.inl rfl, ?_, ?_⟩
    · rw [size_put]; exact get?_lt hobj2
    · rw [hfs, hs1]; rfl
    · rw [hfs]; rfl
    · rw [get?_put_ne (by omega), get?_put_ne (by omega)]; simp only [h2]; rw [hs1]
      exact get?_put_self (by rw [size_alloc]; omega)
    · simp only [ranged]; rw [copyWithin_size]; simp; omega
    · intro h1'; cases h1'
  · refine (Frame.alloc h (.obj 1 (Q.fieldsOf 1)) (Nat.le_refl _)).trans ?_
    refine (Frame.alloc h1 (.iarr .byte (Array.replicate (f + n - f) 0#32)) (by omega)).trans ?_
    refine (Frame.put _ h1.size (.iarr .byte (ranged data f (f + n))) (by omega)).trans ?_
    exact (Frame.put h2 h.size _ (Nat.le_refl _)).trans (Frame.put _ h.size _ (Nat.le_refl _))

/-- **`substring(b, e)`** of a `LATIN1` string, `0 < b < e ≤ length`: a new `LATIN1` string (at
    the heap's end, its array next) of the bytes from `b` to `e`; nothing that was there changes. -/
theorem substring_runs {Q : Program} (hQ : SubProg Q) {h : Heap} (hr : SBReady h) {a va : Nat} {data : Array I32}
    (hf : StrFields h a va 0#32 data) (b e : Nat) (hb : 1 ≤ b ∨ e < data.size) (hbe : b < e) (he : e ≤ data.size) :
    ∃ h', Runs Q (.invoke (.virtual java_lang_String.«substring_II_Ljava_lang_String».id) [.ref (.addr a), .int (BitVec.ofNat 32 b), .int (BitVec.ofNat 32 e)] h)
        (.returned (some (.ref (.addr h.size))) h') ∧
      StrFields h' h.size (h.size + 1) 0#32 (ranged data b e) ∧ Frame h h' h.size ∧ h'.size = h.size + 2 ∧
      Unhashed h' h.size := by
  obtain ⟨fs, hobj, h0, _⟩ := hf.obj
  have hs := hf.small
  have hlen := length_runs hQ.toStrProg hr.str hf
  have lt : (fieldUnits 0#32 data).length = data.size := by rw [fieldUnits_length (Or.inl rfl)]; rfl
  rw [lt] at hlen
  obtain ⟨h', hns, hsf, hfr, hsz, hun⟩ := newString_calls hQ hr hf.arr hs b (e - b) (by omega) (by omega) (by omega)
  rw [show b + (e - b) = e by omega] at hsf
  refine ⟨h', runs_virtual_of_select hobj hQ.substringSel hQ.substring rfl ((java_lang_String.«substring_II_Ljava_lang_String».correct Q _ _ _ h _).2 ?_), hsf, hfr, hsz, hun⟩
  simp only [AReaches, java_lang_String.«substring_II_Ljava_lang_String».step, java_lang_String.«substring_II_Ljava_lang_String».step_b0]
  refine ARun.callRet hlen rfl ?_
  refine ARun.callRet (checkBounds_calls hQ hr.str b e data.size (by omega) he hs) rfl ?_
  have tail : AReaches Q (java_lang_String.«substring_II_Ljava_lang_String».step Q)
      (.b14 (.addr a) (BitVec.ofNat 32 b) (BitVec.ofNat 32 e) (BitVec.ofNat 32 data.size)) h
      (.returned (some (.ref (.addr h.size))) h') := by
    simp only [AReaches, java_lang_String.«substring_II_Ljava_lang_String».step, java_lang_String.«substring_II_Ljava_lang_String».step_b14]
    refine ARun.callRet (isLatin1_runs hQ.toStrProg hr.str hf) rfl ?_
    simp only [decide_true, Bool.cond_true, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    have hsub : BitVec.ofNat 32 e - BitVec.ofNat 32 b = BitVec.ofNat 32 (e - b) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
    simp only [java_lang_String.«substring_II_Ljava_lang_String».step, java_lang_String.«substring_II_Ljava_lang_String».step_b21, Heap.withField, Heap.withObj, hobj, h0, RetTy.proj, hsub]
    refine ARun.callRet hns rfl ?_
    refine ARun.jump ?_
    simp only [java_lang_String.«substring_II_Ljava_lang_String».step, java_lang_String.«substring_II_Ljava_lang_String».step_b32]
    exact ARun.halt
  by_cases hb0 : b = 0
  · have he' : e < data.size := by omega
    have hz : decide (BitVec.ofNat 32 b = 0#32) = true := by subst hb0; decide
    have hne : decide (BitVec.ofNat 32 e = BitVec.ofNat 32 data.size) = false := by
      apply decide_eq_false; intro h'; have := ofNat32_inj (by omega) (by omega) h'; omega
    simp only [hz, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_String.«substring_II_Ljava_lang_String».step, java_lang_String.«substring_II_Ljava_lang_String».step_b9,
      hne, Bool.not_false, Bool.cond_true]
    exact ARun.jump tail
  · have hnz : decide (BitVec.ofNat 32 b = 0#32) = false := by
      apply decide_eq_false; intro h'; have := ofNat32_inj (by omega) (by omega) h'; omega
    simp only [hnz, Bool.not_false, Bool.cond_true]
    exact ARun.jump tail

end Specs.JDKSubstring
