/-
  Specs/JDKStartsWith.lean — `String.startsWith` of a short prefix (issue #16, stage 2).

  NOT trusted.  The JDK's HTTP/1.1 parser checks that a status line starts with `HTTP/1.`.
  Here, from the lifted bytecode of the pinned JDK (`String.startsWith(String)`,
  `String.startsWith(String, int)`, `ArraysSupport.mismatch` — `LIFT_LIB` in
  scripts/subject.lock): `ArraysSupport.mismatch(a, 0, b, 0, n)` for `n ≤ 7` returns the first
  index whose bytes differ, or -1 (`mismatch_calls`, its loop by induction: `mismatch_loop`), and
  `startsWith(prefix)` of two `LATIN1` strings, the prefix of at most 7 characters and no longer
  than the string, returns whether the string's first bytes are the prefix's (`startsWith_runs`).
  In any program with the JDK's bytecode at these ids (`SWProg`).
-/
import Specs.JDKBuffer
import Gen.Facts.jdk_internal_util_ArraysSupport

open JVM Gen SpecLib

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.JDKStartsWith
open Specs.JDKString

/-- The program has the JDK's `startsWith` and `ArraysSupport.mismatch` at their ids, besides
    its strings (`StrProg`). -/
structure SWProg (Q : Program) : Prop extends StrProg Q where
  arraysSupport : ∃ C, Q.classes 5452 = some C
  mismatch : Q.methods jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».id =
    some jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».method
  startsWith : Q.methods java_lang_String.«startsWith_Ljava_lang_String_Z».id = some java_lang_String.«startsWith_Ljava_lang_String_Z».method
  startsWithSel : Q.select 1 java_lang_String.«startsWith_Ljava_lang_String_Z».id = some java_lang_String.«startsWith_Ljava_lang_String_Z».id
  startsWithI : Q.methods java_lang_String.«startsWith_Ljava_lang_StringI_Z».id = some java_lang_String.«startsWith_Ljava_lang_StringI_Z».method
  startsWithISel : Q.select 1 java_lang_String.«startsWith_Ljava_lang_StringI_Z».id = some java_lang_String.«startsWith_Ljava_lang_StringI_Z».id

theorem swProg_gen (env : Env) : SWProg (Prog env) := by
  constructor
  case toStrProg => exact strProg_gen env
  all_goals first | rfl | exact ⟨_, rfl⟩

/-! ### `ArraysSupport.mismatch` of fewer than 8 bytes: its loop -/

/-- The loop's answer from index `i` with `k` indices to go: the first index whose bytes differ,
    or -1. -/
def scanM (da db : Array I32) : Nat → Nat → I32
  | _, 0 => -1#32
  | i, k + 1 => bif decide (da.getD i 0#32 = db.getD i 0#32) then scanM da db (i + 1) k else BitVec.ofNat 32 i

/-- Whether the first `k` bytes from `i` are the same. -/
def sameFrom (da db : Array I32) (i k : Nat) : Bool := (List.range k).all fun j => decide (da.getD (i + j) 0#32 = db.getD (i + j) 0#32)

theorem scanM_sle (da db : Array I32) : ∀ (k i : Nat), i + k < 2 ^ 31 →
    BitVec.sle 0#32 (scanM da db i k) = !sameFrom da db i k := by
  intro k
  induction k with
  | zero => intro i _; simp [scanM, sameFrom]
  | succ k ih =>
    intro i hik
    have hs : sameFrom da db i (k + 1) = (decide (da.getD i 0#32 = db.getD i 0#32) && sameFrom da db (i + 1) k) := by
      simp only [sameFrom, List.range_succ_eq_map, List.all_cons, List.all_map, Nat.add_zero]
      have hf : ((fun j => decide (da.getD (i + j) 0#32 = db.getD (i + j) 0#32)) ∘ Nat.succ) =
          (fun j => decide (da.getD (i + 1 + j) 0#32 = db.getD (i + 1 + j) 0#32)) := by
        funext j; simp only [Function.comp]; rw [show i + Nat.succ j = i + 1 + j by omega]
      rw [hf]
    rw [hs]
    cases he : decide (da.getD i 0#32 = db.getD i 0#32)
    · simp only [scanM, he, Bool.cond_false, Bool.false_and, Bool.not_false]
      simp [BitVec.sle_eq_decide, toInt_ofNat_small (show i < 2 ^ 31 by omega)]
    · simp only [scanM, he, Bool.cond_true, Bool.true_and]
      exact ih (i + 1) (by omega)

theorem inBounds_ofNat {i n : Nat} (hi : i < n) (hn : n < 2 ^ 31) : inBounds (0#32 + BitVec.ofNat 32 i) n = true := by
  simp only [inBounds, BitVec.zero_add, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  have hz : (0#32 : I32).toInt = 0 := by decide
  constructor
  · simp [BitVec.slt_eq_decide, toInt_ofNat_small (show i < 2 ^ 31 by omega)]
  · simp [BitVec.toNat_ofNat]; omega

theorem mismatch_loop (Q : Program) {h : Heap} {pa pb : Nat} {da db : Array I32}
    (ha : h.get? pa = some (.iarr .byte da)) (hb : h.get? pb = some (.iarr .byte db)) (n : Nat) (hn : n ≤ 7)
    (hna : n ≤ da.size) (hnb : n ≤ db.size) (hsa : da.size < 2 ^ 31) (hsb : db.size < 2 ^ 31) :
    ∀ (k i : Nat) (l6 l8 : Value), i + k = n →
      AReaches Q (jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step Q)
        (.b42 (.addr pa) 0#32 (.addr pb) 0#32 (BitVec.ofNat 32 n) (BitVec.ofNat 32 i) l6 l8) h
        (.returned (some (.int (scanM da db i k))) h) := by
  intro k
  induction k with
  | zero =>
    intro i l6 l8 hik
    have : BitVec.sle (BitVec.ofNat 32 n) (BitVec.ofNat 32 i) = true := by
      rw [show i = n by omega]; simp [BitVec.sle_eq_decide]
    simp only [AReaches, jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step,
      jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step_b42, this, Bool.cond_true]
    refine ARun.jump ?_
    simp only [jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step,
      jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step_b60, scanM]
    exact ARun.halt
  | succ k ih =>
    intro i l6 l8 hik
    have hlt : BitVec.sle (BitVec.ofNat 32 n) (BitVec.ofNat 32 i) = false := by
      simp [BitVec.sle_eq_decide, toInt_ofNat_small (show n < 2 ^ 31 by omega), toInt_ofNat_small (show i < 2 ^ 31 by omega)]
      omega
    simp only [AReaches, jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step,
      jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step_b42, hlt, Bool.cond_false]
    refine ARun.jump ?_
    have hi : (0#32 + BitVec.ofNat 32 i).toNat = i := by simp [BitVec.toNat_ofNat]; omega
    simp only [jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step,
      jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step_b45, Heap.withIArr, ha, hb, isByteKind, Bool.cond_true,
      inBounds_ofNat (show i < da.size by omega) hsa, inBounds_ofNat (show i < db.size by omega) hsb, hi]
    cases he : decide (da.getD i 0#32 = db.getD i 0#32)
    · simp only [Bool.cond_false]
      refine ARun.jump ?_
      simp only [jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step,
        jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step_b56, scanM, he, Bool.cond_false]
      exact ARun.halt
    · simp only [Bool.cond_true]
      refine ARun.jump ?_
      simp only [jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step,
        jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step_b58, scanM, he, Bool.cond_true]
      have hsucc : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
      rw [hsucc]
      exact ARun.jump (ih (i + 1) l6 l8 (by omega))

/-- **`ArraysSupport.mismatch(a, 0, b, 0, n)`** for `n ≤ 7`: the first index whose bytes differ, or -1. -/
theorem mismatch_calls {Q : Program} (hQ : SWProg Q) {h : Heap} (hs : h.started 5452 = true) {pa pb : Nat} {da db : Array I32}
    (ha : h.get? pa = some (.iarr .byte da)) (hb : h.get? pb = some (.iarr .byte db)) (n : Nat) (hn : n ≤ 7)
    (hna : n ≤ da.size) (hnb : n ≤ db.size) (hsa : da.size < 2 ^ 31) (hsb : db.size < 2 ^ 31) :
    Calls Q 5452 jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».id
      [.ref (.addr pa), .int 0#32, .ref (.addr pb), .int 0#32, .int (BitVec.ofNat 32 n)] h
      (.returned (some (.int (scanM da db 0 n))) h) := by
  rw [jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».calls_iff_of Q _ _ _ _ _ h (glue hQ.mismatch hQ.arraysSupport hs)]
  have h7 : BitVec.sle (BitVec.ofNat 32 n) 7#32 = true := by
    have : (7#32 : I32).toInt = 7 := by decide
    simp [BitVec.sle_eq_decide, toInt_ofNat_small (show n < 2 ^ 31 by omega), this]; omega
  simp only [AReaches, jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step,
    jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step_b0, h7, Bool.cond_true]
  exact ARun.jump (mismatch_loop Q ha hb n hn hna hnb hsa hsb n 0 _ _ (by omega))

theorem and1 (b : Bool) : (bif b then 1#32 else 0#32) &&& 1#32 = (bif b then (1#32 : I32) else 0#32) := by
  cases b <;> rfl

/-- **`startsWith(prefix)`** of two `LATIN1` strings, the prefix of at most 7 characters and no
    longer than the string: 1 if the string's first bytes are the prefix's, 0 if not. -/
theorem startsWith_runs {Q : Program} (hQ : SWProg Q) {h : Heap} (hr : StringReady h) (hs : h.started 5452 = true)
    {a va p vp : Nat} {dt dp : Array I32} (hft : StrFields h a va 0#32 dt) (hfp : StrFields h p vp 0#32 dp)
    (hn : dp.size ≤ 7) (hle : dp.size ≤ dt.size) :
    Runs Q (.invoke (.virtual java_lang_String.«startsWith_Ljava_lang_String_Z».id) [.ref (.addr a), .ref (.addr p)] h)
      (.returned (some (.int (bif sameFrom dt dp 0 dp.size then 1#32 else 0#32))) h) := by
  obtain ⟨fs, hobj, h0, _⟩ := hft.obj
  obtain ⟨fsp, hobjp, h0p, _⟩ := hfp.obj
  have hst := hft.small
  have hsp := hfp.small
  have lt : (fieldUnits 0#32 dt).length = dt.size := by rw [fieldUnits_length (Or.inl rfl)]; rfl
  have lp : (fieldUnits 0#32 dp).length = dp.size := by rw [fieldUnits_length (Or.inl rfl)]; rfl
  refine runs_virtual_of_select hobj hQ.startsWithSel hQ.startsWith rfl ((java_lang_String.«startsWith_Ljava_lang_String_Z».correct Q _ _ h _).2 ?_)
  simp only [AReaches, java_lang_String.«startsWith_Ljava_lang_String_Z».step, java_lang_String.«startsWith_Ljava_lang_String_Z».step_b0]
  refine ARun.callRet (rv := some (.int (bif sameFrom dt dp 0 dp.size then 1#32 else 0#32))) (h2 := h) ?_ rfl ?_
  · refine runs_virtual_of_select hobj hQ.startsWithISel hQ.startsWithI rfl ((java_lang_String.«startsWith_Ljava_lang_StringI_Z».correct Q _ _ _ h _).2 ?_)
    simp only [AReaches, java_lang_String.«startsWith_Ljava_lang_StringI_Z».step, java_lang_String.«startsWith_Ljava_lang_StringI_Z».step_b0, show BitVec.slt (0#32 : I32) 0#32 = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_String.«startsWith_Ljava_lang_StringI_Z».step, java_lang_String.«startsWith_Ljava_lang_StringI_Z».step_b2]
    have hlt := length_runs hQ.toStrProg hr hft
    have hlp := length_runs hQ.toStrProg hr hfp
    rw [lt] at hlt; rw [lp] at hlp
    refine ARun.callRet hlt rfl ?_
    refine ARun.callRet hlp rfl ?_
    have hsub : BitVec.sle 0#32 (BitVec.ofNat 32 dt.size - BitVec.ofNat 32 dp.size) = true := by
      have e : BitVec.ofNat 32 dt.size - BitVec.ofNat 32 dp.size = BitVec.ofNat 32 (dt.size - dp.size) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
      rw [e, show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, Specs.JDKBuffer.sle_ofNat' 0 _ (by omega) (by omega)]
      simp
    simp only [hsub, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_String.«startsWith_Ljava_lang_StringI_Z».step, java_lang_String.«startsWith_Ljava_lang_StringI_Z».step_b11, Heap.withField, Heap.withObj, hobj, h0, hobjp, h0p, RetTy.proj, Heap.withArrLen,
      hfp.arr]
    refine ARun.callRet (coder_runs hQ.toStrProg hr hft) rfl ?_
    refine ARun.callRet (coder_runs hQ.toStrProg hr hfp) rfl ?_
    simp only [decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_String.«startsWith_Ljava_lang_StringI_Z».step, java_lang_String.«startsWith_Ljava_lang_StringI_Z».step_b29, show decide ((0#32 : I32) = 1#32) = false by decide, Bool.not_false,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_String.«startsWith_Ljava_lang_StringI_Z».step, java_lang_String.«startsWith_Ljava_lang_StringI_Z».step_b36]
    refine ARun.callRet (mismatch_calls hQ hs hft.arr hfp.arr dp.size hn hle (Nat.le_refl _) hst hsp) rfl ?_
    rw [scanM_sle dt dp dp.size 0 (by omega)]
    cases hsame : sameFrom dt dp 0 dp.size
    · simp only [Bool.not_false, Bool.cond_true]
      refine ARun.jump ?_
      simp only [java_lang_String.«startsWith_Ljava_lang_StringI_Z».step, java_lang_String.«startsWith_Ljava_lang_StringI_Z».step_b45]
      refine ARun.jump ?_
      simp only [java_lang_String.«startsWith_Ljava_lang_StringI_Z».step, java_lang_String.«startsWith_Ljava_lang_StringI_Z».step_b46]
      exact ARun.halt
    · simp only [Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      simp only [java_lang_String.«startsWith_Ljava_lang_StringI_Z».step, java_lang_String.«startsWith_Ljava_lang_StringI_Z».step_b43]
      refine ARun.jump ?_
      simp only [java_lang_String.«startsWith_Ljava_lang_StringI_Z».step, java_lang_String.«startsWith_Ljava_lang_StringI_Z».step_b46]
      exact ARun.halt
  · rw [and1]; exact ARun.halt

end Specs.JDKStartsWith
