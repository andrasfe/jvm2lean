/-
  Specs for `org.apache.commons.lang3.StringUtils.startsWith(CharSequence, CharSequence)` — the
  second subject (issue #6: scripts/lang3.lock, the package GenLang3).  The method calls
  `Strings.CS.startsWith`, which calls `CharSequence.length()` twice and
  `CharSequenceUtils.regionMatches`, which for two strings calls `String.regionMatches`, which
  compares the bytes with `ArraysSupport.mismatch`.  Each is lifted; the loop of `mismatch` is
  proved by induction with its invariant (`mismatch_loop`), and `regionMatches_runs` is the
  lemma of issue #10 for `String.regionMatches`.  The ids of the JDK's classes and methods are
  those of Gen (GenLang3/ids.tsv was seeded from Gen/ids.tsv), so the heap predicates of
  `Specs/JDKString.lean` (`StrFields`, `StringReady`) apply here as they are; the lemmas about
  runs are restated for this program (`coder_runs`, `length_runs`: the same proofs).
  Evidence ids refer to `Specs/CommonsLang/registry.json`.
-/
import Specs.JDKString
import GenLang3.Facts.java_lang_String
import GenLang3.Facts.jdk_internal_util_ArraysSupport
import GenLang3.Facts.org_apache_commons_lang3_CharSequenceUtils
import GenLang3.Facts.org_apache_commons_lang3_Strings
import GenLang3.Facts.org_apache_commons_lang3_StringUtils

open JVM GenLang3 SpecLib Specs.JDKString

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.CommonsLang

/-! ### Calls through an interface -/

/-- A call through an interface runs as the virtual call does, on an object of a class that
    implements the interface. -/
theorem runs_interface_of_virtual {Q : Program} {i g a c : Nat} {fs : Array Value} {rest : List Value}
    {h : Heap} {o : Outcome} (hobj : h.get? a = some (.obj c fs)) (hsub : Q.isSub c i = true)
    (hv : Runs Q (.invoke (.virtual g) (.ref (.addr a) :: rest) h) o) :
    Runs Q (.invoke (.interface i g) (.ref (.addr a) :: rest) h) o := by
  obtain ⟨n, hrun⟩ := hv
  cases n with
  | zero => simp [run] at hrun
  | succ n =>
    refine ⟨n + 1, ?_⟩
    rw [run_invoke_succ] at hrun ⊢
    simpa only [invokeStep, resolve, Heap.dispatchClass, hobj, hsub, Bool.cond_true] using hrun

/-! ### `String.coder()` and `String.length()` in this program (the proofs of `Specs/JDKString.lean`) -/

theorem coder_runs (env : Env) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va coder data) :
    Runs (Prog env) (.invoke (.virtual java_lang_String.«coder».id) [.ref (.addr a)] h) (.returned (some (.int coder)) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  obtain ⟨vs, hvs, hcs⟩ := hr.string
  refine runs_virtual_of_select hobj rfl (java_lang_String.«coder».at_prog env) rfl ((java_lang_String.«coder».correct (Prog env) _ h _).2 ?_)
  simp only [AReaches, java_lang_String.«coder».step, java_lang_String.«coder».step_b0]
  refine ARun.initOk (JVM.init_started (P := Prog env) (c := 1) rfl hr.started1) ?_
  simp only [Heap.withStatic, Heap.withStatics, hvs, hcs, RetTy.proj]
  have hne : decide ((1#32 : I32) = 0#32) = false := by decide
  simp only [hne, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_String.«coder».step, java_lang_String.«coder».step_b2, Heap.withField, Heap.withObj, hobj, h1, RetTy.proj]
  refine ARun.jump ?_
  simp only [java_lang_String.«coder».step, java_lang_String.«coder».step_b6]
  rcases hf.coder01 with rfl | rfl <;> exact ARun.halt

theorem length_runs (env : Env) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va coder data) :
    Runs (Prog env) (.invoke (.virtual java_lang_String.«length».id) [.ref (.addr a)] h)
      (.returned (some (.int (BitVec.ofNat 32 (fieldUnits coder data).length))) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  refine runs_virtual_of_select hobj rfl (java_lang_String.«length».at_prog env) rfl ((java_lang_String.«length».correct (Prog env) _ h _).2 ?_)
  simp only [AReaches, java_lang_String.«length».step, java_lang_String.«length».step_b0, Heap.withField, Heap.withObj,
    hobj, h0, RetTy.proj, Heap.withArrLen, hf.arr]
  refine ARun.callRet (coder_runs env hr hf) rfl ?_
  rw [fieldUnits_length hf.coder01]
  have hs := hf.small
  rcases hf.coder01 with rfl | rfl
  · have : BitVec.sshiftRight (BitVec.ofNat 32 data.size) (BitVec.toNat ((0#32 : I32) &&& 31#32)) = BitVec.ofNat 32 data.size := by
      simp
    simp only [this, decide_true, Bool.cond_true]
    exact ARun.halt
  · have : BitVec.sshiftRight (BitVec.ofNat 32 data.size) (BitVec.toNat ((1#32 : I32) &&& 31#32)) = BitVec.ofNat 32 (data.size / 2) := by
      have hm : (BitVec.ofNat 32 data.size).msb = false := by
        rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega
      rw [BitVec.sshiftRight_eq_of_msb_false hm]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      omega
    have hd : decide ((1#32 : I32) = 0#32) = false := by decide
    simp only [this, hd, Bool.cond_false]
    exact ARun.halt

/-- `CharSequence.length()` on a string: `String.length()`. -/
theorem length_iface (env : Env) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va coder data) :
    Runs (Prog env) (.invoke (.interface 2182 8360) [.ref (.addr a)] h)
      (.returned (some (.int (BitVec.ofNat 32 (fieldUnits coder data).length))) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  obtain ⟨n, hrun⟩ := length_runs env hr hf
  cases n with
  | zero => simp [run] at hrun
  | succ n =>
    refine ⟨n + 1, ?_⟩
    rw [run_invoke_succ] at hrun ⊢
    have hsel : (Prog env).select 1 8360 = (Prog env).select 1 java_lang_String.«length».id := rfl
    have hsub : (Prog env).isSub 1 2182 = true := rfl
    simpa only [invokeStep, resolve, Heap.dispatchClass, hobj, hsub, Bool.cond_true, selectFor, hsel] using hrun


/-! ### What the methods on the path need initialised -/

/-- The string classes (`StringReady`), `StringUtils`, `CharSequenceUtils` and `ArraysSupport`
    are initialised, and `Strings.CS` is the case-sensitive instance (`ignoreCase` false). -/
structure LangReady (h : Heap) : Prop where
  str : StringReady h
  utils : h.started 5526 = true
  csu : h.started 11268 = true
  arrays : h.started 5452 = true
  strings : ∃ (vs : Array Value) (cs : Nat) (fs : Array Value), h.staticsOf? 11279 = some vs ∧
    vs[1]? = some (.ref (.addr cs)) ∧ h.get? cs = some (.obj 11284 fs) ∧ fs[0]? = some (.int 0#32)

theorem LangReady.started11279 {h : Heap} (hr : LangReady h) : h.started 11279 = true := by
  obtain ⟨vs, _, _, hvs, _⟩ := hr.strings
  simp [Heap.started, hvs]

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

theorem mismatch_loop (env : Env) {h : Heap} {pa pb : Nat} {da db : Array I32}
    (ha : h.get? pa = some (.iarr .byte da)) (hb : h.get? pb = some (.iarr .byte db)) (n : Nat) (hn : n ≤ 7)
    (hna : n ≤ da.size) (hnb : n ≤ db.size) (hsa : da.size < 2 ^ 31) (hsb : db.size < 2 ^ 31) :
    ∀ (k i : Nat) (l6 l8 : Value), i + k = n →
      AReaches (Prog env) (jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step (Prog env))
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
theorem mismatch_calls (env : Env) {h : Heap} (hr : LangReady h) {pa pb : Nat} {da db : Array I32}
    (ha : h.get? pa = some (.iarr .byte da)) (hb : h.get? pb = some (.iarr .byte db)) (n : Nat) (hn : n ≤ 7)
    (hna : n ≤ da.size) (hnb : n ≤ db.size) (hsa : da.size < 2 ^ 31) (hsb : db.size < 2 ^ 31) :
    Calls (Prog env) 5452 jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».id
      [.ref (.addr pa), .int 0#32, .ref (.addr pb), .int 0#32, .int (BitVec.ofNat 32 n)] h
      (.returned (some (.int (scanM da db 0 n))) h) := by
  rw [jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».calls_iff env _ _ _ _ _ h hr.arrays]
  have h7 : BitVec.sle (BitVec.ofNat 32 n) 7#32 = true := by
    have : (7#32 : I32).toInt = 7 := by decide
    simp [BitVec.sle_eq_decide, toInt_ofNat_small (show n < 2 ^ 31 by omega), this]; omega
  simp only [AReaches, jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step,
    jdk_internal_util_ArraysSupport.«mismatch_ABIABII_I».step_b0, h7, Bool.cond_true]
  exact ARun.jump (mismatch_loop env ha hb n hn hna hnb hsa hsb n 0 _ _ (by omega))

/-! ### `String.regionMatches` -/

theorem sext64 (m : Nat) (hm : m < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 m) = BitVec.ofNat 64 m := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), toInt_ofNat_small hm]
  rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega

theorem lcmp_nonpos (d : Nat) (hd : d < 2 ^ 31) : BitVec.slt 0#32 (lcmpVal 0#64 (BitVec.ofNat 64 d)) = false := by
  unfold lcmpVal
  by_cases h0 : d = 0
  · subst h0; decide
  · have h64 : (BitVec.ofNat 64 d).toInt = d := by
      rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
    have : (0#64 : I64).slt (BitVec.ofNat 64 d) = true := by
      have h0i : (0#64 : I64).toInt = 0 := by decide
      simp only [BitVec.slt_eq_decide, h64, h0i]; simp; omega
    simp [this]

theorem sub64 (m n : Nat) (hnm : n ≤ m) (hm : m < 2 ^ 31) :
    BitVec.ofNat 64 m - BitVec.ofNat 64 n = BitVec.ofNat 64 (m - n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- **`regionMatches(0, other, 0, n)`** of two `LATIN1` strings, `n` the length of `other`, at
    most 7 and at most the length of this string: 1 if the first `n` bytes are the same, else 0. -/
theorem regionMatches_runs (env : Env) {h : Heap} (hr : LangReady h) {s vs p vp : Nat} {ds dp : Array I32}
    (hs : StrFields h s vs 0#32 ds) (hp : StrFields h p vp 0#32 dp) (h7 : dp.size ≤ 7) (hle : dp.size ≤ ds.size) :
    Runs (Prog env) (.invoke (.virtual 9650) [.ref (.addr s), .int 0#32, .ref (.addr p), .int 0#32, .int (BitVec.ofNat 32 dp.size)] h)
      (.returned (some (.int (bif sameFrom ds dp 0 dp.size then 1#32 else 0#32))) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hs.obj
  obtain ⟨fp, hpobj, hp0, hp1⟩ := hp.obj
  have hss := hs.small
  have hps := hp.small
  have lens : (fieldUnits 0#32 ds).length = ds.size := by rw [fieldUnits_length hs.coder01]; simp
  have lenp : (fieldUnits 0#32 dp).length = dp.size := by rw [fieldUnits_length hp.coder01]; simp
  refine runs_virtual_of_select hobj rfl (java_lang_String.«regionMatches_ILjava_lang_StringII_Z».at_prog env) rfl
    ((java_lang_String.«regionMatches_ILjava_lang_StringII_Z».correct (Prog env) _ _ _ _ _ _ _).2 ?_)
  have hz : BitVec.slt (0#32 : I32) 0#32 = false := by decide
  simp only [AReaches, java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
    java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b0, hz, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
    java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b2, hz, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
    java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b4]
  have hl1 := length_runs env hr.str hs
  rw [lens] at hl1
  refine ARun.callRet hl1 rfl ?_
  have hz64 : BitVec.signExtend 64 (0#32 : I32) = 0#64 := by decide
  rw [hz64, sext64 _ (by omega), sext64 _ (by omega), sub64 _ _ hle (by omega), lcmp_nonpos _ (by omega)]
  simp only [Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
    java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b14]
  have hl2 := length_runs env hr.str hp
  rw [lenp] at hl2
  refine ARun.callRet hl2 rfl ?_
  have hle0 : BitVec.sle (lcmpVal (BitVec.signExtend 64 (0#32 : I32))
      (BitVec.signExtend 64 (BitVec.ofNat 32 dp.size) - BitVec.signExtend 64 (BitVec.ofNat 32 dp.size))) 0#32 = true := by
    rw [BitVec.sub_self]; simp [lcmpVal]
  simp only [hle0, Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
    java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b26]
  by_cases hn0 : dp.size = 0
  · have hsl : BitVec.slt 0#32 (BitVec.ofNat 32 dp.size) = false := by rw [hn0]; decide
    simp only [hsl, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
      java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b28]
    have : sameFrom ds dp 0 dp.size = true := by simp [sameFrom, hn0]
    rw [this]
    exact ARun.halt
  · have hsl : BitVec.slt 0#32 (BitVec.ofNat 32 dp.size) = true := by
      have hz32 : (0#32 : I32).toInt = 0 := by decide
      simp [BitVec.slt_eq_decide, toInt_ofNat_small (show dp.size < 2 ^ 31 by omega), hz32]; omega
    simp only [hsl, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
      java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b30, Heap.withField, Heap.withObj, hobj, hpobj,
      h0, hp0, RetTy.proj]
    refine ARun.callRet (coder_runs env hr.str hs) rfl ?_
    refine ARun.callRet (coder_runs env hr.str hp) rfl ?_
    simp only [decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    have h01 : decide ((0#32 : I32) = 1#32) = false := by decide
    simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
      java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b43, h01, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
      java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b58]
    refine ARun.callRet (mismatch_calls env hr hs.arr hp.arr dp.size h7 hle (Nat.le_refl _) hss hps) rfl ?_
    rw [scanM_sle ds dp dp.size 0 (by omega)]
    cases hsame : sameFrom ds dp 0 dp.size
    · simp only [Bool.not_false, Bool.cond_true]
      refine ARun.jump ?_
      simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
        java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b67]
      refine ARun.jump ?_
      simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
        java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b68, Bool.cond_false]
      exact ARun.halt
    · simp only [Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
        java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b65]
      refine ARun.jump ?_
      simp only [java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step,
        java_lang_String.«regionMatches_ILjava_lang_StringII_Z».step_b68, Bool.cond_true]
      exact ARun.halt


/-! ### The bytes and the characters -/

theorem byte_inj {x y : I32} (hx : BitVec.signExtend 32 (BitVec.setWidth 8 x) = x)
    (hy : BitVec.signExtend 32 (BitVec.setWidth 8 y) = y) (h : x.toNat % 256 = y.toNat % 256) : x = y := by
  have : BitVec.setWidth 8 x = BitVec.setWidth 8 y := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; exact h
  rw [← hx, ← hy, this]

/-- The same first bytes are the same first characters: the prefix test on the characters. -/
theorem sameFrom_eq_isPrefixOf {ds dp : Array I32} (hbs : ByteVals ds) (hbp : ByteVals dp) (hle : dp.size ≤ ds.size) :
    sameFrom ds dp 0 dp.size = (fieldUnits 0#32 dp).isPrefixOf (fieldUnits 0#32 ds) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.isPrefixOf_iff_prefix, List.prefix_iff_getElem]
  simp only [sameFrom, List.all_eq_true, List.mem_range, decide_eq_true_eq, Nat.zero_add, fieldUnits, decide_true,
    Bool.cond_true, List.length_map, Array.length_toList, List.getElem_map, Array.getElem_toList]
  constructor
  · intro hall
    refine ⟨hle, fun j hj => ?_⟩
    have := hall j hj
    simp only [Array.getD, show j < ds.size by omega, hj, dite_true] at this
    exact (congrArg (fun x : I32 => x.toNat % 256) this).symm
  · intro ⟨_, hall⟩ j hj
    have := hall j hj
    simp only [Array.getD, show j < ds.size by omega, hj, dite_true]
    exact (byte_inj (hbp _ (Array.getElem_mem_toList _)) (hbs _ (Array.getElem_mem_toList _)) this).symm

theorem and1 (b : Bool) : (bif b then 1#32 else 0#32) &&& 1#32 = (bif b then (1#32 : I32) else 0#32) := by
  cases b <;> decide

/-! ### The path of `StringUtils.startsWith` -/

/-- `String.regionMatches(false, 0, other, 0, n)`: the case-sensitive one. -/
theorem regionMatchesZ_runs (env : Env) {h : Heap} (hr : LangReady h) {s vs p vp : Nat} {ds dp : Array I32}
    (hs : StrFields h s vs 0#32 ds) (hp : StrFields h p vp 0#32 dp) (h7 : dp.size ≤ 7) (hle : dp.size ≤ ds.size) :
    Runs (Prog env) (.invoke (.virtual 9651)
        [.ref (.addr s), .int 0#32, .int 0#32, .ref (.addr p), .int 0#32, .int (BitVec.ofNat 32 dp.size)] h)
      (.returned (some (.int (bif sameFrom ds dp 0 dp.size then 1#32 else 0#32))) h) := by
  obtain ⟨fs, hobj, _, _⟩ := hs.obj
  refine runs_virtual_of_select hobj rfl (java_lang_String.«regionMatches_ZILjava_lang_StringII_Z».at_prog env) rfl
    ((java_lang_String.«regionMatches_ZILjava_lang_StringII_Z».correct (Prog env) _ _ _ _ _ _ _ _).2 ?_)
  simp only [AReaches, java_lang_String.«regionMatches_ZILjava_lang_StringII_Z».step,
    java_lang_String.«regionMatches_ZILjava_lang_StringII_Z».step_b0, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_String.«regionMatches_ZILjava_lang_StringII_Z».step,
    java_lang_String.«regionMatches_ZILjava_lang_StringII_Z».step_b2]
  refine ARun.callRet (regionMatches_runs env hr hs hp h7 hle) rfl ?_
  rw [and1]
  exact ARun.halt

/-- `CharSequenceUtils.regionMatches(s, false, 0, p, 0, n)` of two strings: `String.regionMatches`. -/
theorem csu_regionMatches (env : Env) {h : Heap} (hr : LangReady h) {s vs p vp : Nat} {ds dp : Array I32}
    (hs : StrFields h s vs 0#32 ds) (hp : StrFields h p vp 0#32 dp) (h7 : dp.size ≤ 7) (hle : dp.size ≤ ds.size) :
    Calls (Prog env) 11268 org_apache_commons_lang3_CharSequenceUtils.«regionMatches».id
        [.ref (.addr s), .int 0#32, .int 0#32, .ref (.addr p), .int 0#32, .int (BitVec.ofNat 32 dp.size)] h
      (.returned (some (.int (bif sameFrom ds dp 0 dp.size then 1#32 else 0#32))) h) := by
  obtain ⟨fs, hobj, _, _⟩ := hs.obj
  obtain ⟨fp, hpobj, _, _⟩ := hp.obj
  rw [org_apache_commons_lang3_CharSequenceUtils.«regionMatches».calls_iff env _ _ _ _ _ _ h hr.csu]
  have hsub : (Prog env).subTy (.cls 1) (.cls 1) = true := rfl
  have hn : decide ((bif true then (1#32 : I32) else 0#32) = 0#32) = false := by decide
  simp only [AReaches, org_apache_commons_lang3_CharSequenceUtils.«regionMatches».step,
    org_apache_commons_lang3_CharSequenceUtils.«regionMatches».step_b0, Heap.withAssignable, Heap.tyOf?, hobj, hsub, hn,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [org_apache_commons_lang3_CharSequenceUtils.«regionMatches».step,
    org_apache_commons_lang3_CharSequenceUtils.«regionMatches».step_b3, Heap.withAssignable, Heap.tyOf?, hpobj, hsub, hn,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [org_apache_commons_lang3_CharSequenceUtils.«regionMatches».step,
    org_apache_commons_lang3_CharSequenceUtils.«regionMatches».step_b6, Heap.withAssignable, Heap.tyOf?, hobj, hpobj, hsub,
    Bool.cond_true]
  refine ARun.callRet (regionMatchesZ_runs env hr hs hp h7 hle) rfl ?_
  rw [and1]
  exact ARun.halt

/-- What `startsWith` answers: whether the characters of `p` begin those of `s`. -/
def startsAns (ds dp : Array I32) : I32 := bif (fieldUnits 0#32 dp).isPrefixOf (fieldUnits 0#32 ds) then 1#32 else 0#32

/-- `Strings.CS.startsWith(s, p)` of two `LATIN1` strings, `p` of at most 7 characters. -/
theorem strings_startsWith (env : Env) {h : Heap} (hr : LangReady h) {cs : Nat} {fc : Array Value}
    (hcs : h.get? cs = some (.obj 11284 fc)) (hc0 : fc[0]? = some (.int 0#32))
    {s vs p vp : Nat} {ds dp : Array I32}
    (hs : StrFields h s vs 0#32 ds) (hp : StrFields h p vp 0#32 dp) (hbs : ByteVals ds) (hbp : ByteVals dp)
    (h7 : dp.size ≤ 7) :
    Runs (Prog env) (.invoke (.virtual 63796) [.ref (.addr cs), .ref (.addr s), .ref (.addr p)] h)
      (.returned (some (.int (startsAns ds dp))) h) := by
  have hss := hs.small
  have lens : (fieldUnits 0#32 ds).length = ds.size := by rw [fieldUnits_length hs.coder01]; simp
  have lenp : (fieldUnits 0#32 dp).length = dp.size := by rw [fieldUnits_length hp.coder01]; simp
  refine runs_virtual_of_select hcs rfl (org_apache_commons_lang3_Strings.«startsWith».at_prog env) rfl
    ((org_apache_commons_lang3_Strings.«startsWith».correct (Prog env) _ _ _ _ _).2 ?_)
  have hns : decide ((Ref.addr s) = Ref.null) = false := by simp
  have hnp : decide ((Ref.addr p) = Ref.null) = false := by simp
  simp only [AReaches, org_apache_commons_lang3_Strings.«startsWith».step,
    org_apache_commons_lang3_Strings.«startsWith».step_b0, hns, Bool.cond_false]
  refine ARun.jump ?_
  simp only [org_apache_commons_lang3_Strings.«startsWith».step, org_apache_commons_lang3_Strings.«startsWith».step_b2,
    hnp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [org_apache_commons_lang3_Strings.«startsWith».step, org_apache_commons_lang3_Strings.«startsWith».step_b11]
  have hl1 := length_iface env hr.str hp
  rw [lenp] at hl1
  refine ARun.callRet hl1 rfl ?_
  have hl2 := length_iface env hr.str hs
  rw [lens] at hl2
  refine ARun.callRet hl2 rfl ?_
  by_cases hle : dp.size ≤ ds.size
  · have hsle : BitVec.sle (BitVec.ofNat 32 dp.size) (BitVec.ofNat 32 ds.size) = true := by
      simp [BitVec.sle_eq_decide, toInt_ofNat_small (show dp.size < 2 ^ 31 by omega), toInt_ofNat_small hss]; omega
    simp only [hsle, Bool.cond_true]
    refine ARun.jump ?_
    simp only [org_apache_commons_lang3_Strings.«startsWith».step, org_apache_commons_lang3_Strings.«startsWith».step_b20,
      Heap.withField, Heap.withObj, hcs, hc0, RetTy.proj]
    refine ARun.callRet (csu_regionMatches env hr hs hp h7 hle) rfl ?_
    rw [and1, sameFrom_eq_isPrefixOf hbs hbp hle]
    exact ARun.halt
  · have hsle : BitVec.sle (BitVec.ofNat 32 dp.size) (BitVec.ofNat 32 ds.size) = false := by
      simp [BitVec.sle_eq_decide, toInt_ofNat_small (show dp.size < 2 ^ 31 by omega), toInt_ofNat_small hss]; omega
    simp only [hsle, Bool.cond_false]
    refine ARun.jump ?_
    simp only [org_apache_commons_lang3_Strings.«startsWith».step, org_apache_commons_lang3_Strings.«startsWith».step_b18]
    have hpre : (fieldUnits 0#32 dp).isPrefixOf (fieldUnits 0#32 ds) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have := (List.isPrefixOf_iff_prefix.mp ht).length_le
      omega
    simp only [startsAns, hpre, Bool.cond_false]
    have : (0#32 : I32) &&& 1#32 = 0#32 := by decide
    rw [this]
    exact ARun.halt

/-- Evidence `StringUtils.javadoc.startsWith`: **`StringUtils.startsWith(str, prefix)`** of two
    `LATIN1` strings, the prefix of at most 7 characters, returns whether the characters of
    `prefix` begin those of `str`, and changes nothing — in every environment, in a heap in which
    the classes on its path are initialised (`LangReady`). -/
theorem startsWith_correct (env : Env) {h : Heap} (hr : LangReady h)
    {s vs p vp : Nat} {ds dp : Array I32}
    (hs : StrFields h s vs 0#32 ds) (hp : StrFields h p vp 0#32 dp) (hbs : ByteVals ds) (hbp : ByteVals dp)
    (h7 : dp.size ≤ 7) :
    Calls (Prog env) 5526 org_apache_commons_lang3_StringUtils.«startsWith».id [.ref (.addr s), .ref (.addr p)] h
      (.returned (some (.int (bif (fieldUnits 0#32 dp).isPrefixOf (fieldUnits 0#32 ds) then 1#32 else 0#32))) h) := by
  obtain ⟨vs', cs, fc, hvs, hv1, hcs, hc0⟩ := hr.strings
  rw [org_apache_commons_lang3_StringUtils.«startsWith».calls_iff env _ _ h hr.utils]
  simp only [AReaches, org_apache_commons_lang3_StringUtils.«startsWith».step,
    org_apache_commons_lang3_StringUtils.«startsWith».step_b0]
  refine ARun.initOk (JVM.init_started (P := Prog env) (c := 11279) rfl hr.started11279) ?_
  simp only [Heap.withStatic, Heap.withStatics, hvs, hv1, RetTy.proj]
  refine ARun.callRet (strings_startsWith env hr hcs hc0 hs hp hbs hbp h7) rfl ?_
  simp only [startsAns]
  rw [and1]
  exact ARun.halt

end Specs.CommonsLang
