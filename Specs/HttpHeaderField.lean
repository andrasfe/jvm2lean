/-
  Specs/HttpHeaderField.lean — the checks of a header field's name and value (issue #16, stage 3b).

  NOT trusted.  `Http1HeaderParser.addHeaderFromString` takes a header line apart at its first
  `:` and checks the two halves with `jdk.internal.net.http.common.Utils.isValidName` (every
  character a `tchar` of RFC 9110, and at least one) and `isValidValue` (no character outside
  the visible ones, space and tab).  Both read a table of 256 booleans that `Utils`' static
  initialiser fills (`tchar`, static 30; `fieldvchar`, static 31): the statements take the
  tables as that initialiser leaves them (`TcharTable`, `VcharTable`).  From the lifted
  bytecode of GenHttp (`isValidName`, `isValidValue`, `String.isEmpty`) and the specifications
  of `String.length` and `String.charAt` (Specs/JDKString.lean).
-/
import Specs.HttpHeaderLine
import GenHttp.Facts.jdk_internal_net_http_common_Utils
import GenHttp.Facts.java_lang_String

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpHeaderField

/-! ### `String.isEmpty()` -/

/-- **`isEmpty()`** of a string with at least one byte: false. -/
theorem isEmpty_runs (env : Env) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hf : StrFields h a va coder data) (hne : 0 < data.size) :
    Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_lang_String.«isEmpty».id) [.ref (.addr a)] h)
      (.returned (some (.int 0#32)) h) := by
  obtain ⟨fs, hobj, h0, _⟩ := hf.obj
  refine runs_virtual_of_select hobj rfl (GenHttp.java_lang_String.«isEmpty».at_prog env) rfl
    ((GenHttp.java_lang_String.«isEmpty».correct _ _ h _).2 ?_)
  have hn : decide (BitVec.ofNat 32 data.size = 0#32) = false := by
    apply decide_eq_false; intro e
    have := ofNat32_inj (by have := hf.small; omega) (by omega) e; omega
  simp only [AReaches, GenHttp.java_lang_String.«isEmpty».step, GenHttp.java_lang_String.«isEmpty».step_b0,
    Heap.withField, Heap.withObj, hobj, h0, RetTy.proj, Heap.withArrLen, hf.arr, hn, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«isEmpty».step, GenHttp.java_lang_String.«isEmpty».step_b6]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«isEmpty».step, GenHttp.java_lang_String.«isEmpty».step_b7]
  exact ARun.halt

/-! ### `Utils.isValidName(token)` -/

open GenHttp.jdk_internal_net_http_common_Utils in
/-- The loop of `isValidName` (blocks `b2` to `b19`) over a name all of whose characters the
    table at `t` admits: from character `j` on, it checks the rest and returns true (the name
    is not empty). -/
theorem name_loop (env : Env) {h : Heap} {a va t : Nat} {data : Array I32} {us : Array Value} {T : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 0#32 data) (hne : 0 < data.size)
    (hsU : h.staticsOf? 12763 = some us) (hus : us[30]? = some (.ref (.addr t))) (ht : h.get? t = some (.iarr .bool T))
    (hT : T.size = 256) (hall : ∀ c ∈ fieldUnits 0#32 data, T.getD c 0#32 ≠ 0#32) :
    ∀ k j (l2 : Value), j + k = data.size →
      AReaches (GenHttp.Prog env) («isValidName».step (GenHttp.Prog env)) (.b2 (.addr a) (BitVec.ofNat 32 j) l2) h
        (.returned (some (.int 1#32)) h) := by
  have hs := hf.small
  have hlenU : (fieldUnits 0#32 data).length = data.size := by rw [fieldUnits_length (Or.inl rfl)]; rfl
  have hlen := length_runs (strProg_http env) hr hf
  rw [hlenU] at hlen
  intro k
  induction k with
  | zero =>
    intro j l2 hj
    simp only [Nat.add_zero] at hj
    subst hj
    simp only [AReaches, «isValidName».step, «isValidName».step_b2]
    refine ARun.callRet hlen rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' _ _ hs hs, Nat.le_refl, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b21]
    refine ARun.callRet (isEmpty_runs env hf hne) rfl ?_
    simp only [decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b24]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b27]
    exact ARun.halt
  | succ k ih =>
    intro j l2 hj
    have hjn : j < data.size := by omega
    obtain ⟨c, hc, hca⟩ := charAt_runs (strProg_http env) hr hf j (by omega)
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    have hTc := hall c hcm
    simp only [AReaches, «isValidName».step, «isValidName».step_b2]
    refine ARun.callRet hlen rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' data.size j hs (by omega), show decide (data.size ≤ j) = false by simp; omega,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b6]
    refine ARun.callRet hca rfl ?_
    have hslt : BitVec.slt 255#32 (BitVec.ofNat 32 c) = false := by
      rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp; omega
    simp only [hslt, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b13]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsU])) ?_
    have hin : inBounds (BitVec.ofNat 32 c) T.size = true := by
      simp only [inBounds, hT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp [BitVec.toNat_ofNat]; omega
    have hget : (T.getD (BitVec.ofNat 32 c).toNat 0#32 = 0#32) = False := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]; simpa using hTc
    simp only [Heap.withStatic, Heap.withStatics, hsU, hus, RetTy.proj, Heap.withIArr, ht, isByteKind, Bool.cond_true,
      hin, hget, decide_false, Bool.not_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b19, Specs.JDKBuffer.ofNat_add]
    exact ARun.jump (ih (j + 1) _ (by omega))

/-- The characters of a token (RFC 9110 `tchar`) as `Utils` lists them. -/
def tchars : List Nat :=
  utf16 "!#$%&'*+-.^_`|~0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"

/-- `Utils.tchar` (static 30) as `Utils`' static initialiser leaves it: a `boolean[256]` that is
    true at the characters of `tchars`. -/
def TcharTable (h : Heap) : Prop :=
  ∃ us t T, h.staticsOf? 12763 = some us ∧ us[30]? = some (.ref (.addr t)) ∧ h.get? t = some (.iarr .bool T) ∧
    T.size = 256 ∧ ∀ c ∈ tchars, T.getD c 0#32 ≠ 0#32

open GenHttp.jdk_internal_net_http_common_Utils in
/-- **`Utils.isValidName(name)`** of a `LATIN1` string whose characters are all `tchar`s, and
    at least one: true. -/
theorem isValidName_runs (env : Env) {h : Heap} {a va : Nat} {data : Array I32}
    (hr : StringReady h) (hT : TcharTable h) (hf : StrFields h a va 0#32 data) (hne : 0 < data.size)
    (hall : ∀ c ∈ fieldUnits 0#32 data, c ∈ tchars) :
    Calls (GenHttp.Prog env) 12763 «isValidName».id [.ref (.addr a)] h (.returned (some (.int 1#32)) h) := by
  obtain ⟨us, t, T, hsU, hus, ht, hT256, hTc⟩ := hT
  rw [«isValidName».calls_iff env _ h (by simp [Heap.started, hsU])]
  simp only [AReaches, «isValidName».step, «isValidName».step_b0]
  exact ARun.jump (name_loop env hr hf hne hsU hus ht hT256 (fun c hc => hTc c (hall c hc)) data.size 0 .top (by omega))

/-! ### `Utils.isValidValue(token)` -/

/-- `Utils.fieldvchar` (static 31) as `Utils`' static initialiser leaves it: a `boolean[256]` that
    is true from 0x21 to 0xFF but at 0x7F. -/
def VcharTable (h : Heap) : Prop :=
  ∃ us t T, h.staticsOf? 12763 = some us ∧ us[31]? = some (.ref (.addr t)) ∧ h.get? t = some (.iarr .bool T) ∧
    T.size = 256 ∧ ∀ c, 33 ≤ c → c < 256 → c ≠ 127 → T.getD c 0#32 ≠ 0#32

/-- A character a field value may have: a space, a tab, or a visible one (0x21 to 0xFF but DEL). -/
def vchar (c : Nat) : Prop := c = 32 ∨ c = 9 ∨ (33 ≤ c ∧ c ≠ 127)

open GenHttp.jdk_internal_net_http_common_Utils in
theorem value_loop (env : Env) {h : Heap} {a va t : Nat} {data : Array I32} {us : Array Value} {T : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 0#32 data)
    (hsU : h.staticsOf? 12763 = some us) (hus : us[31]? = some (.ref (.addr t))) (ht : h.get? t = some (.iarr .bool T))
    (hT : T.size = 256) (hTc : ∀ c, 33 ≤ c → c < 256 → c ≠ 127 → T.getD c 0#32 ≠ 0#32)
    (hall : ∀ c ∈ fieldUnits 0#32 data, vchar c) :
    ∀ k j (l2 : Value), j + k = data.size →
      AReaches (GenHttp.Prog env) («isValidValue».step (GenHttp.Prog env)) (.b2 (.addr a) (BitVec.ofNat 32 j) l2) h
        (.returned (some (.int 1#32)) h) := by
  have hs := hf.small
  have hlenU : (fieldUnits 0#32 data).length = data.size := by rw [fieldUnits_length (Or.inl rfl)]; rfl
  have hlen := length_runs (strProg_http env) hr hf
  rw [hlenU] at hlen
  intro k
  induction k with
  | zero =>
    intro j l2 hj
    simp only [Nat.add_zero] at hj
    subst hj
    simp only [AReaches, «isValidValue».step, «isValidValue».step_b2]
    refine ARun.callRet hlen rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' _ _ hs hs, Nat.le_refl, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b30, show (1#32 &&& 1#32 : I32) = 1#32 by decide]
    exact ARun.halt
  | succ k ih =>
    intro j l2 hj
    have hjn : j < data.size := by omega
    obtain ⟨c, hc, hca⟩ := charAt_runs (strProg_http env) hr hf j (by omega)
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    have hv := hall c hcm
    simp only [AReaches, «isValidValue».step, «isValidValue».step_b2]
    refine ARun.callRet hlen rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' data.size j hs (by omega), show decide (data.size ≤ j) = false by simp; omega,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b6]
    refine ARun.callRet hca rfl ?_
    simp only [show (255#32 : I32) = BitVec.ofNat 32 255 from rfl, Specs.JDKBuffer.sle_ofNat' c 255 (by omega) (by omega),
      show decide (c ≤ 255) = true by simp; omega, Bool.cond_true]
    refine ARun.jump ?_
    have hnext : ARun (GenHttp.Prog env) («isValidValue».step (GenHttp.Prog env))
        («isValidValue».step (GenHttp.Prog env) (.b2 (.addr a) (BitVec.ofNat 32 j + 1#32) (.int (BitVec.ofNat 32 c))) h)
        (.returned (some (.int 1#32)) h) := by
      rw [Specs.JDKBuffer.ofNat_add]; exact ih (j + 1) _ (by omega)
    simp only [«isValidValue».step, «isValidValue».step_b15]
    by_cases h32 : c = 32
    · subst h32
      simp only [show decide (BitVec.ofNat 32 32 = 32#32) = true by decide, Bool.cond_true]
      refine ARun.jump ?_
      simp only [«isValidValue».step, «isValidValue».step_b28]
      exact ARun.jump hnext
    · have e32 := ofNat_ne_of_lt hc256 (by decide : 32 < 256) h32
      simp only [show (32#32 : I32) = BitVec.ofNat 32 32 from rfl, e32, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«isValidValue».step, «isValidValue».step_b18]
      by_cases h9 : c = 9
      · subst h9
        simp only [show decide (BitVec.ofNat 32 9 = 9#32) = true by decide, Bool.not_true, Bool.cond_false]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b21]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b28]
        exact ARun.jump hnext
      · have e9 := ofNat_ne_of_lt hc256 (by decide : 9 < 256) h9
        have hvis : 33 ≤ c ∧ c ≠ 127 := by
          rcases hv with e | e | e
          · exact absurd e h32
          · exact absurd e h9
          · exact e
        simp only [show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, e9, Bool.not_false, Bool.cond_true]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b22]
        refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsU])) ?_
        have hin : inBounds (BitVec.ofNat 32 c) T.size = true := by
          simp only [inBounds, hT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp [BitVec.toNat_ofNat]; omega
        have hget : (T.getD (BitVec.ofNat 32 c).toNat 0#32 = 0#32) = False := by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]
          simpa using hTc c hvis.1 hc256 hvis.2
        simp only [Heap.withStatic, Heap.withStatics, hsU, hus, RetTy.proj, Heap.withIArr, ht, isByteKind, Bool.cond_true,
          hin, hget, decide_false, Bool.not_false]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b28]
        exact ARun.jump hnext

open GenHttp.jdk_internal_net_http_common_Utils in
/-- **`Utils.isValidValue(value)`** of a `LATIN1` string whose characters are all spaces, tabs
    or visible (0x21 to 0xFF but DEL): true. -/
theorem isValidValue_runs (env : Env) {h : Heap} {a va : Nat} {data : Array I32}
    (hr : StringReady h) (hT : VcharTable h) (hf : StrFields h a va 0#32 data) (hall : ∀ c ∈ fieldUnits 0#32 data, vchar c) :
    Calls (GenHttp.Prog env) 12763 «isValidValue».id [.ref (.addr a)] h (.returned (some (.int 1#32)) h) := by
  obtain ⟨us, t, T, hsU, hus, ht, hT256, hTc⟩ := hT
  rw [«isValidValue».calls_iff env _ h (by simp [Heap.started, hsU])]
  simp only [AReaches, «isValidValue».step, «isValidValue».step_b0]
  exact ARun.jump (value_loop env hr hf hsU hus ht hT256 hTc hall data.size 0 .top (by omega))

end Specs.HttpHeaderField
