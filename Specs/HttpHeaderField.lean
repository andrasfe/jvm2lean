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
import GenHttp.Facts.java_lang_StringLatin1
import GenHttp.Facts.java_lang_CharacterDataLatin1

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

/-! ### `String.trim()` of a `LATIN1` string -/

theorem and255 (x : I32) : x &&& 255#32 = BitVec.ofNat 32 (x.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (255#32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

theorem slt32 (u : Nat) (hu : u < 256) : BitVec.slt 32#32 (BitVec.ofNat 32 u) = decide (32 < u) := by
  rw [BitVec.slt_eq_decide, toInt_ofNat_small (show u < 2 ^ 31 by omega), show (32#32 : I32).toInt = 32 from rfl]
  simp only [decide_eq_decide]; omega

theorem sub_one (m : Nat) (hm : 1 ≤ m) (hm2 : m < 2 ^ 31) : BitVec.ofNat 32 m + -1#32 = BitVec.ofNat 32 (m - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (-1#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl]
  omega

theorem sub_ofNat (e l : Nat) (h : l ≤ e) (he : e < 2 ^ 31) :
    BitVec.ofNat 32 e - BitVec.ofNat 32 l = BitVec.ofNat 32 (e - l) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem inBounds_ofNat (i n : Nat) (hi : i < n) (hn : n < 2 ^ 31) : inBounds (BitVec.ofNat 32 i) n = true := by
  simp only [inBounds, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  rw [BitVec.slt_eq_decide, toInt_ofNat_small (show i < 2 ^ 31 by omega)]
  simp [BitVec.toNat_ofNat]; omega

theorem byte_at (data : Array I32) (i : Nat) (hi : i < 2 ^ 32) :
    data.getD (BitVec.ofNat 32 i).toNat 0#32 &&& 255#32 = BitVec.ofNat 32 (ubyte data i) := by
  rw [and255, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]; rfl

open GenHttp.java_lang_StringLatin1 in
/-- The first loop of `StringLatin1.trim` (blocks `b5` to `b15`): from `st` on it skips the
    characters up to `' '` before `L`, and stops at `L` (the end, or a character after `' '`). -/
theorem trim_loop1 (env : Env) {h : Heap} {va : Nat} {data : Array I32} {L : Nat} {o : Outcome}
    (harr : h.get? va = some (.iarr .byte data)) (hs : data.size < 2 ^ 31) (hL : L ≤ data.size)
    (hws : ∀ i < L, ubyte data i ≤ 32) (hstop : L < data.size → 32 < ubyte data L)
    (hk : AReaches (GenHttp.Prog env) («trim».step (GenHttp.Prog env))
      (.b17 (.addr va) (BitVec.ofNat 32 data.size) (BitVec.ofNat 32 L)) h o) :
    ∀ k st, st + k = L →
      AReaches (GenHttp.Prog env) («trim».step (GenHttp.Prog env))
        (.b5 (.addr va) (BitVec.ofNat 32 data.size) (BitVec.ofNat 32 st)) h o := by
  intro k
  induction k with
  | zero =>
    intro st hst
    simp only [Nat.add_zero] at hst
    rw [hst]
    simp only [AReaches, «trim».step, «trim».step_b5, Specs.JDKBuffer.sle_ofNat' data.size L hs (by omega)]
    by_cases hLn : L = data.size
    · subst hLn
      simp only [Nat.le_refl, decide_true, Bool.cond_true]
      exact ARun.jump hk
    · simp only [show decide (data.size ≤ L) = false by simp; omega, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«trim».step, «trim».step_b8, Heap.withIArr, harr, isByteKind, Bool.cond_true,
        inBounds_ofNat L data.size (by omega) hs, byte_at data L (by omega), slt32 _ (ubyte_lt _ _),
        show decide (32 < ubyte data L) = true by simp; exact hstop (by omega)]
      exact ARun.jump hk
  | succ k ih =>
    intro st hst
    have hsL : st < L := by omega
    simp only [AReaches, «trim».step, «trim».step_b5, Specs.JDKBuffer.sle_ofNat' data.size st hs (by omega),
      show decide (data.size ≤ st) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«trim».step, «trim».step_b8, Heap.withIArr, harr, isByteKind, Bool.cond_true,
      inBounds_ofNat st data.size (by omega) hs, byte_at data st (by omega), slt32 _ (ubyte_lt _ _),
      show decide (32 < ubyte data st) = false by simp; exact hws st hsL, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«trim».step, «trim».step_b15, Specs.JDKBuffer.ofNat_add]
    exact ARun.jump (ih (st + 1) (by omega))

open GenHttp.java_lang_StringLatin1 in
/-- The second loop (blocks `b17` to `b29`), with `L` before the end and a character after `' '`
    at `L`: from `m` down it drops the characters up to `' '` at the end, and stops at `E`
    (after a character after `' '`). -/
theorem trim_loop2 (env : Env) {h : Heap} {va : Nat} {data : Array I32} {L E : Nat} {o : Outcome}
    (harr : h.get? va = some (.iarr .byte data)) (hs : data.size < 2 ^ 31) (hLE : L < E) (hE : E ≤ data.size)
    (hws : ∀ i, E ≤ i → i < data.size → ubyte data i ≤ 32) (hstop : 32 < ubyte data (E - 1))
    (hk : AReaches (GenHttp.Prog env) («trim».step (GenHttp.Prog env))
      (.b31 (.addr va) (BitVec.ofNat 32 E) (BitVec.ofNat 32 L)) h o) :
    ∀ k m, E + k = m → m ≤ data.size →
      AReaches (GenHttp.Prog env) («trim».step (GenHttp.Prog env))
        (.b17 (.addr va) (BitVec.ofNat 32 m) (BitVec.ofNat 32 L)) h o := by
  intro k
  induction k with
  | zero =>
    intro m hm _
    simp only [Nat.add_zero] at hm
    rw [← hm]
    simp only [AReaches, «trim».step, «trim».step_b17, Specs.JDKBuffer.sle_ofNat' E L (by omega) (by omega),
      show decide (E ≤ L) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    have hsub : BitVec.ofNat 32 E - 1#32 = BitVec.ofNat 32 (E - 1) := sub_ofNat E 1 (by omega) (by omega)
    simp only [«trim».step, «trim».step_b20, Heap.withIArr, harr, isByteKind, Bool.cond_true, hsub,
      inBounds_ofNat (E - 1) data.size (by omega) hs, byte_at data (E - 1) (by omega), slt32 _ (ubyte_lt _ _),
      show decide (32 < ubyte data (E - 1)) = true by simp; exact hstop]
    exact ARun.jump hk
  | succ k ih =>
    intro m hm hmn
    simp only [AReaches, «trim».step, «trim».step_b17, Specs.JDKBuffer.sle_ofNat' m L (by omega) (by omega),
      show decide (m ≤ L) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    have hsub : BitVec.ofNat 32 m - 1#32 = BitVec.ofNat 32 (m - 1) := sub_ofNat m 1 (by omega) (by omega)
    simp only [«trim».step, «trim».step_b20, Heap.withIArr, harr, isByteKind, Bool.cond_true, hsub,
      inBounds_ofNat (m - 1) data.size (by omega) hs, byte_at data (m - 1) (by omega), slt32 _ (ubyte_lt _ _),
      show decide (32 < ubyte data (m - 1)) = false by simp; exact hws (m - 1) (by omega) (by omega), Bool.cond_false]
    refine ARun.jump ?_
    simp only [«trim».step, «trim».step_b29, sub_one m (by omega) (by omega)]
    exact ARun.jump (ih (m - 1) (by omega) (by omega))

/-- Where `trim` cuts: the characters before `L` and from `E` on are up to `' '`, those at `L` and
    at `E - 1` are not. -/
structure Cut (data : Array I32) (L E : Nat) : Prop where
  lt : L < E
  le : E ≤ data.size
  pre : ∀ i < L, ubyte data i ≤ 32
  first : 32 < ubyte data L
  post : ∀ i, E ≤ i → i < data.size → ubyte data i ≤ 32
  last : 32 < ubyte data (E - 1)

open GenHttp.java_lang_StringLatin1 in
/-- **`StringLatin1.trim(value)`** with something to cut: a new `LATIN1` string of the bytes
    from `L` to `E`. -/
theorem latin1Trim_cut (env : Env) {h : Heap} {va : Nat} {data : Array I32} {L E : Nat}
    (hr : SBReady h) (harr : h.get? va = some (.iarr .byte data)) (hs : data.size < 2 ^ 31) (hc : Cut data L E)
    (hcut : L ≠ 0 ∨ E ≠ data.size) :
    ∃ h', Calls (GenHttp.Prog env) 2318 «trim».id [.ref (.addr va)] h (.returned (some (.ref (.addr h.size))) h') ∧
      StrFields h' h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged data L E) ∧ Frame h h' h.size ∧
      h'.size = h.size + 2 ∧ Specs.JDKSubstring.Unhashed h' h.size := by
  obtain ⟨h', hns, hsf, hfr, hsz, hun⟩ := Specs.JDKSubstring.newString_calls (subProg_http env) hr harr hs L (E - L)
    (by have := hc.lt; omega) (by have := hc.lt; have := hc.le; omega) (by have := hc.lt; omega)
  rw [show L + (E - L) = E by have := hc.lt; omega] at hsf
  refine ⟨h', ?_, hsf, hfr, hsz, hun⟩
  have hlt := hc.lt
  have hle := hc.le
  have hend : AReaches (GenHttp.Prog env) («trim».step (GenHttp.Prog env))
      (.b37 (.addr va) (BitVec.ofNat 32 E) (BitVec.ofNat 32 L)) h (.returned (some (.ref (.addr h.size))) h') := by
    simp only [AReaches, «trim».step, «trim».step_b37, sub_ofNat E L (by omega) (by omega)]
    refine ARun.callRet hns rfl ?_
    refine ARun.jump ?_
    simp only [«trim».step, «trim».step_b45]
    exact ARun.halt
  have h31 : AReaches (GenHttp.Prog env) («trim».step (GenHttp.Prog env))
      (.b31 (.addr va) (BitVec.ofNat 32 E) (BitVec.ofNat 32 L)) h (.returned (some (.ref (.addr h.size))) h') := by
    simp only [AReaches, «trim».step, «trim».step_b31]
    by_cases hL0 : L = 0
    · have hEn : E ≠ data.size := by rcases hcut with e | e; exact absurd hL0 e; exact e
      subst hL0
      simp only [show BitVec.slt 0#32 (BitVec.ofNat 32 0) = false by decide, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«trim».step, «trim».step_b33, Heap.withArrLen, harr, Specs.JDKBuffer.sle_ofNat' data.size E hs (by omega),
        show decide (data.size ≤ E) = false by simp; omega, Bool.cond_false]
      exact ARun.jump hend
    · have : BitVec.slt 0#32 (BitVec.ofNat 32 L) = true := by
        rw [BitVec.slt_eq_decide, toInt_ofNat_small (show L < 2 ^ 31 by omega)]; simp; omega
      simp only [this, Bool.cond_true]
      exact ARun.jump hend
  have h17 := trim_loop2 env harr hs hlt hle hc.post hc.last h31 (data.size - E) data.size (by omega) (Nat.le_refl _)
  have h5 := trim_loop1 env harr hs (by omega) hc.pre (fun _ => hc.first) h17 L 0 (by omega)
  rw [«trim».calls_iff env _ h hr.str.latin1]
  simp only [AReaches, «trim».step, «trim».step_b0, Heap.withArrLen, harr]
  exact ARun.jump h5

open GenHttp.java_lang_StringLatin1 in
/-- **`StringLatin1.trim(value)`** with nothing to cut (the first and the last character are
    after `' '`): null. -/
theorem latin1Trim_none (env : Env) {h : Heap} {va : Nat} {data : Array I32}
    (hr : StringReady h) (harr : h.get? va = some (.iarr .byte data)) (hs : data.size < 2 ^ 31) (hne : 0 < data.size)
    (hfirst : 32 < ubyte data 0) (hlast : 32 < ubyte data (data.size - 1)) :
    Calls (GenHttp.Prog env) 2318 «trim».id [.ref (.addr va)] h (.returned (some (.ref .null)) h) := by
  have h31 : AReaches (GenHttp.Prog env) («trim».step (GenHttp.Prog env))
      (.b31 (.addr va) (BitVec.ofNat 32 data.size) (BitVec.ofNat 32 0)) h (.returned (some (.ref .null)) h) := by
    simp only [AReaches, «trim».step, «trim».step_b31, show BitVec.slt 0#32 (BitVec.ofNat 32 0) = false by decide,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«trim».step, «trim».step_b33, Heap.withArrLen, harr, Specs.JDKBuffer.sle_ofNat' data.size data.size hs hs,
      Nat.le_refl, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«trim».step, «trim».step_b44]
    refine ARun.jump ?_
    simp only [«trim».step, «trim».step_b45]
    exact ARun.halt
  have h17 := trim_loop2 (L := 0) env harr hs hne (Nat.le_refl _) (fun i h1 h2 => absurd h2 (by omega)) hlast h31
    0 data.size (by omega) (Nat.le_refl _)
  have h5 := trim_loop1 env harr hs (by omega) (fun i hi => absurd hi (by omega)) (fun _ => hfirst) h17 0 0 (by omega)
  rw [«trim».calls_iff env _ h hr.latin1]
  simp only [AReaches, «trim».step, «trim».step_b0, Heap.withArrLen, harr]
  exact ARun.jump h5

/-- **`String.trim()`** of a `LATIN1` string with something to cut: a new `LATIN1` string of
    the bytes from `L` to `E`. -/
theorem trim_cut (env : Env) {h : Heap} {a va : Nat} {data : Array I32} {L E : Nat}
    (hr : SBReady h) (hf : StrFields h a va 0#32 data) (hc : Cut data L E) (hcut : L ≠ 0 ∨ E ≠ data.size) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_lang_String.«trim».id) [.ref (.addr a)] h)
        (.returned (some (.ref (.addr h.size))) h') ∧
      StrFields h' h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged data L E) ∧ Frame h h' h.size ∧
      h'.size = h.size + 2 ∧ Specs.JDKSubstring.Unhashed h' h.size := by
  obtain ⟨fs, hobj, h0, _⟩ := hf.obj
  obtain ⟨h', hcl, hsf, hfr, hsz, hun⟩ := latin1Trim_cut env hr hf.arr hf.small hc hcut
  refine ⟨h', runs_virtual_of_select hobj rfl (GenHttp.java_lang_String.«trim».at_prog env) rfl
    ((GenHttp.java_lang_String.«trim».correct _ _ h _).2 ?_), hsf, hfr, hsz, hun⟩
  simp only [AReaches, GenHttp.java_lang_String.«trim».step, GenHttp.java_lang_String.«trim».step_b0]
  refine ARun.callRet (isLatin1_runs (strProg_http env) hr.str hf) rfl ?_
  simp only [decide_true, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«trim».step, GenHttp.java_lang_String.«trim».step_b3, Heap.withField, Heap.withObj,
    hobj, h0, RetTy.proj]
  refine ARun.callRet hcl rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«trim».step, GenHttp.java_lang_String.«trim».step_b10,
    show decide (Ref.addr h.size = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«trim».step, GenHttp.java_lang_String.«trim».step_b15]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«trim».step, GenHttp.java_lang_String.«trim».step_b16]
  exact ARun.halt

/-- **`String.trim()`** of a `LATIN1` string whose first and last characters are after `' '`:
    the string itself. -/
theorem trim_same (env : Env) {h : Heap} {a va : Nat} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 0#32 data) (hne : 0 < data.size)
    (hfirst : 32 < ubyte data 0) (hlast : 32 < ubyte data (data.size - 1)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_lang_String.«trim».id) [.ref (.addr a)] h)
      (.returned (some (.ref (.addr a))) h) := by
  obtain ⟨fs, hobj, h0, _⟩ := hf.obj
  refine runs_virtual_of_select hobj rfl (GenHttp.java_lang_String.«trim».at_prog env) rfl
    ((GenHttp.java_lang_String.«trim».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_String.«trim».step, GenHttp.java_lang_String.«trim».step_b0]
  refine ARun.callRet (isLatin1_runs (strProg_http env) hr hf) rfl ?_
  simp only [decide_true, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«trim».step, GenHttp.java_lang_String.«trim».step_b3, Heap.withField, Heap.withObj,
    hobj, h0, RetTy.proj]
  refine ARun.callRet (latin1Trim_none env hr hf.arr hf.small hne hfirst hlast) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«trim».step, GenHttp.java_lang_String.«trim».step_b10, decide_true, Bool.not_true,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«trim».step, GenHttp.java_lang_String.«trim».step_b13]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«trim».step, GenHttp.java_lang_String.«trim».step_b16]
  exact ARun.halt

/-! ### `String.toLowerCase(locale)` of a name without capitals -/

/-- `CharacterDataLatin1` is initialised: its `instance` (static 2) is an object of the class, and
    its table `B` (static 4) has the upper-case bit (2) clear at every ASCII character that is
    not a capital letter, as the JDK lists it (`0x0031` for 'a' to 'z', `0x0032` for 'A' to 'Z'). -/
def LowerReady (h : Heap) : Prop :=
  ∃ vs ia fs ba B, h.staticsOf? 2194 = some vs ∧ vs[2]? = some (.ref (.addr ia)) ∧ h.get? ia = some (.obj 2194 fs) ∧
    vs[4]? = some (.ref (.addr ba)) ∧ h.get? ba = some (.iarr .char B) ∧ 256 ≤ B.size ∧ B.size < 2 ^ 31 ∧
    ∀ c < 128, ¬(65 ≤ c ∧ c ≤ 90) → B.getD c 0#32 &&& 2#32 = 0#32

theorem char_of_byte (c : Nat) (hc : c < 256) :
    BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.ofNat 32 c)) = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- **`CharacterDataLatin1.isUpperCase(c)`** of an ASCII character that is not a capital: false. -/
theorem isUpperCase_false (env : Env) {h : Heap} {ia : Nat} (hL : LowerReady h)
    (hia : ∃ vs fs, h.staticsOf? 2194 = some vs ∧ vs[2]? = some (.ref (.addr ia)) ∧ h.get? ia = some (.obj 2194 fs))
    (c : Nat) (hc : c < 128) (hup : ¬(65 ≤ c ∧ c ≤ 90)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».id)
      [.ref (.addr ia), .int (BitVec.ofNat 32 c)] h) (.returned (some (.int 0#32)) h) := by
  obtain ⟨vs, ia', fs', ba, B, hsv, hv2, hia', hv4, hB, hBs, hBs2, hBc⟩ := hL
  obtain ⟨vs2, fs, hsv2, hv22, hobj⟩ := hia
  refine runs_virtual_of_select hobj rfl (GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».at_prog env) rfl
    ((GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step,
    GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step_b0]
  have hgp : Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_lang_CharacterDataLatin1.«getPropertiesEx».id)
      [.ref (.addr ia), .int (BitVec.ofNat 32 c)] h) (.returned (some (.int (B.getD c 0#32))) h) := by
    refine runs_virtual_of_select hobj rfl (GenHttp.java_lang_CharacterDataLatin1.«getPropertiesEx».at_prog env) rfl
      ((GenHttp.java_lang_CharacterDataLatin1.«getPropertiesEx».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_lang_CharacterDataLatin1.«getPropertiesEx».step,
      GenHttp.java_lang_CharacterDataLatin1.«getPropertiesEx».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsv])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsv, hv4, RetTy.proj, Heap.withIArr, hB, isCharKind, Bool.cond_true,
      char_of_byte c (by omega), inBounds_ofNat c B.size (by omega) hBs2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]
    exact ARun.halt
  refine ARun.callRet hgp rfl ?_
  simp only [hBc c hc hup, decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step_b8]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step_b9]
  exact ARun.halt

/-- A character with no other lower case: ASCII, and not a capital letter. -/
def NoCap (c : Nat) : Prop := c < 128 ∧ ¬(65 ≤ c ∧ c ≤ 90)

open GenHttp.java_lang_StringLatin1 in
/-- The loop of `StringLatin1.toLowerCase` (blocks `b11` to `b23`) over bytes with no capital:
    it finds none, and returns the string itself. -/
theorem lower_loop (env : Env) {h : Heap} {str va : Nat} {locale : Ref} {data : Array I32}
    (hL : LowerReady h) (harr : h.get? va = some (.iarr .byte data)) (hs : data.size < 2 ^ 31)
    (hall : ∀ i < data.size, NoCap (ubyte data i)) :
    ∀ k j, j + k = data.size →
      AReaches (GenHttp.Prog env) («toLowerCase».step (GenHttp.Prog env))
        (.b11 (.addr str) (.addr va) locale (BitVec.ofNat 32 j) (BitVec.ofNat 32 data.size)) h
        (.returned (some (.ref (.addr str))) h) := by
  obtain ⟨vs, ia, fs, ba, B, hsv, hv2, hia, hv4, hB, hBs, hBs2, hBc⟩ := id hL
  intro k
  induction k with
  | zero =>
    intro j hj
    simp only [Nat.add_zero] at hj
    rw [hj]
    simp only [AReaches, «toLowerCase».step, «toLowerCase».step_b11, Specs.JDKBuffer.sle_ofNat' _ _ hs hs, Nat.le_refl,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b25, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b28]
    exact ARun.halt
  | succ k ih =>
    intro j hj
    have hjn : j < data.size := by omega
    obtain ⟨hc128, hcap⟩ := hall j hjn
    simp only [AReaches, «toLowerCase».step, «toLowerCase».step_b11, Specs.JDKBuffer.sle_ofNat' data.size j hs (by omega),
      show decide (data.size ≤ j) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b14]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsv])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsv, hv2, RetTy.proj, Heap.withIArr, harr, isByteKind, Bool.cond_true,
      inBounds_ofNat j data.size hjn hs, byte_at data j (by omega)]
    refine ARun.callRet (isUpperCase_false env hL ⟨vs, fs, hsv, hv2, hia⟩ _ hc128 hcap) rfl ?_
    simp only [decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b23, Specs.JDKBuffer.ofNat_add]
    exact ARun.jump (ih (j + 1) (by omega))

open GenHttp.java_lang_StringLatin1 in
/-- **`StringLatin1.toLowerCase(str, value, locale)`** with no capital in `value`, for a locale that
    is not null: `str` itself. -/
theorem latin1Lower_same (env : Env) {h : Heap} {str va loc : Nat} {data : Array I32}
    (hr : StringReady h) (hL : LowerReady h) (harr : h.get? va = some (.iarr .byte data)) (hs : data.size < 2 ^ 31)
    (hall : ∀ i < data.size, NoCap (ubyte data i)) :
    Calls (GenHttp.Prog env) 2318 «toLowerCase».id [.ref (.addr str), .ref (.addr va), .ref (.addr loc)] h
      (.returned (some (.ref (.addr str))) h) := by
  rw [«toLowerCase».calls_iff env _ _ _ h hr.latin1]
  simp only [AReaches, «toLowerCase».step, «toLowerCase».step_b0, show decide (Ref.addr loc = Ref.null) = false by simp,
    Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«toLowerCase».step, «toLowerCase».step_b6, Heap.withArrLen, harr]
  exact ARun.jump (lower_loop env hL harr hs hall data.size 0 (by omega))

/-- **`String.toLowerCase(locale)`** of a `LATIN1` string with no capital (every character ASCII
    and not 'A' to 'Z'), for a locale that is not null: the string itself. -/
theorem toLowerCase_same (env : Env) {h : Heap} {a va loc : Nat} {data : Array I32}
    (hr : StringReady h) (hL : LowerReady h) (hf : StrFields h a va 0#32 data)
    (hall : ∀ i < data.size, NoCap (ubyte data i)) :
    Runs (GenHttp.Prog env)
      (.invoke (.virtual GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».id)
        [.ref (.addr a), .ref (.addr loc)] h)
      (.returned (some (.ref (.addr a))) h) := by
  obtain ⟨fs, hobj, h0, _⟩ := hf.obj
  refine runs_virtual_of_select hobj rfl
    (GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».at_prog env) rfl
    ((GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step,
    GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step_b0]
  refine ARun.callRet (isLatin1_runs (strProg_http env) hr hf) rfl ?_
  simp only [decide_true, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step,
    GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step_b3, Heap.withField, Heap.withObj,
    hobj, h0, RetTy.proj]
  refine ARun.callRet (latin1Lower_same env hr hL hf.arr hf.small hall) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step,
    GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step_b14]
  exact ARun.halt

end Specs.HttpHeaderField
