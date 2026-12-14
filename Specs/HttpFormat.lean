import Specs.HttpNull
import Specs.JDKStringBuilderGrow
import GenHttp.Facts.java_lang_String
import GenHttp.Facts.java_lang_Math
import GenHttp.Facts.java_util_Formatter
import GenHttp.Facts.java_util_Formatter_S_FixedString
import GenHttp.Facts.java_util_Formatter_S_FormatSpecifier
import GenHttp.Facts.java_util_Formatter_S_Conversion
import GenHttp.Facts.java_lang_Record
import GenHttp.Facts.java_lang_Character
import GenHttp.Facts.java_util_Locale
import GenHttp.Facts.java_util_ArrayList_S_Itr
import GenHttp.Facts.java_util_ArrayList
import GenHttp.Facts.jdk_internal_util_Preconditions
import GenHttp.Facts.java_lang_AbstractStringBuilder
import GenHttp.Facts.java_lang_StringBuilder
import GenHttp.Facts.java_util_Formatter_S_Flags

/-!
# `String.format` of a `%s` message, as the HTTP/1.1 parser builds its `ProtocolException`s

The parser's checks throw `protocolException(format, args)`, which is
`new ProtocolException(String.format(format, args))`. Here: the pieces of `String.format` for a
format with one `%s` in it — `Formatter.parse`, the printing of its parts, the builder — on the
way to the message of each of the parser's exceptions.
-/

set_option maxRecDepth 100000

namespace Specs.HttpFormat

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeadOne Specs.JDKBuffer Specs.PipeIO
  Specs.HttpHeaderMap Specs.HttpHeadersOf Specs.HttpHeaderField Specs.HttpTwo Specs.HttpHeadEnd

/-- `Math.max(int, int)` in the third subject's program. -/
theorem max_runs (env : Env) (a b : I32) {h : Heap} (hs : h.started 2251 = true) :
    Calls (GenHttp.Prog env) 2251 9205 [.int a, .int b] h (.returned (some (.int (bif BitVec.slt a b then b else a))) h) := by
  rw [GenHttp.java_lang_Math.«max_II_I».calls_iff env a b h hs]
  cases hc : BitVec.slt a b
  · simp only [AReaches, GenHttp.java_lang_Math.«max_II_I».step, GenHttp.java_lang_Math.«max_II_I».step_b0, hc, Bool.cond_false]
    arun
  · simp only [AReaches, GenHttp.java_lang_Math.«max_II_I».step, GenHttp.java_lang_Math.«max_II_I».step_b0, hc, Bool.cond_true]
    arun

/-- **`s.indexOf(ch, from)`** of a `LATIN1` string, `from` within it: the first index from `from`
    whose byte is `ch`, or -1 (and -1 for a character that is no byte). -/
theorem indexOfFrom_latin1 (env : Env) {h : Heap} {a va : Nat} {data : Array I32}
    (hr : StringReady h) (hm : h.started 2251 = true) (hf : StrFields h a va 0#32 data) (ch : I32) (i : Nat)
    (hi : i ≤ data.size) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 9618) [.ref (.addr a), .int ch, .int (BitVec.ofNat 32 i)] h)
      (.returned (some (.int (bif !ch.slt 0#32 && !BitVec.slt 255#32 ch then
        indexResult (scanFrom data (BitVec.signExtend 32 (BitVec.setWidth 8 ch)) i (data.size - i)) else -1#32))) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  have hQ := strProg_http env
  have hsm := hf.small
  refine runs_virtual_of_select hobj (show (GenHttp.Prog env).select 1 9618 = some 9618 by kernel_rfl)
    (GenHttp.java_lang_String.«indexOf_II_I».at_prog env) rfl ((GenHttp.java_lang_String.«indexOf_II_I».correct _ _ ch _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_String.«indexOf_II_I».step, GenHttp.java_lang_String.«indexOf_II_I».step_b0]
  refine ARun.callRet (max_runs env _ _ hm) rfl ?_
  have hmx : BitVec.slt (BitVec.ofNat 32 i) 0#32 = false := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show i < 2 ^ 31 by omega)]
  simp only [hmx, Bool.cond_false]
  refine ARun.callRet (isLatin1_runs hQ hr hf) rfl ?_
  simp only [decide_true, Bool.cond_true, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«indexOf_II_I».step, GenHttp.java_lang_String.«indexOf_II_I».step_b7, Heap.withField,
    Heap.withObj, hobj, h0, RetTy.proj, Heap.withArrLen, hf.arr]
  have hmin := min_int (sbProg_http env) (BitVec.ofNat 32 i) (BitVec.ofNat 32 data.size) (h := h) hm
  have hlt : BitVec.slt (BitVec.ofNat 32 data.size) (BitVec.ofNat 32 i) = false := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show i < 2 ^ 31 by omega), toInt_ofNat_small (show data.size < 2 ^ 31 by omega)]
    omega
  simp only [hlt, Bool.cond_false] at hmin
  refine ARun.callRet hmin rfl ?_
  simp only [Heap.withField, Heap.withObj, hobj, h0, RetTy.proj, Heap.withArrLen, hf.arr]
  refine ARun.callRet (latin1_indexOf_calls hQ hr hf.arr hsm ch i data.size hi (Nat.le_refl _)) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«indexOf_II_I».step, GenHttp.java_lang_String.«indexOf_II_I».step_b36]
  exact ARun.halt

/-- `al.add(e)` called virtually (as `ArrayList.add`) on an empty list: as `add_empty`. -/
theorem addV_emptyList (env : Env) {h : Heap} {b e e0 c : Nat} {mc : I32} {efs : Array Value} (hL : ListReady h e0)
    (hM : h.started 2251 = true) (hb : h.get? b = some (.obj 3417 (emptyList mc e0)))
    (he : h.get? e = some (.obj c efs))
    (hsub : (GenHttp.Prog env).subTy (.cls c) (.cls 0) = true := by rfl) (hc : c ≠ 3417 := by decide) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 17106) [.ref (.addr b), .ref (.addr e)] h)
      (.returned (some (.int (1#32 &&& 1#32)))
        (addedHeap (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))) b e e0 (mc + 1#32))) := by
  obtain ⟨ws, hsw, hw3, he0⟩ := hL
  have hne0 : e0 ≠ b := by intro x; rw [x, hb] at he0; cases he0
  have hneE : e ≠ b := by intro x; rw [x, hb] at he; simp at he; exact absurd he.1.symm hc
  have hL0 : ListReady (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))) e0 :=
    ⟨ws, hsw, hw3, by rw [get?_put_ne hne0]; exact he0⟩
  have hb0 : (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))).get? b = some (.obj 3417 (emptyList (mc + 1#32) e0)) :=
    get?_put_self (get?_lt hb)
  have he' : (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))).get? e = some (.obj c efs) := by
    rw [get?_put_ne hneE]; exact he
  refine runs_virtual_of_select hb rfl (GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».at_prog env) rfl
    ((GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step,
    GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step_b0, Heap.withField, Heap.withObj, hb, emptyList_0,
    RetTy.proj]
  rw [show (emptyList mc e0).setIfInBounds 0 (.int (mc + 1#32)) = emptyList (mc + 1#32) e0 from rfl]
  simp only [hb0, emptyList_1, emptyList_2, RetTy.proj]
  exact ARun.callRet (add3_empty env hL0 hM hb0 he' hsub hc) rfl ARun.halt

/-- `al.add(e)` called virtually on a list with room: as `add_room`. -/
theorem addV_roomList (env : Env) {h : Heap} {b a e c n : Nat} {mc : I32} {arr : Array Ref} {efs : Array Value}
    (hb : h.get? b = some (.obj 3417 (listOf mc a n))) (ha : h.get? a = some (.rarr (.cls 0) arr)) (hn : n < arr.size)
    (hsz : arr.size < 2 ^ 31) (he : h.get? e = some (.obj c efs)) (hab : a ≠ b)
    (hsub : (GenHttp.Prog env).subTy (.cls c) (.cls 0) = true := by rfl) (hc : c ≠ 3417 := by decide) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 17106) [.ref (.addr b), .ref (.addr e)] h)
      (.returned (some (.int (1#32 &&& 1#32)))
        (((h.put b (.obj 3417 (listOf (mc + 1#32) a n))).put a (.rarr (.cls 0) (arr.setIfInBounds n (.addr e)))).put b
          (.obj 3417 ((listOf (mc + 1#32) a n).setIfInBounds 2 (.int (BitVec.ofNat 32 n + 1#32)))))) := by
  have hb0 : (h.put b (.obj 3417 (listOf (mc + 1#32) a n))).get? b = some (.obj 3417 (listOf (mc + 1#32) a n)) :=
    get?_put_self (get?_lt hb)
  have ha0 : (h.put b (.obj 3417 (listOf (mc + 1#32) a n))).get? a = some (.rarr (.cls 0) arr) := by
    rw [get?_put_ne hab]; exact ha
  have heb : e ≠ b := by intro x; rw [x, hb] at he; simp at he; exact absurd he.1.symm hc
  have he0 : (h.put b (.obj 3417 (listOf (mc + 1#32) a n))).get? e = some (.obj c efs) := by
    rw [get?_put_ne heb]; exact he
  refine runs_virtual_of_select hb rfl (GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».at_prog env) rfl
    ((GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step,
    GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step_b0, Heap.withField, Heap.withObj, hb,
    RetTy.proj, listOf_0]
  rw [show (listOf mc a n).setIfInBounds 0 (.int (mc + 1#32)) = listOf (mc + 1#32) a n from rfl]
  simp only [hb0, listOf_1, listOf_2, RetTy.proj]
  exact ARun.callRet (add3_room env hb0 ha0 hn hsz he0 hab hsub) rfl ARun.halt

/-- `Object()`, then nothing: `Record()`. -/
theorem recordInit_runs (env : Env) (h : Heap) (b : Nat) :
    Runs (GenHttp.Prog env) (.invoke (.special 9361) [.ref (.addr b)] h) (.returned none h) := by
  refine runs_special (GenHttp.java_lang_Record.«new».at_prog env) rfl ((GenHttp.java_lang_Record.«new».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Record.«new».step, GenHttp.java_lang_Record.«new».step_b0]
  exact ARun.callRet (runs_special (m := GenHttp.java_lang_Object.«new».method) rfl rfl ⟨1, rfl⟩) rfl ARun.halt

/-- **`new FixedString(s, start, end)`**'s constructor (a record): its three fields. -/
theorem fixedInit_runs (env : Env) {h : Heap} {b : Nat} {fs : Array Value} (hb : h.get? b = some (.obj 3531 fs))
    (s : Ref) (st en : I32) :
    Runs (GenHttp.Prog env) (.invoke (.special 18109) [.ref (.addr b), .ref s, .int st, .int en] h)
      (.returned none (h.put b (.obj 3531 (((fs.setIfInBounds 0 (.ref s)).setIfInBounds 1 (.int st)).setIfInBounds 2 (.int en))))) := by
  have hbl := get?_lt hb
  refine runs_special (GenHttp.java_util_Formatter_S_FixedString.«new».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FixedString.«new».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter_S_FixedString.«new».step, GenHttp.java_util_Formatter_S_FixedString.«new».step_b0]
  refine ARun.callRet (recordInit_runs env h b) rfl ?_
  simp only [Heap.withObj, hb, get?_put_self hbl, put_put]
  exact ARun.halt

/-- `CharacterData.isUpperCase(c)` called as the abstract method (`Character.isUpperCase(int)`
    calls it so): `CharacterDataLatin1`'s, false for an ASCII character that is not a capital. -/
theorem isUpperCase_false' (env : Env) {h : Heap} {ia : Nat} (hL : LowerReady h)
    (hia : ∃ vs fs, h.staticsOf? 2194 = some vs ∧ vs[2]? = some (.ref (.addr ia)) ∧ h.get? ia = some (.obj 2194 fs))
    (c : Nat) (hc : c < 128) (hup : ¬(65 ≤ c ∧ c ≤ 90)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 8476)
      [.ref (.addr ia), .int (BitVec.ofNat 32 c)] h) (.returned (some (.int 0#32)) h) := by
  obtain ⟨vs, ia', fs', ba, B, hsv, hv2, hia', hv4, hB, hBs, hBs2, hBc⟩ := hL
  obtain ⟨vs2, fs, hsv2, hv22, hobj⟩ := hia
  refine runs_virtual_of_select hobj (show (GenHttp.Prog env).select 2194 8476 = some 8645 by kernel_rfl)
    (GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».at_prog env) rfl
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

/-- **`Character.isUpperCase(char)`** of an ASCII character that is not a capital: false. -/
theorem charIsUpper_false (env : Env) {h : Heap} {ia : Nat} (hLR : LatinReady h ia) (hL : LowerReady h)
    {c : Nat} (hc : c < 128) (hup : ¬(65 ≤ c ∧ c ≤ 90)) :
    Calls (GenHttp.Prog env) 2183 8436 [.int (BitVec.ofNat 32 c)] h (.returned (some (.int 0#32)) h) := by
  obtain ⟨hC, hD, vs, fs, hvs, hv2, hia⟩ := hLR
  have hof : Calls (GenHttp.Prog env) 2188 8478 [.int (BitVec.ofNat 32 c)] h (.returned (some (.ref (.addr ia))) h) := by
    rw [GenHttp.java_lang_CharacterData.«of».calls_iff env _ h]
    have hsh : ((BitVec.ofNat 32 c : I32) >>> (8#32 &&& 31#32)) = 0#32 := by
      have key : ∀ x : Fin 128, ((BitVec.ofNat 32 x.val : I32) >>> (8#32 &&& 31#32)) = 0#32 := by decide
      exact key ⟨c, hc⟩
    simp only [AReaches, GenHttp.java_lang_CharacterData.«of».step, GenHttp.java_lang_CharacterData.«of».step_b0, hsh,
      decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterData.«of».step, GenHttp.java_lang_CharacterData.«of».step_b4]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hD) ?_
    simp only [Heap.withStatic, Heap.withStatics, hvs, hv2, RetTy.proj]
    exact ARun.halt
  have hI : Calls (GenHttp.Prog env) 2183 8437 [.int (BitVec.ofNat 32 c)] h (.returned (some (.int 0#32)) h) := by
    rw [GenHttp.java_lang_Character.«isUpperCase_I_Z».calls_iff env _ h hC]
    simp only [AReaches, GenHttp.java_lang_Character.«isUpperCase_I_Z».step, GenHttp.java_lang_Character.«isUpperCase_I_Z».step_b0]
    refine ARun.callRet hof rfl ?_
    refine ARun.callRet (isUpperCase_false' env hL ⟨vs, fs, hvs, hv2, hia⟩ c hc hup) rfl ?_
    exact ARun.halt
  rw [GenHttp.java_lang_Character.«isUpperCase_C_Z».calls_iff env _ h hC]
  simp only [AReaches, GenHttp.java_lang_Character.«isUpperCase_C_Z».step, GenHttp.java_lang_Character.«isUpperCase_C_Z».step_b0]
  exact ARun.callRet hI rfl ARun.halt

/-- `Conversion.isValid('s')`: true. -/
theorem isValid_s (env : Env) {h : Heap} (hs : h.started 3529 = true) :
    Calls (GenHttp.Prog env) 3529 18107 [.int 115#32] h (.returned (some (.int 1#32)) h) := by
  rw [GenHttp.java_util_Formatter_S_Conversion.«isValid».calls_iff env _ h hs]
  simp (config := { decide := true }) only [AReaches, GenHttp.java_util_Formatter_S_Conversion.«isValid».step, GenHttp.java_util_Formatter_S_Conversion.«isValid».step_b0, Bool.cond_true, Bool.cond_false]
  repeat (first | exact ARun.halt | (apply ARun.jump; simp (config := { decide := true }) only [GenHttp.java_util_Formatter_S_Conversion.«isValid».step, GenHttp.java_util_Formatter_S_Conversion.«isValid».step_b2,
    GenHttp.java_util_Formatter_S_Conversion.«isValid».step_b4, GenHttp.java_util_Formatter_S_Conversion.«isValid».step_b7, GenHttp.java_util_Formatter_S_Conversion.«isValid».step_b9, GenHttp.java_util_Formatter_S_Conversion.«isValid».step_b10, Bool.cond_true, Bool.cond_false]))

/-- `Conversion.isText('s')`: false (only `%` and `n` are text). -/
theorem isText_s (env : Env) {h : Heap} (hs : h.started 3529 = true) :
    Calls (GenHttp.Prog env) 3529 18106 [.int 115#32] h (.returned (some (.int 0#32)) h) := by
  rw [GenHttp.java_util_Formatter_S_Conversion.«isText».calls_iff env _ h hs]
  simp (config := { decide := true }) only [AReaches, GenHttp.java_util_Formatter_S_Conversion.«isText».step, GenHttp.java_util_Formatter_S_Conversion.«isText».step_b0, Bool.cond_true, Bool.cond_false]
  repeat (first | exact ARun.halt | (apply ARun.jump; simp (config := { decide := true }) only [GenHttp.java_util_Formatter_S_Conversion.«isText».step, GenHttp.java_util_Formatter_S_Conversion.«isText».step_b2,
    GenHttp.java_util_Formatter_S_Conversion.«isText».step_b4, GenHttp.java_util_Formatter_S_Conversion.«isText».step_b5, Bool.cond_true, Bool.cond_false]))

/-- The fields `FormatSpecifier('s')` sets: `index` 0, `flags` 0, `width` -1, `precision` -1,
    `dt` false, `c` 's'. -/
abbrev specS (fs : Array Value) : Array Value :=
  (((((fs.setIfInBounds 0 (.int 0#32)).setIfInBounds 1 (.int 0#32)).setIfInBounds 2 (.int (-1#32))).setIfInBounds 3
    (.int (-1#32))).setIfInBounds 4 (.int (0#32 &&& 1#32))).setIfInBounds 5 (.int (BitVec.setWidth 32 (BitVec.setWidth 16 115#32)))

/-- **`new FormatSpecifier('s')`**'s constructor: the specifier of `%s` (not upper case, not
    text). -/
theorem specInit_s (env : Env) {h : Heap} {b ia : Nat} {fs : Array Value} (hb : h.get? b = some (.obj 3533 fs))
    (hLR : LatinReady h ia) (hL : LowerReady h) (hs : h.started 3529 = true) :
    Runs (GenHttp.Prog env) (.invoke (.special 18130) [.ref (.addr b), .int 115#32] h)
      (.returned none (h.put b (.obj 3533 (specS fs)))) := by
  have hbl := get?_lt hb
  refine runs_special (GenHttp.java_util_Formatter_S_FormatSpecifier.«new_C_V».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FormatSpecifier.«new_C_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter_S_FormatSpecifier.«new_C_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«new_C_V».step_b0]
  refine ARun.callRet (runs_special (m := GenHttp.java_lang_Object.«new».method) rfl rfl ⟨1, rfl⟩) rfl ?_
  simp only [Heap.withObj, hb, get?_put_self hbl, put_put]
  have hLR' : LatinReady (h.put b (.obj 3533 (specS fs))) ia := by
    obtain ⟨hC, hD, vs, fs', hvs, hv2, hia⟩ := hLR
    refine ⟨hC, hD, vs, fs', hvs, hv2, ?_⟩
    rw [get?_put_ne (by intro e; rw [e, hb] at hia; cases hia)]; exact hia
  have hL' : LowerReady (h.put b (.obj 3533 (specS fs))) := by
    obtain ⟨vs, ia', fs', ba, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hL
    exact ⟨vs, ia', fs', ba, B, h1, h2, by rw [get?_put_ne (by intro e; rw [e, hb] at h3; cases h3)]; exact h3, h4,
      by rw [get?_put_ne (by intro e; rw [e, hb] at h5; cases h5)]; exact h5, h6, h7, h8⟩
  have hu := charIsUpper_false env hLR' hL' (c := 115) (by decide) (by decide)
  refine ARun.callRet hu rfl ?_
  simp only [decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«new_C_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«new_C_V».step_b30]
  refine ARun.callRet (isText_s env (by simpa [Heap.started, Heap.staticsOf?, PipeIO.statics_put] using hs)) rfl ?_
  simp only [decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«new_C_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«new_C_V».step_b36]
  exact ARun.halt

/-- The fields of a `FixedString` of the format at `s` from `st` to `en`. -/
abbrev fixedOf (s : Nat) (st en : Nat) : Array Value := #[.ref (.addr s), .int (BitVec.ofNat 32 st), .int (BitVec.ofNat 32 en)]

/-- What `Formatter.parse` needs: the classes it uses initialised, `ArrayList`'s shared empty
    array, and what `Character.isUpperCase` reads. -/
structure ParseReady (h : Heap) (e0 ia : Nat) : Prop where
  str : StringReady h
  math : h.started 2251 = true
  formatter : h.started 3527 = true
  list : h.started 3417 = true
  fixed : h.started 3531 = true
  spec : h.started 3533 = true
  conv : h.started 3529 = true
  listReady : ListReady h e0
  latin : LatinReady h ia
  lower : LowerReady h

/-- **`Formatter.parse(s)` of a format `P%sQ`** (`P` and `Q` not empty and without `%`): a new
    `ArrayList` (at the heap's end) of three pieces — a `FixedString` of `P` (from 0 to `n`), the
    specifier of `%s`, a `FixedString` of `Q` (from `n + 2` to the end) — in a new `Object[10]`. -/
theorem parse_oneSpec (env : Env) {h : Heap} {s sva e0 ia n : Nat} {data : Array I32} (hR : ParseReady h e0 ia)
    (hf : StrFields h s sva 0#32 data)
    (hpct : scanFrom data 37#32 0 data.size = some n) (hn0 : 0 < n) (hsl : latin1At data (n + 1) = 115)
    (hn2 : n + 2 < data.size) (hrest : scanFrom data 37#32 (n + 2) (data.size - (n + 2)) = none) :
    ∃ h' arr, Calls (GenHttp.Prog env) 3527 18213 [.ref (.addr s)] h (.returned (some (.ref (.addr h.size))) h') ∧
      (∃ lf, h'.get? h.size = some (.obj 3417 lf) ∧ lf[1]? = some (.ref (.addr (h.size + 2))) ∧
        lf[2]? = some (.int (BitVec.ofNat 32 3)) ∧ ∃ mc, lf[0]? = some (.int mc)) ∧
      h'.get? (h.size + 2) = some (.rarr (.cls 0) arr) ∧ arr.size = 10 ∧
      arr[0]? = some (.addr (h.size + 1)) ∧ arr[1]? = some (.addr (h.size + 3)) ∧ arr[2]? = some (.addr (h.size + 4)) ∧
      h'.get? (h.size + 1) = some (.obj 3531 (fixedOf s 0 n)) ∧
      h'.get? (h.size + 3) = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) ∧
      h'.get? (h.size + 4) = some (.obj 3531 (fixedOf s (n + 2) data.size)) ∧
      h'.size = h.size + 5 ∧ (∀ x, x < h.size → h'.get? x = h.get? x) ∧ h'.statics = h.statics ∧ h'.done = h.done := by
  obtain ⟨hstr, hm, hfmt, hl, hfx, hsp, hcv, hL, hLR, hLo⟩ := hR
  have hQ := strProg_http env
  have hsm := hf.small
  have hvl := get?_lt hf.arr
  have hso := get?_lt (hf.obj.choose_spec.1)
  obtain ⟨ws, hsw, hw3, he0⟩ := hL
  have he0l := get?_lt he0
  -- the layers of the heap
  have hfl : (GenHttp.Prog env).fieldsOf 3417 = #[.int 0#32, .ref .null, .int 0#32] := by kernel_rfl
  have hff : (GenHttp.Prog env).fieldsOf 3531 = #[.ref .null, .int 0#32, .int 0#32] := by kernel_rfl
  have hfs : (GenHttp.Prog env).fieldsOf 3533 = #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32] := by
    kernel_rfl
  obtain ⟨H0, eH0⟩ : ∃ y, y = h.alloc (.obj 3417 #[.int 0#32, .ref .null, .int 0#32]) := ⟨_, rfl⟩
  have sH0 : H0.size = h.size + 1 := by rw [eH0, size_alloc]
  obtain ⟨H1, eH1⟩ : ∃ y, y = H0.put h.size (.obj 3417 (emptyList 0#32 e0)) := ⟨_, rfl⟩
  have sH1 : H1.size = h.size + 1 := by rw [eH1, size_put, sH0]
  have k1 : ∀ x, x < h.size → H1.get? x = h.get? x := fun x hx => by
    rw [eH1, get?_put_ne (by omega), eH0, get?_alloc_lt hx]
  have h1al : H1.get? h.size = some (.obj 3417 (emptyList 0#32 e0)) := by rw [eH1]; exact get?_put_self (by omega)
  have hLk : ∀ X : Heap, X.statics = h.statics → X.get? e0 = h.get? e0 → ListReady X e0 := fun X e g =>
    ⟨ws, by simp only [Heap.staticsOf?, e]; exact hsw, hw3, by rw [g]; exact he0⟩
  have st1 : H1.statics = h.statics := by rw [eH1, eH0]; rfl
  have dn1 : H1.done = h.done := by rw [eH1, eH0]; rfl
  have hinit : Runs (GenHttp.Prog env) (.invoke (.special 17102) [.ref (.addr h.size)] H0) (.returned none H1) := by
    have := arrayListInit_runs env (hLk H0 (by rw [eH0]; rfl) (by rw [eH0, get?_alloc_lt he0l])) (b := h.size)
      (by rw [eH0]; exact get?_alloc_self _ _)
    rw [put_put] at this; rw [eH1]; exact this
  -- the first piece: FixedString(s, 0, n) at h.size + 1, into the list
  obtain ⟨H2, eH2⟩ : ∃ y, y = (H1.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])).put (h.size + 1) (.obj 3531 (fixedOf s 0 n)) :=
    ⟨_, rfl⟩
  have sH2 : H2.size = h.size + 2 := by rw [eH2, size_put, size_alloc, sH1]
  have k2 : ∀ x, x < h.size + 1 → H2.get? x = H1.get? x := fun x hx => by
    rw [eH2, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have h2f : H2.get? (h.size + 1) = some (.obj 3531 (fixedOf s 0 n)) := by
    rw [eH2]; exact get?_put_self (by rw [size_alloc, sH1]; omega)
  have hfix1 : Runs (GenHttp.Prog env) (.invoke (.special 18109) [.ref (.addr (h.size + 1)), .ref (.addr s), .int 0#32,
      .int (BitVec.ofNat 32 n)] (H1.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32]))) (.returned none H2) := by
    have := fixedInit_runs env (h := H1.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])) (b := h.size + 1)
      (by rw [← sH1]; exact get?_alloc_self _ _) (.addr s) 0#32 (BitVec.ofNat 32 n)
    rw [eH2]; exact this
  have st2 : H2.statics = h.statics := by rw [eH2]; exact st1
  have dn2 : H2.done = h.done := by rw [eH2]; exact dn1
  have h2al : H2.get? h.size = some (.obj 3417 (emptyList 0#32 e0)) := by rw [k2 _ (by omega)]; exact h1al
  have he02 : H2.get? e0 = h.get? e0 := by rw [k2 _ (by omega), k1 _ he0l]
  have hadd1 := addV_emptyList env (hLk H2 st2 he02) (by simpa [Heap.started, Heap.staticsOf?, st2, dn2] using hm) h2al h2f
  obtain ⟨H3, eH3⟩ : ∃ y, y = addedHeap (H2.put h.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) h.size (h.size + 1) e0
      (0#32 + 1#32) := ⟨_, rfl⟩
  rw [← eH3] at hadd1
  have sH3 : H3.size = h.size + 3 := by rw [eH3]; simp [addedHeap, size_put, size_alloc, sH2]
  have k3 : ∀ x, x < h.size + 2 → x ≠ h.size → H3.get? x = H2.get? x := fun x hx hxa => by
    rw [eH3]; simp only [addedHeap]
    rw [get?_put_ne hxa, get?_put_ne (by simp [size_put, sH2]; omega), get?_put_ne hxa,
      get?_alloc_lt (by simp [size_put, sH2]; omega), get?_put_ne hxa]
  have h3al : H3.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32) (h.size + 2) 1)) := by
    rw [eH3]; simp only [addedHeap]; rw [get?_put_self (by simp [size_put, size_alloc, sH2]; omega)]
    simp only [size_put, sH2]; rfl
  have h3ea : H3.get? (h.size + 2) = some (.rarr (.cls 0) ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr (h.size + 1)))) := by
    rw [eH3]; simp only [addedHeap]; rw [get?_put_ne (by simp [size_put, sH2]), size_put, sH2]
    exact get?_put_self (by simp [size_put, size_alloc, sH2])
  have st3 : H3.statics = h.statics := by rw [eH3]; simp only [addedHeap]; exact st2
  have dn3 : H3.done = h.done := by rw [eH3]; simp only [addedHeap]; exact dn2
  -- the second piece: the specifier of %s at h.size + 3
  obtain ⟨H4, eH4⟩ : ∃ y, y = (H3.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])).put
      (h.size + 3) (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) := ⟨_, rfl⟩
  have sH4 : H4.size = h.size + 4 := by rw [eH4, size_put, size_alloc, sH3]
  have k4 : ∀ x, x < h.size + 3 → H4.get? x = H3.get? x := fun x hx => by
    rw [eH4, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have st4 : H4.statics = h.statics := by rw [eH4]; exact st3
  have dn4 : H4.done = h.done := by rw [eH4]; exact dn3
  have kh4 : ∀ x, x < h.size → H4.get? x = h.get? x := fun x hx => by
    rw [k4 _ (by omega), k3 _ (by omega) (by omega), k2 _ (by omega), k1 _ hx]
  have hspec : Runs (GenHttp.Prog env) (.invoke (.special 18130) [.ref (.addr (h.size + 3)), .int 115#32]
      (H3.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32]))) (.returned none H4) := by
    rw [eH4]
    obtain ⟨hC, hD, vs, fs', hvs, hv2, hia⟩ := hLR
    have hial := get?_lt hia
    have k3' : ∀ x, x < h.size → (H3.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])).get? x
        = h.get? x := fun x hx => by
      rw [get?_alloc_lt (by omega), k3 _ (by omega) (by omega), k2 _ (by omega), k1 _ hx]
    refine specInit_s env (ia := ia) (by rw [← sH3]; exact get?_alloc_self _ _) ?_ ?_ (by simpa [Heap.started, Heap.staticsOf?, st3, dn3] using hcv)
    · exact ⟨by simpa [Heap.started, Heap.staticsOf?, st3, dn3] using hC, by simpa [Heap.started, Heap.staticsOf?, st3, dn3] using hD,
        vs, fs', by simpa [Heap.staticsOf?, st3] using hvs, hv2, by rw [k3' _ hial]; exact hia⟩
    · obtain ⟨vs, ia', fs'', ba, B, l1, l2, l3, l4, l5, l6, l7, l8⟩ := hLo
      exact ⟨vs, ia', fs'', ba, B, by simpa [Heap.staticsOf?, st3] using l1, l2, by rw [k3' _ (get?_lt l3)]; exact l3, l4,
        by rw [k3' _ (get?_lt l5)]; exact l5, l6, l7, l8⟩
  -- the specifier into the list
  have h4al : H4.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32) (h.size + 2) 1)) := by rw [k4 _ (by omega)]; exact h3al
  have h4ea : H4.get? (h.size + 2) = some (.rarr (.cls 0) ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr (h.size + 1)))) := by
    rw [k4 _ (by omega)]; exact h3ea
  have h4sp : H4.get? (h.size + 3) = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) := by
    rw [eH4]; exact get?_put_self (by rw [size_alloc, sH3]; omega)
  have hadd2 := addV_roomList env h4al h4ea (by simp) (by simp) h4sp (by omega)
  obtain ⟨arr2, earr2⟩ : ∃ y, y = ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr (h.size + 1))).setIfInBounds 1
      (.addr (h.size + 3)) := ⟨_, rfl⟩
  have el2 : (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 1).setIfInBounds 2 (.int (BitVec.ofNat 32 1 + 1#32)) =
      listOf (0#32 + 1#32 + 1#32) (h.size + 2) 2 := by simp [listOf]
  obtain ⟨H5, eH5⟩ : ∃ y, y = ((H4.put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 1))).put (h.size + 2)
      (.rarr (.cls 0) arr2)).put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 2)) := ⟨_, rfl⟩
  rw [el2, ← earr2, ← eH5] at hadd2
  have sH5 : H5.size = h.size + 4 := by rw [eH5]; simp [size_put, sH4]
  have k5 : ∀ x, x < h.size + 4 → x ≠ h.size → x ≠ h.size + 2 → H5.get? x = H4.get? x := fun x _ h1 h2 => by
    rw [eH5, get?_put_ne h1, get?_put_ne h2, get?_put_ne h1]
  have h5al : H5.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 2)) := by
    rw [eH5]; exact get?_put_self (by simp [size_put, sH4])
  have h5ea : H5.get? (h.size + 2) = some (.rarr (.cls 0) arr2) := by
    rw [eH5, get?_put_ne (by omega)]; exact get?_put_self (by simp [size_put, sH4])
  have st5 : H5.statics = h.statics := by rw [eH5]; exact st4
  have dn5 : H5.done = h.done := by rw [eH5]; exact dn4
  -- the third piece: FixedString(s, n + 2, end) at h.size + 4, into the list
  obtain ⟨H6, eH6⟩ : ∃ y, y = (H5.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])).put (h.size + 4)
      (.obj 3531 (fixedOf s (n + 2) data.size)) := ⟨_, rfl⟩
  have sH6 : H6.size = h.size + 5 := by rw [eH6, size_put, size_alloc, sH5]
  have k6 : ∀ x, x < h.size + 4 → H6.get? x = H5.get? x := fun x hx => by
    rw [eH6, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have h6f : H6.get? (h.size + 4) = some (.obj 3531 (fixedOf s (n + 2) data.size)) := by
    rw [eH6]; exact get?_put_self (by rw [size_alloc, sH5]; omega)
  have hfix2 : Runs (GenHttp.Prog env) (.invoke (.special 18109) [.ref (.addr (h.size + 4)), .ref (.addr s),
      .int (BitVec.ofNat 32 (n + 2)), .int (BitVec.ofNat 32 data.size)] (H5.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])))
      (.returned none H6) := by
    have := fixedInit_runs env (h := H5.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])) (b := h.size + 4)
      (by rw [← sH5]; exact get?_alloc_self _ _) (.addr s) (BitVec.ofNat 32 (n + 2)) (BitVec.ofNat 32 data.size)
    rw [eH6]; exact this
  have hadd3 := addV_roomList env (h := H6) (b := h.size) (a := h.size + 2) (e := h.size + 4) (by rw [k6 _ (by omega)]; exact h5al) (by rw [k6 _ (by omega)]; exact h5ea)
    (n := 2) (by rw [earr2]; simp) (by rw [earr2]; simp) h6f (by omega)
  obtain ⟨arr3, earr3⟩ : ∃ y, y = arr2.setIfInBounds 2 (.addr (h.size + 4)) := ⟨_, rfl⟩
  obtain ⟨H7, eH7⟩ : ∃ y, y = ((H6.put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 2))).put (h.size + 2)
      (.rarr (.cls 0) arr3)).put h.size (.obj 3417 ((listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 2).setIfInBounds 2
        (.int (BitVec.ofNat 32 2 + 1#32)))) := ⟨_, rfl⟩
  rw [← earr3, ← eH7] at hadd3
  -- the format string, and what strings need, at each heap
  have sf : ∀ X : Heap, (∀ x, x < h.size → X.get? x = h.get? x) → StrFields X s sva 0#32 data := fun X hk => by
    obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
    exact ⟨⟨fs, by rw [hk _ (get?_lt hobj)]; exact hobj, h0, h1⟩, by rw [hk _ hvl]; exact hf.arr, hf.coder01, hf.small, hf.even⟩
  have sr : ∀ X : Heap, X.statics = h.statics → X.done = h.done → StringReady X := fun X e d => by
    obtain ⟨⟨vs, hv, hv1⟩, hl', ⟨ws', hw, hw0, hw1, x, hx⟩, ⟨us, f, hu, hu0⟩⟩ := hstr
    have hs : ∀ c, X.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, e]
    have hst : ∀ c, X.started c = h.started c := fun c => by simp [Heap.started, hs, d]
    exact ⟨⟨vs, by rw [hs]; exact hv, hv1⟩, by rw [hst]; exact hl', ⟨ws', by rw [hs]; exact hw, hw0, hw1, x, hx⟩,
      ⟨us, f, by rw [hs]; exact hu, hu0⟩⟩
  have stt : ∀ (X : Heap) (c : Nat), X.statics = h.statics → X.done = h.done → h.started c = true → X.started c = true :=
    fun X c e d hc => by simpa [Heap.started, Heap.staticsOf?, e, d] using hc
  have kh3 : ∀ x, x < h.size → H3.get? x = h.get? x := fun x hx => by
    rw [k3 _ (by omega) (by omega), k2 _ (by omega), k1 _ hx]
  have kh5 : ∀ x, x < h.size → H5.get? x = h.get? x := fun x hx => by
    rw [k5 _ (by omega) (by omega) (by omega), kh4 _ hx]
  -- the values of the loop
  have hsz : data.size < 2 ^ 31 := hsm
  have hn : n < data.size := by omega
  have e37 : BitVec.signExtend 32 (BitVec.setWidth 8 (37#32 : I32)) = 37#32 := by decide
  have encode : (!(37#32 : I32).slt 0#32 && !BitVec.slt 255#32 (37#32 : I32)) = true := by decide
  have i1 : BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have i2 : BitVec.ofNat 32 (n + 1) + 1#32 = BitVec.ofNat 32 (n + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have ltb : ∀ a b : Nat, a < 2 ^ 31 → b < 2 ^ 31 → BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
    intro a b ha hb; simp [BitVec.slt_eq_decide, toInt_ofNat_small ha, toInt_ofNat_small hb]
  have leb : ∀ a b : Nat, a < 2 ^ 31 → b < 2 ^ 31 → BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
    intro a b ha hb; simp [BitVec.sle_eq_decide, toInt_ofNat_small ha, toInt_ofNat_small hb]
  have hlen : (fieldUnits 0#32 data).length = data.size := by simp [fieldUnits]
  refine ⟨H7, arr3, ?run, ?_⟩
  case run =>
    rw [GenHttp.java_util_Formatter.«parse».calls_iff env _ h hfmt]
    simp only [AReaches, GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hl) ?_
    rw [hfl, ← eH0]
    refine ARun.callRet hinit rfl ?_
    have hlenr := length_runs hQ (sr H1 st1 dn1) (sf H1 k1)
    rw [hlen] at hlenr
    refine ARun.callRet hlenr rfl ?_
    refine ARun.jump ?_
    have m0 : BitVec.sle (BitVec.ofNat 32 data.size) 0#32 = false := by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, leb data.size 0 hsz (by decide)]; simp only [decide_eq_false_iff_not]; omega
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b11, m0, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b14]
    have hix := indexOfFrom_latin1 env (sr H1 st1 dn1) (stt H1 _ st1 dn1 hm) (sf H1 k1) 37#32 0 (by omega)
    simp only [e37, encode, Bool.cond_true, Nat.sub_zero, hpct, indexResult, show BitVec.ofNat 32 0 = 0#32 from rfl] at hix
    refine ARun.callRet hix rfl ?_
    have p0 : BitVec.sle (0#32 : I32) (BitVec.ofNat 32 n) = true := by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, leb 0 n (by decide) (by omega)]; simp
    simp only [p0, Bool.cond_true]
    refine ARun.jump ?_
    have q0 : decide ((0#32 : I32) = BitVec.ofNat 32 n) = false := by
      apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b31, q0, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b34]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H1 _ st1 dn1 hfx)) ?_
    rw [hff, sH1]
    refine ARun.callRet hfix1 rfl ?_
    refine ARun.callRet hadd1 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b43]
    rw [i1]
    simp only [ltb _ _ (show n + 1 < 2 ^ 31 by omega) hsz, show n + 1 < data.size by omega,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b55]
    have hca := charAt_latin1 hQ (sr H3 st3 dn3) (sf H3 kh3) (BitVec.ofNat 32 (n + 1))
      (by rw [toInt_ofNat_small (show n + 1 < 2 ^ 31 by omega)]; omega)
      (by simp [BitVec.toNat_ofNat]; omega)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n + 1 < 2 ^ 32 by omega), hsl] at hca
    refine ARun.callRet hca rfl ?_
    refine ARun.callRet (isValid_s env (stt H3 _ st3 dn3 hcv)) rfl ?_
    simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b62]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H3 _ st3 dn3 hsp)) ?_
    rw [hfs, sH3]
    refine ARun.callRet hspec rfl ?_
    refine ARun.callRet hadd2 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b103]
    refine ARun.jump ?_
    rw [i2]
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b11, leb _ _ hsz (show n + 2 < 2 ^ 31 by omega), show ¬ data.size ≤ n + 2 by omega,
      decide_false, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b14]
    have hix2 := indexOfFrom_latin1 env (sr H5 st5 dn5) (stt H5 _ st5 dn5 hm) (sf H5 kh5) 37#32 (n + 2) (by omega)
    simp only [e37, encode, Bool.cond_true, hrest, indexResult] at hix2
    refine ARun.callRet hix2 rfl ?_
    simp only [show BitVec.sle (0#32 : I32) (-1#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b21]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H5 _ st5 dn5 hfx)) ?_
    rw [hff, sH5]
    refine ARun.callRet hfix2 rfl ?_
    refine ARun.callRet hadd3 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b104]
    exact ARun.halt
  have k7 : ∀ x, x ≠ h.size → x ≠ h.size + 2 → H7.get? x = H6.get? x := fun x h1 h2 => by
    rw [eH7, get?_put_ne h1, get?_put_ne h2, get?_put_ne h1]
  have sH7 : H7.size = h.size + 5 := by rw [eH7]; simp [size_put, sH6]
  refine ⟨⟨_, by rw [eH7]; exact get?_put_self (by simp [size_put, sH6]), by simp [listOf], by simp [listOf], 0#32 + 1#32 + 1#32 + 1#32, rfl⟩,
    by rw [eH7, get?_put_ne (by omega)]; exact get?_put_self (by simp [size_put, sH6]),
    by rw [earr3, earr2]; simp, by rw [earr3, earr2]; simp, by rw [earr3, earr2]; simp, by rw [earr3, earr2]; simp, ?_, ?_, ?_,
    sH7, ?_, ?_, ?_⟩
  · rw [k7 _ (by omega) (by omega), k6 _ (by omega), k5 _ (by omega) (by omega) (by omega), k4 _ (by omega),
      k3 _ (by omega) (by omega)]; exact h2f
  · rw [k7 _ (by omega) (by omega), k6 _ (by omega), k5 _ (by omega) (by omega) (by omega)]; exact h4sp
  · rw [k7 _ (by omega) (by omega)]; exact h6f
  · intro x hx; rw [k7 _ (by omega) (by omega), k6 _ (by omega), kh5 _ hx]
  · rw [eH7, eH6]; exact st5
  · rw [eH7, eH6]; exact dn5

/-- The default locale for formatting as the JVM has set it up: `Locale.Category`'s `DISPLAY` and
    `FORMAT` (two objects), `Locale`'s `defaultFormatLocale` set (at `loc`), its assertions off. -/
structure LocaleReady (h : Heap) (loc : Nat) : Prop where
  category : h.started 3632 = true
  locale : h.started 3624 = true
  cats : ∃ cs d f, h.staticsOf? 3632 = some cs ∧ cs[0]? = some (.ref (.addr d)) ∧ cs[1]? = some (.ref (.addr f)) ∧ d ≠ f
  statics : ∃ ls D, h.staticsOf? 3624 = some ls ∧ ls[38]? = some (.int D) ∧ D ≠ 0#32 ∧ ls[34]? = some (.ref (.addr loc))

/-- **`Locale.getDefault(FORMAT)`**: the default locale for formatting. -/
theorem getDefaultFormat (env : Env) {h : Heap} {loc f : Nat} (hR : LocaleReady h loc)
    (hf : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f))) :
    Calls (GenHttp.Prog env) 3624 19065 [.ref (.addr f)] h (.returned (some (.ref (.addr loc))) h) := by
  obtain ⟨cs, d, f', hcs, hc0, hc1, hdf⟩ := hR.cats
  obtain ⟨cs', hcs', hc1'⟩ := hf
  rw [hcs] at hcs'; cases hcs'; rw [hc1] at hc1'; cases hc1'
  obtain ⟨ls, D, hls, hl38, hD, hl34⟩ := hR.statics
  rw [GenHttp.java_util_Locale.«getDefault_Ljava_util_Locale_S_Category_Ljava_util_Locale».calls_iff env _ h hR.locale]
  simp only [AReaches, GenHttp.java_util_Locale.«getDefault_Ljava_util_Locale_S_Category_Ljava_util_Locale».step, GenHttp.java_util_Locale.«getDefault_Ljava_util_Locale_S_Category_Ljava_util_Locale».step_b0]
  refine ARun.callRet (requireNonNull_runs env h f) rfl ?_
  refine ARun.initOk (init_of ⟨_, rfl⟩ hR.category) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs, hc0, RetTy.proj,
    show decide (Ref.addr f = Ref.addr d) = false by simp; omega, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Locale.«getDefault_Ljava_util_Locale_S_Category_Ljava_util_Locale».step, GenHttp.java_util_Locale.«getDefault_Ljava_util_Locale_S_Category_Ljava_util_Locale».step_b14]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hR.locale) ?_
  simp only [Heap.withStatic, Heap.withStatics, hls, hl38, RetTy.proj, show (!decide (D = 0#32)) = true by simp [hD],
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Locale.«getDefault_Ljava_util_Locale_S_Category_Ljava_util_Locale».step, GenHttp.java_util_Locale.«getDefault_Ljava_util_Locale_S_Category_Ljava_util_Locale».step_b24]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hR.locale) ?_
  simp only [Heap.withStatic, Heap.withStatics, hls, hl34, RetTy.proj,
    show decide (Ref.addr loc = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Locale.«getDefault_Ljava_util_Locale_S_Category_Ljava_util_Locale».step, GenHttp.java_util_Locale.«getDefault_Ljava_util_Locale_S_Category_Ljava_util_Locale».step_b30]
  exact ARun.halt

/-- **`new Formatter()`**'s constructor on a new `Formatter` (`a`, `l`, `lastException` null): a new
    `StringBuilder` (at the heap's end) to append to, and the default locale for formatting. -/
theorem formatterInit_runs (env : Env) {h : Heap} {b loc f : Nat}
    (hb : h.get? b = some (.obj 3527 #[.ref .null, .ref .null, .ref .null])) (hL : LocaleReady h loc)
    (hf : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f))) (hr : SBReady h) :
    Runs (GenHttp.Prog env) (.invoke (.special 18195) [.ref (.addr b)] h)
      (.returned none ((sbMade h).put b (.obj 3527 #[.ref (.addr h.size), .ref (.addr loc), .ref .null]))) := by
  have hbl := get?_lt hb
  obtain ⟨cs, hcs, hc1⟩ := hf
  refine runs_special (GenHttp.java_util_Formatter.«new__V».at_prog env) rfl ((GenHttp.java_util_Formatter.«new__V».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter.«new__V».step, GenHttp.java_util_Formatter.«new__V».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hL.category) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs, hc1, RetTy.proj]
  refine ARun.callRet (getDefaultFormat env hL ⟨cs, hcs, hc1⟩) rfl ?_
  refine ARun.initOk (init_of ⟨_, rfl⟩ hr.sb) ?_
  refine ARun.callRet (sb_new (sbProg_http env) hr) rfl ?_
  have hbM : (sbMade h).get? b = some (.obj 3527 #[.ref .null, .ref .null, .ref .null]) := by
    rw [(sbMade_frame h).1.below b hbl]; exact hb
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (GenHttp.java_util_Formatter.«new_Ljava_util_LocaleLjava_lang_Appendable_V».at_prog env) rfl ((GenHttp.java_util_Formatter.«new_Ljava_util_LocaleLjava_lang_Appendable_V».correct _ _ _ _ _ _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter.«new_Ljava_util_LocaleLjava_lang_Appendable_V».step, GenHttp.java_util_Formatter.«new_Ljava_util_LocaleLjava_lang_Appendable_V».step_b0]
  refine ARun.callRet (runs_special (m := GenHttp.java_lang_Object.«new».method) rfl rfl ⟨1, rfl⟩) rfl ?_
  simp only [Heap.withObj, hbM, get?_put_self (show b < (sbMade h).size by rw [(sbMade_frame h).2]; omega), put_put]
  exact ARun.halt

/-! ### The list's iterator -/

theorem push_set {α : Type} (a : Array α) (o o' : α) : (a.push o).setIfInBounds a.size o' = a.push o' := by
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_setIfInBounds]
  by_cases hi : a.size = i
  · subst hi; simp
  · simp [hi, Array.getElem?_push, show ¬ i = a.size from fun e => hi e.symm]

theorem alloc_put_self (h : Heap) (o o' : HeapObj) : (h.alloc o).put h.size o' = h.alloc o' := by
  cases h; simp only [Heap.alloc, Heap.put, Heap.size, push_set]

/-- The fields of an `ArrayList.Itr`: `cursor`, `lastRet`, `expectedModCount`, the list. -/
abbrev itrOf (c lr emc : I32) (al : Nat) : Array Value := #[.int c, .int lr, .int emc, .ref (.addr al)]

/-- **`list.iterator()`** (through `List`) of an `ArrayList` whose `modCount` is `mc`: a new
    iterator at the heap's end, before the first element. -/
theorem iterator_runs (env : Env) {h : Heap} {al : Nat} {lf : Array Value} {mc : I32}
    (hal : h.get? al = some (.obj 3417 lf)) (hmc : lf[0]? = some (.int mc)) (hs : h.started 3419 = true) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3622 18983) [.ref (.addr al)] h)
      (.returned (some (.ref (.addr h.size))) (h.alloc (.obj 3419 (itrOf 0#32 (-1#32) mc al)))) := by
  have hall := get?_lt hal
  refine runs_interface_of_select hal rfl rfl (GenHttp.java_util_ArrayList.«iterator».at_prog env) rfl ((GenHttp.java_util_ArrayList.«iterator».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«iterator».step, GenHttp.java_util_ArrayList.«iterator».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hs) ?_
  rw [show (GenHttp.Prog env).fieldsOf 3419 = #[.int 0#32, .int 0#32, .int 0#32, .ref .null] by kernel_rfl]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  have hit : (h.alloc (.obj 3419 #[.int 0#32, .int 0#32, .int 0#32, .ref .null])).get? h.size =
      some (.obj 3419 #[.int 0#32, .int 0#32, .int 0#32, .ref .null]) := get?_alloc_self _ _
  have hal' : ∀ (X : Heap), X = (h.alloc (.obj 3419 #[.int 0#32, .int 0#32, .int 0#32, .ref .null])).put h.size
      (.obj 3419 #[.int 0#32, .int (-1#32), .int 0#32, .ref (.addr al)]) → X.get? al = some (.obj 3417 lf) := by
    intro X e; rw [e, get?_put_ne (by omega), get?_alloc_lt hall]; exact hal
  refine runs_special (GenHttp.java_util_ArrayList_S_Itr.«new».at_prog env) rfl ((GenHttp.java_util_ArrayList_S_Itr.«new».correct _ _ _ _ _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList_S_Itr.«new».step, GenHttp.java_util_ArrayList_S_Itr.«new».step_b0]
  refine ARun.callRet (requireNonNull_runs env _ al) rfl ?_
  simp only [Heap.withObj, hit]
  refine ARun.callRet (runs_special (m := GenHttp.java_lang_Object.«new».method) rfl rfl ⟨1, rfl⟩) rfl ?_
  simp only [Heap.withObj, Heap.withField, get?_put_self (show h.size < (h.alloc (.obj 3419 #[.int 0#32, .int 0#32, .int 0#32,
    .ref .null])).size by rw [size_alloc]; omega), put_put, RetTy.proj]
  simp only [show (#[.int 0#32, .int 0#32, .int 0#32, .ref .null] : Array Value).setIfInBounds 3 (.ref (.addr al)) =
      #[.int 0#32, .int 0#32, .int 0#32, .ref (.addr al)] from rfl,
    show (#[.int 0#32, .int 0#32, .int 0#32, .ref (.addr al)] : Array Value).setIfInBounds 1 (.int (-1#32)) =
      #[.int 0#32, .int (-1#32), .int 0#32, .ref (.addr al)] from rfl]
  simp only [show (#[.int 0#32, .int (-1#32), .int 0#32, .ref (.addr al)] : Array Value)[3]? = some (.ref (.addr al)) from rfl,
    RetTy.proj, hal' _ rfl, get?_alloc_lt hall, hal, hmc, get?_put_self (show h.size < (h.alloc (.obj 3419 #[.int 0#32, .int 0#32, .int 0#32,
    .ref .null])).size by rw [size_alloc]; omega), put_put, alloc_put_self]
  exact ARun.halt

/-- **`it.hasNext()`** (through `Iterator`): whether the cursor is not at the list's size. -/
theorem hasNext_runs (env : Env) {h : Heap} {it al : Nat} {lf : Array Value} {c lr emc k : I32}
    (hit : h.get? it = some (.obj 3419 (itrOf c lr emc al))) (hal : h.get? al = some (.obj 3417 lf))
    (hk : lf[2]? = some (.int k)) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3603 18762) [.ref (.addr it)] h)
      (.returned (some (.int ((bif decide (c = k) then 0#32 else 1#32) &&& 1#32))) h) := by
  refine runs_interface_of_select hit rfl (show (GenHttp.Prog env).select 3419 18762 = some 17043 by kernel_rfl)
    (GenHttp.java_util_ArrayList_S_Itr.«hasNext».at_prog env) rfl ((GenHttp.java_util_ArrayList_S_Itr.«hasNext».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList_S_Itr.«hasNext».step, GenHttp.java_util_ArrayList_S_Itr.«hasNext».step_b0, Heap.withField, Heap.withObj, hit, hal, hk, RetTy.proj,
    show (itrOf c lr emc al)[0]? = some (.int c) from rfl, show (itrOf c lr emc al)[3]? = some (.ref (.addr al)) from rfl]
  cases hck : decide (c = k)
  · simp only [Bool.cond_false]; refine ARun.jump ?_
    simp only [GenHttp.java_util_ArrayList_S_Itr.«hasNext».step, GenHttp.java_util_ArrayList_S_Itr.«hasNext».step_b6]; refine ARun.jump ?_
    simp only [GenHttp.java_util_ArrayList_S_Itr.«hasNext».step, GenHttp.java_util_ArrayList_S_Itr.«hasNext».step_b9]; exact ARun.halt
  · simp only [Bool.cond_true]; refine ARun.jump ?_
    simp only [GenHttp.java_util_ArrayList_S_Itr.«hasNext».step, GenHttp.java_util_ArrayList_S_Itr.«hasNext».step_b8]; refine ARun.jump ?_
    simp only [GenHttp.java_util_ArrayList_S_Itr.«hasNext».step, GenHttp.java_util_ArrayList_S_Itr.«hasNext».step_b9]; exact ARun.halt

/-- **`it.next()`** (through `Iterator`) with an element left: the element at the cursor; the cursor
    moves on, `lastRet` is the element's index. -/
theorem next_runs (env : Env) {h : Heap} {it al ea : Nat} {lf : Array Value} {arr : Array Ref} {lr mc : I32} {c k : Nat}
    (hit : h.get? it = some (.obj 3419 (itrOf (BitVec.ofNat 32 c) lr mc al))) (hal : h.get? al = some (.obj 3417 lf))
    (h0 : lf[0]? = some (.int mc)) (h1 : lf[1]? = some (.ref (.addr ea))) (hk : lf[2]? = some (.int (BitVec.ofNat 32 k)))
    (hea : h.get? ea = some (.rarr (.cls 0) arr)) (hck : c < k) (hca : c < arr.size) (hsz : arr.size < 2 ^ 31)
    (hks : k < 2 ^ 31) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3603 18763) [.ref (.addr it)] h)
      (.returned (some (.ref (arr.getD c .null)))
        (h.put it (.obj 3419 (itrOf (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 c) mc al)))) := by
  have hitl := get?_lt hit
  have hne : it ≠ ea := by intro e; rw [e, hea] at hit; cases hit
  refine runs_interface_of_select hit rfl (show (GenHttp.Prog env).select 3419 18763 = some 17044 by kernel_rfl)
    (GenHttp.java_util_ArrayList_S_Itr.«next».at_prog env) rfl ((GenHttp.java_util_ArrayList_S_Itr.«next».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList_S_Itr.«next».step, GenHttp.java_util_ArrayList_S_Itr.«next».step_b0]
  have hcf : Runs (GenHttp.Prog env) (.invoke (.virtual 17041) [.ref (.addr it)] h) (.returned none h) := by
    refine runs_virtual_of_select hit (show (GenHttp.Prog env).select 3419 17041 = some 17041 by kernel_rfl)
      (GenHttp.java_util_ArrayList_S_Itr.«checkForComodification».at_prog env) rfl ((GenHttp.java_util_ArrayList_S_Itr.«checkForComodification».correct _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_ArrayList_S_Itr.«checkForComodification».step, GenHttp.java_util_ArrayList_S_Itr.«checkForComodification».step_b0, Heap.withField, Heap.withObj, hit, hal, h0, RetTy.proj,
      show (itrOf (BitVec.ofNat 32 c) lr mc al)[3]? = some (.ref (.addr al)) from rfl,
      show (itrOf (BitVec.ofNat 32 c) lr mc al)[2]? = some (.int mc) from rfl, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_ArrayList_S_Itr.«checkForComodification».step, GenHttp.java_util_ArrayList_S_Itr.«checkForComodification».step_b10]
    exact ARun.halt
  refine ARun.callRet hcf rfl ?_
  have lt1 : BitVec.slt (BitVec.ofNat 32 c) (BitVec.ofNat 32 k) = true := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega), toInt_ofNat_small hks]; omega
  simp only [Heap.withField, Heap.withObj, hit, hal, hk, RetTy.proj, lt1, Bool.cond_true,
    show (itrOf (BitVec.ofNat 32 c) lr mc al)[0]? = some (.int (BitVec.ofNat 32 c)) from rfl,
    show (itrOf (BitVec.ofNat 32 c) lr mc al)[3]? = some (.ref (.addr al)) from rfl]
  refine ARun.jump ?_
  have lt2 : BitVec.slt (BitVec.ofNat 32 c) (BitVec.ofNat 32 arr.size) = true := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega), toInt_ofNat_small hsz]; omega
  simp only [GenHttp.java_util_ArrayList_S_Itr.«next».step, GenHttp.java_util_ArrayList_S_Itr.«next».step_b14, Heap.withField, Heap.withObj, hit, hal, h1, RetTy.proj, Heap.withArrLen, hea, lt2,
    Bool.cond_true, show (itrOf (BitVec.ofNat 32 c) lr mc al)[3]? = some (.ref (.addr al)) from rfl]
  refine ARun.jump ?_
  have hib : inBounds (BitVec.ofNat 32 c) arr.size = true := inBounds_ofNat c arr.size hca hsz
  simp only [GenHttp.java_util_ArrayList_S_Itr.«next».step, GenHttp.java_util_ArrayList_S_Itr.«next».step_b26, Heap.withObj, Heap.withRArr, hit, get?_put_self hitl, put_put,
    get?_put_ne (Ne.symm hne), hea, hib, Bool.cond_true]
  have e1 : BitVec.ofNat 32 c + 1#32 = BitVec.ofNat 32 (c + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have e2 : (BitVec.ofNat 32 c).toNat = c := by simp [BitVec.toNat_ofNat]; omega
  rw [e1, e2]
  exact ARun.halt

/-! ### The pieces' `index()` -/

/-- `index()` of a `FixedString` (through `FormatString`): -2, text. -/
theorem fixedIndex_runs (env : Env) {h : Heap} {f : Nat} {fs : Array Value} (hf : h.get? f = some (.obj 3531 fs)) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3536 18191) [.ref (.addr f)] h) (.returned (some (.int (-2#32))) h) := by
  refine runs_interface_of_select hf rfl (show (GenHttp.Prog env).select 3531 18191 = some 18112 by kernel_rfl)
    (GenHttp.java_util_Formatter_S_FixedString.«index».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FixedString.«index».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter_S_FixedString.«index».step, GenHttp.java_util_Formatter_S_FixedString.«index».step_b0]
  exact ARun.halt

/-- `index()` of a specifier (through `FormatString`): its `index` field. -/
theorem specIndex_runs (env : Env) {h : Heap} {f : Nat} {fs : Array Value} {i : I32} (hf : h.get? f = some (.obj 3533 fs))
    (hi : fs[0]? = some (.int i)) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3536 18191) [.ref (.addr f)] h) (.returned (some (.int i)) h) := by
  refine runs_interface_of_select hf rfl (show (GenHttp.Prog env).select 3533 18191 = some 18149 by kernel_rfl)
    (GenHttp.java_util_Formatter_S_FormatSpecifier.«index__I».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FormatSpecifier.«index__I».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter_S_FormatSpecifier.«index__I».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«index__I».step_b0, Heap.withField, Heap.withObj, hf, hi, RetTy.proj]
  exact ARun.halt

/-! ### Appending a range of a string to a builder -/

/-- `Preconditions.checkFromToIndex(from, to, length, f)` of a range within the length: `from`. -/
theorem checkFromTo_runs (env : Env) {h : Heap} (st en len : Nat) (hse : st ≤ en) (hel : en ≤ len) (hl : len < 2 ^ 31)
    (f : Ref) (hs : h.started 5466 = true) :
    Calls (GenHttp.Prog env) 5466 29288 [.int (BitVec.ofNat 32 st), .int (BitVec.ofNat 32 en), .int (BitVec.ofNat 32 len), .ref f] h
      (.returned (some (.int (BitVec.ofNat 32 st))) h) := by
  rw [GenHttp.jdk_internal_util_Preconditions.«checkFromToIndex».calls_iff env _ _ _ _ h hs]
  have a : BitVec.slt (BitVec.ofNat 32 st) 0#32 = false := by simp [BitVec.slt_eq_decide, toInt_ofNat_small (show st < 2 ^ 31 by omega)]
  have b : BitVec.slt (BitVec.ofNat 32 en) (BitVec.ofNat 32 st) = false := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show st < 2 ^ 31 by omega), toInt_ofNat_small (show en < 2 ^ 31 by omega)]; omega
  have c : BitVec.sle (BitVec.ofNat 32 en) (BitVec.ofNat 32 len) = true := by
    simp [BitVec.sle_eq_decide, toInt_ofNat_small hl, toInt_ofNat_small (show en < 2 ^ 31 by omega)]; omega
  simp only [AReaches, GenHttp.jdk_internal_util_Preconditions.«checkFromToIndex».step, GenHttp.jdk_internal_util_Preconditions.«checkFromToIndex».step_b0, a, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_Preconditions.«checkFromToIndex».step, GenHttp.jdk_internal_util_Preconditions.«checkFromToIndex».step_b2, b, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_Preconditions.«checkFromToIndex».step, GenHttp.jdk_internal_util_Preconditions.«checkFromToIndex».step_b5, c, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_Preconditions.«checkFromToIndex».step, GenHttp.jdk_internal_util_Preconditions.«checkFromToIndex».step_b14]
  exact ARun.halt

/-- `System.arraycopy(src, sp, dst, dp, n)` of byte arrays, within both. -/
theorem arraycopyAt_runs (env : Env) {h : Heap} (hsys : h.started 2322 = true) {s d : Nat} {a1 a2 : Array I32}
    (hs : h.get? s = some (.iarr .byte a1)) (hd : h.get? d = some (.iarr .byte a2)) (sp dp n : Nat)
    (hn1 : sp + n ≤ a1.size) (hn2 : dp + n ≤ a2.size) (h1 : a1.size < 2 ^ 31) (h2 : a2.size < 2 ^ 31) :
    Runs (GenHttp.Prog env) (.invoke (.static 2322 9952) [.ref (.addr s), .int (BitVec.ofNat 32 sp), .ref (.addr d),
        .int (BitVec.ofNat 32 dp), .int (BitVec.ofNat 32 n)] h)
      (.returned none (h.put d (.iarr .byte (copyWithin a1 sp a2 dp n)))) := by
  have hQ := sbProg_http env
  have hi := init_of hQ.system hsys
  obtain ⟨k, hk⟩ := hi
  refine ⟨k + 1 + 1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve]
  rw [run_mono_le _ hk (by omega)]
  simp only [thenOk]
  rw [show (GenHttp.Prog env).methods 9952 = some Gen.java_lang_System.«arraycopy».method from hQ.arraycopy]
  simp only [Gen.java_lang_System.«arraycopy».method, Bool.cond_true]
  rw [show (GenHttp.Prog env).native = nativeCall env GenHttp.refl from rfl, nativeCall_arraycopy]
  have hsn : (BitVec.ofNat 32 sp).toNat = sp := by simp [BitVec.toNat_ofNat]; omega
  have hdn : (BitVec.ofNat 32 dp).toNat = dp := by simp [BitVec.toNat_ofNat]; omega
  have hnn : (BitVec.ofNat 32 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
  have hr : copyInRange (BitVec.ofNat 32 sp) (BitVec.ofNat 32 dp) (BitVec.ofNat 32 n) a1.size a2.size = true := by
    simp only [copyInRange, hsn, hdn, hnn]
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show sp < 2 ^ 31 by omega), toInt_ofNat_small (show dp < 2 ^ 31 by omega),
      toInt_ofNat_small (show n < 2 ^ 31 by omega)]; omega
  simp [hs, hd, hr, hsn, hdn, hnn, NativeResult.keepDone]
  rfl

/-- `s.value()` of a string: its array. -/
theorem strValue_runs (env : Env) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32} (hf : StrFields h a va coder data) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 9678) [.ref (.addr a)] h) (.returned (some (.ref (.addr va))) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  refine runs_virtual_of_select hobj (show (GenHttp.Prog env).select 1 9678 = some 9678 by kernel_rfl)
    (GenHttp.java_lang_String.«value».at_prog env) rfl ((GenHttp.java_lang_String.«value».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_String.«value».step, GenHttp.java_lang_String.«value».step_b0, Heap.withField, Heap.withObj, hobj, h0, RetTy.proj]
  exact ARun.halt

/-- **`appendChars(value, LATIN1, count, s, off, end)`** of a `LATIN1` string: the bytes of `s`
    from `off` to `end` copied into `value` at `count`; `value` returned. -/
theorem appendChars_latin1 (env : Env) {h : Heap} {v a sva : Nat} {d data : Array I32} (hr : SBReady h)
    (hv : h.get? v = some (.iarr .byte d)) (hf : StrFields h a sva 0#32 data) (count off en : Nat)
    (hoe : off ≤ en) (hen : en ≤ data.size) (hroom : count + (en - off) ≤ d.size) (hd : d.size < 2 ^ 31) :
    Calls (GenHttp.Prog env) 2169 8260 [.ref (.addr v), .int 0#32, .int (BitVec.ofNat 32 count), .ref (.addr a),
        .int (BitVec.ofNat 32 off), .int (BitVec.ofNat 32 en)] h
      (.returned (some (.ref (.addr v))) (h.put v (.iarr .byte (copyWithin data off d count (en - off))))) := by
  have hQ := sbProg_http env
  have hs := hf.small
  rw [GenHttp.java_lang_AbstractStringBuilder.«appendChars_ABBILjava_lang_StringII_AB».calls_iff env _ _ _ _ _ _ h hr.asb]
  simp only [AReaches, GenHttp.java_lang_AbstractStringBuilder.«appendChars_ABBILjava_lang_StringII_AB».step, GenHttp.java_lang_AbstractStringBuilder.«appendChars_ABBILjava_lang_StringII_AB».step_b0]
  refine ARun.callRet (isLatin1B_calls hQ hr) rfl ?_
  simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«appendChars_ABBILjava_lang_StringII_AB».step, GenHttp.java_lang_AbstractStringBuilder.«appendChars_ABBILjava_lang_StringII_AB».step_b3]
  refine ARun.callRet (isLatin1_runs hQ.toStrProg hr.str hf) rfl ?_
  simp only [decide_true, Bool.cond_true, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«appendChars_ABBILjava_lang_StringII_AB».step, GenHttp.java_lang_AbstractStringBuilder.«appendChars_ABBILjava_lang_StringII_AB».step_b6]
  refine ARun.callRet (strValue_runs env hf) rfl ?_
  have esub : BitVec.ofNat 32 en - BitVec.ofNat 32 off = BitVec.ofNat 32 (en - off) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
  rw [esub]
  refine ARun.callRet (arraycopyAt_runs env hr.system hf.arr hv off count (en - off) (by omega) (by omega) hs hd) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«appendChars_ABBILjava_lang_StringII_AB».step, GenHttp.java_lang_AbstractStringBuilder.«appendChars_ABBILjava_lang_StringII_AB».step_b86]
  exact ARun.halt

/-- The third subject's program grows builders as the JDK does. -/
theorem sbGrowProg_http (env : Env) : SBGrowProg (GenHttp.Prog env) := by
  constructor
  case toSBProg => exact sbProg_http env
  all_goals first | rfl | exact ⟨_, rfl⟩

/-- `ArraysSupport.newLength(len, g, len + 2)` for a growth `g ≥ 1`: `len + max g (len + 2)`, when
    that is at most `softMax`. -/
theorem newLength_gen {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBGrowReady h) (L g : Nat) (hg : 1 ≤ g)
    (hL : L + max g (L + 2) ≤ softMax) :
    Calls Q 5452 Gen.jdk_internal_util_ArraysSupport.«newLength».id
      [.int (BitVec.ofNat 32 L), .int (BitVec.ofNat 32 g), .int (BitVec.ofNat 32 L + 2#32)] h
      (.returned (some (.int (BitVec.ofNat 32 (L + max g (L + 2))))) h) := by
  have hL' : L + max g (L + 2) ≤ 2147483639 := hL
  rw [Gen.jdk_internal_util_ArraysSupport.«newLength».calls_iff_of Q _ _ _ h (glue hQ.newLength hQ.arraysSupport hr.support)]
  simp only [AReaches, Gen.jdk_internal_util_ArraysSupport.«newLength».step, Gen.jdk_internal_util_ArraysSupport.«newLength».step_b0]
  refine ARun.callRet (max_int hQ _ _ hr.math) rfl ?_
  have e2 : BitVec.ofNat 32 L + 2#32 = BitVec.ofNat 32 (L + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have hm : (bif BitVec.slt (BitVec.ofNat 32 g) (BitVec.ofNat 32 (L + 2)) then BitVec.ofNat 32 (L + 2) else BitVec.ofNat 32 g) =
      BitVec.ofNat 32 (max g (L + 2)) := by
    cases hc : BitVec.slt (BitVec.ofNat 32 g) (BitVec.ofNat 32 (L + 2))
    · simp only [Bool.cond_false]; simp [BitVec.slt_eq_decide, toInt_ofNat_small (show g < 2 ^ 31 by omega),
        toInt_ofNat_small (show L + 2 < 2 ^ 31 by omega)] at hc
      congr 1; omega
    · simp only [Bool.cond_true]; simp [BitVec.slt_eq_decide, toInt_ofNat_small (show g < 2 ^ 31 by omega),
        toInt_ofNat_small (show L + 2 < 2 ^ 31 by omega)] at hc
      congr 1; omega
  have e3 : BitVec.ofNat 32 L + BitVec.ofNat 32 (max g (L + 2)) = BitVec.ofNat 32 (L + max g (L + 2)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have hpos : BitVec.sle (BitVec.ofNat 32 (L + max g (L + 2))) 0#32 = false := by
    simp only [BitVec.sle_eq_decide, toInt_ofNat_small (show L + max g (L + 2) < 2 ^ 31 by omega)]; simp; omega
  have hsm : BitVec.slt (2147483639#32 : I32) (BitVec.ofNat 32 (L + max g (L + 2))) = false := by
    simp only [BitVec.slt_eq_decide, toInt_ofNat_small (show L + max g (L + 2) < 2 ^ 31 by omega)]
    simp only [show (2147483639#32 : I32).toInt = 2147483639 by decide]; simp; omega
  simp only [e2, hm, e3, hpos, Bool.cond_false]
  refine ARun.jump ?_
  simp only [Gen.jdk_internal_util_ArraysSupport.«newLength».step, Gen.jdk_internal_util_ArraysSupport.«newLength».step_b9, hsm,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [Gen.jdk_internal_util_ArraysSupport.«newLength».step, Gen.jdk_internal_util_ArraysSupport.«newLength».step_b12]
  exact ARun.halt

/-- `newCapacity(value, LATIN1, m)` of an array of `len < m` bytes: `len + max (m - len) (len + 2)`. -/
theorem newCapacity_gen {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBGrowReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (m : Nat) (hm : data.size < m)
    (hL : data.size + max (m - data.size) (data.size + 2) ≤ softMax) :
    Calls Q 2169 Gen.java_lang_AbstractStringBuilder.«newCapacity».id [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 m)] h
      (.returned (some (.int (BitVec.ofNat 32 (data.size + max (m - data.size) (data.size + 2))))) h) := by
  have hL' : data.size + max (m - data.size) (data.size + 2) ≤ 2147483639 := hL
  rw [Gen.java_lang_AbstractStringBuilder.«newCapacity».calls_iff_of Q _ _ _ h (glue hQ.newCap hQ.abstractStringBuilder hr.asb)]
  simp only [AReaches, Gen.java_lang_AbstractStringBuilder.«newCapacity».step, Gen.java_lang_AbstractStringBuilder.«newCapacity».step_b0,
    Heap.withArrLen, harr]
  have hz : ((0#32 : I32) &&& 31#32) = 0#32 := by decide
  have e1 : (BitVec.ofNat 32 m <<< ((0#32 : I32) &&& 31#32)) - BitVec.ofNat 32 data.size = BitVec.ofNat 32 (m - data.size) := by
    rw [hz]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
  have e2 : BitVec.ofNat 32 data.size + (2#32 <<< ((0#32 : I32) &&& 31#32)) = BitVec.ofNat 32 data.size + 2#32 := by
    rw [hz]; rfl
  rw [e1, e2]
  refine ARun.callRet (newLength_gen hQ hr data.size (m - data.size) (by omega) hL) rfl ?_
  have hne : decide (BitVec.ofNat 32 (data.size + max (m - data.size) (data.size + 2)) = 2147483647#32) = false := by
    apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
  simp only [hne, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [Gen.java_lang_AbstractStringBuilder.«newCapacity».step, Gen.java_lang_AbstractStringBuilder.«newCapacity».step_b28, hz]
  simp
  exact ARun.halt

/-- `ensureCapacitySameCoder(value, LATIN1, m)` with room (`m` at most the length): `value`. -/
theorem ensureSame_room (env : Env) {h : Heap} {va : Nat} {data : Array I32} (hr : SBReady h)
    (harr : h.get? va = some (.iarr .byte data)) (m : Nat) (hm : m ≤ data.size) (hs : data.size < 2 ^ 31) :
    Calls (GenHttp.Prog env) 2169 8272 [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 m)] h
      (.returned (some (.ref (.addr va))) h) := by
  rw [GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».calls_iff env _ _ _ h hr.asb]
  have hz : ((0#32 : I32) &&& 31#32) = 0#32 := by decide
  have e : BitVec.sle (BitVec.ofNat 32 m - BitVec.sshiftRight (BitVec.ofNat 32 data.size) (BitVec.toNat ((0#32 : I32) &&& 31#32)))
      0#32 = true := by
    rw [hz]; simp only [BitVec.toNat_zero, BitVec.sshiftRight_zero]
    rw [show BitVec.ofNat 32 m - BitVec.ofNat 32 data.size = -(BitVec.ofNat 32 (data.size - m)) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_neg]; omega]
    rw [BitVec.sle_eq_decide, BitVec.toInt_neg_of_ne_intMin (by
      intro hc; have := congrArg BitVec.toNat hc; simp [BitVec.toNat_ofNat, BitVec.intMin] at this; omega)]
    simp [toInt_ofNat_small (show data.size - m < 2 ^ 31 by omega)]
  simp only [AReaches, GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».step, GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».step_b0, Heap.withArrLen, harr, e, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».step, GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».step_b18]
  exact ARun.halt

/-- `ensureCapacitySameCoder(value, LATIN1, m)` without room: a new array (at the heap's end) of
    `len + max (m - len) (len + 2)` bytes that begins with the old ones. -/
theorem ensureSame_grow (env : Env) {h : Heap} {va : Nat} {data : Array I32} (hr : SBGrowReady h)
    (harr : h.get? va = some (.iarr .byte data)) (m : Nat) (hm : data.size < m)
    (hL : data.size + max (m - data.size) (data.size + 2) ≤ softMax) :
    Calls (GenHttp.Prog env) 2169 8272 [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 m)] h
      (.returned (some (.ref (.addr h.size))) (copiedOf h data (data.size + max (m - data.size) (data.size + 2)))) := by
  have hL' : data.size + max (m - data.size) (data.size + 2) ≤ 2147483639 := hL
  rw [GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».calls_iff env _ _ _ h hr.asb]
  have hz : ((0#32 : I32) &&& 31#32) = 0#32 := by decide
  have e : BitVec.sle (BitVec.ofNat 32 m - BitVec.sshiftRight (BitVec.ofNat 32 data.size) (BitVec.toNat ((0#32 : I32) &&& 31#32)))
      0#32 = false := by
    rw [hz]; simp only [BitVec.toNat_zero, BitVec.sshiftRight_zero]
    rw [show BitVec.ofNat 32 m - BitVec.ofNat 32 data.size = BitVec.ofNat 32 (m - data.size) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega]
    simp [BitVec.sle_eq_decide, toInt_ofNat_small (show m - data.size < 2 ^ 31 by omega)]; omega
  simp only [AReaches, GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».step, GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».step_b0, Heap.withArrLen, harr, e, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».step, GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».step_b9]
  refine ARun.callRet (newCapacity_gen (sbGrowProg_http env) hr harr m hm hL) rfl ?_
  rw [hz, show BitVec.ofNat 32 (data.size + max (m - data.size) (data.size + 2)) <<< (0#32 : I32) =
    BitVec.ofNat 32 (data.size + max (m - data.size) (data.size + 2)) by simp]
  refine ARun.callRet (copyOf_calls (sbGrowProg_http env) hr.toSBReady harr _ (by omega) (by omega)) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».step, GenHttp.java_lang_AbstractStringBuilder.«ensureCapacitySameCoder».step_b18]
  exact ARun.halt

/-- A copy of `len` elements from `sp` into `dst` at `dp`: those elements, and `dst` elsewhere. -/
theorem copyWithin_at {α : Type} (src dst : Array α) (sp dp len i : Nat) (hl : sp + len ≤ src.size) (hd : dp + len ≤ dst.size) :
    (copyWithin src sp dst dp len)[i]? = if dp ≤ i ∧ i < dp + len then src[sp + (i - dp)]? else dst[i]? := by
  induction len with
  | zero => simp [copyWithin]; omega
  | succ k ih =>
    have ih := ih (by omega) (by omega)
    unfold copyWithin at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Array.getElem?_eq_getElem (show sp + k < src.size by omega)]
    simp only []
    rw [Array.getElem?_setIfInBounds]
    by_cases hik : dp + k = i
    · subst hik
      rw [foldl_size _ (fun acc j => by split <;> simp)]
      simp [show dp + k < dst.size by omega, Array.getElem?_eq_getElem (show sp + k < src.size by omega)]
    · simp only [hik, ite_false]
      rw [ih]
      by_cases h1 : dp ≤ i ∧ i < dp + k
      · simp [h1, show dp ≤ i ∧ i < dp + (k + 1) by omega]
      · have : ¬ (dp ≤ i ∧ i < dp + (k + 1)) := by omega
        simp [h1, this]

/-- `s.length()` of a `LATIN1` string called through `CharSequence`: its length. -/
theorem csLength_runs (env : Env) {h : Heap} {a va : Nat} {data : Array I32} (hr : StringReady h)
    (hf : StrFields h a va 0#32 data) :
    Runs (GenHttp.Prog env) (.invoke (.interface 2182 8360) [.ref (.addr a)] h)
      (.returned (some (.int (BitVec.ofNat 32 data.size))) h) := by
  have hQ := strProg_http env
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  refine runs_interface_of_select hobj rfl (show (GenHttp.Prog env).select 1 8360 = some 9643 by kernel_rfl) hQ.length rfl
    ((Gen.java_lang_String.«length».correct _ _ h _).2 ?_)
  simp only [AReaches, Gen.java_lang_String.«length».step, Gen.java_lang_String.«length».step_b0, Heap.withField, Heap.withObj,
    hobj, h0, RetTy.proj, Heap.withArrLen, hf.arr]
  refine ARun.callRet (coder_runs hQ hr hf) rfl ?_
  have : BitVec.sshiftRight (BitVec.ofNat 32 data.size) (BitVec.toNat ((0#32 : I32) &&& 31#32)) = BitVec.ofNat 32 data.size := by
    simp
  simp only [this, decide_true, Bool.cond_true]
  exact ARun.halt

/-- **`AbstractStringBuilder.append(s, start, end)`** of a range of a `LATIN1` string to a `LATIN1`
    builder with room for it: the bytes copied into the builder's array after its characters;
    `count` grows by the range's length. -/
theorem asbAppendRange_room (env : Env) {h : Heap} {b va a sva : Nat} {fs : Array Value} {d data : Array I32}
    {cs : List Nat} (hr : SBReady h)
    (hb : h.get? b = some (.obj 2314 fs)) (hf0 : fs[0]? = some (.ref (.addr va))) (hf1 : fs[1]? = some (.int 0#32))
    (hf3 : fs[3]? = some (.int (BitVec.ofNat 32 cs.length)))
    (hv : h.get? va = some (.iarr .byte d)) (hf : StrFields h a sva 0#32 data) (st en : Nat) (hse : st ≤ en)
    (hen : en ≤ data.size) (hroom : cs.length + (en - st) ≤ d.size) (hd : d.size < 2 ^ 31)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f)) :
    Runs (GenHttp.Prog env) (.invoke (.special 8253) [.ref (.addr b), .ref (.addr a), .int (BitVec.ofNat 32 st),
        .int (BitVec.ofNat 32 en)] h)
      (.returned (some (.ref (.addr b)))
        (((h.put va (.iarr .byte (copyWithin data st d cs.length (en - st)))).put b
          (.obj 2314 (fs.setIfInBounds 3 (.int (BitVec.ofNat 32 cs.length + BitVec.ofNat 32 (en - st)))))).put b
          (.obj 2314 ((fs.setIfInBounds 3 (.int (BitVec.ofNat 32 cs.length + BitVec.ofNat 32 (en - st)))).setIfInBounds 0
            (.ref (.addr va)))))) := by
  obtain ⟨ps, hps, f, hp2⟩ := hpre
  have hs := hf.small
  have hbv : b ≠ va := by intro e; rw [e, hv] at hb; cases hb
  have hvl := get?_lt hv
  have hbl := get?_lt hb
  refine runs_special (GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».at_prog env) rfl ((GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step_b0, show decide (Ref.addr a = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step_b4]
  refine ARun.callRet (csLength_runs env hr.str hf) rfl ?_
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hps])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hps, hp2, RetTy.proj]
  refine ARun.callRet (checkFromTo_runs env st en data.size hse hen hs f (by simp [Heap.started, hps])) rfl ?_
  simp only [Heap.withField, Heap.withObj, hb, hf1, hf3, hf0, RetTy.proj]
  have esub : BitVec.ofNat 32 cs.length + (BitVec.ofNat 32 en - BitVec.ofNat 32 st) =
      BitVec.ofNat 32 (cs.length + (en - st)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_add]; omega
  rw [esub]
  refine ARun.callRet (ensureSame_room env hr hv _ hroom hd) rfl ?_
  have hsub : (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true := by kernel_rfl
  obtain ⟨sfs, so, -, -⟩ := hf.obj
  simp only [Heap.withAssignable, Heap.tyOf?, so, hsub, Bool.cond_true, show decide ((1#32 : I32) = 0#32) = false by decide,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step_b32, Heap.withAssignable, Heap.tyOf?, so, hsub, Bool.cond_true]
  refine ARun.callRet (appendChars_latin1 env hr hv hf cs.length st en hse hen hroom hd) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step_b50, decide_true, Bool.cond_true]
  refine ARun.jump ?_
  have esub2 : BitVec.ofNat 32 en - BitVec.ofNat 32 st = BitVec.ofNat 32 (en - st) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step_b57, Heap.withObj, get?_put_ne hbv, hb, esub2]
  rw [get?_put_self (by rw [size_put]; exact hbl)]
  exact ARun.halt

/-- As `asbAppendRange_room`, on a builder without room for the range: its array is first
    replaced by a new one (at the heap's end) of `len + max (m - len) (len + 2)` bytes, `m` the
    length needed, that begins with the old bytes. -/
theorem asbAppendRange_grow (env : Env) {h : Heap} {b va a sva : Nat} {fs : Array Value} {d data : Array I32}
    {cs : List Nat} (hr : SBGrowReady h)
    (hb : h.get? b = some (.obj 2314 fs)) (hf0 : fs[0]? = some (.ref (.addr va))) (hf1 : fs[1]? = some (.int 0#32))
    (hf3 : fs[3]? = some (.int (BitVec.ofNat 32 cs.length)))
    (hv : h.get? va = some (.iarr .byte d)) (hf : StrFields h a sva 0#32 data) (st en : Nat) (hse : st ≤ en)
    (hen : en ≤ data.size) (hgrow : d.size < cs.length + (en - st)) (hcs : cs.length ≤ d.size)
    (hL : d.size + max (cs.length + (en - st) - d.size) (d.size + 2) ≤ softMax)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f)) :
    Runs (GenHttp.Prog env) (.invoke (.special 8253) [.ref (.addr b), .ref (.addr a), .int (BitVec.ofNat 32 st),
        .int (BitVec.ofNat 32 en)] h)
      (.returned (some (.ref (.addr b)))
        ((((copiedOf h d (d.size + max (cs.length + (en - st) - d.size) (d.size + 2))).put h.size
          (.iarr .byte (copyWithin data st (copyWithin d 0 (Array.replicate (d.size + max (cs.length + (en - st) - d.size)
            (d.size + 2)) 0#32) 0 d.size) cs.length (en - st)))).put b
          (.obj 2314 (fs.setIfInBounds 3 (.int (BitVec.ofNat 32 cs.length + BitVec.ofNat 32 (en - st)))))).put b
          (.obj 2314 ((fs.setIfInBounds 3 (.int (BitVec.ofNat 32 cs.length + BitVec.ofNat 32 (en - st)))).setIfInBounds 0
            (.ref (.addr h.size)))))) := by
  have hL' : d.size + max (cs.length + (en - st) - d.size) (d.size + 2) ≤ 2147483639 := hL
  obtain ⟨ps, hps, f, hp2⟩ := hpre
  have hs := hf.small
  have hbv : b ≠ va := by intro e; rw [e, hv] at hb; cases hb
  have hvl := get?_lt hv
  have hbl := get?_lt hb
  refine runs_special (GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».at_prog env) rfl ((GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step_b0, show decide (Ref.addr a = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step_b4]
  refine ARun.callRet (csLength_runs env hr.str hf) rfl ?_
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hps])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hps, hp2, RetTy.proj]
  refine ARun.callRet (checkFromTo_runs env st en data.size hse hen hs f (by simp [Heap.started, hps])) rfl ?_
  simp only [Heap.withField, Heap.withObj, hb, hf1, hf3, hf0, RetTy.proj]
  have esub : BitVec.ofNat 32 cs.length + (BitVec.ofNat 32 en - BitVec.ofNat 32 st) =
      BitVec.ofNat 32 (cs.length + (en - st)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_add]; omega
  rw [esub]
  refine ARun.callRet (ensureSame_grow env hr hv _ hgrow hL) rfl ?_
  obtain ⟨N, eN⟩ : ∃ y, y = d.size + max (cs.length + (en - st) - d.size) (d.size + 2) := ⟨_, rfl⟩
  rw [← eN]
  have hC : (copiedOf h d N).get? h.size = some (.iarr .byte (copyWithin d 0 (Array.replicate N 0#32) 0 d.size)) := by
    simp only [copiedOf]; exact get?_put_self (by simp [size_alloc])
  have hCs : (copyWithin d 0 (Array.replicate N 0#32) 0 d.size).size = N := by rw [cw_size]; simp
  have kC : ∀ x, x < h.size → (copiedOf h d N).get? x = h.get? x := fun x hx => by
    simp only [copiedOf]; rw [get?_put_ne (by omega), get?_alloc_lt hx]
  have hfC : StrFields (copiedOf h d N) a sva 0#32 data := by
    obtain ⟨sfs', so', s0', s1'⟩ := hf.obj
    exact ⟨⟨sfs', by rw [kC _ (get?_lt so')]; exact so', s0', s1'⟩, by rw [kC _ (get?_lt hf.arr)]; exact hf.arr, hf.coder01,
      hf.small, hf.even⟩
  have hrC : SBReady (copiedOf h d N) := hr.toSBReady.of_statics (by simp [copiedOf]) (by simp [copiedOf])
  have hsub : (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true := by kernel_rfl
  obtain ⟨sfs, so, -, -⟩ := hfC.obj
  simp only [Heap.withAssignable, Heap.tyOf?, so, hsub, Bool.cond_true, show decide ((1#32 : I32) = 0#32) = false by decide,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step_b32, Heap.withAssignable, Heap.tyOf?, so, hsub, Bool.cond_true]
  refine ARun.callRet (appendChars_latin1 env hrC hC hfC cs.length st en hse hen (by rw [hCs]; omega) (by rw [hCs]; omega)) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step_b50, decide_true, Bool.cond_true]
  refine ARun.jump ?_
  have esub2 : BitVec.ofNat 32 en - BitVec.ofNat 32 st = BitVec.ofNat 32 (en - st) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step,
    GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_AbstractStringBuilder».step_b57,
    Heap.withObj, get?_put_ne (show b ≠ h.size by omega), kC _ hbl, get?_alloc_lt hbl, hb, esub2]
  rw [get?_put_self (by simp [copiedOf, size_put, size_alloc]; omega)]
  exact ARun.halt

/-- `Appendable.append(s, start, end)` on a `StringBuilder`: its bridge methods call
    `AbstractStringBuilder.append(s, start, end)`. -/
theorem appendRange_bridge (env : Env) {h H : Heap} {b : Nat} {fs : Array Value} (hb : h.get? b = some (.obj 2314 fs))
    (s : Ref) (st en : I32)
    (hrun : Runs (GenHttp.Prog env) (.invoke (.special 8253) [.ref (.addr b), .ref s, .int st, .int en] h)
      (.returned (some (.ref (.addr b))) H)) :
    Runs (GenHttp.Prog env) (.invoke (.interface 2170 8305) [.ref (.addr b), .ref s, .int st, .int en] h)
      (.returned (some (.ref (.addr b))) H) := by
  refine runs_interface_of_select hb rfl (show (GenHttp.Prog env).select 2314 8305 = some 9739 by kernel_rfl)
    (GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_Appendable».at_prog env) rfl ((GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_Appendable».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_Appendable».step, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_Appendable».step_b0]
  refine ARun.callRet (rv := some (.ref (.addr b))) ?_ rfl ARun.halt
  refine runs_virtual_of_select hb (show (GenHttp.Prog env).select 2314 9740 = some 9740 by kernel_rfl)
    (GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_StringBuilder».at_prog env) rfl ((GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_StringBuilder».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_StringBuilder».step, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequenceII_Ljava_lang_StringBuilder».step_b0]
  exact ARun.callRet hrun rfl ARun.halt

/-- A byte as the JDK's strings store it is the sign extension of its unsigned value. -/
theorem byte_canon (x : I32) (hx : BitVec.signExtend 32 (BitVec.setWidth 8 x) = x) :
    BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 (x.toNat % 256))) = x := by
  have : BitVec.setWidth 8 (BitVec.ofNat 32 (x.toNat % 256)) = BitVec.setWidth 8 x := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [this, hx]

/-- The array after a range of a string's bytes is copied after a builder's characters: the
    builder's characters, then the range's, each as the JDK stores it. -/
theorem contents_after {D data : Array I32} {cs : List Nat} {st len : Nat} (hbv : ByteVals data)
    (hD : ∀ (i : Nat) (hi : i < cs.length), D[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i]))))
    (hl : st + len ≤ data.size) (hd : cs.length + len ≤ D.size) :
    ∀ (i : Nat) (hi : i < (cs ++ lineFrom data st len).length),
      (copyWithin data st D cs.length len)[i]? =
        some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 (cs ++ lineFrom data st len)[i]))) := by
  intro i hi
  simp only [List.length_append, lineFrom_length] at hi
  rw [copyWithin_at _ _ _ _ _ _ hl hd]
  by_cases hc : i < cs.length
  · rw [if_neg (by omega), hD i hc, List.getElem_append_left hc]
  · rw [if_pos (by omega), List.getElem_append_right (by omega)]
    simp only [lineFrom, List.getElem_map, List.getElem_range, ubyte]
    rw [Array.getElem?_eq_getElem (by omega)]
    have hmem : data[st + (i - cs.length)]'(by omega) ∈ data.toList := by
      rw [Array.mem_toList_iff]; exact Array.getElem_mem _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      byte_canon _ (hbv _ hmem)]

/-- **`builder.append(s, start, end)`** (through `Appendable`) of a range of a `LATIN1` string to a
    `LATIN1` builder of any capacity: the builder holds its characters, then the range's; its
    array is the same when it had room, a new one at the heap's end otherwise. Below the heap's
    old end only the builder and its old array may change. -/
theorem sbc_appendRange (env : Env) {h : Heap} {b va cap a sva : Nat} {cs : List Nat} {data : Array I32}
    (hr : SBGrowReady h) (hsb : SBC h b va cs cap) (hf : StrFields h a sva 0#32 data) (hbv : ByteVals data)
    (st en : Nat) (hse : st ≤ en) (hen : en ≤ data.size)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hL : cap + max (cs.length + (en - st) - cap) (cap + 2) ≤ softMax) :
    ∃ h' va' cap', Runs (GenHttp.Prog env) (.invoke (.interface 2170 8305) [.ref (.addr b), .ref (.addr a),
        .int (BitVec.ofNat 32 st), .int (BitVec.ofNat 32 en)] h) (.returned (some (.ref (.addr b))) h') ∧
      SBC h' b va' (cs ++ lineFrom data st (en - st)) cap' ∧ cap' ≤ max (cs.length + (en - st)) (2 * cap + 2) ∧ (va' = va ∨ h.size ≤ va') ∧ h.size ≤ h'.size ∧
      (∀ x, x < h.size → x ≠ b → x ≠ va → h'.get? x = h.get? x) ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  obtain ⟨d, harr, hcap, hdata⟩ := hsb.arr
  have hfits := hsb.fits
  have hsm : cap ≤ 2147483639 := hsb.small
  have hL' : cap + max (cs.length + (en - st) - cap) (cap + 2) ≤ 2147483639 := hL
  have hbv' : b ≠ va := hsb.ne
  have hbl := get?_lt hobj
  have hvl := get?_lt harr
  have hlenl : (cs ++ lineFrom data st (en - st)).length = cs.length + (en - st) := by simp [lineFrom_length]
  have hchars : ∀ c ∈ cs ++ lineFrom data st (en - st), c < 256 := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hsb.chars c hc
    · simp only [lineFrom, List.mem_map, List.mem_range] at hc
      obtain ⟨j, -, rfl⟩ := hc; simp only [ubyte]; omega
  have hcnt : BitVec.ofNat 32 cs.length + BitVec.ofNat 32 (en - st) = BitVec.ofNat 32 (cs ++ lineFrom data st (en - st)).length := by
    rw [hlenl]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  by_cases hroom : cs.length + (en - st) ≤ cap
  · have hrun := asbAppendRange_room env hr.toSBReady hobj hf0 hf1 hf3 harr hf st en hse hen (by omega) (by omega) hpre
    rw [put_put] at hrun
    refine ⟨_, va, cap, appendRange_bridge env hobj _ _ _ hrun, ⟨⟨_, get?_put_self (by simp [size_put]; exact hbl),
      by simp [hfs4], by simp [hfs4], by simp [Array.getElem?_setIfInBounds, hf1], by simp [Array.getElem?_setIfInBounds, hfs4, hcnt]⟩,
      ⟨_, by rw [get?_put_ne (Ne.symm hbv')]; exact get?_put_self hvl, by rw [Specs.JDKSubstring.copyWithin_size, hcap], ?_⟩,
      by rw [hlenl]; exact hroom, hsb.small, hchars, hbv'⟩, by omega, Or.inl rfl, by simp [size_put], ?_, rfl, rfl, rfl, rfl⟩
    · exact contents_after hbv hdata (by omega) (by omega)
    · intro x _ hxb hxv; rw [get?_put_ne hxb, get?_put_ne hxv]
  · have hrun := asbAppendRange_grow env hr hobj hf0 hf1 hf3 harr hf st en hse hen (by omega) (by omega)
      (by rw [hcap]; exact hL) hpre
    rw [put_put, hcap] at hrun
    obtain ⟨N, eN⟩ : ∃ y, y = cap + max (cs.length + (en - st) - cap) (cap + 2) := ⟨_, rfl⟩
    rw [← eN] at hrun
    have hCs : (copyWithin d 0 (Array.replicate N 0#32) 0 cap).size = N := by rw [Specs.JDKSubstring.copyWithin_size]; simp
    have hsC : (copiedOf h d N).size = h.size + 1 := by simp [copiedOf, size_put, size_alloc]
    refine ⟨_, h.size, N, appendRange_bridge env hobj _ _ _ hrun, ⟨⟨_, get?_put_self (by rw [size_put, hsC]; omega),
      by simp [hfs4], by simp [hfs4], by simp [Array.getElem?_setIfInBounds, hf1], by simp [Array.getElem?_setIfInBounds, hfs4, hcnt]⟩,
      ⟨_, by rw [get?_put_ne (by omega)]; exact get?_put_self (by rw [hsC]; omega), by rw [Specs.JDKSubstring.copyWithin_size, hCs], ?_⟩,
      by rw [hlenl]; omega, by rw [eN]; exact hL, hchars, by omega⟩, by rw [eN]; omega, Or.inr (Nat.le_refl _), by simp [size_put, size_alloc], ?_, ?_, ?_, ?_, ?_⟩
    · refine contents_after hbv ?_ (by omega) (by rw [hCs]; omega)
      intro i hi
      rw [← hcap, copyWithin_getElem? _ _ _ _ (by omega) (by simp; omega), if_pos (by omega)]
      exact hdata i hi
    · intro x hx hxb _
      rw [get?_put_ne hxb, get?_put_ne (by omega)]; simp only [copiedOf]; rw [get?_put_ne (by omega), get?_alloc_lt hx]
    · rfl
    · rfl
    · rfl
    · rfl

/-- **`FixedString.print(fmt, arg, l)`** (through `FormatString`): the format's text from `start`
    to `end` appended to the formatter's builder. -/
theorem fixedPrint_runs (env : Env) {h : Heap} {f fmt b va cap a sva : Nat} {cs : List Nat} {data : Array I32}
    {ffs : Array Value} {st en : Nat} (arg l : Ref)
    (hfx : h.get? f = some (.obj 3531 (fixedOf a st en))) (hfm : h.get? fmt = some (.obj 3527 ffs))
    (hfa : ffs[0]? = some (.ref (.addr b)))
    (hr : SBGrowReady h) (hsb : SBC h b va cs cap) (hf : StrFields h a sva 0#32 data) (hbv : ByteVals data)
    (hse : st ≤ en) (hen : en ≤ data.size)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hL : cap + max (cs.length + (en - st) - cap) (cap + 2) ≤ softMax) :
    ∃ h' va' cap', Runs (GenHttp.Prog env) (.invoke (.interface 3536 18192) [.ref (.addr f), .ref (.addr fmt), .ref arg, .ref l] h)
        (.returned none h') ∧
      SBC h' b va' (cs ++ lineFrom data st (en - st)) cap' ∧ cap' ≤ max (cs.length + (en - st)) (2 * cap + 2) ∧ (va' = va ∨ h.size ≤ va') ∧ h.size ≤ h'.size ∧
      (∀ x, x < h.size → x ≠ b → x ≠ va → h'.get? x = h.get? x) ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  obtain ⟨h', va', cap', hrun, hsb', hc', hva', hsz, hk, hst, hdn, hmi, hstr⟩ := sbc_appendRange env hr hsb hf hbv st en hse hen hpre hL
  refine ⟨h', va', cap', ?_, hsb', hc', hva', hsz, hk, hst, hdn, hmi, hstr⟩
  refine runs_interface_of_select hfx rfl (show (GenHttp.Prog env).select 3531 18192 = some 18113 by kernel_rfl)
    (GenHttp.java_util_Formatter_S_FixedString.«print».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FixedString.«print».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter_S_FixedString.«print».step, GenHttp.java_util_Formatter_S_FixedString.«print».step_b0, Heap.withField, Heap.withObj, hfm, hfa, hfx, RetTy.proj,
    show (fixedOf a st en)[0]? = some (.ref (.addr a)) from rfl, show (fixedOf a st en)[1]? = some (.int (BitVec.ofNat 32 st)) from rfl,
    show (fixedOf a st en)[2]? = some (.int (BitVec.ofNat 32 en)) from rfl]
  exact ARun.callRet hrun rfl ARun.halt

/-- `needsNewBuffer(value, LATIN1, n, LATIN1)` for any `n`: whether `n` exceeds the length. -/
theorem needsNewBuffer_gen {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (hsz : data.size < 2 ^ 30) (n : Nat) (hn : n < 2 ^ 30) :
    Calls Q 2169 Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».id
      [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 n), .int 0#32] h
      (.returned (some (.int (bif decide (data.size < n) then 1#32 else 0#32))) h) := by
  rw [Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».calls_iff_of Q _ _ _ _ h (glue hQ.toSBProg.needsNewBuffer hQ.toSBProg.abstractStringBuilder hr.asb)]
  simp only [AReaches, Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step,
    Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step_b0, decide_true, Bool.not_true, Bool.cond_false]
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
    simp only [Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step, Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step_b8,
      Heap.withArrLen, harr, hnl, hsv, hlc, Bool.cond_true, hg, decide_true]
    refine ARun.jump ?_
    simp only [Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step, Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step_b18]
    refine ARun.jump ?_
    simp only [Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step, Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step_b21]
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
    simp only [Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step, Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step_b8,
      Heap.withArrLen, harr, hnl, hsv, hlc, Bool.cond_false, hg, decide_false]
    refine ARun.jump ?_
    simp only [Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step, Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step_b14,
      hl0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step, Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step_b20]
    refine ARun.jump ?_
    simp only [Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step, Gen.java_lang_AbstractStringBuilder.«needsNewBuffer».step_b21]
    exact ARun.halt


/-- `ensureCapacityNewCoder(value, LATIN1, count, m, LATIN1)` for `m` above the array's length:
    a new array of `len + max (m - len) (len + 2)` bytes that begins with the old ones. -/
theorem ensureCapacity_gen {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBGrowReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (c m : Nat) (hc : c ≤ data.size) (hm : data.size < m)
    (hL : data.size + max (m - data.size) (data.size + 2) ≤ softMax) :
    Calls Q 2169 Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».id
      [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 c), .int (BitVec.ofNat 32 m), .int 0#32] h
      (.returned (some (.ref (.addr h.size))) (copiedOf h data (data.size + max (m - data.size) (data.size + 2)))) := by
  have hL' : data.size + max (m - data.size) (data.size + 2) ≤ 2147483639 := hL
  obtain ⟨ws, D, hw, hw1, hD⟩ := hr.noAssert
  rw [Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».calls_iff_of Q _ _ _ _ _ h
    (glue hQ.ensureCap hQ.abstractStringBuilder hr.asb)]
  simp only [AReaches, Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b0]
  refine ARun.initOk (init_of hQ.abstractStringBuilder hr.asb) ?_
  simp only [Heap.withStatic, Heap.withStatics, hw, hw1, RetTy.proj, show (!decide (D = 0#32)) = true by simp [hD],
    Bool.cond_true]
  refine ARun.jump ?_
  have hz : ((0#32 : I32) &&& 31#32) = 0#32 := by decide
  have hsh : BitVec.sshiftRight (BitVec.ofNat 32 data.size) (BitVec.toNat ((0#32 : I32) &&& 31#32)) = BitVec.ofNat 32 data.size := by
    rw [hz]; simp
  have e2 : BitVec.ofNat 32 m - BitVec.ofNat 32 data.size = BitVec.ofNat 32 (m - data.size) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
  have e3 : BitVec.slt (0#32 : I32) (BitVec.ofNat 32 (m - data.size)) = true := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show m - data.size < 2 ^ 31 by omega)]; omega
  simp only [Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b13, Heap.withArrLen, harr, hsh, e2, e3, Bool.cond_true]
  refine ARun.jump ?_
  simp only [Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b26]
  refine ARun.callRet (newCapacity_gen hQ hr harr m hm hL) rfl ?_
  refine ARun.jump ?_
  simp only [Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b30]
  refine ARun.initOk (init_of hQ.abstractStringBuilder hr.asb) ?_
  simp only [Heap.withStatic, Heap.withStatics, hw, hw1, RetTy.proj, show (!decide (D = 0#32)) = true by simp [hD],
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b41, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  have hle : BitVec.sle (BitVec.ofNat 32 (data.size + max (m - data.size) (data.size + 2))) (BitVec.ofNat 32 data.size) = false := by
    simp only [BitVec.sle_eq_decide, toInt_small (show data.size + max (m - data.size) (data.size + 2) < 2 ^ 31 by omega),
      toInt_small (show data.size < 2 ^ 31 by omega)]; simp; omega
  simp only [Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b44, hle, Bool.cond_false]
  refine ARun.jump ?_
  have hsl : BitVec.ofNat 32 (data.size + max (m - data.size) (data.size + 2)) <<< ((0#32 : I32) &&& 31#32) =
      BitVec.ofNat 32 (data.size + max (m - data.size) (data.size + 2)) := by
    rw [hz]; simp
  simp only [Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b47, hsl]
  refine ARun.callRet (copyOf_calls hQ hr.toSBReady harr _ (by omega) (by omega)) rfl ?_
  refine ARun.jump ?_
  simp only [Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step,
    Gen.java_lang_AbstractStringBuilder.«ensureCapacityNewCoder».step_b53]
  exact ARun.halt

/-- **`s.getBytes(dst, at, LATIN1)`** of a `LATIN1` string: its bytes copied into `dst` at `at`. -/
theorem getBytes_latin1 (env : Env) {h : Heap} {a sva v : Nat} {data d : Array I32} (hr : SBReady h)
    (hf : StrFields h a sva 0#32 data) (hv : h.get? v = some (.iarr .byte d)) (at' : Nat) (hroom : at' + data.size ≤ d.size)
    (hd : d.size < 2 ^ 31) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 9614) [.ref (.addr a), .ref (.addr v), .int (BitVec.ofNat 32 at'), .int 0#32] h)
      (.returned none (h.put v (.iarr .byte (copyWithin data 0 d at' data.size)))) := by
  have hQ := strProg_http env
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  refine runs_virtual_of_select hobj (show (GenHttp.Prog env).select 1 9614 = some 9614 by kernel_rfl)
    (GenHttp.java_lang_String.«getBytes_ABIB_V».at_prog env) rfl ((GenHttp.java_lang_String.«getBytes_ABIB_V».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_String.«getBytes_ABIB_V».step, GenHttp.java_lang_String.«getBytes_ABIB_V».step_b0]
  refine ARun.callRet (coder_runs hQ hr.str hf) rfl ?_
  simp only [decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  have hz : BitVec.ofNat 32 at' <<< ((0#32 : I32) &&& 31#32) = BitVec.ofNat 32 at' := by simp
  simp only [GenHttp.java_lang_String.«getBytes_ABIB_V».step, GenHttp.java_lang_String.«getBytes_ABIB_V».step_b4, Heap.withField, Heap.withObj, hobj, h0, RetTy.proj, Heap.withArrLen, hf.arr, hz]
  refine ARun.callRet (arraycopyAt_runs env hr.system hf.arr hv 0 at' data.size (by omega) hroom hf.small hd) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«getBytes_ABIB_V».step, GenHttp.java_lang_String.«getBytes_ABIB_V».step_b25]
  exact ARun.halt

/-- **`AbstractStringBuilder.append(str)`** of a `LATIN1` string to a `LATIN1` builder with room:
    its bytes copied after the builder's characters; `count` grows by its length. -/
theorem asbAppendString_room (env : Env) {h : Heap} {b va a sva : Nat} {fs : Array Value} {d data : Array I32}
    {cs : List Nat} (hr : SBGrowReady h)
    (hb : h.get? b = some (.obj 2314 fs)) (hf0 : fs[0]? = some (.ref (.addr va))) (hf1 : fs[1]? = some (.int 0#32))
    (hf3 : fs[3]? = some (.int (BitVec.ofNat 32 cs.length)))
    (hv : h.get? va = some (.iarr .byte d)) (hf : StrFields h a sva 0#32 data)
    (hroom : cs.length + data.size ≤ d.size) (hd : d.size < 2 ^ 30) :
    Runs (GenHttp.Prog env) (.invoke (.special 8254) [.ref (.addr b), .ref (.addr a)] h)
      (.returned (some (.ref (.addr b)))
        ((h.put va (.iarr .byte (copyWithin data 0 d cs.length data.size))).put b
          (.obj 2314 (fs.setIfInBounds 3 (.int (BitVec.ofNat 32 cs.length + BitVec.ofNat 32 data.size)))))) := by
  have hQ := strProg_http env
  have hbv : b ≠ va := by intro e; rw [e, hv] at hb; cases hb
  have hbl := get?_lt hb
  refine runs_special (GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».at_prog env) rfl ((GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step_b0, show decide (Ref.addr a = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step_b5, Heap.withField, Heap.withObj, hb, hf1, hf3, hf0, RetTy.proj]
  have hlen := length_runs hQ hr.str hf
  simp only [fieldUnits, decide_true, Bool.cond_true, List.length_map, Array.length_toList] at hlen
  refine ARun.callRet hlen rfl ?_
  refine ARun.callRet (coder_runs hQ hr.str hf) rfl ?_
  have e0 : BitVec.signExtend 32 (BitVec.setWidth 8 ((0#32 : I32) ||| 0#32)) = 0#32 := by decide
  have esum : BitVec.ofNat 32 cs.length + BitVec.ofNat 32 data.size = BitVec.ofNat 32 (cs.length + data.size) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  rw [e0, esum]
  have hnb := needsNewBuffer_gen (sbGrowProg_http env) hr.toSBReady hv (by omega) (cs.length + data.size) (by omega)
  simp only [show decide (d.size < cs.length + data.size) = false by simp; omega, Bool.cond_false] at hnb
  refine ARun.callRet hnb rfl ?_
  simp only [decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step_b46]
  refine ARun.callRet (getBytes_latin1 env hr.toSBReady hf hv cs.length hroom (by omega)) rfl ?_
  simp only [Heap.withObj, get?_put_ne hbv, hb]
  rw [← esum]
  exact ARun.halt

/-- As `asbAppendString_room`, on a builder without room for the string: its array is first
    replaced by `ensureCapacityNewCoder`'s new one (at the heap's end). -/
theorem asbAppendString_grow (env : Env) {h : Heap} {b va a sva : Nat} {fs : Array Value} {d data : Array I32}
    {cs : List Nat} (hr : SBGrowReady h)
    (hb : h.get? b = some (.obj 2314 fs)) (hf0 : fs[0]? = some (.ref (.addr va))) (hf1 : fs[1]? = some (.int 0#32))
    (hf3 : fs[3]? = some (.int (BitVec.ofNat 32 cs.length)))
    (hv : h.get? va = some (.iarr .byte d)) (hf : StrFields h a sva 0#32 data)
    (hgrow : d.size < cs.length + data.size) (hcs : cs.length ≤ d.size)
    (hL : d.size + max (cs.length + data.size - d.size) (d.size + 2) ≤ softMax) (hn30 : cs.length + data.size < 2 ^ 30) :
    Runs (GenHttp.Prog env) (.invoke (.special 8254) [.ref (.addr b), .ref (.addr a)] h)
      (.returned (some (.ref (.addr b)))
        ((((copiedOf h d (d.size + max (cs.length + data.size - d.size) (d.size + 2))).put b
          (.obj 2314 ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 1
            (.int (BitVec.signExtend 32 (BitVec.setWidth 8 (0#32 : I32))))))).put h.size
          (.iarr .byte (copyWithin data 0 (copyWithin d 0 (Array.replicate (d.size + max (cs.length + data.size - d.size)
            (d.size + 2)) 0#32) 0 d.size) cs.length data.size))).put b
          (.obj 2314 (((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 1
            (.int (BitVec.signExtend 32 (BitVec.setWidth 8 (0#32 : I32))))).setIfInBounds 3
            (.int (BitVec.ofNat 32 cs.length + BitVec.ofNat 32 data.size)))))) := by
  have hL' : d.size + max (cs.length + data.size - d.size) (d.size + 2) ≤ 2147483639 := hL
  have hQ := strProg_http env
  have hbv : b ≠ va := by intro e; rw [e, hv] at hb; cases hb
  have hbl := get?_lt hb
  obtain ⟨N, eN⟩ : ∃ y, y = d.size + max (cs.length + data.size - d.size) (d.size + 2) := ⟨_, rfl⟩
  rw [← eN]
  have hsC : (copiedOf h d N).size = h.size + 1 := by simp [copiedOf, size_put, size_alloc]
  have kC : ∀ x, x < h.size → (copiedOf h d N).get? x = h.get? x := fun x hx => by
    simp only [copiedOf]; rw [get?_put_ne (by omega), get?_alloc_lt hx]
  have hCs : (copyWithin d 0 (Array.replicate N 0#32) 0 d.size).size = N := by rw [cw_size]; simp
  refine runs_special (GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».at_prog env) rfl ((GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step_b0, show decide (Ref.addr a = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step_b5, Heap.withField, Heap.withObj, hb, hf1, hf3, hf0, RetTy.proj]
  have hlen := length_runs hQ hr.str hf
  simp only [fieldUnits, decide_true, Bool.cond_true, List.length_map, Array.length_toList] at hlen
  refine ARun.callRet hlen rfl ?_
  refine ARun.callRet (coder_runs hQ hr.str hf) rfl ?_
  have e0 : BitVec.signExtend 32 (BitVec.setWidth 8 ((0#32 : I32) ||| 0#32)) = 0#32 := by decide
  have esum : BitVec.ofNat 32 cs.length + BitVec.ofNat 32 data.size = BitVec.ofNat 32 (cs.length + data.size) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  rw [e0, esum]
  have hnb := needsNewBuffer_gen (sbGrowProg_http env) hr.toSBReady hv (by omega) (cs.length + data.size) (by omega)
  simp only [show decide (d.size < cs.length + data.size) = true by simp; omega, Bool.cond_true] at hnb
  refine ARun.callRet hnb rfl ?_
  simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step_b31]
  rw [esum]
  have hens := ensureCapacity_gen (sbGrowProg_http env) hr hv cs.length (cs.length + data.size) hcs hgrow hL
  rw [← eN] at hens
  refine ARun.callRet hens rfl ?_
  simp only [Heap.withObj, kC _ hbl, hb, get?_put_self (show b < (copiedOf h d N).size by rw [hsC]; omega), put_put]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step_b46]
  have hCA : ((copiedOf h d N).put b (.obj 2314 ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 1
      (.int (BitVec.signExtend 32 (BitVec.setWidth 8 (0#32 : I32))))))).get? h.size =
      some (.iarr .byte (copyWithin d 0 (Array.replicate N 0#32) 0 d.size)) := by
    rw [get?_put_ne (by omega)]; simp only [copiedOf]; exact get?_put_self (by simp [size_alloc])
  have hfC : StrFields ((copiedOf h d N).put b (.obj 2314 ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 1
      (.int (BitVec.signExtend 32 (BitVec.setWidth 8 (0#32 : I32))))))) a sva 0#32 data := by
    obtain ⟨sfs, so, s0, s1⟩ := hf.obj
    have hab : a ≠ b := by intro e; rw [e, hb] at so; simp at so
    exact ⟨⟨sfs, by rw [get?_put_ne hab, kC _ (get?_lt so)]; exact so, s0, s1⟩,
      by rw [get?_put_ne (by intro e; have := hf.arr; rw [e, hb] at this; cases this), kC _ (get?_lt hf.arr)]; exact hf.arr,
      hf.coder01, hf.small, hf.even⟩
  have hrC : SBReady ((copiedOf h d N).put b (.obj 2314 ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 1
      (.int (BitVec.signExtend 32 (BitVec.setWidth 8 (0#32 : I32))))))) := hr.toSBReady.of_statics rfl rfl
  have e00 : BitVec.signExtend 32 (BitVec.setWidth 8 (0#32 : I32)) = 0#32 := by decide
  refine ARun.callRet (getBytes_latin1 env hrC hfC hCA cs.length (by rw [hCs]; omega) (by rw [hCs]; omega)) rfl ?_
  simp only [Heap.withObj, get?_put_ne (show b ≠ h.size by omega), get?_put_self (show b < (copiedOf h d N).size by rw [hsC]; omega)]
  rw [← esum]
  exact ARun.halt

/-- `Appendable.append(s)` of a string on a `StringBuilder`: through the bridge methods and
    `AbstractStringBuilder.append(CharSequence)` (which sees a `String`) to `append(String)`. -/
theorem appendCS_bridge (env : Env) {h H : Heap} {b a : Nat} {fs sfs : Array Value} (hb : h.get? b = some (.obj 2314 fs))
    (ha : h.get? a = some (.obj 1 sfs))
    (hrun : Runs (GenHttp.Prog env) (.invoke (.special 8254) [.ref (.addr b), .ref (.addr a)] h)
      (.returned (some (.ref (.addr b))) H)) :
    Runs (GenHttp.Prog env) (.invoke (.interface 2170 8304) [.ref (.addr b), .ref (.addr a)] h)
      (.returned (some (.ref (.addr b))) H) := by
  refine runs_interface_of_select hb rfl (show (GenHttp.Prog env).select 2314 8304 = some 9736 by kernel_rfl)
    (GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_Appendable».at_prog env) rfl ((GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_Appendable».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_Appendable».step, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_Appendable».step_b0]
  refine ARun.callRet (rv := some (.ref (.addr b))) ?_ rfl ARun.halt
  refine runs_virtual_of_select hb (show (GenHttp.Prog env).select 2314 9737 = some 9737 by kernel_rfl)
    (GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_StringBuilder».at_prog env) rfl ((GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_StringBuilder».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_StringBuilder».step, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_StringBuilder».step_b0]
  refine ARun.callRet (rv := some (.ref (.addr b))) ?_ rfl ARun.halt
  refine runs_special (GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_AbstractStringBuilder».at_prog env) rfl ((GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_AbstractStringBuilder».correct _ _ _ h _).2 ?_)
  have hsub : (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true := by kernel_rfl
  simp only [AReaches, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_AbstractStringBuilder».step_b0, show decide (Ref.addr a = Ref.null) = false by simp, Bool.not_false,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_AbstractStringBuilder».step_b5, Heap.withAssignable, Heap.tyOf?, ha, hsub, Bool.cond_true,
    show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_AbstractStringBuilder.«append_Ljava_lang_CharSequence_Ljava_lang_AbstractStringBuilder».step_b8, Heap.withAssignable, Heap.tyOf?, ha, hsub, Bool.cond_true]
  refine ARun.callRet (rv := some (.ref (.addr b))) ?_ rfl ARun.halt
  refine runs_virtual_of_select hb (show (GenHttp.Prog env).select 2314 8254 = some 9742 by kernel_rfl)
    (GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».at_prog env) rfl ((GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_AbstractStringBuilder».step_b0]
  refine ARun.callRet (rv := some (.ref (.addr b))) ?_ rfl ARun.halt
  refine runs_virtual_of_select hb (show (GenHttp.Prog env).select 2314 9743 = some 9743 by kernel_rfl)
    (GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_StringBuilder».at_prog env) rfl ((GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_StringBuilder».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_StringBuilder».step, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_StringBuilder».step_b0]
  exact ARun.callRet hrun rfl ARun.halt

/-- **`builder.append(s)`** (through `Appendable`) of a `LATIN1` string to a `LATIN1` builder of any
    capacity: the builder holds its characters, then the string's. -/
theorem sbc_appendString (env : Env) {h : Heap} {b va cap a sva : Nat} {cs : List Nat} {data : Array I32}
    (hr : SBGrowReady h) (hsb : SBC h b va cs cap) (hf : StrFields h a sva 0#32 data) (hbv : ByteVals data)
    (hL : cap + max (cs.length + data.size - cap) (cap + 2) ≤ softMax) (hn30 : cs.length + data.size < 2 ^ 30) :
    ∃ h' va' cap', Runs (GenHttp.Prog env) (.invoke (.interface 2170 8304) [.ref (.addr b), .ref (.addr a)] h)
        (.returned (some (.ref (.addr b))) h') ∧
      SBC h' b va' (cs ++ lineFrom data 0 data.size) cap' ∧ cap' ≤ max (cs.length + data.size) (2 * cap + 2) ∧ (va' = va ∨ h.size ≤ va') ∧ h.size ≤ h'.size ∧
      (∀ x, x < h.size → x ≠ b → x ≠ va → h'.get? x = h.get? x) ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  obtain ⟨d, harr, hcap, hdata⟩ := hsb.arr
  have hfits := hsb.fits
  have hsm : cap ≤ 2147483639 := hsb.small
  have hL' : cap + max (cs.length + data.size - cap) (cap + 2) ≤ 2147483639 := hL
  have hbv' : b ≠ va := hsb.ne
  have hbl := get?_lt hobj
  have hvl := get?_lt harr
  obtain ⟨sfs, so, -, -⟩ := hf.obj
  have hlenl : (cs ++ lineFrom data 0 data.size).length = cs.length + data.size := by simp [lineFrom_length]
  have hchars : ∀ c ∈ cs ++ lineFrom data 0 data.size, c < 256 := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hsb.chars c hc
    · simp only [lineFrom, List.mem_map, List.mem_range] at hc
      obtain ⟨j, -, rfl⟩ := hc; simp only [ubyte]; omega
  have hcnt : BitVec.ofNat 32 cs.length + BitVec.ofNat 32 data.size = BitVec.ofNat 32 (cs ++ lineFrom data 0 data.size).length := by
    rw [hlenl]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have hc0 : (fieldUnits 0#32 data).length = data.size := by simp [fieldUnits]
  by_cases hroom : cs.length + data.size ≤ cap
  · have hrun := asbAppendString_room env hr hobj hf0 hf1 hf3 harr hf (by omega) (by omega)
    refine ⟨_, va, cap, appendCS_bridge env hobj so hrun, ⟨⟨_, get?_put_self (by simp [size_put]; exact hbl),
      by simp [hfs4], by simp [Array.getElem?_setIfInBounds, hf0], by simp [Array.getElem?_setIfInBounds, hf1],
      by simp [Array.getElem?_setIfInBounds, hfs4, hcnt]⟩,
      ⟨_, by rw [get?_put_ne (Ne.symm hbv')]; exact get?_put_self hvl, by rw [Specs.JDKSubstring.copyWithin_size, hcap], ?_⟩,
      by rw [hlenl]; exact hroom, hsb.small, hchars, hbv'⟩, by omega, Or.inl rfl, by simp [size_put], ?_, rfl, rfl, rfl, rfl⟩
    · have := contents_after (st := 0) (len := data.size) hbv hdata (by omega) (by omega)
      simpa using this
    · intro x _ hxb hxv; rw [get?_put_ne hxb, get?_put_ne hxv]
  · have hrun := asbAppendString_grow env hr hobj hf0 hf1 hf3 harr hf (by omega) (by omega) (by rw [hcap]; exact hL) hn30
    rw [hcap] at hrun
    obtain ⟨N, eN⟩ : ∃ y, y = cap + max (cs.length + data.size - cap) (cap + 2) := ⟨_, rfl⟩
    rw [← eN] at hrun
    have hCs : (copyWithin d 0 (Array.replicate N 0#32) 0 cap).size = N := by rw [Specs.JDKSubstring.copyWithin_size]; simp
    have hsC : (copiedOf h d N).size = h.size + 1 := by simp [copiedOf, size_put, size_alloc]
    have e00 : BitVec.signExtend 32 (BitVec.setWidth 8 (0#32 : I32)) = 0#32 := by decide
    refine ⟨_, h.size, N, appendCS_bridge env hobj so hrun, ⟨⟨_, get?_put_self (by rw [size_put, size_put, hsC]; omega),
      by simp [hfs4], by simp [Array.getElem?_setIfInBounds, hfs4], by simp [Array.getElem?_setIfInBounds, hfs4, e00],
      by simp [Array.getElem?_setIfInBounds, hfs4, hcnt]⟩,
      ⟨_, by rw [get?_put_ne (by omega)]; exact get?_put_self (by rw [size_put, hsC]; omega),
        by rw [Specs.JDKSubstring.copyWithin_size, hCs], ?_⟩,
      by rw [hlenl]; omega, by rw [eN]; exact hL, hchars, by omega⟩, by rw [eN]; omega, Or.inr (Nat.le_refl _), by simp [size_put, size_alloc], ?_, rfl, rfl, rfl, rfl⟩
    · have := contents_after (cs := cs) (st := 0) (len := data.size) (D := copyWithin d 0 (Array.replicate N 0#32) 0 cap) hbv
        (fun i hi => by rw [← hcap, copyWithin_getElem? _ _ _ _ (by omega) (by simp; omega), if_pos (by omega)]; exact hdata i hi)
        (by omega) (by rw [hCs]; omega)
      simpa using this
    · intro x hx hxb _
      rw [get?_put_ne hxb, get?_put_ne (by omega), get?_put_ne hxb]; simp only [copiedOf]
      rw [get?_put_ne (by omega), get?_alloc_lt hx]

/-! ### The specifier's printing of `%s` -/

/-- `Flags.contains(0, f)` of a flag `f ≠ 0`: false. -/
theorem flagsNone_runs (env : Env) {h : Heap} (hs : h.started 3532 = true) (f : I32) (hf : f ≠ 0#32) :
    Calls (GenHttp.Prog env) 3532 18116 [.int 0#32, .int f] h (.returned (some (.int 0#32)) h) := by
  rw [GenHttp.java_util_Formatter_S_Flags.«contains».calls_iff env _ _ h hs]
  simp only [AReaches, GenHttp.java_util_Formatter_S_Flags.«contains».step, GenHttp.java_util_Formatter_S_Flags.«contains».step_b0, BitVec.zero_and, show decide ((0#32 : I32) = f) = false by simp; exact Ne.symm hf,
    Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter_S_Flags.«contains».step, GenHttp.java_util_Formatter_S_Flags.«contains».step_b7]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter_S_Flags.«contains».step, GenHttp.java_util_Formatter_S_Flags.«contains».step_b8]
  exact ARun.halt

/-- `s.toString()` of a string: `s`. -/
theorem strToString_runs (env : Env) {h : Heap} {a : Nat} {sfs : Array Value} (ha : h.get? a = some (.obj 1 sfs)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] h) (.returned (some (.ref (.addr a))) h) := by
  refine runs_virtual_of_select ha (show (GenHttp.Prog env).select 1 9337 = some 9673 by kernel_rfl)
    (GenHttp.java_lang_String.«toString».at_prog env) rfl ((GenHttp.java_lang_String.«toString».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_String.«toString».step, GenHttp.java_lang_String.«toString».step_b0]
  exact ARun.halt

/-- **`print(fmt, arg, l)` of the specifier of `%s`** (through `FormatString`) with a `LATIN1`
    string argument: the string appended to the formatter's builder (no flags, no width, no
    precision: `printString`, `print(String)`, `appendJustified`). -/
theorem specPrint_s (env : Env) {h : Heap} {sp fmt b va cap a sva : Nat} {cs : List Nat} {data : Array I32}
    {ffs sfs : Array Value} (l : Ref)
    (hsp : h.get? sp = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])))
    (hfm : h.get? fmt = some (.obj 3527 ffs)) (hfa : ffs[0]? = some (.ref (.addr b)))
    (ha : h.get? a = some (.obj 1 sfs)) (hfl : h.started 3532 = true)
    (hr : SBGrowReady h) (hsb : SBC h b va cs cap) (hf : StrFields h a sva 0#32 data) (hbv : ByteVals data)
    (hL : cap + max (cs.length + data.size - cap) (cap + 2) ≤ softMax) (hn30 : cs.length + data.size < 2 ^ 30) :
    ∃ h' va' cap', Runs (GenHttp.Prog env) (.invoke (.interface 3536 18192) [.ref (.addr sp), .ref (.addr fmt), .ref (.addr a), .ref l] h)
        (.returned none h') ∧
      SBC h' b va' (cs ++ lineFrom data 0 data.size) cap' ∧ cap' ≤ max (cs.length + data.size) (2 * cap + 2) ∧ (va' = va ∨ h.size ≤ va') ∧ h.size ≤ h'.size ∧
      (∀ x, x < h.size → x ≠ b → x ≠ va → h'.get? x = h.get? x) ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  obtain ⟨h', va', cap', hrun, hsb', hc', hva', hsz, hk, hst, hdn, hmi, hstr⟩ := sbc_appendString env hr hsb hf hbv hL hn30
  refine ⟨h', va', cap', ?_, hsb', hc', hva', hsz, hk, hst, hdn, hmi, hstr⟩
  have f1 : (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])[1]? = some (.int 0#32) := rfl
  have f2 : (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])[2]? = some (.int (-1#32)) := rfl
  have f3 : (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])[3]? = some (.int (-1#32)) := rfl
  have f4 : (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])[4]? = some (.int (0#32 &&& 1#32)) := rfl
  have f5 : (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])[5]? = some (.int 115#32) := rfl
  refine runs_interface_of_select hsp rfl (show (GenHttp.Prog env).select 3533 18192 = some 18161 by kernel_rfl)
    (GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».correct _ _ _ _ _ h _).2 ?_)
  simp (config := { decide := true }) only [AReaches, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step_b0, Heap.withField, Heap.withObj, hsp, f4,
    RetTy.proj, Bool.cond_true]
  refine ARun.jump ?_
  simp (config := { decide := true }) only [GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step_b9, Heap.withField, Heap.withObj, hsp, f5, RetTy.proj,
    Bool.cond_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step_b36]
  refine ARun.callRet (rv := none) (h2 := h') ?_ rfl ?_
  · refine runs_special (GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».correct _ _ _ _ _ h _).2 ?_)
    have hnf : (GenHttp.Prog env).subTy (.cls 1) (.cls 3526) = false := by kernel_rfl
    simp only [AReaches, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step_b0, Heap.withAssignable, Heap.tyOf?, ha, hnf, Bool.cond_false, decide_true,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step_b25, Heap.withField, Heap.withObj, hsp, f1, RetTy.proj]
    refine ARun.callRet (flagsNone_runs env hfl 4#32 (by decide)) rfl ?_
    simp only [decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step_b34, show decide (Ref.addr a = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step_b42]
    refine ARun.callRet (strToString_runs env ha) rfl ?_
    refine ARun.callRet (rv := none) (h2 := h') ?_ rfl ?_
    · refine runs_special (GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».correct _ _ _ _ _ h _).2 ?_)
      simp only [AReaches, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step_b0, Heap.withField, Heap.withObj, hsp, f3, RetTy.proj, decide_true,
        Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step_b15, Heap.withField, Heap.withObj, hsp, f1, RetTy.proj]
      refine ARun.callRet (flagsNone_runs env hfl 2#32 (by decide)) rfl ?_
      simp only [decide_true, Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step_b25, Heap.withField, Heap.withObj, hfm, hfa, RetTy.proj]
      refine ARun.callRet (rv := none) ?_ rfl ARun.halt
      refine runs_special (GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».correct _ _ _ _ h _).2 ?_)
      simp only [AReaches, GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».step_b0, Heap.withField, Heap.withObj, hsp, f2, RetTy.proj, decide_true,
        Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».step_b4]
      exact ARun.callRet hrun rfl ARun.halt
    · refine ARun.jump ?_
      simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step_b48]
      exact ARun.halt
  · refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step_b66]
    exact ARun.halt

/-! ### `Formatter.format(l, format, args)`'s loop over the pieces -/

/-- The loop's head (`hasNext`, `next`, the cast to `FormatString`, `index`) and a
    `FixedString` piece: printed with no argument, then back to the head. -/
theorem fmtLoop_fixed (env : Env) {h h' : Heap} {o : Outcome} {this_ l format args fsa : Ref} {last lasto : I32}
    {l8 l9 l10 : Value} {it al ea f : Nat} {lf fs : Array Value} {arr : Array Ref} {lr mc : I32} {c k : Nat}
    (hit : h.get? it = some (.obj 3419 (itrOf (BitVec.ofNat 32 c) lr mc al))) (hal : h.get? al = some (.obj 3417 lf))
    (h0 : lf[0]? = some (.int mc)) (h1 : lf[1]? = some (.ref (.addr ea))) (hk : lf[2]? = some (.int (BitVec.ofNat 32 k)))
    (hea : h.get? ea = some (.rarr (.cls 0) arr)) (hck : c < k) (hca : c < arr.size) (hsz : arr.size < 2 ^ 31)
    (hks : k < 2 ^ 31) (hp : arr.getD c .null = .addr f) (hf : h.get? f = some (.obj 3531 fs)) (hfi : f ≠ it)
    (hprint : Runs (GenHttp.Prog env) (.invoke (.interface 3536 18192) [.ref (.addr f), .ref this_, .ref .null, .ref l]
      (h.put it (.obj 3419 (itrOf (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 c) mc al)))) (.returned none h'))
    (hnext : AReaches (GenHttp.Prog env) (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step (GenHttp.Prog env))
      (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».St.b12 this_ l format args last lasto fsa (.addr it) (.ref (.addr f)) (.int (-2#32)) l10) h' o) :
    AReaches (GenHttp.Prog env) (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step (GenHttp.Prog env))
      (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».St.b12 this_ l format args last lasto fsa (.addr it) l8 l9 l10) h o := by
  have hne : decide (BitVec.ofNat 32 c = BitVec.ofNat 32 k) = false := by
    apply decide_eq_false; intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; omega
  have hf' : (h.put it (.obj 3419 (itrOf (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 c) mc al))).get? f = some (.obj 3531 fs) := by
    rw [get?_put_ne hfi]; exact hf
  have hsub : (GenHttp.Prog env).subTy (.cls 3531) (.cls 3536) = true := by kernel_rfl
  simp only [AReaches, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b12]
  refine ARun.callRet (hasNext_runs env hit hal hk) rfl ?_
  simp only [hne, Bool.cond_false, show decide (((1#32 : I32) &&& 1#32) = 0#32) = false by decide]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b15]
  refine ARun.callRet (next_runs env hit hal h0 h1 hk hea hck hca hsz hks) rfl ?_
  simp only [hp, Heap.withAssignable, Heap.tyOf?, hf', hsub, Bool.cond_true]
  refine ARun.callRet (fixedIndex_runs env hf') rfl ?_
  simp only [decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b24]
  refine ARun.callRet (rv := none) hprint rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b29]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b116]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b121]
  exact ARun.jump hnext

/-- The loop's head and a specifier of ordinary index (`lasto + 1`, the argument `j`): printed
    with `args[j]`, then back to the head with `last` and `lasto` at `j`. -/
theorem fmtLoop_spec (env : Env) {h h' : Heap} {o : Outcome} {this_ l format fsa : Ref} {last lasto : I32}
    {l8 l9 l10 : Value} {it al ea f ar : Nat} {lf fs : Array Value} {arr argv : Array Ref} {lr mc : I32} {c k j : Nat}
    (hit : h.get? it = some (.obj 3419 (itrOf (BitVec.ofNat 32 c) lr mc al))) (hal : h.get? al = some (.obj 3417 lf))
    (h0 : lf[0]? = some (.int mc)) (h1 : lf[1]? = some (.ref (.addr ea))) (hk : lf[2]? = some (.int (BitVec.ofNat 32 k)))
    (hea : h.get? ea = some (.rarr (.cls 0) arr)) (hck : c < k) (hca : c < arr.size) (hsz : arr.size < 2 ^ 31)
    (hks : k < 2 ^ 31) (hp : arr.getD c .null = .addr f) (hf : h.get? f = some (.obj 3533 fs)) (hfi : f ≠ it)
    (hfs0 : fs[0]? = some (.int 0#32))
    (har : h.get? ar = some (.rarr (.cls 0) argv)) (hai : ar ≠ it) (hj : lasto + 1#32 = BitVec.ofNat 32 j)
    (hjn : j < argv.size) (hargs : argv.size < 2 ^ 31)
    (hprint : Runs (GenHttp.Prog env) (.invoke (.interface 3536 18192) [.ref (.addr f), .ref this_, .ref (argv.getD j .null), .ref l]
      (h.put it (.obj 3419 (itrOf (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 c) mc al)))) (.returned none h'))
    (hnext : AReaches (GenHttp.Prog env) (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step (GenHttp.Prog env))
      (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».St.b12 this_ l format (.addr ar) (BitVec.ofNat 32 j) (BitVec.ofNat 32 j) fsa (.addr it) (.ref (.addr f)) (.int 0#32) l10) h' o) :
    AReaches (GenHttp.Prog env) (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step (GenHttp.Prog env))
      (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».St.b12 this_ l format (.addr ar) last lasto fsa (.addr it) l8 l9 l10) h o := by
  have hne : decide (BitVec.ofNat 32 c = BitVec.ofNat 32 k) = false := by
    apply decide_eq_false; intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; omega
  have hf' : (h.put it (.obj 3419 (itrOf (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 c) mc al))).get? f = some (.obj 3533 fs) := by
    rw [get?_put_ne hfi]; exact hf
  have har' : (h.put it (.obj 3419 (itrOf (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 c) mc al))).get? ar = some (.rarr (.cls 0) argv) := by
    rw [get?_put_ne hai]; exact har
  have hsub : (GenHttp.Prog env).subTy (.cls 3533) (.cls 3536) = true := by kernel_rfl
  have hsle : BitVec.sle (BitVec.ofNat 32 j) (BitVec.ofNat 32 argv.size - 1#32) = true := by
    have e : BitVec.ofNat 32 argv.size - 1#32 = BitVec.ofNat 32 (argv.size - 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
    rw [e]; simp only [BitVec.sle_eq_decide, toInt_ofNat_small (show j < 2 ^ 31 by omega),
      toInt_ofNat_small (show argv.size - 1 < 2 ^ 31 by omega)]; simp; omega
  have hin : inBounds (BitVec.ofNat 32 j) argv.size = true := by
    simp only [inBounds, BitVec.slt_eq_decide, toInt_ofNat_small (show j < 2 ^ 31 by omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hjn' : (BitVec.ofNat 32 j).toNat = j := by simp [BitVec.toNat_ofNat]; omega
  simp only [AReaches, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b12]
  refine ARun.callRet (hasNext_runs env hit hal hk) rfl ?_
  simp only [hne, Bool.cond_false, show decide (((1#32 : I32) &&& 1#32) = 0#32) = false by decide]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b15]
  refine ARun.callRet (next_runs env hit hal h0 h1 hk hea hck hca hsz hks) rfl ?_
  simp only [hp, Heap.withAssignable, Heap.tyOf?, hf', hsub, Bool.cond_true]
  refine ARun.callRet (specIndex_runs env hf' hfs0) rfl ?_
  simp only [show decide ((0#32 : I32) = -2#32) = false by decide, show decide ((0#32 : I32) = -1#32) = false by decide,
    decide_true, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b58, show decide (Ref.addr ar = Ref.null) = false by simp, Bool.cond_false, hj]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b63, Heap.withArrLen, har']
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b66, hsle, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b75, show decide (Ref.addr ar = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b81, Heap.withRArr, har', hin, Bool.cond_true, hjn']
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b84]
  refine ARun.callRet (rv := none) hprint rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b86]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b116]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b121]
  exact ARun.jump hnext

/-- The loop's head after the last piece: `format` returns the formatter. -/
theorem fmtLoop_end (env : Env) {h : Heap} {this_ l format args fsa : Ref} {last lasto : I32}
    {l8 l9 l10 : Value} {it al : Nat} {lf : Array Value} {lr mc : I32} {k : Nat}
    (hit : h.get? it = some (.obj 3419 (itrOf (BitVec.ofNat 32 k) lr mc al))) (hal : h.get? al = some (.obj 3417 lf))
    (hk : lf[2]? = some (.int (BitVec.ofNat 32 k))) :
    AReaches (GenHttp.Prog env) (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step (GenHttp.Prog env))
      (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».St.b12 this_ l format args last lasto fsa (.addr it) l8 l9 l10) h (.returned (some (.ref this_)) h) := by
  simp only [AReaches, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b12]
  refine ARun.callRet (hasNext_runs env hit hal hk) rfl ?_
  simp only [decide_true, Bool.cond_true, show decide (((0#32 : I32) &&& 1#32) = 0#32) = true by decide]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b122]
  exact ARun.halt

theorem SBC.keep {h h' : Heap} {b va : Nat} {cs : List Nat} {cap : Nat} (hsb : SBC h b va cs cap)
    (kb : h'.get? b = h.get? b) (kv : h'.get? va = h.get? va) : SBC h' b va cs cap := by
  obtain ⟨fs, hobj, a1, a2, a3, a4⟩ := hsb.obj
  obtain ⟨d, harr, hcap, hd⟩ := hsb.arr
  exact ⟨⟨fs, by rw [kb]; exact hobj, a1, a2, a3, a4⟩, ⟨d, by rw [kv]; exact harr, hcap, hd⟩, hsb.fits, hsb.small,
    hsb.chars, hsb.ne⟩

theorem StrFields.keep {h h' : Heap} {a va : Nat} {coder : I32} {data : Array I32} (hf : StrFields h a va coder data)
    (ka : h'.get? a = h.get? a) (kv : h'.get? va = h.get? va) : StrFields h' a va coder data := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  exact ⟨⟨fs, by rw [ka]; exact hobj, h0, h1⟩, by rw [kv]; exact hf.arr, hf.coder01, hf.small, hf.even⟩

/-- What stays put while `format` prints its pieces: below `H`'s size, everything but the
    builder `b`, its first array `va0` and the iterator `it`; the builder's array `v` is `va0` or
    new. -/
structure FmtInv (H G : Heap) (b va0 it v : Nat) : Prop where
  keep : ∀ x, x < H.size → x ≠ b → x ≠ va0 → x ≠ it → G.get? x = H.get? x
  va : v = va0 ∨ H.size ≤ v
  size : H.size ≤ G.size
  statics : G.statics = H.statics
  done : G.done = H.done

theorem FmtInv.put_it {H G : Heap} {b va0 it v : Nat} (I : FmtInv H G b va0 it v) (o : HeapObj) :
    FmtInv H (G.put it o) b va0 it v :=
  ⟨fun x hx h1 h2 h3 => by rw [get?_put_ne h3]; exact I.keep x hx h1 h2 h3, I.va, by simp [size_put]; exact I.size,
    I.statics, I.done⟩

theorem FmtInv.print {H G G' : Heap} {b va0 it v v' : Nat} (I : FmtInv H G b va0 it v)
    (hk : ∀ x, x < G.size → x ≠ b → x ≠ v → G'.get? x = G.get? x) (hv : v' = v ∨ G.size ≤ v')
    (hs : G.size ≤ G'.size) (est : G'.statics = G.statics) (edn : G'.done = G.done) : FmtInv H G' b va0 it v' := by
  have h1 := I.size
  refine ⟨fun x hx hb hva hit => ?_, ?_, by omega, by rw [est, I.statics], by rw [edn, I.done]⟩
  · rw [hk x (by omega) hb (by rcases I.va with e | e <;> omega)]; exact I.keep x hx hb hva hit
  · rcases hv with e | e
    · rw [e]; exact I.va
    · right; omega

theorem FmtInv.v_ne {H G : Heap} {b va0 it v : Nat} (I : FmtInv H G b va0 it v) (hit : it < H.size) (hv : va0 ≠ it) :
    v ≠ it := by rcases I.va with e | e <;> omega

/-- `ensureOpen()` of an open formatter (its `a` set): nothing. -/
theorem ensureOpen_runs (env : Env) {h : Heap} {fm b : Nat} {ffs : Array Value} (hfm : h.get? fm = some (.obj 3527 ffs))
    (hfa : ffs[0]? = some (.ref (.addr b))) :
    Runs (GenHttp.Prog env) (.invoke (.special 18200) [.ref (.addr fm)] h) (.returned none h) := by
  refine runs_special (GenHttp.java_util_Formatter.«ensureOpen».at_prog env) rfl ((GenHttp.java_util_Formatter.«ensureOpen».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter.«ensureOpen».step, GenHttp.java_util_Formatter.«ensureOpen».step_b0, Heap.withField, Heap.withObj, hfm, hfa, RetTy.proj,
    show decide (Ref.addr b = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter.«ensureOpen».step, GenHttp.java_util_Formatter.«ensureOpen».step_b7]
  exact ARun.halt

/-- **`formatter.format(l, "P%sQ", args)`** with a `LATIN1` string `args[0]`, on an open formatter
    whose builder holds `cs`: the builder then holds `cs`, `P`, the argument, `Q`; `format` returns
    the formatter. -/
theorem format_oneSpec (env : Env) {h : Heap} {fm b va cap s sva a asv ar e0 ia n : Nat} {ffs : Array Value}
    {cs : List Nat} {fdata data : Array I32} {argv : Array Ref} (l : Ref)
    (hfm : h.get? fm = some (.obj 3527 ffs)) (hfa : ffs[0]? = some (.ref (.addr b)))
    (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hsb : SBC h b va cs cap) (hf : StrFields h s sva 0#32 fdata) (hfb : ByteVals fdata)
    (hpct : scanFrom fdata 37#32 0 fdata.size = some n) (hn0 : 0 < n) (hsl : latin1At fdata (n + 1) = 115)
    (hn2 : n + 2 < fdata.size) (hrest : scanFrom fdata 37#32 (n + 2) (fdata.size - (n + 2)) = none)
    (ha : StrFields h a asv 0#32 data) (hab : ByteVals data)
    (har : h.get? ar = some (.rarr (.cls 0) argv)) (ha0 : argv[0]? = some (.addr a)) (hargs : argv.size < 2 ^ 31)
    (hsv : sva ≠ va) (hav : asv ≠ va)
    (hL : 8 * (cap + cs.length + fdata.size + data.size) + 16 ≤ softMax) :
    ∃ h' va' cap', Runs (GenHttp.Prog env) (.invoke (.virtual 18202) [.ref (.addr fm), .ref l, .ref (.addr s), .ref (.addr ar)] h)
        (.returned (some (.ref (.addr fm))) h') ∧
      SBC h' b va' (cs ++ lineFrom fdata 0 n ++ lineFrom data 0 data.size ++ lineFrom fdata (n + 2) (fdata.size - (n + 2))) cap' ∧
      h.size ≤ h'.size ∧ (∀ x, x < h.size → x ≠ b → x ≠ va → h'.get? x = h.get? x) ∧
      h'.statics = h.statics ∧ h'.done = h.done := by
  have hL' : 8 * (cap + cs.length + fdata.size + data.size) + 16 ≤ 2147483639 := hL
  have hfits := hsb.fits
  obtain ⟨bfs, hbo, -, -, -, -⟩ := hsb.obj
  obtain ⟨vd, hvo, -, -⟩ := hsb.arr
  obtain ⟨sfs, hso, -, -⟩ := hf.obj
  obtain ⟨afs, hao, -, -⟩ := ha.obj
  have hsvo := hf.arr
  have hasvo := ha.arr
  have ne_of : ∀ {x y : Nat} {o1 o2 : HeapObj}, h.get? x = some o1 → h.get? y = some o2 → o1 ≠ o2 → x ≠ y := by
    intro x y o1 o2 e1 e2 hne e; rw [e, e2] at e1; exact hne (Option.some.inj e1).symm
  have hbs := get?_lt hbo
  have hvs := get?_lt hvo
  have hfms := get?_lt hfm
  have hss := get?_lt hso
  have hsvs := get?_lt hsvo
  have has := get?_lt hao
  have hasvs := get?_lt hasvo
  have hars := get?_lt har
  have fmb : fm ≠ b := ne_of hfm hbo (by simp)
  have fmv : fm ≠ va := ne_of hfm hvo (by simp)
  have sb : s ≠ b := ne_of hso hbo (by simp)
  have sv : s ≠ va := ne_of hso hvo (by simp)
  have svb : sva ≠ b := ne_of hsvo hbo (by simp)
  have ab : a ≠ b := ne_of hao hbo (by simp)
  have av : a ≠ va := ne_of hao hvo (by simp)
  have asb : asv ≠ b := ne_of hasvo hbo (by simp)
  have arb : ar ≠ b := ne_of har hbo (by simp)
  have arv : ar ≠ va := ne_of har hvo (by simp)
  -- parse
  obtain ⟨H1, arr, hparse, ⟨lf, hlf, hlf1, hlf2, mc, hlf0⟩, hea, hasz, hp0, hp1, hp2, hfx1, hsp, hfx2, hsz1, hk1, hst1, hdn1⟩ :=
    parse_oneSpec env hR hf hpct hn0 hsl hn2 hrest
  have hits1 : H1.started 3419 = true := by simpa [Heap.started, Heap.staticsOf?, hst1, hdn1] using hits
  obtain ⟨H2, eH2⟩ : ∃ y, y = H1.alloc (.obj 3419 (itrOf 0#32 (-1#32) mc h.size)) := ⟨_, rfl⟩
  have sH2 : H2.size = h.size + 6 := by rw [eH2, size_alloc, hsz1]
  have k2 : ∀ x, x < H1.size → H2.get? x = H1.get? x := fun x hx => by rw [eH2]; exact get?_alloc_lt hx
  have k2h : ∀ x, x < h.size → H2.get? x = h.get? x := fun x hx => by rw [k2 x (by omega)]; exact hk1 x hx
  have hit2 : H2.get? (h.size + 5) = some (.obj 3419 (itrOf 0#32 (-1#32) mc h.size)) := by
    rw [eH2, ← hsz1]; exact get?_alloc_self _ _
  have st2 : H2.statics = h.statics := by rw [eH2]; exact hst1
  have dn2 : H2.done = h.done := by rw [eH2]; exact hdn1
  have I0 : FmtInv H2 H2 b va (h.size + 5) va := ⟨fun _ _ _ _ _ => rfl, Or.inl rfl, Nat.le_refl _, rfl, rfl⟩
  have stG : ∀ {G : Heap}, G.statics = H2.statics → G.done = H2.done → ∀ c, G.started c = h.started c := by
    intro G e1 e2 c; simp [Heap.started, Heap.staticsOf?, e1, e2, st2, dn2]
  have preG : ∀ {G : Heap}, G.statics = H2.statics → ∃ ps, G.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f) := by
    intro G e1; simpa [Heap.staticsOf?, e1, st2] using hpre
  have rG : ∀ {G : Heap}, G.statics = H2.statics → G.done = H2.done → SBGrowReady G := fun e1 e2 =>
    hr.of_statics (by rw [e1, st2]) (by rw [e2, dn2])
  -- the objects below `H2`'s size that the loop reads
  have kI : ∀ {G v}, FmtInv H2 G b va (h.size + 5) v → ∀ x, x < h.size → x ≠ b → x ≠ va → G.get? x = h.get? x :=
    fun I x hx h1 h2 => by rw [I.keep x (by omega) h1 h2 (by omega)]; exact k2h x hx
  have kN : ∀ {G v}, FmtInv H2 G b va (h.size + 5) v → ∀ x, h.size ≤ x → x < h.size + 5 → G.get? x = H1.get? x :=
    fun I x h1 h2 => by rw [I.keep x (by omega) (by omega) (by omega) (by omega)]; exact k2 x (by omega)
  have hel : ∀ {G v}, FmtInv H2 G b va (h.size + 5) v → G.get? h.size = some (.obj 3417 lf) :=
    fun I => by rw [kN I h.size (Nat.le_refl _) (by omega)]; exact hlf
  have hea' : ∀ {G v}, FmtInv H2 G b va (h.size + 5) v → G.get? (h.size + 2) = some (.rarr (.cls 0) arr) :=
    fun I => by rw [kN I (h.size + 2) (by omega) (by omega)]; exact hea
  have g0 : arr.getD 0 .null = .addr (h.size + 1) := by simp [Array.getD_eq_getD_getElem?, hp0]
  have g1 : arr.getD 1 .null = .addr (h.size + 3) := by simp [Array.getD_eq_getD_getElem?, hp1]
  have g2 : arr.getD 2 .null = .addr (h.size + 4) := by simp [Array.getD_eq_getD_getElem?, hp2]
  have ga : argv.getD 0 .null = .addr a := by simp [Array.getD_eq_getD_getElem?, ha0]
  have hj0 : argv.size > 0 := by
    rcases Nat.eq_zero_or_pos argv.size with e | e
    · simp [Array.getElem?_eq_none (show argv.size ≤ 0 by omega)] at ha0
    · exact e
  have hlen1 : (cs ++ lineFrom fdata 0 n).length = cs.length + n := by simp [lineFrom_length]
  have hlen2 : (cs ++ lineFrom fdata 0 n ++ lineFrom data 0 data.size).length = cs.length + n + data.size := by
    simp [lineFrom_length]; omega
  -- piece 1: `P`
  obtain ⟨G1, eG1⟩ : ∃ y, y = H2.put (h.size + 5) (.obj 3419 (itrOf (BitVec.ofNat 32 (0 + 1)) (BitVec.ofNat 32 0) mc h.size)) :=
    ⟨_, rfl⟩
  have I0' : FmtInv H2 G1 b va (h.size + 5) va := by rw [eG1]; exact I0.put_it _
  have hfxG1 : G1.get? (h.size + 1) = some (.obj 3531 (fixedOf s 0 n)) := by rw [kN I0' _ (by omega) (by omega)]; exact hfx1
  have hsbG1 : SBC G1 b va cs cap := Specs.HttpFormat.SBC.keep hsb (by rw [eG1, get?_put_ne (by omega)]; exact k2h b hbs)
    (by rw [eG1, get?_put_ne (by omega)]; exact k2h va hvs)
  have hfG1 : StrFields G1 s sva 0#32 fdata := Specs.HttpFormat.StrFields.keep hf (kI I0' s hss sb sv) (kI I0' sva hsvs svb hsv)
  obtain ⟨G1', v1, c1, hrun1, hsb1, hc1, hv1, hsz1', hk1', hst1', hdn1', -, -⟩ :=
    fixedPrint_runs env .null l hfxG1 (by rw [kI I0' fm hfms fmb fmv]; exact hfm) hfa (rG I0'.statics I0'.done) hsbG1 hfG1 hfb
      (Nat.zero_le n) (by omega) (preG I0'.statics) (by simp only [Nat.sub_zero]; omega)
  simp only [Nat.sub_zero] at hsb1 hc1
  have I1 : FmtInv H2 G1' b va (h.size + 5) v1 := I0'.print hk1' hv1 hsz1' hst1' hdn1'
  have hit1 : G1'.get? (h.size + 5) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (0 + 1)) (BitVec.ofNat 32 0) mc h.size)) := by
    rw [hk1' _ (by have := I0'.size; omega) (by omega) (by omega), eG1]; exact get?_put_self (by rw [sH2]; omega)
  -- piece 2: `%s`
  obtain ⟨G2, eG2⟩ : ∃ y, y = G1'.put (h.size + 5) (.obj 3419 (itrOf (BitVec.ofNat 32 (1 + 1)) (BitVec.ofNat 32 1) mc h.size)) :=
    ⟨_, rfl⟩
  have I1' : FmtInv H2 G2 b va (h.size + 5) v1 := by rw [eG2]; exact I1.put_it _
  have v1ne := I1.v_ne (by omega) (by omega)
  have hsbG2 : SBC G2 b v1 (cs ++ lineFrom fdata 0 n) c1 := Specs.HttpFormat.SBC.keep hsb1 (by rw [eG2, get?_put_ne (by omega)])
    (by rw [eG2, get?_put_ne v1ne])
  have haG2 : StrFields G2 a asv 0#32 data := Specs.HttpFormat.StrFields.keep ha (kI I1' a has ab av) (kI I1' asv hasvs asb hav)
  obtain ⟨G2', v2, c2, hrun2, hsb2, hc2, hv2, hsz2', hk2', hst2', hdn2', -, -⟩ :=
    specPrint_s env l (by rw [kN I1' (h.size + 3) (by omega) (by omega)]; exact hsp)
      (by rw [kI I1' fm hfms fmb fmv]; exact hfm) hfa (by rw [kI I1' a has ab av]; exact hao)
      (by rw [stG I1'.statics I1'.done]; exact hfl) (rG I1'.statics I1'.done) hsbG2 haG2 hab
      (by rw [hlen1]; omega) (by rw [hlen1]; omega)
  have I2 : FmtInv H2 G2' b va (h.size + 5) v2 := I1'.print hk2' hv2 hsz2' hst2' hdn2'
  have hit2' : G2'.get? (h.size + 5) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (1 + 1)) (BitVec.ofNat 32 1) mc h.size)) := by
    rw [hk2' _ (by have := I1'.size; omega) (by omega) v1ne.symm, eG2]
    exact get?_put_self (by have := I1.size; omega)
  -- piece 3: `Q`
  obtain ⟨G3, eG3⟩ : ∃ y, y = G2'.put (h.size + 5) (.obj 3419 (itrOf (BitVec.ofNat 32 (2 + 1)) (BitVec.ofNat 32 2) mc h.size)) :=
    ⟨_, rfl⟩
  have I2' : FmtInv H2 G3 b va (h.size + 5) v2 := by rw [eG3]; exact I2.put_it _
  have v2ne := I2.v_ne (by omega) (by omega)
  have hsbG3 : SBC G3 b v2 (cs ++ lineFrom fdata 0 n ++ lineFrom data 0 data.size) c2 :=
    Specs.HttpFormat.SBC.keep hsb2 (by rw [eG3, get?_put_ne (by omega)]) (by rw [eG3, get?_put_ne v2ne])
  have hfG3 : StrFields G3 s sva 0#32 fdata := Specs.HttpFormat.StrFields.keep hf (kI I2' s hss sb sv) (kI I2' sva hsvs svb hsv)
  obtain ⟨G3', v3, c3, hrun3, hsb3, hc3, hv3, hsz3', hk3', hst3', hdn3', -, -⟩ :=
    fixedPrint_runs env .null l (by rw [kN I2' (h.size + 4) (by omega) (by omega)]; exact hfx2)
      (by rw [kI I2' fm hfms fmb fmv]; exact hfm) hfa (rG I2'.statics I2'.done) hsbG3 hfG3 hfb
      (by omega) (Nat.le_refl _) (preG I2'.statics) (by rw [hlen2]; omega)
  have I3 : FmtInv H2 G3' b va (h.size + 5) v3 := I2'.print hk3' hv3 hsz3' hst3' hdn3'
  have hit3 : G3'.get? (h.size + 5) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (2 + 1)) (BitVec.ofNat 32 2) mc h.size)) := by
    rw [hk3' _ (by have := I2'.size; omega) (by omega) v2ne.symm, eG3]
    exact get?_put_self (by have := I2.size; omega)
  refine ⟨G3', v3, c3, ?_, by simpa only [List.append_assoc] using hsb3, by have := I3.size; omega,
    fun x hx h1 h2 => kI I3 x hx h1 h2, by rw [I3.statics, st2], by rw [I3.done, dn2]⟩
  -- the run
  refine runs_virtual_of_select hfm (show (GenHttp.Prog env).select 3527 18202 = some 18202 by kernel_rfl)
    (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».at_prog env) rfl ((GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b0]
  refine ARun.callRet (ensureOpen_runs env hfm hfa) rfl ?_
  refine ARun.callRet hparse rfl ?_
  refine ARun.callRet (iterator_runs env hlf hlf0 hits1) rfl ?_
  rw [← eH2, hsz1]
  refine ARun.jump ?_
  refine fmtLoop_fixed env (c := 0) (k := 3) hit2 (hel I0) hlf0 hlf1 hlf2 (hea' I0) (by omega) (by omega) (by omega) (by omega)
    g0 (by rw [kN I0 (h.size + 1) (by omega) (by omega)]; exact hfx1) (by omega) (by rw [← eG1]; exact hrun1) ?_
  refine fmtLoop_spec env (c := 1) (k := 3) (j := 0) hit1 (hel I1) hlf0 hlf1 hlf2 (hea' I1) (by omega) (by omega) (by omega)
    (by omega) g1 (by rw [kN I1 (h.size + 3) (by omega) (by omega)]; exact hsp) (by omega) rfl
    (by rw [kI I1 ar hars arb arv]; exact har) (by omega) (by decide) hj0 hargs (by rw [ga, ← eG2]; exact hrun2) ?_
  refine fmtLoop_fixed env (c := 2) (k := 3) hit2' (hel I2) hlf0 hlf1 hlf2 (hea' I2) (by omega) (by omega) (by omega) (by omega)
    g2 (by rw [kN I2 (h.size + 4) (by omega) (by omega)]; exact hfx2) (by omega) (by rw [← eG3]; exact hrun3) ?_
  exact fmtLoop_end env hit3 (hel I3) hlf2

/-- An interface call that selects the same method as a virtual call that runs: it runs the same. -/
theorem runs_interface_of_virtual {Q : Program} {i g g2 g' c a : Nat} {fs : Array Value} {m' : Method}
    {rest : List Value} {h : Heap} {o : Outcome}
    (hobj : h.get? a = some (.obj c fs)) (hsub : Q.isSub c i = true) (hsel : Q.select c g = some g')
    (hsel2 : Q.select c g2 = some g') (hm : Q.methods g' = some m') (hn : m'.native = false)
    (hr : Runs Q (.invoke (.virtual g) (.ref (.addr a) :: rest) h) o) :
    Runs Q (.invoke (.interface i g2) (.ref (.addr a) :: rest) h) o := by
  obtain ⟨n, hrun⟩ := hr
  cases n with
  | zero => rw [run_zero] at hrun; cases hrun
  | succ n =>
    rw [run_invoke_succ] at hrun
    simp only [invokeStep, resolve, Heap.dispatchClass, hobj, selectFor, hsel, thenOk, hm, hn, Bool.cond_false] at hrun
    exact runs_interface_of_select hobj hsub hsel2 hm hn ⟨n, hrun⟩

/-- **`formatter.toString()`** of an open formatter whose builder holds `cs` (not empty): a new
    `LATIN1` string of `cs` at the heap's end. -/
theorem fmtToString_runs (env : Env) {h : Heap} {fm b va cap : Nat} {ffs : Array Value} {cs : List Nat}
    (hfm : h.get? fm = some (.obj 3527 ffs)) (hfa : ffs[0]? = some (.ref (.addr b))) (hr : SBGrowReady h)
    (hsb : SBC h b va cs cap) (hne : cs ≠ []) :
    ∃ h' data', Runs (GenHttp.Prog env) (.invoke (.virtual 18214) [.ref (.addr fm)] h) (.returned (some (.ref (.addr h.size))) h') ∧
      StrFields h' h.size (h.size + 1) 0#32 data' ∧ fieldUnits 0#32 data' = cs ∧ Frame h h' h.size ∧
      h'.size = h.size + 2 := by
  have hfits := hsb.fits
  obtain ⟨bfs, hbo, -, -, -, -⟩ := hsb.obj
  obtain ⟨h', d', hrun, hsf, hfu, hfr, hsz⟩ : ∃ h' data', Runs (GenHttp.Prog env) (.invoke (.virtual 9779) [.ref (.addr b)] h)
      (.returned (some (.ref (.addr h.size))) h') ∧ StrFields h' h.size (h.size + 1) 0#32 data' ∧
      fieldUnits 0#32 data' = cs ∧ Frame h h' h.size ∧ h'.size = h.size + 2 := by
    by_cases hlt : cs.length < cap
    · obtain ⟨h', d', a1, a2, a3, a4, a5, -⟩ := sbc_toString (sbGrowProg_http env).toSBProg hr.toSBReady hsb hne hlt
      exact ⟨h', d', a1, a2, a3, a4, a5⟩
    · obtain ⟨h', d', a1, a2, a3, a4, a5, -⟩ := sbc_toString_full (sbGrowProg_http env) hr.toSBReady hsb hne (by omega)
      exact ⟨h', d', a1, a2, a3, a4, a5⟩
  refine ⟨h', d', ?_, hsf, hfu, hfr, hsz⟩
  refine runs_virtual_of_select hfm (show (GenHttp.Prog env).select 3527 18214 = some 18214 by kernel_rfl)
    (GenHttp.java_util_Formatter.«toString».at_prog env) rfl ((GenHttp.java_util_Formatter.«toString».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter.«toString».step, GenHttp.java_util_Formatter.«toString».step_b0]
  refine ARun.callRet (ensureOpen_runs env hfm hfa) rfl ?_
  simp only [Heap.withField, Heap.withObj, hfm, hfa, RetTy.proj]
  refine ARun.callRet (runs_interface_of_virtual hbo (show (GenHttp.Prog env).isSub 2314 2170 = true by kernel_rfl)
    (sbGrowProg_http env).toSBProg.sbToStringSel
    (show (GenHttp.Prog env).select 2314 9337 = some Gen.java_lang_StringBuilder.«toString».id by kernel_rfl)
    (sbGrowProg_http env).toSBProg.sbToString rfl hrun) rfl ?_
  exact ARun.halt

theorem LocaleReady.of_statics {h h' : Heap} {loc : Nat} (hR : LocaleReady h loc) (est : h'.statics = h.statics)
    (edn : h'.done = h.done) : LocaleReady h' loc := by
  have hs : ∀ c, h'.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, est]
  have hst : ∀ c, h'.started c = h.started c := fun c => by simp [Heap.started, hs, edn]
  exact ⟨by rw [hst]; exact hR.category, by rw [hst]; exact hR.locale, by simp only [hs]; exact hR.cats,
    by simp only [hs]; exact hR.statics⟩

theorem ParseReady.keep {h h' : Heap} {e0 ia : Nat} (hR : ParseReady h e0 ia) (est : h'.statics = h.statics)
    (edn : h'.done = h.done) (hk : ∀ x, x < h.size → h'.get? x = h.get? x) : ParseReady h' e0 ia := by
  have hs : ∀ c, h'.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, est]
  have hst : ∀ c, h'.started c = h.started c := fun c => by simp [Heap.started, hs, edn]
  obtain ⟨⟨s1, s2, s3, s4⟩, m, f, l, fx, sp, cv, lr, lt, lw⟩ := hR
  obtain ⟨ws, hws, hw3, he0⟩ := lr
  obtain ⟨a1, a2, vs, fs, hv, hv2, hia⟩ := lt
  obtain ⟨vs', ia', fs', ba, B, hv', hv2', hia', hv4, hba, hB1, hB2, hB3⟩ := lw
  exact ⟨⟨by simp only [hs]; exact s1, by rw [hst]; exact s2, by simp only [hs]; exact s3, by simp only [hs]; exact s4⟩,
    by rw [hst]; exact m, by rw [hst]; exact f, by rw [hst]; exact l, by rw [hst]; exact fx, by rw [hst]; exact sp,
    by rw [hst]; exact cv, ⟨ws, by rw [hs]; exact hws, hw3, by rw [hk _ (get?_lt he0)]; exact he0⟩,
    ⟨by rw [hst]; exact a1, by rw [hst]; exact a2, vs, fs, by rw [hs]; exact hv, hv2, by rw [hk _ (get?_lt hia)]; exact hia⟩,
    ⟨vs', ia', fs', ba, B, by rw [hs]; exact hv', hv2', by rw [hk _ (get?_lt hia')]; exact hia', hv4,
      by rw [hk _ (get?_lt hba)]; exact hba, hB1, hB2, hB3⟩⟩

/-- **`String.format("P%sQ", args)`** with a `LATIN1` string `args[0]`: a new `LATIN1` string of
    `P`, the argument and `Q` (`new Formatter()`, `format`, `toString`). -/
theorem stringFormat_oneSpec (env : Env) {h : Heap} {s sva a asv ar e0 ia n loc f : Nat}
    {fdata data : Array I32} {argv : Array Ref}
    (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hf : StrFields h s sva 0#32 fdata) (hfb : ByteVals fdata)
    (hpct : scanFrom fdata 37#32 0 fdata.size = some n) (hn0 : 0 < n) (hsl : latin1At fdata (n + 1) = 115)
    (hn2 : n + 2 < fdata.size) (hrest : scanFrom fdata 37#32 (n + 2) (fdata.size - (n + 2)) = none)
    (ha : StrFields h a asv 0#32 data) (hab : ByteVals data)
    (har : h.get? ar = some (.rarr (.cls 0) argv)) (ha0 : argv[0]? = some (.addr a)) (hargs : argv.size < 2 ^ 31)
    (hL : 8 * (16 + fdata.size + data.size) + 16 ≤ softMax) :
    ∃ h' r data', Calls (GenHttp.Prog env) 1 9608 [.ref (.addr s), .ref (.addr ar)] h (.returned (some (.ref (.addr r))) h') ∧
      StrFields h' r (r + 1) 0#32 data' ∧
      fieldUnits 0#32 data' = lineFrom fdata 0 n ++ lineFrom data 0 data.size ++ lineFrom fdata (n + 2) (fdata.size - (n + 2)) ∧
      h.size ≤ h'.size ∧ (∀ x, x < h.size → h'.get? x = h.get? x) ∧ h'.statics = h.statics ∧ h'.done = h.done := by
  obtain ⟨H, eH⟩ : ∃ y, y = h.alloc (.obj 3527 #[.ref .null, .ref .null, .ref .null]) := ⟨_, rfl⟩
  have sH : H.size = h.size + 1 := by rw [eH, size_alloc]
  have hfmH : H.get? h.size = some (.obj 3527 #[.ref .null, .ref .null, .ref .null]) := by rw [eH]; exact get?_alloc_self _ _
  obtain ⟨K, eK⟩ : ∃ y, y = (sbMade H).put h.size (.obj 3527 #[.ref (.addr H.size), .ref (.addr loc), .ref .null]) := ⟨_, rfl⟩
  obtain ⟨frM, sM⟩ := sbMade_frame H
  have sK : K.size = h.size + 3 := by rw [eK, size_put, sM, sH]
  have stK : K.statics = h.statics := by rw [eK, PipeIO.statics_put, frM.statics, eH]; rfl
  have dnK : K.done = h.done := by rw [eK]; show (sbMade H).done = h.done; rw [frM.done, eH]; rfl
  have kK : ∀ x, x < h.size → K.get? x = h.get? x := fun x hx => by
    rw [eK, get?_put_ne (by omega), frM.below x (by omega), eH, get?_alloc_lt hx]
  have hfmK : K.get? h.size = some (.obj 3527 #[.ref (.addr H.size), .ref (.addr loc), .ref .null]) := by
    rw [eK]; exact get?_put_self (by rw [sM]; omega)
  have hsbK : SBC K H.size (H.size + 1) [] 16 :=
    Specs.HttpFormat.SBC.keep (sbMade_sb H).toSBC (by rw [eK, get?_put_ne (by omega)]) (by rw [eK, get?_put_ne (by omega)])
  have hsK : ∀ c, K.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stK]
  have hstK : ∀ c, K.started c = h.started c := fun c => by simp [Heap.started, hsK, dnK]
  have hrK : SBGrowReady K := hr.of_statics stK dnK
  have hfK : StrFields K s sva 0#32 fdata := Specs.HttpFormat.StrFields.keep hf (kK s (get?_lt hf.obj.choose_spec.1)) (kK sva (get?_lt hf.arr))
  have haK : StrFields K a asv 0#32 data := Specs.HttpFormat.StrFields.keep ha (kK a (get?_lt ha.obj.choose_spec.1)) (kK asv (get?_lt ha.arr))
  have hsvs := get?_lt hf.arr
  have hasvs := get?_lt ha.arr
  obtain ⟨K', va', cap', hfmt, hsb', hsz', hk', hst', hdn'⟩ :=
    format_oneSpec env (.addr loc) hfmK rfl (hR.keep stK dnK kK) hrK (by rw [hstK]; exact hits) (by rw [hstK]; exact hfl)
      (by simp only [hsK]; exact hpre) hsbK hfK hfb hpct hn0 hsl hn2 hrest haK hab (by rw [kK ar (get?_lt har)]; exact har) ha0 hargs
      (by omega) (by omega) (by simpa using hL)
  have hne : ([] ++ lineFrom fdata 0 n ++ lineFrom data 0 data.size ++ lineFrom fdata (n + 2) (fdata.size - (n + 2))) ≠ [] := by
    intro e; have := congrArg List.length e; simp [lineFrom_length] at this; omega
  obtain ⟨K'', d', hts, hsf, hfu, hfr, hsz''⟩ :=
    fmtToString_runs env (by rw [hk' h.size (by omega) (by omega) (by omega)]; exact hfmK) rfl (hrK.of_statics hst' hdn') hsb' hne
  refine ⟨K'', K'.size, d', ?_, hsf, by rw [hfu]; simp, by have := hfr.grows; omega,
    fun x hx => by rw [hfr.below x (by omega), hk' x (by omega) (by omega) (by omega), kK x hx],
    by rw [hfr.statics, hst', stK], by rw [hfr.done, hdn', dnK]⟩
  rw [GenHttp.java_lang_String.«format_Ljava_lang_StringALjava_lang_Object_Ljava_lang_String».calls_iff env _ _ h hR.str.started1]
  simp only [AReaches, GenHttp.java_lang_String.«format_Ljava_lang_StringALjava_lang_Object_Ljava_lang_String».step, GenHttp.java_lang_String.«format_Ljava_lang_StringALjava_lang_Object_Ljava_lang_String».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hR.formatter) ?_
  rw [show (GenHttp.Prog env).fieldsOf 3527 = #[.ref .null, .ref .null, .ref .null] by kernel_rfl, ← eH]
  refine ARun.callRet (formatterInit_runs env hfmH (hLR.of_statics (by rw [eH]; rfl) (by rw [eH]; rfl)) (by rw [eH]; exact hff)
    (hr.toSBReady.of_statics (by rw [eH]; rfl) (by rw [eH]; rfl))) rfl ?_
  rw [← eK]
  refine ARun.callRet (rv := some (.ref (.addr h.size))) (h2 := K') ?_ rfl ?_
  · refine runs_virtual_of_select hfmK (show (GenHttp.Prog env).select 3527 18201 = some 18201 by kernel_rfl)
      (GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».at_prog env) rfl ((GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».correct _ _ _ _ K _).2 ?_)
    simp only [AReaches, GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b0, Heap.withField, Heap.withObj, hfmK, RetTy.proj,
      show (#[Value.ref (.addr H.size), .ref (.addr loc), .ref .null])[1]? = some (.ref (.addr loc)) from rfl]
    exact ARun.callRet hfmt rfl ARun.halt
  refine ARun.callRet hts rfl ?_
  exact ARun.halt

end Specs.HttpFormat
