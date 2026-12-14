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
  Specs.HttpHeaderMap Specs.HttpHeadersOf Specs.HttpHeaderField Specs.HttpTwo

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

end Specs.HttpFormat
