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
  Specs.HttpHeaderMap Specs.HttpHeadersOf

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

end Specs.HttpFormat
