import Specs.HttpNull
import Specs.JDKStringBuilderGrow
import GenHttp.Facts.java_lang_String
import GenHttp.Facts.java_lang_Math
import GenHttp.Facts.java_util_Formatter
import GenHttp.Facts.java_util_Formatter_S_FixedString
import GenHttp.Facts.java_util_Formatter_S_FormatSpecifier
import GenHttp.Facts.java_util_Formatter_S_Conversion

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

end Specs.HttpFormat
