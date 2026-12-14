/-
  Specs/HttpStatusLine.lean — the JDK's HTTP/1.1 parser reads a status line (issue #16, stage 2).

  NOT trusted.  `jdk.internal.net.http.Http1HeaderParser` is the parser of the JDK's HTTP client
  (`java.net.http.HttpClient`) for the head of an HTTP/1.1 response.  It is in the third subject's
  program (`GenHttp`: scripts/httpclient.lock), whose JDK ids are Gen's, so the specifications of
  the JDK's `String`, `StringBuilder`, `Integer` and `ByteBuffer` apply to it through their
  bundles (`StrProg`, `SBProg`, `IntProg`, `BufProg`: instances below, by `rfl`).
-/
import Specs.JDKBuffer
import Specs.JDKInteger
import Specs.JDKSubstring
import GenHttp.Facts.jdk_internal_net_http_Http1HeaderParser

open JVM SpecLib Specs.JDKString Specs.JDKBuffer Specs.JDKInteger Specs.JDKStartsWith Specs.JDKSubstring

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpStatusLine

/-! ### The JDK in the third subject's program -/

theorem strProg_http (env : Env) : StrProg (GenHttp.Prog env) := by
  constructor <;> first | rfl | exact ⟨_, rfl⟩

theorem sbProg_http (env : Env) : SBProg (GenHttp.Prog env) := by
  constructor
  case toStrProg => exact strProg_http env
  case native => exact ⟨env, GenHttp.refl, rfl⟩
  case objInit =>
    intro h b c fs _ _
    exact runs_special (m := GenHttp.java_lang_Object.«new».method) rfl rfl ⟨1, rfl⟩
  all_goals first | rfl | exact ⟨_, rfl⟩

theorem intProg_http (env : Env) : IntProg (GenHttp.Prog env) := by
  constructor
  case toStrProg => exact strProg_http env
  case characterDataInit =>
    exact JVM.init_noop (P := GenHttp.Prog env) (c := 2188) rfl rfl rfl
      (And.intro (JVM.init_noop (P := GenHttp.Prog env) (c := 0) rfl rfl rfl True.intro) True.intro)
  all_goals first | rfl | exact ⟨_, rfl⟩

theorem bufProg_http (env : Env) : BufProg (GenHttp.Prog env) := by
  constructor <;> rfl

/-! ### `get(input)`: the next byte, as an ISO-8859-1 character -/

/-- What `(char) (b & 0xFF)` is of a byte `b` read as `byte`: its unsigned value. -/
theorem uchar_byte : ∀ n : Fin 256,
    BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16
      (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 8 n.val)) &&& 255#32)))) = BitVec.ofNat 32 n.val := by
  decide

theorem uchar (x : I32) :
    BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16
      (BitVec.signExtend 32 (BitVec.setWidth 8 x) &&& 255#32)))) = BitVec.ofNat 32 (x.toNat % 256) := by
  have h8 : BitVec.setWidth 8 x = BitVec.ofNat 8 (x.toNat % 256) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [h8]
  exact uchar_byte ⟨x.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- The byte at index `i` of an array, as an unsigned value. -/
def ubyte (data : Array I32) (i : Nat) : Nat := (data.getD i 0#32).toNat % 256

/-- **`get(input)`** of a heap buffer below its limit: the byte at the position, as an
    ISO-8859-1 character (its unsigned value); the position moves on by one. -/
theorem get_runs (env : Env) {h : Heap} {p b hb : Nat} {fs : Array Value} {pos lim off : Nat} {data : Array I32}
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) :
    Runs (GenHttp.Prog env)
      (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«get».id) [.ref (.addr p), .ref (.addr b)] h)
      (.returned (some (.int (BitVec.ofNat 32 (ubyte data (pos + off))))) (advanced h b fs pos)) := by
  refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«get».at_prog env) rfl
    ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«get».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«get».step,
    GenHttp.jdk_internal_net_http_Http1HeaderParser.«get».step_b0]
  refine ARun.callRet (Specs.JDKBuffer.get_runs (bufProg_http env) hB hlt) rfl ?_
  simp only [uchar, ubyte]
  exact ARun.halt

/-! ### Frames: what a step leaves alone -/

theorem _root_.Specs.JDKBuffer.BufAt.frame {h h' : Heap} {b hb : Nat} {fs : Array Value} {pos lim off : Nat} {data : Array I32}
    (hB : BufAt h b hb fs pos lim off data) (e1 : h'.get? b = h.get? b) (e2 : h'.get? hb = h.get? hb) :
    BufAt h' b hb fs pos lim off data :=
  ⟨e1 ▸ hB.obj, hB.fpos, hB.flim, hB.farr, hB.foff, e2 ▸ hB.fdata, hB.bounds, hB.ne⟩

theorem _root_.Specs.JDKBuffer.BufAt.advance {h : Heap} {b hb : Nat} {fs : Array Value} {pos lim off : Nat} {data : Array I32}
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) :
    BufAt (advanced h b fs pos) b hb (fs.setIfInBounds 1 (.int (BitVec.ofNat 32 (pos + 1)))) (pos + 1) lim off data := by
  obtain ⟨hp, hl, hs⟩ := hB.bounds
  refine ⟨get?_put_self (get?_lt hB.obj), ?_, ?_, ?_, ?_, ?_, ⟨by omega, hl, hs⟩, hB.ne⟩
  · have : 1 < fs.size := by
      have := hB.fpos; rw [Array.getElem?_eq_some_iff] at this; exact this.1
    rw [Array.getElem?_setIfInBounds]; simp [this]
  · rw [Array.getElem?_setIfInBounds]; simp [hB.flim]
  · rw [Array.getElem?_setIfInBounds]; simp [hB.farr]
  · rw [Array.getElem?_setIfInBounds]; simp [hB.foff]
  · simp only [advanced]; rw [get?_put_ne (Ne.symm hB.ne)]; exact hB.fdata

theorem _root_.Specs.JDKString.SB.frame {h h' : Heap} {b va : Nat} {cs : List Nat} (hsb : SB h b va cs)
    (e1 : h'.get? b = h.get? b) (e2 : h'.get? va = h.get? va) : SB h' b va cs := by
  obtain ⟨fs, hobj, rest⟩ := hsb.obj
  obtain ⟨data, harr, rest2⟩ := hsb.arr
  exact ⟨⟨fs, e1 ▸ hobj, rest⟩, ⟨data, e2 ▸ harr, rest2⟩, hsb.short, hsb.chars, hsb.ne⟩

/-- The characters of the status line: `n` bytes of the array from `st` on, unsigned. -/
def lineFrom (data : Array I32) (st n : Nat) : List Nat := (List.range n).map fun i => ubyte data (st + i)

theorem lineFrom_succ (data : Array I32) (st j : Nat) :
    lineFrom data st (j + 1) = lineFrom data st j ++ [ubyte data (st + j)] := by
  simp [lineFrom, List.range_succ]

theorem lineFrom_length (data : Array I32) (st n : Nat) : (lineFrom data st n).length = n := by
  simp [lineFrom]

theorem ubyte_lt (data : Array I32) (i : Nat) : ubyte data i < 256 := Nat.mod_lt _ (by decide)

/-- The check against the largest head: `count + 1 ≤ max`. -/
theorem count_ok (j : Nat) (M : I64) (hj : j + 1 < 2 ^ 31) (hM : ((j + 1 : Nat) : Int) ≤ M.toInt) :
    BitVec.sle (lcmpVal (BitVec.signExtend 64 (BitVec.ofNat 32 (j + 1))) M) 0#32 = true := by
  have e : BitVec.signExtend 64 (BitVec.ofNat 32 (j + 1)) = BitVec.ofNat 64 (j + 1) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide), toInt_ofNat_small hj]
    rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  rw [e]
  unfold lcmpVal
  have hi : (BitVec.ofNat 64 (j + 1)).toInt = (j + 1 : Nat) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
  by_cases hlt : (BitVec.ofNat 64 (j + 1)).slt M = true
  · simp only [hlt, Bool.cond_true]; decide
  · simp only [Bool.not_eq_true] at hlt
    simp only [hlt, Bool.cond_false]
    have heq : BitVec.ofNat 64 (j + 1) = M := by
      apply BitVec.eq_of_toInt_eq
      simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not] at hlt
      omega
    simp [heq]

/-! ### `readResumeStatusLine(input)`: the loop -/

section
variable (env : Env) (h0 : Heap) (p sbA va b hb : Nat) (cs : List Nat) (pos lim off : Nat) (data : Array I32)

/-- What holds after `j` characters of the line: they are in the builder, the buffer is `j` on,
    the parser object and the classes are as they were. -/
structure Read (H : Heap) (j : Nat) : Prop where
  sb : SB H sbA va (cs ++ lineFrom data (pos + off) j)
  buf : ∃ fs, BufAt H b hb fs (pos + j) lim off data
  parser : H.get? p = h0.get? p
  statics : H.statics = h0.statics
  done : H.done = h0.done
  others : ∀ a, a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H.get? a = h0.get? a
  mirrors : H.mirrors = h0.mirrors
  strs : H.strings = h0.strings

end

theorem ofNat_ne_of_lt {c d : Nat} (hc : c < 256) (hd : d < 256) (hne : c ≠ d) :
    decide (BitVec.ofNat 32 c = BitVec.ofNat 32 d) = false := by
  simp only [decide_eq_false_iff_not]
  intro e; exact hne (ofNat32_inj (by omega) (by omega) e)

/-- **The loop** of `readResumeStatusLine` (blocks `b17` to `b31`), by induction on what is left
    of the line: with `j` of its `n` characters read into the builder, it reads the rest, then the
    CR after them, and sets the parser's state to `STATUS_LINE_FOUND_CR`. -/
theorem status_loop (env : Env) {h0 : Heap} {p sbA va b hb : Nat} {cs : List Nat} {pos lim off n : Nat}
    {data : Array I32} {pfs : Array Value} {M : I64} {x : Ref} {vs : Array Value}
    (hr : SBReady h0) (hp : h0.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hst : h0.staticsOf? 12181 = some vs) (hx : vs[2]? = some (.ref x))
    (hne : p ≠ b ∧ p ≠ sbA ∧ p ≠ va ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hcr : ubyte data (pos + off + n) = 13) (hroom : pos + n < lim)
    (hlen : cs.length + n < 16) (hM : (n : Int) ≤ M.toInt) :
    ∀ (k j : Nat) (c : I32) (H : Heap), j + k = n → Read h0 p sbA va b hb cs pos lim off data H j →
      ∃ h', AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step (GenHttp.Prog env))
          (.b17 (.addr p) (.addr b) M (BitVec.ofNat 32 j) c) H (.returned none h') ∧
        SB h' sbA va (cs ++ lineFrom data (pos + off) n) ∧ (∃ fs, BufAt h' b hb fs (pos + n + 1) lim off data) ∧
        h'.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref x))) ∧ h'.statics = h0.statics ∧ h'.done = h0.done ∧
        (∀ a, a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h0.get? a) ∧ h'.mirrors = h0.mirrors ∧
        h'.strings = h0.strings := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hne
  intro k
  induction k with
  | zero =>
    intro j c H hj hR
    simp only [Nat.add_zero] at hj
    subst hj
    obtain ⟨fs, hB⟩ := hR.buf
    have hHp : H.get? p = some (.obj 12176 pfs) := hR.parser.trans hp
    have hbyte : ubyte data (pos + j + off) = 13 := by rw [show pos + j + off = pos + off + j by omega]; exact hcr
    have h1p : (advanced H b fs (pos + j)).get? p = some (.obj 12176 pfs) := by simp only [advanced]; rw [get?_put_ne n1]; exact hHp
    have hst1 : (advanced H b fs (pos + j)).staticsOf? 12181 = some vs := by
      simp only [advanced, Heap.put, Heap.staticsOf?]; rw [hR.statics]; exact hst
    refine ⟨(advanced H b fs (pos + j)).put p (.obj 12176 (pfs.setIfInBounds 6 (.ref x))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b17]
      refine ARun.callRet (hasRemaining_runs (bufProg_http env) hB) rfl ?_
      simp only [show decide (pos + j < lim) = true by simp; omega, Bool.cond_true,
        show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b20]
      refine ARun.callRet (get_runs env hB (by omega)) rfl ?_
      simp only [hbyte, show decide (BitVec.ofNat 32 13 = 13#32) = true by decide, Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b48, show decide (BitVec.ofNat 32 13 = 13#32) = true by decide, Bool.not_true,
        Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b51]
      refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst1])) ?_
      simp only [Heap.withStatic, Heap.withStatics, hst1, hx, RetTy.proj, Heap.withObj, h1p]
      refine ARun.jump ?_
      simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b61]
      exact ARun.halt
    · refine hR.sb.frame ?_ ?_
      · simp only [advanced]; rw [get?_put_ne (Ne.symm n2), get?_put_ne (Ne.symm n5)]
      · simp only [advanced]; rw [get?_put_ne (Ne.symm n3), get?_put_ne (Ne.symm n6)]
    · refine ⟨_, (hB.advance (by omega)).frame ?_ ?_⟩
      · rw [get?_put_ne (Ne.symm n1)]
      · rw [get?_put_ne (Ne.symm n4)]
    · exact get?_put_self (get?_lt h1p)
    · simp only [advanced, Heap.put]; exact hR.statics
    · simp only [advanced, Heap.put]; exact hR.done
    · intro a hap hab has hav
      rw [get?_put_ne hap]; simp only [advanced]; rw [get?_put_ne hab]; exact hR.others a hap hab has hav
    · simp only [advanced, Heap.put]; exact hR.mirrors
    · simp only [advanced, Heap.put]; exact hR.strs
  | succ k ih =>
    intro j c H hj hR
    obtain ⟨fs, hB⟩ := hR.buf
    have hjn : j < n := by omega
    have hHp : H.get? p = some (.obj 12176 pfs) := hR.parser.trans hp
    obtain ⟨ch, hch⟩ : ∃ ch, ch = ubyte data (pos + off + j) := ⟨_, rfl⟩
    have hbyte : ubyte data (pos + j + off) = ch := by rw [show pos + j + off = pos + off + j by omega, hch]
    obtain ⟨hn13, hn10⟩ := hline j hjn
    rw [← hch] at hn13 hn10
    have h1p : (advanced H b fs (pos + j)).get? p = some (.obj 12176 pfs) := by simp only [advanced]; rw [get?_put_ne n1]; exact hHp
    have hsb1 : SB (advanced H b fs (pos + j)) sbA va (cs ++ lineFrom data (pos + off) j) := by
      refine hR.sb.frame ?_ ?_
      · simp only [advanced]; rw [get?_put_ne (Ne.symm n5)]
      · simp only [advanced]; rw [get?_put_ne (Ne.symm n6)]
    have hr1 : SBReady (advanced H b fs (pos + j)) := hr.of_statics (by simp only [advanced, Heap.put]; exact hR.statics)
      (by simp only [advanced, Heap.put]; exact hR.done)
    have hroom' : (cs ++ lineFrom data (pos + off) j).length + 1 < 16 := by
      simp [lineFrom_length]; omega
    obtain ⟨H2, hap, hsb2, hfr2, -, honly⟩ := sb_append (sbProg_http env) hr1 hsb1 ch (hch ▸ ubyte_lt _ _) hroom'
    have hR2 : Read h0 p sbA va b hb cs pos lim off data H2 (j + 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [lineFrom_succ, ← List.append_assoc, ← hch]; exact hsb2
      · rw [show pos + (j + 1) = pos + j + 1 by omega]
        exact ⟨_, (hB.advance (by omega)).frame (honly b n5 n6) (honly hb n7 n8)⟩
      · rw [honly p n2 n3]; exact h1p.trans hp.symm
      · rw [hfr2.statics]; simp only [advanced, Heap.put]; exact hR.statics
      · rw [hfr2.done]; simp only [advanced, Heap.put]; exact hR.done
      · intro a hap hab has hav
        rw [honly a has hav]; simp only [advanced]; rw [get?_put_ne hab]; exact hR.others a hap hab has hav
      · rw [hfr2.mirrors]; simp only [advanced, Heap.put]; exact hR.mirrors
      · rw [hfr2.strings]; simp only [advanced, Heap.put]; exact hR.strs
    obtain ⟨h', hrun, rest⟩ := ih (j + 1) (BitVec.ofNat 32 ch) H2 (by omega) hR2
    refine ⟨h', ?_, rest⟩
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b17]
    refine ARun.callRet (hasRemaining_runs (bufProg_http env) hB) rfl ?_
    simp only [show decide (pos + j < lim) = true by simp; omega, Bool.cond_true,
      show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b20]
    refine ARun.callRet (get_runs env hB (by omega)) rfl ?_
    have e13 := ofNat_ne_of_lt (hch ▸ ubyte_lt data (pos + off + j)) (by decide : 13 < 256) hn13
    have e10 := ofNat_ne_of_lt (hch ▸ ubyte_lt data (pos + off + j)) (by decide : 10 < 256) hn10
    simp only [hbyte]
    simp only [show (13#32 : I32) = BitVec.ofNat 32 13 from rfl, e13, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b27, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, e10, Bool.not_false,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b31, Heap.withField, Heap.withObj, h1p, hp0, RetTy.proj]
    refine ARun.callRet hap rfl ?_
    simp only [count_ok j M (by omega) (by omega), Bool.cond_true, ofNat_add]
    exact ARun.jump hrun

/-- The bound `readResumeStatusLine` reads against: the largest head (`MAX_HTTP_HEADER_SIZE`)
    less what the parser has taken (`size`), 32, and what is in the builder. -/
def readMax (MAX : I32) (S : I64) (k : Nat) : I64 :=
  ((BitVec.signExtend 64 MAX - S) - 32#64) - BitVec.signExtend 64 (BitVec.ofNat 32 k)

/-- **`readResumeStatusLine(input)`**, on a buffer holding the rest of a status line of `n`
    characters (none a CR or an LF) followed by a CR: the characters are added to the parser's
    builder, the buffer moves past the CR, and the parser's state is `STATUS_LINE_FOUND_CR`
    (static 2 of `Http1HeaderParser.State`); nothing else of the parser changes. -/
theorem readResumeStatusLine_runs (env : Env) {h : Heap} {p sbA va b hb : Nat} {cs : List Nat}
    {pos lim off n : Nat} {data : Array I32} {fs pfs ws vs : Array Value} {MAX : I32} {S : I64} {x : Ref}
    (hr : SBReady h) (hp : h.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hp5 : pfs[5]? = some (.long S))
    (hsp : h.staticsOf? 12176 = some ws) (hmax : ws[5]? = some (.int MAX))
    (hst : h.staticsOf? 12181 = some vs) (hx : vs[2]? = some (.ref x))
    (hne : p ≠ b ∧ p ≠ sbA ∧ p ≠ va ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hsb : SB h sbA va cs) (hB : BufAt h b hb fs pos lim off data)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hcr : ubyte data (pos + off + n) = 13) (hroom : pos + n < lim)
    (hlen : cs.length + n < 16) (hM : (n : Int) ≤ (readMax MAX S cs.length).toInt) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      SB h' sbA va (cs ++ lineFrom data (pos + off) n) ∧ (∃ fs', BufAt h' b hb fs' (pos + n + 1) lim off data) ∧
      h'.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref x))) ∧ h'.statics = h.statics ∧ h'.done = h.done ∧
      (∀ a, a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h.get? a) ∧ h'.mirrors = h.mirrors ∧
      h'.strings = h.strings := by
  have hR : Read h p sbA va b hb cs pos lim off data h 0 :=
    ⟨by simpa [lineFrom] using hsb, ⟨fs, by simpa using hB⟩, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, rfl, rfl⟩
  obtain ⟨h', hrun, rest⟩ := status_loop env hr hp hp0 hst hx hne hline hcr hroom hlen hM n 0 0#32 h (by omega) hR
  refine ⟨h', runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».correct _ _ _ h _).2 ?_), rest⟩
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hmax, RetTy.proj, Heap.withField, Heap.withObj, hp, hp5, hp0]
  refine ARun.callRet (sb_length (sbProg_http env) hsb 9767 (sbProg_http env).sbLengthSel) rfl ?_
  exact ARun.jump hrun

/-! ### The literal `"HTTP/1."` -/

/-- The code units of `"HTTP/1."`. -/
def lit : List Nat := utf16 "HTTP/1."

theorem lit_facts : lit = [72, 84, 84, 80, 47, 49, 46] ∧ strCoder lit = 0#32 ∧ (strBytes lit).size = 7 ∧
    fieldUnits 0#32 (strBytes lit) = lit := by
  decide

/-- The heap's interned `"HTTP/1."`, if it has one, is a `LATIN1` string of those bytes. -/
def LitOK (h : Heap) : Prop :=
  h.strings.lookup lit = none ∨ ∃ a va, h.strings.lookup lit = some a ∧ StrFields h a va 0#32 (strBytes lit)

/-- **`ldc "HTTP/1."`**: a `LATIN1` string of its bytes; the heap only grows. -/
theorem intern_lit {h : Heap} (hl : LitOK h) :
    ∃ va, StrFields (h.intern "HTTP/1.").2 (h.intern "HTTP/1.").1 va 0#32 (strBytes lit) ∧
      (h.intern "HTTP/1.").2.statics = h.statics ∧ (h.intern "HTTP/1.").2.done = h.done ∧
      (∀ x, x < h.size → (h.intern "HTTP/1.").2.get? x = h.get? x) ∧
      h.size ≤ (h.intern "HTTP/1.").2.size ∧ (h.intern "HTTP/1.").2.size ≤ h.size + 2 := by
  obtain ⟨_, hc, hsz, _⟩ := lit_facts
  unfold Heap.intern
  rw [show utf16 "HTTP/1." = lit from rfl]
  unfold Heap.internUnits
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · rw [hn]
    simp only [Heap.newStringUnits]
    refine ⟨h.size, ⟨⟨#[.ref (.addr h.size), .int (strCoder lit), .int 0#32, .int 0#32], ?_, rfl, ?_⟩, ?_, Or.inl rfl, ?_, ?_⟩, ?_, ?_⟩
    · show ((h.alloc _).alloc _).get? (h.alloc _).size = _
      exact get?_alloc_self _ _
    · simp [hc]
    · show ((h.alloc _).alloc _).get? h.size = _
      rw [get?_alloc_lt (by rw [size_alloc]; omega)]; exact get?_alloc_self _ _
    · rw [hsz]; decide
    · intro e; cases e
    · rfl
    · refine ⟨rfl, fun x hx => ?_, ?_, ?_⟩
      · show ((h.alloc _).alloc _).get? x = h.get? x
        rw [get?_alloc_lt (by rw [size_alloc]; omega), get?_alloc_lt hx]
      · show h.size ≤ ((h.alloc _).alloc _).size
        rw [size_alloc, size_alloc]; omega
      · show ((h.alloc _).alloc _).size ≤ h.size + 2
        rw [size_alloc, size_alloc]; omega
  · simp only [hs]
    refine ⟨va, hf, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl | (intros; trivial) | omega

/-! ### What `readStatusLineFeed` leaves alone -/

theorem swProg_http (env : Env) : SWProg (GenHttp.Prog env) := by
  constructor
  case toStrProg => exact strProg_http env
  all_goals first | rfl | exact ⟨_, rfl⟩

theorem subProg_http (env : Env) : SubProg (GenHttp.Prog env) := by
  constructor
  case toSBProg => exact sbProg_http env
  all_goals first | rfl | exact ⟨_, rfl⟩

/-- `new StringBuilder()` changes no object that was there and interns nothing. -/
theorem sbMade_frame (H : Heap) : Frame H (sbMade H) H.size ∧ (sbMade H).size = H.size + 2 := by
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, rfl, fun a ha => ?_, ?_, rfl, rfl⟩
    · unfold sbMade
      rw [get?_put_ne (by omega), get?_put_ne (by omega), get?_alloc_lt (by rw [size_alloc]; omega),
        get?_alloc_lt ha]
    · simp [sbMade, size_put, size_alloc]; omega
  · simp [sbMade, size_put, size_alloc]

/-- The new builder `sbMade` makes is empty. -/
theorem sbMade_sb (h : Heap) : SB (sbMade h) h.size (h.size + 1) [] := by
  refine ⟨⟨(#[Value.ref .null, .int 0#32, .int 0#32, .int 0#32].setIfInBounds 0 (.ref (.addr (h.size + 1)))).setIfInBounds 1
      (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32))), ?_, ?_, ?_, ?_, ?_⟩, ⟨Array.replicate 16 0#32, ?_, by simp, fun i hi => absurd hi (by simp)⟩, by simp,
    fun c hc => absurd hc (by simp), by omega⟩
  · exact get?_put_self (by simp [size_put, size_alloc]; omega)
  · simp
  · simp
  · simp
  · simp
  · simp only [sbMade]
    rw [get?_put_ne (by omega), get?_put_ne (by omega)]
    have := get?_alloc_self (h.alloc (.obj 2314 #[.ref .null, .int 0#32, .int 0#32, .int 0#32])) (.iarr .byte (Array.replicate 16 0#32))
    rw [size_alloc] at this
    exact this

/-- The heap `H` keeps what `h` had, but for the parser at `p` and the buffer at `b`: the static
    fields, the completed initialisations, every other object. -/
structure Kept (h H : Heap) (p b : Nat) : Prop where
  statics : H.statics = h.statics
  done : H.done = h.done
  objs : ∀ a, a < h.size → a ≠ p → a ≠ b → H.get? a = h.get? a
  grows : h.size ≤ H.size
  mirrors : H.mirrors = h.mirrors

theorem intern_lookup' {h : Heap} {s : String} {u : List Nat} (hu : u ≠ utf16 s) :
    (h.intern s).2.strings.lookup u = h.strings.lookup u := by
  unfold Heap.intern Heap.internUnits
  split
  · rfl
  · simp only [Heap.newStringUnits, List.lookup, show (u == utf16 s) = false by simp [hu]]
    rfl

theorem intern_mirrors (h : Heap) (s : String) : (h.intern s).2.mirrors = h.mirrors := by
  unfold Heap.intern Heap.internUnits
  split
  · rfl
  · rfl

theorem Kept.refl (h : Heap) (p b : Nat) : Kept h h p b := ⟨rfl, rfl, fun _ _ _ _ => rfl, Nat.le_refl _, rfl⟩

theorem Kept.frame {h H H' : Heap} {p b : Nat} (k : Kept h H p b) (f : Frame H H' H.size) : Kept h H' p b :=
  ⟨f.statics.trans k.statics, f.done.trans k.done,
    fun a ha hp hb => (f.below a (by have := k.grows; omega)).trans (k.objs a ha hp hb), Nat.le_trans k.grows f.grows,
    f.mirrors.trans k.mirrors⟩

theorem Kept.put {h H : Heap} {p b : Nat} (k : Kept h H p b) (x : Nat) (o : HeapObj) (hx : x = p ∨ x = b ∨ h.size ≤ x) :
    Kept h (H.put x o) p b :=
  ⟨k.statics, k.done, fun a ha hp hb => by rw [get?_put_ne (by omega)]; exact k.objs a ha hp hb,
    by rw [size_put]; exact k.grows, k.mirrors⟩

theorem Kept.alloc {h H : Heap} {p b : Nat} (k : Kept h H p b) (o : HeapObj) : Kept h (H.alloc o) p b :=
  k.frame (Frame.alloc H o (Nat.le_refl _))

/-- Ready classes stay ready. -/
theorem Kept.sbReady {h H : Heap} {p b : Nat} (k : Kept h H p b) (hr : SBReady h) : SBReady H :=
  hr.of_statics k.statics k.done

theorem Kept.digitReady {h H : Heap} {p b : Nat} {pfs : Array Value} {bfs : Array Value} (k : Kept h H p b)
    (hr : DigitReady h) (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs)) :
    DigitReady H := by
  have hs : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, k.statics]
  have hst : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hs, k.done]
  obtain ⟨vs, da, ia, D, fs, h2194, hd, hi, hD, hsz, hsm, hvals, hnd, hobj⟩ := hr.latin1
  have nda_p : da ≠ p := fun e => by rw [e, hp] at hD; cases hD
  have nda_b : da ≠ b := fun e => by rw [e, hb] at hD; cases hD
  have nia_p : ia ≠ p := fun e => by rw [e, hp] at hobj; cases hobj
  have nia_b : ia ≠ b := fun e => by rw [e, hb] at hobj; cases hobj
  refine ⟨by rw [hst]; exact hr.integer, by rw [hst]; exact hr.character,
    ⟨vs, da, ia, D, fs, by rw [hs]; exact h2194, hd, hi, ?_, hsz, hsm, hvals, hnd, ?_⟩⟩
  · rw [k.objs da (get?_lt hD) nda_p nda_b]; exact hD
  · rw [k.objs ia (get?_lt hobj) nia_p nia_b]; exact hobj

theorem Kept.strFields {h H : Heap} {p b : Nat} {a va : Nat} {coder : I32} {data : Array I32} (k : Kept h H p b)
    (hf : StrFields h a va coder data) (hap : a ≠ p) (hab : a ≠ b) (hvp : va ≠ p) (hvb : va ≠ b) :
    StrFields H a va coder data := by
  obtain ⟨fs, hobj, rest⟩ := hf.obj
  exact ⟨⟨fs, by rw [k.objs a (get?_lt hobj) hap hab]; exact hobj, rest⟩,
    by rw [k.objs va (get?_lt hf.arr) hvp hvb]; exact hf.arr, hf.coder01, hf.small, hf.even⟩

theorem Kept.litOK {h H : Heap} {p b : Nat} {pfs bfs : Array Value} (k : Kept h H p b) (hstr : H.strings = h.strings)
    (hl : LitOK h) (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs)) : LitOK H := by
  unfold LitOK
  rw [hstr]
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · exact Or.inl hn
  · obtain ⟨fs, hobj, _⟩ := hf.obj
    have nap : a ≠ p := fun e => by rw [e, hp] at hobj; cases hobj
    have nab : a ≠ b := fun e => by rw [e, hb] at hobj; cases hobj
    have nvp : va ≠ p := fun e => by have := hf.arr; rw [e, hp] at this; cases this
    have nvb : va ≠ b := fun e => by have := hf.arr; rw [e, hb] at this; cases this
    exact Or.inr ⟨a, va, hs, k.strFields hf nap nab nvp nvb⟩

/-! ### The status line's bytes -/

theorem sx_lit : ∀ k : Fin 7, (strBytes lit).getD k.val 0#32 =
    BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 (lit.getD k.val 0))) := by
  decide

/-- A string whose characters start with `HTTP/1.` has the bytes of the literal first. -/
theorem sameFrom_lit {d : Array I32} {cs : List Nat} (h7 : 7 ≤ cs.length) (hpre : cs.take 7 = lit)
    (hb : ∀ (i : Nat) (hi : i < cs.length), d[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i])))) :
    sameFrom d (strBytes lit) 0 7 = true := by
  simp only [sameFrom, List.all_eq_true, List.mem_range, decide_eq_true_eq, Nat.zero_add]
  intro j hj
  have hd := hb j (by omega)
  have hc : cs[j]'(by omega) = lit.getD j 0 := by
    rw [← hpre]; simp [List.getD, List.getElem?_take, hj, List.getElem?_eq_getElem (show j < cs.length by omega)]
  obtain ⟨hjd, hdj⟩ := Array.getElem?_eq_some_iff.1 hd
  have e1 : d.getD j 0#32 = d[j] := by simp [Array.getD, hjd]
  rw [e1, hdj, hc, sx_lit ⟨j, hj⟩]

theorem copyWithin_from_getElem? {α : Type} (src dst : Array α) (f len i : Nat) (hl : f + len ≤ src.size)
    (hd : len ≤ dst.size) :
    (copyWithin src f dst 0 len)[i]? = if i < len then src[f + i]? else dst[i]? := by
  induction len with
  | zero => simp [copyWithin]
  | succ k ih =>
    have ih := ih (by omega) (by omega)
    have hsz : ((List.range k).foldl (fun acc i => match src[f + i]? with
        | some x => acc.setIfInBounds (0 + i) x
        | none => acc) dst).size = dst.size := foldl_size _ (fun acc j => by split <;> simp) _ _
    unfold copyWithin at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Array.getElem?_eq_getElem (show f + k < src.size by omega)]
    simp only []
    rw [Array.getElem?_setIfInBounds]
    by_cases hik : i = k
    · subst hik
      simp only [Nat.zero_add] at hsz ⊢
      simp [show i < dst.size by omega, hsz, Array.getElem?_eq_getElem (show f + i < src.size by omega)]
      rw [foldl_size _ (fun acc j => by split <;> simp)]; omega
    · simp only [Nat.zero_add, show k ≠ i from fun e => hik e.symm, ite_false]
      simp only [Nat.zero_add] at ih
      rw [ih]
      by_cases hi : i < k
      · simp [hi, show i < k + 1 by omega]
      · simp [hi, show ¬ i < k + 1 by omega]

/-- The characters of `substring(9, 12)` of a `LATIN1` string with the characters `cs`. -/
theorem units_ranged {d : Array I32} {cs : List Nat} (h12 : 12 ≤ cs.length) (hsz : d.size = cs.length)
    (hchars : ∀ c ∈ cs, c < 256)
    (hb : ∀ (i : Nat) (hi : i < cs.length), d[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i])))) :
    fieldUnits 0#32 (ranged d 9 12) = (cs.drop 9).take 3 := by
  simp only [fieldUnits, decide_true, Bool.cond_true]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, Array.getElem?_toList]
  simp only [ranged, show 12 - 9 = 3 from rfl]
  rw [copyWithin_from_getElem? _ _ 9 3 i (by omega) (by simp)]
  by_cases hi : i < 3
  · rw [if_pos hi, hb (9 + i) (by omega)]
    simp only [Option.map_some]
    rw [byte_char _ (hchars _ (List.getElem_mem _))]
    simp [List.getElem?_take, List.getElem?_drop, hi, show 9 + i < cs.length by omega]
  · rw [if_neg hi]
    simp [List.getElem?_take, hi]

/-! ### `readStatusLineFeed(input)` -/

theorem setIf_other {fs : Array Value} {i j : Nat} {v : Value} (hij : i ≠ j) : (fs.setIfInBounds i v)[j]? = fs[j]? := by
  rw [Array.getElem?_setIfInBounds]; simp [hij]

theorem setIf_self {fs : Array Value} {i : Nat} {v : Value} (hi : i < fs.size) : (fs.setIfInBounds i v)[i]? = some v := by
  rw [Array.getElem?_setIfInBounds]; simp [hi]

/-- **`readStatusLineFeed(input)`** after a status line read up to its CR
    (`STATUS_LINE_FOUND_CR`), on a buffer holding the LF: the line, `HTTP/1.x DDD...` (12 to
    15 characters, the digits `DDD` at least 100), becomes the parser's `statusLine` (field 1), its
    code its `responseCode` (field 2: `Integer.parseInt` of `DDD`), and its state
    `STATUS_LINE_END` (static 4 of `Http1HeaderParser.State`); the buffer moves past the LF. -/
theorem readStatusLineFeed_runs (env : Env) {h : Heap} {p b hb sbA va : Nat} {cs : List Nat}
    {pos lim off : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64} {x y z : Ref}
    (hrS : SBReady h) (hrD : DigitReady h) (hA : h.started 5452 = true) (hl : LitOK h)
    (hp : h.get? p = some (.obj 12176 pfs)) (hpsz : 7 ≤ pfs.size) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hp5 : pfs[5]? = some (.long S)) (hp6 : pfs[6]? = some (.ref x))
    (hst : h.staticsOf? 12181 = some vs) (hy : vs[3]? = some (.ref y)) (hxy : x ≠ y) (hz : vs[4]? = some (.ref z))
    (hsb : SB h sbA va cs) (hlen : 12 ≤ cs.length) (hpre : cs.take 7 = lit)
    (hdig : ∀ c ∈ (cs.drop 9).take 3, 48 ≤ c ∧ c < 58) (h100 : 100 ≤ decVal ((cs.drop 9).take 3))
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hlf : ubyte data (pos + off) = 10) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      (∃ pfs' S1 va1 d1, h'.get? p = some (.obj 12176 pfs') ∧ pfs'[1]? = some (.ref (.addr S1)) ∧
        StrFields h' S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = cs ∧
        pfs'[2]? = some (.int (BitVec.ofNat 32 (decVal ((cs.drop 9).take 3)))) ∧ pfs'[6]? = some (.ref z) ∧
        pfs'.size = pfs.size ∧ pfs'[4]? = pfs[4]? ∧
        pfs'[5]? = some (.long ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length))) ∧
        (∃ nsb nva, pfs'[0]? = some (.ref (.addr nsb)) ∧ SB h' nsb nva [] ∧ h.size ≤ nsb ∧ h.size ≤ nva)) ∧
      (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧ Kept h h' p b ∧
      (∀ u, u ≠ utf16 "HTTP/1." → h'.strings.lookup u = h.strings.lookup u) := by
  -- the objects
  have hbo := hB.obj
  have npb : p ≠ b := fun e => by rw [e, hbo] at hp; cases hp
  have hps := get?_lt hp
  have nphb : p ≠ hb := fun e => by have := hB.fdata; rw [← e, hp] at this; cases this
  obtain ⟨sfs, sobj, _⟩ := hsb.obj
  obtain ⟨sdata, sarr, _⟩ := hsb.arr
  have nsb : sbA ≠ b := fun e => by rw [e, hbo] at sobj; cases sobj
  have nvb : va ≠ b := fun e => by rw [e, hbo] at sarr; cases sarr
  have hshort := hsb.short
  have hne : cs ≠ [] := by intro e; rw [e] at hlen; simp at hlen
  -- (b6) the LF
  let H1 := advanced h b fs pos
  have k1 : Kept h H1 p b := (Kept.refl h p b).put b _ (Or.inr (Or.inl rfl))
  have h1p : H1.get? p = some (.obj 12176 pfs) := by simp only [H1, advanced]; rw [get?_put_ne npb]; exact hp
  have hsb1 : SB H1 sbA va cs := hsb.frame (by simp only [H1, advanced]; rw [get?_put_ne nsb])
    (by simp only [H1, advanced]; rw [get?_put_ne nvb])
  have hs1 : H1.size = h.size := size_put _ _ _
  -- (b30) the line as a string
  obtain ⟨H2, d1, hts, hsf2, hu, fr2, hsz2, hbytes⟩ := sb_toString (sbProg_http env) (k1.sbReady hrS) hsb1 hne
  have k2 : Kept h H2 p b := k1.frame fr2
  have h2p : H2.get? p = some (.obj 12176 pfs) := by rw [fr2.below p (by omega)]; exact h1p
  let S1 := H1.size
  let pfs1 := pfs.setIfInBounds 1 (.ref (.addr S1))
  let H3 := H2.put p (.obj 12176 pfs1)
  have k3 : Kept h H3 p b := k2.put p _ (Or.inl rfl)
  have h3p : H3.get? p = some (.obj 12176 pfs1) := get?_put_self (get?_lt h2p)
  have hsf3 : StrFields H3 S1 (S1 + 1) 0#32 d1 := by
    obtain ⟨f0, o0, rest⟩ := hsf2.obj
    exact ⟨⟨f0, by simp only [H3]; rw [get?_put_ne (by omega)]; exact o0, rest⟩,
      by simp only [H3]; rw [get?_put_ne (by omega)]; exact hsf2.arr, hsf2.coder01, hsf2.small, hsf2.even⟩
  have hd1 : d1.size = cs.length := by
    have := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu] at this; simpa using this.symm
  have hlen3 := length_runs (strProg_http env) (k3.sbReady hrS).str hsf3
  rw [hu] at hlen3
  let pfs2 := pfs1.setIfInBounds 5 (.long ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)))
  let H4 := H3.put p (.obj 12176 pfs2)
  have k4 : Kept h H4 p b := k3.put p _ (Or.inl rfl)
  have hr4 : SBReady H4 := k4.sbReady hrS
  have h4p : H4.get? p = some (.obj 12176 pfs2) := get?_put_self (get?_lt h3p)
  let H5 := sbMade H4
  obtain ⟨fr5, hsz5⟩ := sbMade_frame H4
  have k5 : Kept h H5 p b := k4.frame fr5
  have h5p : H5.get? p = some (.obj 12176 pfs2) := by rw [fr5.below p (by have := k4.grows; omega)]; exact h4p
  let pfs3 := pfs2.setIfInBounds 0 (.ref (.addr H4.size))
  let H6 := H5.put p (.obj 12176 pfs3)
  have k6 : Kept h H6 p b := k5.put p _ (Or.inl rfl)
  have h6p : H6.get? p = some (.obj 12176 pfs3) := get?_put_self (get?_lt h5p)
  have str6 : H6.strings = h.strings := by
    show (H5.put p _).strings = h.strings
    rw [show (H5.put p (.obj 12176 pfs3)).strings = H5.strings from rfl, fr5.strings, show H4.strings = H2.strings from rfl,
      fr2.strings]; rfl
  have hl6 : LitOK H6 := k6.litOK str6 hl hp hbo
  obtain ⟨vL, hsfL, st7, dn7, below7, gr7, _⟩ := intern_lit hl6
  let H7 := (H6.intern "HTTP/1.").2
  have k7 : Kept h H7 p b := ⟨st7.trans k6.statics, dn7.trans k6.done,
    fun a ha hpa hba => (below7 a (by have := k6.grows; omega)).trans (k6.objs a ha hpa hba), Nat.le_trans k6.grows gr7,
    (intern_mirrors H6 "HTTP/1.").trans k6.mirrors⟩
  have hr7 : SBReady H7 := k7.sbReady hrS
  have h7p : H7.get? p = some (.obj 12176 pfs3) := by rw [below7 p (by have := k6.grows; omega)]; exact h6p
  have hS1 : S1 + 1 < H4.size := by
    have := hsz2; have g3 : H3.size = H2.size := size_put _ _ _; have g4 : H4.size = H3.size := size_put _ _ _
    simp only [S1]; omega
  have g6 : S1 + 1 < H6.size := by
    simp only [H6, H5, size_put]; rw [hsz5]; omega
  have hsf7 : StrFields H7 S1 (S1 + 1) 0#32 d1 := by
    obtain ⟨f0, o0, rest⟩ := hsf3.obj
    have e1 : H7.get? S1 = H3.get? S1 := by
      rw [below7 S1 (by omega)]
      simp only [H6]; rw [get?_put_ne (by omega), fr5.below S1 (by omega)]
      simp only [H4]; rw [get?_put_ne (by omega)]
    have e2 : H7.get? (S1 + 1) = H3.get? (S1 + 1) := by
      rw [below7 (S1 + 1) g6]
      simp only [H6]; rw [get?_put_ne (by omega), fr5.below (S1 + 1) (by omega)]
      simp only [H4]; rw [get?_put_ne (by omega)]
    exact ⟨⟨f0, by rw [e1]; exact o0, rest⟩, by rw [e2]; exact hsf3.arr, hsf3.coder01, hsf3.small, hsf3.even⟩
  obtain ⟨_, _, hbsz, _⟩ := lit_facts
  have hsw := startsWith_runs (swProg_http env) hr7.str (by
      have : H7.started 5452 = h.started 5452 := by simp [Heap.started, Heap.staticsOf?, k7.statics, k7.done]
      rw [this]; exact hA)
    hsf7 hsfL (by omega) (by omega)
  rw [hbsz, sameFrom_lit (by omega) hpre hbytes] at hsw
  have hlen7 := length_runs (strProg_http env) hr7.str hsf7
  rw [hu] at hlen7
  -- (b86, b89) the code
  obtain ⟨H8, hsub, hsf8, fr8, hsz8, -⟩ := substring_runs (subProg_http env) hr7 hsf7 9 12 (by omega) (by omega) (by omega)
  have k8 : Kept h H8 p b := k7.frame fr8
  have hunits : fieldUnits 0#32 (ranged d1 9 12) = (cs.drop 9).take 3 :=
    units_ranged hlen hd1 hsb.chars hbytes
  have hpi := parseInt_digits (intProg_http env) (k8.sbReady hrS).str (k8.digitReady hrD hp hbo) hsf8
    (by rw [hunits]; exact hdig) (by rw [hunits]; simp only [List.length_take, List.length_drop]; omega)
    (by rw [hunits]; simp only [List.length_take, List.length_drop]; omega)
  rw [hunits] at hpi
  have h8p : H8.get? p = some (.obj 12176 pfs3) := by rw [fr8.below p (by have := k7.grows; omega)]; exact h7p
  let code := BitVec.ofNat 32 (decVal ((cs.drop 9).take 3))
  let pfs4 := pfs3.setIfInBounds 2 (.int code)
  let H9 := H8.put p (.obj 12176 pfs4)
  have h9p : H9.get? p = some (.obj 12176 pfs4) := get?_put_self (get?_lt h8p)
  let pfs5 := pfs4.setIfInBounds 6 (.ref z)
  let H10 := H9.put p (.obj 12176 pfs5)
  -- the sizes of the parser's fields
  have sz1 : pfs1.size = pfs.size := by simp [pfs1]
  have sz2 : pfs2.size = pfs.size := by simp [pfs2, sz1]
  have sz3 : pfs3.size = pfs.size := by simp [pfs3, sz2]
  have sz4 : pfs4.size = pfs.size := by simp [pfs4, sz3]
  have hcode3 : (decVal ((cs.drop 9).take 3)) < 1000 := by
    have := decVal_lt ((cs.drop 9).take 3) (fun c hc => (hdig c hc).2)
    have hl3 : ((cs.drop 9).take 3).length = 3 := by simp; omega
    rw [hl3] at this; simpa using this
  -- sizes along the way
  have g2 : H1.size ≤ H2.size := fr2.grows
  have g3 : H3.size = H2.size := size_put _ _ _
  have g4 : H4.size = H3.size := size_put _ _ _
  have g5 : H4.size ≤ H5.size := fr5.grows
  have g6' : H6.size = H5.size := size_put _ _ _
  have g8 : H7.size ≤ H8.size := fr8.grows
  -- what the parser does not touch, from the buffer's step on
  have sH4 : H1.size ≤ H4.size := by omega
  have sH6 : H1.size ≤ H6.size := by omega
  have sH7 : H1.size ≤ H7.size := Nat.le_trans sH6 gr7
  have chain : ∀ a, a < H1.size → a ≠ p → H10.get? a = H1.get? a := by
    intro a ha hap
    simp only [H10, H9]
    rw [get?_put_ne hap, get?_put_ne hap, fr8.below a (Nat.lt_of_lt_of_le ha sH7), below7 a (Nat.lt_of_lt_of_le ha sH6)]
    simp only [H6]
    rw [get?_put_ne hap, fr5.below a (Nat.lt_of_lt_of_le ha sH4)]
    simp only [H4, H3]
    rw [get?_put_ne hap, get?_put_ne hap, fr2.below a ha]
  have chain7 : ∀ a, a < H7.size → a ≠ p → H10.get? a = H7.get? a := by
    intro a ha hap
    simp only [H10, H9]
    rw [get?_put_ne hap, get?_put_ne hap, fr8.below a ha]
  -- the fields of the parser along the way
  have f1_1 : pfs1[1]? = some (.ref (.addr S1)) := setIf_self (by omega)
  have f1_5 : pfs1[5]? = some (.long S) := by rw [setIf_other (by decide)]; exact hp5
  have f3_1 : pfs3[1]? = some (.ref (.addr S1)) := by
    simp only [pfs3, pfs2]; rw [setIf_other (by decide), setIf_other (by decide)]; exact f1_1
  have f4_2 : pfs4[2]? = some (.int code) := setIf_self (by rw [sz3]; omega)
  have hst9 : H9.staticsOf? 12181 = some vs := by
    simp only [H9, Heap.put, Heap.staticsOf?]; rw [k8.statics]; exact hst
  refine ⟨H10, ?_, ⟨pfs5, S1, S1 + 1, d1, ?_, ?_, ?_, hu, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- the run
    refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».correct _ _ _ h _).2 ?_)
    dsimp only [H10, H9, H7, H6, H5, H4, H3, H1, pfs5, pfs4, pfs3, pfs2, pfs1, S1, code] at h1p h2p h3p h4p h5p h6p h7p h8p h9p f1_1 f1_5 f3_1 f4_2 hsw hlen3 hlen7 hsub hpi hst9 hts ⊢
    have hst_h : h.started 12181 = true := by simp [Heap.started, hst]
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b0, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hst_h) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst, hy, RetTy.proj, show decide (x = y) = false from decide_eq_false hxy,
      Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b6]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    rw [hlf]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b9, show decide (BitVec.ofNat 32 10 = 10#32) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b30, Heap.withField, Heap.withObj, h1p, hp0, RetTy.proj]
    refine ARun.callRet hts rfl ?_
    simp only [Heap.withObj, Heap.withField, h2p, h3p, f1_5, f1_1, RetTy.proj]
    refine ARun.callRet hlen3 rfl ?_
    simp only [Heap.withObj, h3p]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hr4.sb) ?_
    refine ARun.callRet (rv := none) (sb_new (sbProg_http env) hr4) rfl ?_
    simp only [Heap.withObj, Heap.withField, h5p, h6p, f3_1, RetTy.proj]
    refine ARun.callRet hsw rfl ?_
    simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b67, Heap.withField, Heap.withObj, h7p, f3_1, RetTy.proj]
    refine ARun.callRet hlen7 rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' 12 cs.length (by omega) (by omega), show decide (12 ≤ cs.length) = true by simp; omega,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b83, Heap.withField, Heap.withObj, h7p, f3_1, RetTy.proj]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b86]
    refine ARun.callRet hsub rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b89]
    refine ARun.callRet hpi rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b90, Heap.withObj, h8p]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b91]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b104, Heap.withField, Heap.withObj, h9p, f4_2, RetTy.proj,
      Specs.JDKBuffer.sle_ofNat' 100 (decVal ((cs.drop 9).take 3)) (by omega) (by omega), show decide (100 ≤ decVal ((cs.drop 9).take 3)) = true by simp; omega,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b119]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst9])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst9, hz, RetTy.proj, Heap.withObj, h9p]
    exact ARun.halt
  · simp only [H10]; exact get?_put_self (get?_lt h9p)
  · simp only [pfs5, pfs4, pfs3, pfs2]
    rw [setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), setIf_other (by decide)]
    exact setIf_self (by omega)
  · obtain ⟨f0, o0, rest⟩ := hsf7.obj
    have hs7 : S1 + 1 < H7.size := Nat.lt_of_lt_of_le g6 gr7
    have hpS : S1 ≠ p := by omega
    have hpS' : S1 + 1 ≠ p := by omega
    exact ⟨⟨f0, by rw [chain7 S1 (by omega) hpS]; exact o0, rest⟩, by rw [chain7 (S1 + 1) hs7 hpS']; exact hsf7.arr,
      hsf7.coder01, hsf7.small, hsf7.even⟩
  · simp only [pfs5, pfs4]; rw [setIf_other (by decide)]; exact setIf_self (by rw [sz3]; omega)
  · exact setIf_self (by rw [sz4]; omega)
  · simp only [pfs5, Array.size_setIfInBounds]; exact sz4
  · simp only [pfs5, pfs4, pfs3, pfs2, pfs1]
    rw [setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), setIf_other (by decide),
      setIf_other (by decide)]
  · show pfs5[5]? = _
    simp only [pfs5, pfs4, pfs3]
    rw [setIf_other (by decide), setIf_other (by decide), setIf_other (by decide)]
    exact setIf_self (by rw [sz1]; omega)
  · have hgr : h.size ≤ H4.size := k4.grows
    refine ⟨H4.size, H4.size + 1, ?_, ?_, hgr, by omega⟩
    · simp only [pfs5, pfs4]
      rw [setIf_other (by decide), setIf_other (by decide)]
      exact setIf_self (by rw [sz2]; omega)
    · have hp4 : p < H4.size := by have := k4.grows; omega
      have h6s : H6.size = H4.size + 2 := by simp only [H6, size_put]; exact hsz5
      have h76 : H6.size ≤ H7.size := gr7
      refine (sbMade_sb H4).frame ?_ ?_
      · simp only [H10, H9]
        rw [get?_put_ne (by omega), get?_put_ne (by omega), fr8.below _ (by omega), below7 _ (by omega)]
        simp only [H6]; rw [get?_put_ne (by omega)]
      · simp only [H10, H9]
        rw [get?_put_ne (by omega), get?_put_ne (by omega), fr8.below _ (by omega), below7 _ (by omega)]
        simp only [H6]; rw [get?_put_ne (by omega)]
  · have hB1 := hB.advance hlt
    have hbs : b < H1.size := by rw [hs1]; exact get?_lt hbo
    have hhbs : hb < H1.size := by rw [hs1]; exact get?_lt hB.fdata
    exact ⟨_, hB1.frame (chain b hbs (Ne.symm npb)) (chain hb hhbs (Ne.symm nphb))⟩
  · exact (k8.put p _ (Or.inl rfl)).put p _ (Or.inl rfl)
  · intro u hu
    show H8.strings.lookup u = h.strings.lookup u
    rw [fr8.strings]
    show (H6.intern "HTTP/1.").2.strings.lookup u = h.strings.lookup u
    rw [intern_lookup' hu, str6]

end Specs.HttpStatusLine
