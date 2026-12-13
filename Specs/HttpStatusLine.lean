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
        h'.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref x))) ∧ h'.statics = h0.statics ∧ h'.done = h0.done := by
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
    refine ⟨(advanced H b fs (pos + j)).put p (.obj 12176 (pfs.setIfInBounds 6 (.ref x))), ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [lineFrom_succ, ← List.append_assoc, ← hch]; exact hsb2
      · rw [show pos + (j + 1) = pos + j + 1 by omega]
        exact ⟨_, (hB.advance (by omega)).frame (honly b n5 n6) (honly hb n7 n8)⟩
      · rw [honly p n2 n3]; exact h1p.trans hp.symm
      · rw [hfr2.statics]; simp only [advanced, Heap.put]; exact hR.statics
      · rw [hfr2.done]; simp only [advanced, Heap.put]; exact hR.done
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
      h'.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref x))) ∧ h'.statics = h.statics ∧ h'.done = h.done := by
  have hR : Read h p sbA va b hb cs pos lim off data h 0 :=
    ⟨by simpa [lineFrom] using hsb, ⟨fs, by simpa using hB⟩, rfl, rfl, rfl⟩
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
  · refine ⟨rfl, rfl, fun a ha => ?_, ?_, rfl⟩
    · unfold sbMade
      rw [get?_put_ne (by omega), get?_put_ne (by omega), get?_alloc_lt (by rw [size_alloc]; omega),
        get?_alloc_lt ha]
    · simp [sbMade, size_put, size_alloc]; omega
  · simp [sbMade, size_put, size_alloc]

/-- The heap `H` keeps what `h` had, but for the parser at `p` and the buffer at `b`: the static
    fields, the completed initialisations, every other object. -/
structure Kept (h H : Heap) (p b : Nat) : Prop where
  statics : H.statics = h.statics
  done : H.done = h.done
  objs : ∀ a, a < h.size → a ≠ p → a ≠ b → H.get? a = h.get? a
  grows : h.size ≤ H.size

theorem Kept.refl (h : Heap) (p b : Nat) : Kept h h p b := ⟨rfl, rfl, fun _ _ _ _ => rfl, Nat.le_refl _⟩

theorem Kept.frame {h H H' : Heap} {p b : Nat} (k : Kept h H p b) (f : Frame H H' H.size) : Kept h H' p b :=
  ⟨f.statics.trans k.statics, f.done.trans k.done,
    fun a ha hp hb => (f.below a (by have := k.grows; omega)).trans (k.objs a ha hp hb), Nat.le_trans k.grows f.grows⟩

theorem Kept.put {h H : Heap} {p b : Nat} (k : Kept h H p b) (x : Nat) (o : HeapObj) (hx : x = p ∨ x = b ∨ h.size ≤ x) :
    Kept h (H.put x o) p b :=
  ⟨k.statics, k.done, fun a ha hp hb => by rw [get?_put_ne (by omega)]; exact k.objs a ha hp hb,
    by rw [size_put]; exact k.grows⟩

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
  obtain ⟨vs, da, ia, D, fs, h2194, hd, hi, hD, hsz, hsm, hvals, hobj⟩ := hr.latin1
  have nda_p : da ≠ p := fun e => by rw [e, hp] at hD; cases hD
  have nda_b : da ≠ b := fun e => by rw [e, hb] at hD; cases hD
  have nia_p : ia ≠ p := fun e => by rw [e, hp] at hobj; cases hobj
  have nia_b : ia ≠ b := fun e => by rw [e, hb] at hobj; cases hobj
  refine ⟨by rw [hst]; exact hr.integer, by rw [hst]; exact hr.character,
    ⟨vs, da, ia, D, fs, by rw [hs]; exact h2194, hd, hi, ?_, hsz, hsm, hvals, ?_⟩⟩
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

end Specs.HttpStatusLine
