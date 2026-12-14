/-
  Specs/HttpHeaderLine.lean — the JDK's HTTP/1.1 parser reads a header line (issue #16, stage 3a).

  NOT trusted.  After the status line (Specs/HttpStatusLine.lean), `Http1HeaderParser` reads the
  head's header fields, one line at a time, into its builder: `maybeStartHeaders` looks at the
  first byte after the status line (CR or LF: no header follows; otherwise the first character
  of a header line), `readResumeHeader` reads the rest of the line up to its CR (a tab becomes
  a space), and `resumeOrLF` takes the LF after the CR.  With assertions disabled (the JVM's
  default: `$assertionsDisabled`, static 6 of the parser's class, is not 0) and the head within
  `MAX_HTTP_HEADER_SIZE` (static 5).  Every JDK method on the way is the lifted bytecode
  (`ByteBuffer`, `StringBuilder`) through the bundles of Specs/HttpStatusLine.lean.

  Not covered here: what the parser makes of a complete line (`addHeaderFromString`: the name,
  the value, the map of the headers) and the end of the head (`HttpHeaders.of`).
-/
import Specs.HttpStatusLine
import GenHttp.Facts.jdk_internal_net_http_Http1HeaderParser

open JVM SpecLib Specs.JDKString Specs.JDKBuffer Specs.HttpStatusLine

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpHeaderLine

open GenHttp.jdk_internal_net_http_Http1HeaderParser

/-! ### `checkMaxHeaderSize(sz)` -/

/-- The check passes: there is no limit (`MAX_HTTP_HEADER_SIZE ≤ 0`), or what the parser has
    taken (`size`), `sz` and 32 are within it. -/
def MaxOK (MAX : I32) (S : I64) (sz : I32) : Prop :=
  BitVec.sle MAX 0#32 = true ∨
    BitVec.sle (lcmpVal ((S + BitVec.signExtend 64 sz) + 32#64) (BitVec.signExtend 64 MAX)) 0#32 = true

/-- **`checkMaxHeaderSize(sz)`**, when the check passes: it returns, and changes nothing. -/
theorem checkMax_runs (env : Env) {h : Heap} {p : Nat} {pfs ws : Array Value} {S : I64} {MAX sz : I32}
    (hp : h.get? p = some (.obj 12176 pfs)) (hp5 : pfs[5]? = some (.long S))
    (hsp : h.staticsOf? 12176 = some ws) (hmax : ws[5]? = some (.int MAX)) (hok : MaxOK MAX S sz) :
    Runs (GenHttp.Prog env) (.invoke (.special «checkMaxHeaderSize».id) [.ref (.addr p), .int sz] h) (.returned none h) := by
  refine runs_special («checkMaxHeaderSize».at_prog env) rfl
    ((«checkMaxHeaderSize».correct _ _ _ h _).2 ?_)
  simp only [AReaches, «checkMaxHeaderSize».step, «checkMaxHeaderSize».step_b0, Heap.withField, Heap.withObj, hp, hp5,
    RetTy.proj]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hmax, RetTy.proj]
  by_cases h0 : BitVec.sle MAX 0#32 = true
  · simp only [h0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«checkMaxHeaderSize».step, «checkMaxHeaderSize».step_b33]
    exact ARun.halt
  · have h1 : BitVec.sle (lcmpVal ((S + BitVec.signExtend 64 sz) + 32#64) (BitVec.signExtend 64 MAX)) 0#32 = true := by
      rcases hok with e | e
      · exact absurd e h0
      · exact e
    simp only [Bool.not_eq_true] at h0
    simp only [h0, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«checkMaxHeaderSize».step, «checkMaxHeaderSize».step_b10]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hmax, RetTy.proj, h1, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«checkMaxHeaderSize».step, «checkMaxHeaderSize».step_b33]
    exact ARun.halt

/-! ### `maybeStartHeaders(input)`: the first byte after the status line -/

/-- What `maybeStartHeaders` needs of the parser: the object (class 12176) with its builder
    (field 0) and `size` (field 5), its class's statics (`MAX_HTTP_HEADER_SIZE`, static 5;
    assertions disabled, static 6), and the statics of `State` (class 12181). -/
structure Parser (h : Heap) (p sbA : Nat) (pfs : Array Value) (S : I64) (MAX : I32) (vs : Array Value) : Prop where
  obj : h.get? p = some (.obj 12176 pfs)
  sb : pfs[0]? = some (.ref (.addr sbA))
  size : pfs[5]? = some (.long S)
  cls : ∃ ws, h.staticsOf? 12176 = some ws ∧ ws[5]? = some (.int MAX) ∧ ∃ D, ws[6]? = some (.int D) ∧ D ≠ 0#32
  st : h.staticsOf? 12181 = some vs

/-- The parser after a step that set its state to `x` and changed nothing else of it. -/
def After (h' : Heap) (p : Nat) (pfs : Array Value) (x : Ref) : Prop :=
  h'.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref x)))

theorem noassert {D : I32} (hD : D ≠ 0#32) : (!decide (D = 0#32)) = true := by simp [hD]

/-- **`maybeStartHeaders(input)`, a CR**: the head has no header fields; the state becomes
    `STATUS_LINE_END_CR` (static 5 of `State`). -/
theorem maybeStartHeaders_cr (env : Env) {h : Heap} {p sbA va b hb : Nat} {cs : List Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {x : Ref}
    (hP : Parser h p sbA pfs S MAX vs) (hx : vs[5]? = some (.ref x)) (hsb : SB h sbA va cs)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 13)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «maybeStartHeaders».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      After h' p pfs x ∧ SB h' sbA va cs ∧ (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ (∀ a, a ≠ p → a ≠ b → h'.get? a = h.get? a) ∧
      h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  obtain ⟨n1, n2, n3, n4⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  have h1p : (advanced h b fs pos).get? p = some (.obj 12176 pfs) := by rw [get?_put_ne n1]; exact hP.obj
  have hst1 : (advanced h b fs pos).staticsOf? 12181 = some vs := by
    simp only [advanced, Heap.put, Heap.staticsOf?]; exact hP.st
  refine ⟨(advanced h b fs pos).put p (.obj 12176 (pfs.setIfInBounds 6 (.ref x))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_special («maybeStartHeaders».at_prog env) rfl ((«maybeStartHeaders».correct _ _ _ h _).2 ?_)
    simp only [AReaches, «maybeStartHeaders».step, «maybeStartHeaders».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b10]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b20]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    simp only [hc, show decide (BitVec.ofNat 32 13 = 13#32) = true by decide, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b27]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst1])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst1, hx, RetTy.proj, Heap.withObj, h1p]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b51]
    exact ARun.halt
  · exact get?_put_self (get?_lt h1p)
  · refine hsb.frame ?_ ?_
    · rw [get?_put_ne (by obtain ⟨_, o, _⟩ := hsb.obj; intro e; rw [e, hP.obj] at o; cases o), get?_put_ne (Ne.symm n3)]
    · rw [get?_put_ne (by obtain ⟨_, o, _⟩ := hsb.arr; intro e; rw [e, hP.obj] at o; cases o), get?_put_ne (Ne.symm n4)]
  · refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [get?_put_ne (Ne.symm n1)]
    · rw [get?_put_ne (Ne.symm n2)]
  · rfl
  · rfl
  · intro a hap hab; rw [get?_put_ne hap, get?_put_ne hab]
  · rfl
  · rfl

/-- **`maybeStartHeaders(input)`, an LF**: the state becomes `STATUS_LINE_END_LF` (static 6). -/
theorem maybeStartHeaders_lf (env : Env) {h : Heap} {p sbA va b hb : Nat} {cs : List Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {x : Ref}
    (hP : Parser h p sbA pfs S MAX vs) (hx : vs[6]? = some (.ref x)) (hsb : SB h sbA va cs)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 10)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «maybeStartHeaders».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      After h' p pfs x ∧ SB h' sbA va cs ∧ (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧
      h'.statics = h.statics ∧ h'.done = h.done := by
  obtain ⟨n1, n2, n3, n4⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  have h1p : (advanced h b fs pos).get? p = some (.obj 12176 pfs) := by rw [get?_put_ne n1]; exact hP.obj
  have hst1 : (advanced h b fs pos).staticsOf? 12181 = some vs := by
    simp only [advanced, Heap.put, Heap.staticsOf?]; exact hP.st
  refine ⟨(advanced h b fs pos).put p (.obj 12176 (pfs.setIfInBounds 6 (.ref x))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_special («maybeStartHeaders».at_prog env) rfl ((«maybeStartHeaders».correct _ _ _ h _).2 ?_)
    simp only [AReaches, «maybeStartHeaders».step, «maybeStartHeaders».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b10]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b20]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    simp only [hc, show decide (BitVec.ofNat 32 10 = 13#32) = false by decide, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b31,
      show decide (BitVec.ofNat 32 10 = 10#32) = true by decide, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b34]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst1])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst1, hx, RetTy.proj, Heap.withObj, h1p]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b51]
    exact ARun.halt
  · exact get?_put_self (get?_lt h1p)
  · refine hsb.frame ?_ ?_
    · rw [get?_put_ne (by obtain ⟨_, o, _⟩ := hsb.obj; intro e; rw [e, hP.obj] at o; cases o), get?_put_ne (Ne.symm n3)]
    · rw [get?_put_ne (by obtain ⟨_, o, _⟩ := hsb.arr; intro e; rw [e, hP.obj] at o; cases o), get?_put_ne (Ne.symm n4)]
  · refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [get?_put_ne (Ne.symm n1)]
    · rw [get?_put_ne (Ne.symm n2)]
  · rfl
  · rfl

/-- **`maybeStartHeaders(input)`, another character `c`**: the first of a header line — it goes
    into the builder, the head stays within its limit, and the state becomes `HEADER`
    (static 7). -/
theorem maybeStartHeaders_char (env : Env) {h : Heap} {p sbA va b hb : Nat} {cs : List Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {x : Ref}
    (hr : SBReady h) (hP : Parser h p sbA pfs S MAX vs) (hx : vs[7]? = some (.ref x)) (hsb : SB h sbA va cs)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc : ubyte data (pos + off) ≠ 13 ∧ ubyte data (pos + off) ≠ 10)
    (hroom : cs.length + 1 < 16) (hok : MaxOK MAX S (BitVec.ofNat 32 (cs.length + 1)))
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «maybeStartHeaders».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      After h' p pfs x ∧ SB h' sbA va (cs ++ [ubyte data (pos + off)]) ∧ (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧
      (∀ a, a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h.get? a) ∧ h'.mirrors = h.mirrors ∧
      h'.strings = h.strings := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  have nps : p ≠ sbA := by obtain ⟨_, o, _⟩ := hsb.obj; intro e; rw [← e, hP.obj] at o; cases o
  have npv : p ≠ va := by obtain ⟨_, o, _⟩ := hsb.arr; intro e; rw [← e, hP.obj] at o; cases o
  obtain ⟨hn13, hn10⟩ := hc
  have h1p : (advanced h b fs pos).get? p = some (.obj 12176 pfs) := by rw [get?_put_ne n1]; exact hP.obj
  have hsb1 : SB (advanced h b fs pos) sbA va cs := hsb.frame (by rw [get?_put_ne (Ne.symm n3)]) (by rw [get?_put_ne (Ne.symm n4)])
  have hr1 : SBReady (advanced h b fs pos) := hr.of_statics rfl rfl
  obtain ⟨H2, hap, hsb2, hfr2, -, honly⟩ := sb_append (sbProg_http env) hr1 hsb1 _ (ubyte_lt _ _) hroom
  have h2p : H2.get? p = some (.obj 12176 pfs) := (honly p nps npv).trans h1p
  have hsp2 : H2.staticsOf? 12176 = some ws := by simp only [Heap.staticsOf?]; rw [hfr2.statics]; exact hsp
  have hst2 : H2.staticsOf? 12181 = some vs := by simp only [Heap.staticsOf?]; rw [hfr2.statics]; exact hP.st
  refine ⟨H2.put p (.obj 12176 (pfs.setIfInBounds 6 (.ref x))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_special («maybeStartHeaders».at_prog env) rfl ((«maybeStartHeaders».correct _ _ _ h _).2 ?_)
    simp only [AReaches, «maybeStartHeaders».step, «maybeStartHeaders».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b10]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b20]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    have e13 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 13 < 256) hn13
    have e10 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 10 < 256) hn10
    simp only [show (13#32 : I32) = BitVec.ofNat 32 13 from rfl, e13, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b31, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl,
      e10, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b38, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
    refine ARun.callRet hap rfl ?_
    simp only [Heap.withField, Heap.withObj, h2p, hP.sb, RetTy.proj]
    refine ARun.callRet (sb_length (sbProg_http env) hsb2 9767 (sbProg_http env).sbLengthSel) rfl ?_
    refine ARun.callRet (checkMax_runs env h2p hP.size hsp2 hmax (by simpa using hok)) rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst2])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst2, hx, RetTy.proj, Heap.withObj, h2p]
    refine ARun.jump ?_
    simp only [«maybeStartHeaders».step, «maybeStartHeaders».step_b51]
    exact ARun.halt
  · exact get?_put_self (get?_lt h2p)
  · exact hsb2.frame (by rw [get?_put_ne (Ne.symm nps)]) (by rw [get?_put_ne (Ne.symm npv)])
  · refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [get?_put_ne (Ne.symm n1), honly b n3 n4]
    · rw [get?_put_ne (Ne.symm n2), honly hb n5 n6]
  · simp only [Heap.put]; rw [hfr2.statics]; rfl
  · simp only [Heap.put]; rw [hfr2.done]; rfl
  · intro a hap hab has hav; rw [get?_put_ne hap, honly a has hav, get?_put_ne hab]
  · simp only [Heap.put]; rw [hfr2.mirrors]; rfl
  · simp only [Heap.put]; rw [hfr2.strings]; rfl

/-! ### `resumeOrLF(input)`: the LF after a header line's CR -/

/-- **`resumeOrLF(input)`** in state `HEADER_FOUND_CR` (field 6 is `y`, not `HEADER_FOUND_LF`,
    static 9), on an LF: the state becomes `HEADER_FOUND_CR_LF` (static 10), the buffer moves on;
    the builder (the line) is as it was. -/
theorem resumeOrLF_lf (env : Env) {h : Heap} {p sbA va b hb : Nat} {cs : List Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {x y z : Ref}
    (hP : Parser h p sbA pfs S MAX vs) (hp6 : pfs[6]? = some (.ref y)) (hz : vs[9]? = some (.ref z)) (hyz : y ≠ z)
    (hx : vs[10]? = some (.ref x)) (hsb : SB h sbA va cs)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 10)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «resumeOrLF».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      After h' p pfs x ∧ SB h' sbA va cs ∧ (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ (∀ a, a ≠ p → a ≠ b → h'.get? a = h.get? a) ∧
      h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  obtain ⟨n1, n2, n3, n4⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  have h1p : (advanced h b fs pos).get? p = some (.obj 12176 pfs) := by rw [get?_put_ne n1]; exact hP.obj
  have hst1 : (advanced h b fs pos).staticsOf? 12181 = some vs := by
    simp only [advanced, Heap.put, Heap.staticsOf?]; exact hP.st
  refine ⟨(advanced h b fs pos).put p (.obj 12176 (pfs.setIfInBounds 6 (.ref x))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_special («resumeOrLF».at_prog env) rfl ((«resumeOrLF».correct _ _ _ h _).2 ?_)
    simp only [AReaches, «resumeOrLF».step, «resumeOrLF».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«resumeOrLF».step, «resumeOrLF».step_b14, Heap.withField, Heap.withObj, hP.obj, hp6, RetTy.proj]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hP.st])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hP.st, hz, RetTy.proj, show decide (y = z) = false by simp [hyz],
      Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«resumeOrLF».step, «resumeOrLF».step_b20]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    refine ARun.jump ?_
    simp only [«resumeOrLF».step, «resumeOrLF».step_b23, hc,
      show decide (BitVec.ofNat 32 10 = 10#32) = true by decide, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«resumeOrLF».step, «resumeOrLF».step_b27]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst1])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst1, hx, RetTy.proj, Heap.withObj, h1p]
    refine ARun.jump ?_
    simp only [«resumeOrLF».step, «resumeOrLF».step_b67]
    exact ARun.halt
  · exact get?_put_self (get?_lt h1p)
  · refine hsb.frame ?_ ?_
    · rw [get?_put_ne (by obtain ⟨_, o, _⟩ := hsb.obj; intro e; rw [e, hP.obj] at o; cases o), get?_put_ne (Ne.symm n3)]
    · rw [get?_put_ne (by obtain ⟨_, o, _⟩ := hsb.arr; intro e; rw [e, hP.obj] at o; cases o), get?_put_ne (Ne.symm n4)]
  · refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [get?_put_ne (Ne.symm n1)]
    · rw [get?_put_ne (Ne.symm n2)]
  · rfl
  · rfl
  · intro a hap hab; rw [get?_put_ne hap]; simp only [advanced]; rw [get?_put_ne hab]
  · rfl
  · rfl

/-! ### `readResumeHeader(input)`: the rest of a header line -/

/-- A character of a header line as the parser keeps it: a tab becomes a space. -/
def hdr (c : Nat) : Nat := if c = 9 then 32 else c

/-- The `n` characters of a header line from `st` on, as the parser keeps them. -/
def headerFrom (data : Array I32) (st n : Nat) : List Nat := (lineFrom data st n).map hdr

theorem headerFrom_succ (data : Array I32) (st j : Nat) :
    headerFrom data st (j + 1) = headerFrom data st j ++ [hdr (ubyte data (st + j))] := by
  simp [headerFrom, lineFrom_succ]

theorem headerFrom_length (data : Array I32) (st n : Nat) : (headerFrom data st n).length = n := by
  simp [headerFrom, lineFrom_length]

theorem hdr_lt {c : Nat} (hc : c < 256) : hdr c < 256 := by unfold hdr; split <;> omega

/-- What holds after `j` characters of the line. -/
structure ReadH (h0 : Heap) (p sbA va b hb : Nat) (cs : List Nat) (pos lim off : Nat) (data : Array I32)
    (H : Heap) (j : Nat) : Prop where
  sb : SB H sbA va (cs ++ headerFrom data (pos + off) j)
  buf : ∃ fs, BufAt H b hb fs (pos + j) lim off data
  parser : H.get? p = h0.get? p
  statics : H.statics = h0.statics
  done : H.done = h0.done
  others : ∀ a, a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H.get? a = h0.get? a
  mirrors : H.mirrors = h0.mirrors
  strs : H.strings = h0.strings

/-- **The loop** of `readResumeHeader` (blocks `b34` to `b76`), by induction on what is left of
    the line: with `j` of its `n` characters read into the builder, it reads the rest (a tab as
    a space), then the CR after them, and sets the state to `HEADER_FOUND_CR` (static 8). -/
theorem header_loop (env : Env) {h0 : Heap} {p sbA va b hb : Nat} {cs : List Nat} {pos lim off n : Nat}
    {data : Array I32} {pfs : Array Value} {M : I64} {x : Ref} {vs : Array Value}
    (hr : SBReady h0) (hp : h0.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hst : h0.staticsOf? 12181 = some vs) (hx : vs[8]? = some (.ref x))
    (hne : p ≠ b ∧ p ≠ sbA ∧ p ≠ va ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hcr : ubyte data (pos + off + n) = 13) (hroom : pos + n < lim)
    (hlen : cs.length + n < 16) (hM : (n : Int) ≤ M.toInt) :
    ∀ (k j : Nat) (l5 : Value) (H : Heap), j + k = n → ReadH h0 p sbA va b hb cs pos lim off data H j →
      ∃ h', AReaches (GenHttp.Prog env) («readResumeHeader».step (GenHttp.Prog env))
          (.b34 (.addr p) (.addr b) M (BitVec.ofNat 32 j) l5) H (.returned none h') ∧
        SB h' sbA va (cs ++ headerFrom data (pos + off) n) ∧ (∃ fs, BufAt h' b hb fs (pos + n + 1) lim off data) ∧
        After h' p pfs x ∧ h'.statics = h0.statics ∧ h'.done = h0.done ∧
        (∀ a, a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h0.get? a) ∧ h'.mirrors = h0.mirrors ∧
        h'.strings = h0.strings := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hne
  intro k
  induction k with
  | zero =>
    intro j l5 H hj hR
    simp only [Nat.add_zero] at hj
    subst hj
    obtain ⟨fs, hB⟩ := hR.buf
    have hHp : H.get? p = some (.obj 12176 pfs) := hR.parser.trans hp
    have hbyte : ubyte data (pos + j + off) = 13 := by rw [show pos + j + off = pos + off + j by omega]; exact hcr
    have h1p : (advanced H b fs (pos + j)).get? p = some (.obj 12176 pfs) := by
      simp only [advanced]; rw [get?_put_ne n1]; exact hHp
    have hst1 : (advanced H b fs (pos + j)).staticsOf? 12181 = some vs := by
      simp only [advanced, Heap.put, Heap.staticsOf?]; rw [hR.statics]; exact hst
    refine ⟨(advanced H b fs (pos + j)).put p (.obj 12176 (pfs.setIfInBounds 6 (.ref x))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [AReaches, «readResumeHeader».step, «readResumeHeader».step_b34]
      refine ARun.callRet (hasRemaining_runs (bufProg_http env) hB) rfl ?_
      simp only [show decide (pos + j < lim) = true by simp; omega, Bool.cond_true,
        show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b37]
      refine ARun.callRet (get_runs env hB (by omega)) rfl ?_
      simp only [hbyte, show decide (BitVec.ofNat 32 13 = 13#32) = true by decide, Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b44]
      refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst1])) ?_
      simp only [Heap.withStatic, Heap.withStatics, hst1, hx, RetTy.proj, Heap.withObj, h1p]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b77]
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
    intro j l5 H hj hR
    obtain ⟨fs, hB⟩ := hR.buf
    have hjn : j < n := by omega
    have hHp : H.get? p = some (.obj 12176 pfs) := hR.parser.trans hp
    obtain ⟨ch, hch⟩ : ∃ ch, ch = ubyte data (pos + off + j) := ⟨_, rfl⟩
    have hbyte : ubyte data (pos + j + off) = ch := by rw [show pos + j + off = pos + off + j by omega, hch]
    have hchl : ch < 256 := hch ▸ ubyte_lt _ _
    obtain ⟨hn13, hn10⟩ := hline j hjn
    rw [← hch] at hn13 hn10
    have h1p : (advanced H b fs (pos + j)).get? p = some (.obj 12176 pfs) := by
      simp only [advanced]; rw [get?_put_ne n1]; exact hHp
    have hsb1 : SB (advanced H b fs (pos + j)) sbA va (cs ++ headerFrom data (pos + off) j) := by
      refine hR.sb.frame ?_ ?_
      · simp only [advanced]; rw [get?_put_ne (Ne.symm n5)]
      · simp only [advanced]; rw [get?_put_ne (Ne.symm n6)]
    have hr1 : SBReady (advanced H b fs (pos + j)) := hr.of_statics (by simp only [advanced, Heap.put]; exact hR.statics)
      (by simp only [advanced, Heap.put]; exact hR.done)
    have hroom' : (cs ++ headerFrom data (pos + off) j).length + 1 < 16 := by
      simp [headerFrom_length]; omega
    obtain ⟨H2, hap, hsb2, hfr2, -, honly⟩ := sb_append (sbProg_http env) hr1 hsb1 (hdr ch) (hdr_lt hchl) hroom'
    have hR2 : ReadH h0 p sbA va b hb cs pos lim off data H2 (j + 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [headerFrom_succ, ← List.append_assoc, ← hch]; exact hsb2
      · rw [show pos + (j + 1) = pos + j + 1 by omega]
        exact ⟨_, (hB.advance (by omega)).frame (honly b n5 n6) (honly hb n7 n8)⟩
      · rw [honly p n2 n3]; exact h1p.trans hp.symm
      · rw [hfr2.statics]; simp only [advanced, Heap.put]; exact hR.statics
      · rw [hfr2.done]; simp only [advanced, Heap.put]; exact hR.done
      · intro a hap hab has hav
        rw [honly a has hav]; simp only [advanced]; rw [get?_put_ne hab]; exact hR.others a hap hab has hav
      · rw [hfr2.mirrors]; simp only [advanced, Heap.put]; exact hR.mirrors
      · rw [hfr2.strings]; simp only [advanced, Heap.put]; exact hR.strs
    obtain ⟨h', hrun, rest⟩ := ih (j + 1) (.int (BitVec.ofNat 32 (hdr ch))) H2 (by omega) hR2
    refine ⟨h', ?_, rest⟩
    simp only [AReaches, «readResumeHeader».step, «readResumeHeader».step_b34]
    refine ARun.callRet (hasRemaining_runs (bufProg_http env) hB) rfl ?_
    simp only [show decide (pos + j < lim) = true by simp; omega, Bool.cond_true,
      show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b37]
    refine ARun.callRet (get_runs env hB (by omega)) rfl ?_
    have e13 := ofNat_ne_of_lt hchl (by decide : 13 < 256) hn13
    have e10 := ofNat_ne_of_lt hchl (by decide : 10 < 256) hn10
    simp only [hbyte]
    simp only [show (13#32 : I32) = BitVec.ofNat 32 13 from rfl, e13, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b48, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl,
      e10, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b55]
    by_cases h9 : ch = 9
    · subst h9
      simp only [show decide (BitVec.ofNat 32 9 = 9#32) = true by decide, Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b58]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b60, Heap.withField, Heap.withObj, h1p, hp0, RetTy.proj]
      refine ARun.callRet (show Runs _ _ (.returned _ H2) from hap) rfl ?_
      simp only [count_ok j M (by omega) (by omega), Bool.cond_true, ofNat_add]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b76]
      exact ARun.jump hrun
    · have e9 := ofNat_ne_of_lt hchl (by decide : 9 < 256) h9
      simp only [show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, e9, Bool.not_false, Bool.cond_true]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b60, Heap.withField, Heap.withObj, h1p, hp0, RetTy.proj]
      have hh : hdr ch = ch := by simp [hdr, h9]
      rw [hh] at hap hrun
      refine ARun.callRet hap rfl ?_
      simp only [count_ok j M (by omega) (by omega), Bool.cond_true, ofNat_add]
      refine ARun.jump ?_
      simp only [«readResumeHeader».step, «readResumeHeader».step_b76]
      exact ARun.jump hrun

/-- **`readResumeHeader(input)`** in state `HEADER`, on a buffer holding the rest of a header line
    of `n` characters (none a CR or an LF) followed by a CR: the characters are added to the
    builder (a tab as a space), the buffer moves past the CR, and the state is
    `HEADER_FOUND_CR` (static 8 of `State`); nothing else of the parser changes. -/
theorem readResumeHeader_runs (env : Env) {h : Heap} {p sbA va b hb : Nat} {cs : List Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off n : Nat} {data : Array I32} {x : Ref}
    (hr : SBReady h) (hP : Parser h p sbA pfs S MAX vs) (hx : vs[8]? = some (.ref x)) (hsb : SB h sbA va cs)
    (hB : BufAt h b hb fs pos lim off data)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hcr : ubyte data (pos + off + n) = 13) (hroom : pos + n < lim)
    (hlen : cs.length + n < 16) (hM : (n : Int) ≤ (readMax MAX S cs.length).toInt) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      After h' p pfs x ∧ SB h' sbA va (cs ++ headerFrom data (pos + off) n) ∧
      (∃ fs', BufAt h' b hb fs' (pos + n + 1) lim off data) ∧ h'.statics = h.statics ∧ h'.done = h.done ∧
      (∀ a, a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h.get? a) ∧ h'.mirrors = h.mirrors ∧
      h'.strings = h.strings := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  have nps : p ≠ sbA := by obtain ⟨_, o, _⟩ := hsb.obj; intro e; rw [← e, hP.obj] at o; cases o
  have npv : p ≠ va := by obtain ⟨_, o, _⟩ := hsb.arr; intro e; rw [← e, hP.obj] at o; cases o
  have hR : ReadH h p sbA va b hb cs pos lim off data h 0 :=
    ⟨by simpa [headerFrom, lineFrom] using hsb, ⟨fs, by simpa using hB⟩, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, rfl, rfl⟩
  obtain ⟨h', hrun, hsb', hB', hA, hs', hd', ho', hm', hstr'⟩ := header_loop env hr hP.obj hP.sb hP.st hx
    ⟨n1, nps, npv, n2, n3, n4, n5, n6⟩ hline hcr hroom hlen hM n 0 .top h (by omega) hR
  refine ⟨h', runs_special («readResumeHeader».at_prog env) rfl ((«readResumeHeader».correct _ _ _ h _).2 ?_),
    hA, hsb', hB', hs', hd', ho', hm', hstr'⟩
  simp only [AReaches, «readResumeHeader».step, «readResumeHeader».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«readResumeHeader».step, «readResumeHeader».step_b10]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«readResumeHeader».step, «readResumeHeader».step_b19]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hmax, RetTy.proj, Heap.withField, Heap.withObj, hP.obj, hP.size,
    hP.sb]
  refine ARun.callRet (sb_length (sbProg_http env) hsb 9767 (sbProg_http env).sbLengthSel) rfl ?_
  exact ARun.jump hrun

/-! ### A header line -/

/-- The parser's facts after a step that set its state and kept the classes. -/
theorem Parser.after {h h' : Heap} {p sbA : Nat} {pfs vs : Array Value} {S : I64} {MAX : I32} {x : Ref}
    (hP : Parser h p sbA pfs S MAX vs) (ha : After h' p pfs x) (hs : h'.statics = h.statics) :
    Parser h' p sbA (pfs.setIfInBounds 6 (.ref x)) S MAX vs := by
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  refine ⟨ha, ?_, ?_, ⟨ws, ?_, hmax, D, hD, hD0⟩, ?_⟩
  · rw [setIf_other (by decide)]; exact hP.sb
  · rw [setIf_other (by decide)]; exact hP.size
  · simp only [Heap.staticsOf?]; rw [hs]; exact hsp
  · simp only [Heap.staticsOf?]; rw [hs]; exact hP.st

theorem setIf_twice {α : Type} {fs : Array α} {i : Nat} {v w : α} :
    (fs.setIfInBounds i v).setIfInBounds i w = fs.setIfInBounds i w := by
  apply Array.ext_getElem?
  intro j
  simp only [Array.getElem?_setIfInBounds]
  split <;> simp

/-- **A header line**, after the status line: `maybeStartHeaders`, `readResumeHeader` and
    `resumeOrLF`, as the parser calls them, on a buffer holding a line — a first character
    `c0` and `n` more, none a CR or an LF — and its CR LF.  The line is in the builder (`c0` as
    it came, a tab among the rest as a space), the buffer is past the LF, and the state is
    `HEADER_FOUND_CR_LF` (static 10 of `State`), where the parser decides whether the next
    line continues this one. -/
theorem headerLine_runs (env : Env) {h : Heap} {p sbA va b hb : Nat} {cs : List Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off n : Nat} {data : Array I32} {x7 x8 x9 x10 : Ref}
    (hr : SBReady h) (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hsb : SB h sbA va cs)
    (hB : BufAt h b hb fs pos lim off data)
    (hx7 : vs[7]? = some (.ref x7)) (hx8 : vs[8]? = some (.ref x8)) (hx9 : vs[9]? = some (.ref x9))
    (hx10 : vs[10]? = some (.ref x10)) (h89 : x8 ≠ x9)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hc0 : ubyte data (pos + off) ≠ 13 ∧ ubyte data (pos + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + off + 1 + i) ≠ 13 ∧ ubyte data (pos + off + 1 + i) ≠ 10)
    (hcr : ubyte data (pos + off + 1 + n) = 13) (hlf : ubyte data (pos + off + 2 + n) = 10) (hroom : pos + n + 2 < lim)
    (hlen : cs.length + 1 + n < 16) (hok : MaxOK MAX S (BitVec.ofNat 32 (cs.length + 1)))
    (hM : (n : Int) ≤ (readMax MAX S (cs.length + 1)).toInt) :
    ∃ h1 h2 h3,
      Runs (GenHttp.Prog env) (.invoke (.special «maybeStartHeaders».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h1) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] h1) (.returned none h2) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrLF».id) [.ref (.addr p), .ref (.addr b)] h2) (.returned none h3) ∧
      After h3 p pfs x10 ∧ SB h3 sbA va (cs ++ ubyte data (pos + off) :: headerFrom data (pos + off + 1) n) ∧
      (∃ fs', BufAt h3 b hb fs' (pos + n + 3) lim off data) ∧ h3.statics = h.statics ∧ h3.done = h.done ∧
      (∀ a, a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h3.get? a = h.get? a) ∧ h3.mirrors = h.mirrors ∧
      h3.strings = h.strings := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  obtain ⟨h1, r1, a1, sb1, ⟨fs1, B1⟩, s1, d1, o1, m1, t1⟩ :=
    maybeStartHeaders_char env hr hP hx7 hsb hB (by omega) hc0 (by omega) hok ⟨n1, n2, n3, n4, n5, n6⟩
  have P1 := hP.after a1 s1
  have hr1 : SBReady h1 := hr.of_statics s1 d1
  obtain ⟨h2, r2, a2, sb2, ⟨fs2, B2⟩, s2, d2, o2, m2, t2⟩ :=
    readResumeHeader_runs (n := n) env hr1 P1 hx8 sb1 B1 ⟨n1, n2, n3, n4, n5, n6⟩
      (by intro i hi; have := hline i hi; rw [show pos + 1 + off + i = pos + off + 1 + i by omega]; exact this)
      (by rw [show pos + 1 + off + n = pos + off + 1 + n by omega]; exact hcr) (by omega)
      (by simp; omega) (by simpa using hM)
  have P2 := P1.after a2 s2
  simp only [After] at a2
  rw [setIf_twice] at P2 a2
  obtain ⟨h3, r3, a3, sb3, B3, s3, d3, o3, m3, t3⟩ :=
    resumeOrLF_lf env P2 (setIf_self (by omega)) hx9 h89 hx10 sb2 B2 (by omega)
      (by rw [show pos + 1 + n + 1 + off = pos + off + 2 + n by omega]; exact hlf) ⟨n1, n2, n3, n4⟩
  simp only [After] at a3
  rw [setIf_twice] at a3
  refine ⟨h1, h2, h3, r1, r2, r3, a3, ?_, ?_, s3.trans (s2.trans s1), d3.trans (d2.trans d1), ?_,
    m3.trans (m2.trans m1), t3.trans (t2.trans t1)⟩
  rotate_left 2
  · intro a hap hab has hav
    rw [o3 a hap hab, o2 a hap hab has hav, o1 a hap hab has hav]
  · rw [List.append_assoc, show pos + 1 + off = pos + off + 1 by omega] at sb3; simpa using sb3
  · obtain ⟨fs3, B3⟩ := B3; exact ⟨fs3, by rw [show pos + n + 3 = pos + 1 + n + 1 + 1 by omega]; exact B3⟩

end Specs.HttpHeaderLine
