import Specs.HttpCaps

/-!
# The JDK's HTTP/1.1 parser: a head that comes in two buffers

`parse(input)` reads what the buffer holds and returns false when it ends before the head does;
the parser keeps its state, and the next call goes on from there.
-/

set_option maxRecDepth 100000

namespace Specs.HttpSplit

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.HttpHeadOne Specs.HttpTwo

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **The loop** of `readResumeHeader` on a buffer that ends before the line's CR: the characters
    go into the builder, the method returns with the state as it was (`HEADER`). -/
theorem header_loop_out (env : Env) {h0 : Heap} {p sbA va b hb : Nat} {cs : List Nat} {pos lim off n : Nat}
    {data : Array I32} {pfs : Array Value} {M : I64} {x : Ref} {vs : Array Value}
    (hr : SBReady h0) (hp : h0.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hst : h0.staticsOf? 12181 = some vs) (hx : vs[8]? = some (.ref x))
    (hne : p ≠ b ∧ p ≠ sbA ∧ p ≠ va ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hend : pos + n = lim)
    (hlen : cs.length + n < 16) (hM : (n : Int) ≤ M.toInt) :
    ∀ (k j : Nat) (l5 : Value) (H : Heap), j + k = n → ReadH h0 p sbA va b hb cs pos lim off data H j →
      ∃ h', AReaches (GenHttp.Prog env) («readResumeHeader».step (GenHttp.Prog env))
          (.b34 (.addr p) (.addr b) M (BitVec.ofNat 32 j) l5) H (.returned none h') ∧
        SB h' sbA va (cs ++ headerFrom data (pos + off) n) ∧ (∃ fs, BufAt h' b hb fs (pos + n) lim off data) ∧
        h'.get? p = some (.obj 12176 pfs) ∧ h'.statics = h0.statics ∧ h'.done = h0.done ∧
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
    refine ⟨H, ?_, hR.sb, ⟨fs, hB⟩, hR.parser.trans hp, hR.statics, hR.done, hR.others, hR.mirrors, hR.strs⟩
    simp only [AReaches, «readResumeHeader».step, «readResumeHeader».step_b34]
    refine ARun.callRet (hasRemaining_runs (bufProg_http env) hB) rfl ?_
    simp only [show decide (pos + j < lim) = false by simp; omega, Bool.cond_false, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b77]
    exact ARun.halt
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


open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`readResumeHeader(input)`** on a buffer that ends before the line's CR: its `n` characters go
    into the builder; the method returns, and the state stays `HEADER`. -/
theorem readResumeHeader_out (env : Env) {h : Heap} {p sbA va b hb : Nat} {cs : List Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off n : Nat} {data : Array I32} {x : Ref}
    (hr : SBReady h) (hP : Parser h p sbA pfs S MAX vs) (hx : vs[8]? = some (.ref x)) (hsb : SB h sbA va cs)
    (hB : BufAt h b hb fs pos lim off data)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hend : pos + n = lim)
    (hlen : cs.length + n < 16) (hM : (n : Int) ≤ (readMax MAX S cs.length).toInt) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      h'.get? p = some (.obj 12176 pfs) ∧ SB h' sbA va (cs ++ headerFrom data (pos + off) n) ∧
      (∃ fs', BufAt h' b hb fs' (pos + n) lim off data) ∧ h'.statics = h.statics ∧ h'.done = h.done ∧
      (∀ a, a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h.get? a) ∧ h'.mirrors = h.mirrors ∧
      h'.strings = h.strings := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  have nps : p ≠ sbA := by obtain ⟨_, o, _⟩ := hsb.obj; intro e; rw [← e, hP.obj] at o; cases o
  have npv : p ≠ va := by obtain ⟨_, o, _⟩ := hsb.arr; intro e; rw [← e, hP.obj] at o; cases o
  have hR : ReadH h p sbA va b hb cs pos lim off data h 0 :=
    ⟨by simpa [headerFrom, lineFrom] using hsb, ⟨fs, by simpa using hB⟩, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, rfl, rfl⟩
  obtain ⟨h', hrun, hsb', hB', hA, hs', hd', ho', hm', hstr'⟩ := header_loop_out env hr hP.obj hP.sb hP.st hx
    ⟨n1, nps, npv, n2, n3, n4, n5, n6⟩ hline hend hlen hM n 0 .top h (by omega) hR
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


/-- **`canContinueParsing(input)`** in a state of ordinal `k` other than 3, 6, 9 and 12, on a buffer
    with nothing left: false. -/
theorem canContinue_empty (env : Env) {h : Heap} {p a b hb : Nat} {pfs fs bfs : Array Value} {k : Nat}
    {lim off : Nat} {data : Array I32}
    (hp : h.get? p = some (.obj 12176 pfs)) (hp6 : pfs[6]? = some (.ref (.addr a)))
    (ha : h.get? a = some (.obj 12181 fs)) (hk : fs[1]? = some (.int (BitVec.ofNat 32 k))) (hk13 : k < 13)
    (hk3 : k ≠ 3) (hk6 : k ≠ 6) (hk9 : k ≠ 9) (hk12 : k ≠ 12)
    (hB : BufAt h b hb bfs lim lim off data) :
    Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».id) [.ref (.addr p), .ref (.addr b)] h)
      (.returned (some (.int 0#32)) h) := by
  have hne : ∀ j, j < 13 → j ≠ k → (BitVec.ofNat 32 k : I32) ≠ BitVec.ofNat 32 j := by
    intro j hj hjk e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; omega
  refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step_b0, Heap.withField, Heap.withObj, hp,
    hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show (3#32 : I32) = BitVec.ofNat 32 3 from rfl, show (6#32 : I32) = BitVec.ofNat 32 6 from rfl,
    show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, show (12#32 : I32) = BitVec.ofNat 32 12 from rfl,
    decide_eq_false (hne 3 (by omega) (Ne.symm hk3)), decide_eq_false (hne 6 (by omega) (Ne.symm hk6)),
    decide_eq_false (hne 9 (by omega) (Ne.symm hk9)), decide_eq_false (hne 12 (by omega) (Ne.symm hk12)), Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step_b8]
  refine ARun.callRet (hasRemaining_runs (bufProg_http env) hB) rfl ?_
  simp only [show decide (lim < lim) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step_b10]
  exact ARun.halt

/-- The loop of `parse` when the buffer ends in a state that is not `FINISHED` (nor one that goes
    on without input): `parse` returns false. -/
theorem iter_out (env : Env) {H : Heap} {p a b hb fin : Nat} {pf fs bfs vs : Array Value} {k lim off : Nat}
    {data : Array I32}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 k))) (hk13 : k < 13) (hk3 : k ≠ 3) (hk6 : k ≠ 6) (hk9 : k ≠ 9)
    (hk12 : k ≠ 12) (hB : BufAt H b hb bfs lim lim off data)
    (hst : H.staticsOf? 12181 = some vs) (hfin : vs[12]? = some (.ref (.addr fin))) (haf : a ≠ fin) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H
      (.returned (some (.int (0#32 &&& 1#32))) H) := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_empty env hp hp6 ha hk hk13 hk3 hk6 hk9 hk12 hB) rfl ?_
  simp only [decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b56, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hst, hfin, RetTy.proj,
    show decide (Ref.addr a = Ref.addr fin) = false by simp [haf], Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b62]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b63]
  exact ARun.halt

open Specs.JDKInteger (DigitReady decVal) in
open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **A head in two buffers**: `parse(input)` on a new parser and a buffer that holds the status
    line, CR LF, and the start of a field's line (its first character and `n` more), then ends:
    `parse` returns false, the parser is in state `HEADER` with the line so far in its builder.
    The next `parse(input)` on a second buffer that holds the rest of the line (`n2` characters),
    CR LF, CR LF returns true, and the parser holds the status line, the response code, `FINISHED`,
    no map, and an `HttpHeaders` with the field, its line the two parts together. -/
theorem parse_split (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu b2 hb2 : Nat}
    {pos lim off n0 n idx L E pos2 lim2 off2 n2 : Nat} {bfs2 : Array Value} {data2 : Array I32} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64} {MAX mc : I32}
    {xE : Ref}
    (hrD : DigitReady h) (hl : LitOK h) (hR : FieldReady h e0 f loc MAX)
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hOf : OfReady h e0 cmp noh) (a1 : h.started 12763 = true) (a2 : h.started 2251 = true)
    (a3 : h.started 11886 = true) (a4 : h.started 3417 = true) (a5 : h.started 3582 = true)
    (a6 : h.started 3588 = true) (a7 : h.started 3424 = true) (a8 : h.started 2322 = true)
    (a9 : h.started 3745 = true) (a10 : h.started 3440 = true) (a11 : h.started 3467 = true)
    (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hX : EmptyIs h xE) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo)
    (hmt : h.mirrors.lookup (.cls 3742) = some mt) (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu)
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null)) (hm4 : mfs[4]? = some (.int 0#32))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32)) (hmsz : 8 ≤ mfs.size)
    (hB : BufAt h b hb fs pos lim off data)
    -- the status line, its CR LF
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hn016 : n0 < 16)
    (hpre : (lineFrom data (pos + off) n0).take 7 = lit)
    (hdig : ∀ c ∈ ((lineFrom data (pos + off) n0).drop 9).take 3, 48 ≤ c ∧ c < 58)
    (h100 : 100 ≤ decVal (((lineFrom data (pos + off) n0).drop 9).take 3))
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10)
    -- the field's line: its first character, n more, CR LF; then CR LF
    (hc0 : ubyte data (pos + n0 + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 2 + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + n0 + 3 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + 3 + off + i) ≠ 10)
    (hend : pos + n0 + 3 + n = lim) (hn1 : 1 ≤ n)
    -- the second buffer: the rest of the line (n2 characters), CR LF; then CR LF
    (hB2 : BufAt h b2 hb2 bfs2 pos2 lim2 off2 data2) (hbb : b2 ≠ b) (hhbb : hb2 ≠ hb) (hb2s : b2 ≠ sbA) (hb2v : b2 ≠ va)
    (hhb2s : hb2 ≠ sbA) (hhb2v : hb2 ≠ va)
    (hline2 : ∀ i < n2, ubyte data2 (pos2 + off2 + i) ≠ 13 ∧ ubyte data2 (pos2 + off2 + i) ≠ 10)
    (hcr' : ubyte data2 (pos2 + off2 + n2) = 13) (hlf' : ubyte data2 (pos2 + n2 + 1 + off2) = 10)
    (hcr2' : ubyte data2 (pos2 + n2 + 2 + off2) = 13) (hlf2' : ubyte data2 (pos2 + n2 + 3 + off2) = 10)
    (hroom2 : pos2 + n2 + 3 < lim2) (hn16 : n + n2 + 1 < 16)
    (hok : MaxOK MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1).toInt)
    (hM2 : (n2 : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (1 + n)).toInt)
    (hfield : ∀ D, Rep D (ubyte data (pos + n0 + 2 + off) :: (headerFrom data (pos + n0 + 3 + off) n ++
        headerFrom data2 (pos2 + off2) n2)) →
      AddPre D idx L E MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0))) :
    ∃ h1 h' pf S1 va1 d1 hh k D,
      Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.returned (some (.int (0#32 &&& 1#32))) h1) ∧
      Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b2)] h1)
        (.returned (some (.int (1#32 &&& 1#32))) h') ∧
      h'.get? p = some (.obj 12176 pf) ∧ pf[1]? = some (.ref (.addr S1)) ∧
      StrFields h' S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = lineFrom data (pos + off) n0 ∧
      pf[2]? = some (.int (BitVec.ofNat 32 (decVal (((lineFrom data (pos + off) n0).drop 9).take 3)))) ∧
      pf[3]? = some (.ref (.addr hh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = vs[12]? ∧
      Rep D (ubyte data (pos + n0 + 2 + off) :: (headerFrom data (pos + n0 + 3 + off) n ++
        headerFrom data2 (pos2 + off2) n2)) ∧ OneHeader h' hh k (k + 4) xE ∧
      StrFields h' k (k + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) ∧
      StrFields h' (k + 4) (k + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) ∧
      (∃ fs', BufAt h' b2 hb2 fs' (pos2 + n2 + 4) lim2 off2 data2) := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  have npb : p ≠ b := ne_obj hP.obj hB.obj (by decide)
  have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
  obtain ⟨sbfs, sbo, -⟩ := hsb.obj
  obtain ⟨sbd, sbv, sbsz, -⟩ := hsb.arr
  have nps : p ≠ sbA := ne_obj hP.obj sbo (by decide)
  have npv : p ≠ va := by intro e; have := hP.obj; rw [e, sbv] at this; cases this
  have nbs : b ≠ sbA := ne_obj hB.obj sbo (by decide)
  have nbv : b ≠ va := by intro e; have := hB.obj; rw [e, sbv] at this; cases this
  have nhs : hb ≠ sbA := by intro e; have := hB.fdata; rw [e, sbo] at this; cases this
  -- the states
  obtain ⟨s0, -, v0, -, -⟩ := hS 0 (by omega)
  obtain ⟨s1, -, v1, -, -⟩ := hS 1 (by omega)
  obtain ⟨s2, -, v2, -, -⟩ := hS 2 (by omega)
  obtain ⟨s3, -, v3, -, -⟩ := hS 3 (by omega)
  obtain ⟨s4, -, v4, -, -⟩ := hS 4 (by omega)
  obtain ⟨s7, -, v7, -, -⟩ := hS 7 (by omega)
  obtain ⟨s8, -, v8, -, -⟩ := hS 8 (by omega)
  obtain ⟨s9, -, v9, -, -⟩ := hS 9 (by omega)
  obtain ⟨s10, -, v10, -, -⟩ := hS 10 (by omega)
  obtain ⟨s11, -, v11, -, -⟩ := hS 11 (by omega)
  obtain ⟨s12, -, v12, -, -⟩ := hS 12 (by omega)
  -- (0) `requireNonNull(input, "null input")`: the string is interned
  obtain ⟨iS, iD, iM, iG, iO⟩ := intern_facts h "null input"
  obtain ⟨hI, eI⟩ : ∃ y, y = (h.intern "null input").2 := ⟨_, rfl⟩
  rw [← eI] at iS iD iM iG iO
  have soI : ∀ c, hI.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, iS]
  have kI : Kept h hI p b := ⟨iS, iD, fun a ha _ _ => iO a ha, iG, iM⟩
  have hSI : StatesOK hI vs := hS.keep (fun a fs ha => by rw [iO a (get?_lt ha)]; exact ha)
  have hpI : hI.get? p = some (.obj 12176 pfs) := by rw [iO p (get?_lt hP.obj)]; exact hP.obj
  have hBI : BufAt hI b hb fs pos lim off data :=
    hB.frame (iO b (get?_lt hB.obj)) (iO hb (get?_lt hB.fdata))
  have hsbI : SB hI sbA va [] := hsb.frame (iO sbA (get?_lt sbo)) (iO va (get?_lt sbv))
  have hRI : FieldReady hI e0 f loc MAX := hR.keep hP.obj hm iS iD (fun x hx _ _ => iO x hx)
  -- (1) INITIAL: the state becomes STATUS_LINE
  obtain ⟨H0, eH0⟩ : ∃ y, y = hI.put p (.obj 12176 (pfs.setIfInBounds 6 (.ref (.addr s1)))) := ⟨_, rfl⟩
  have h0p : H0.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref (.addr s1)))) := by
    rw [eH0]; exact get?_put_self (get?_lt hpI)
  have k0 : ∀ a, a ≠ p → H0.get? a = hI.get? a := fun a hap => by rw [eH0, get?_put_ne hap]
  have hS0 : StatesOK H0 vs := hSI.keep (fun a fs ha => by rw [k0 a (ne_obj ha hpI (by decide))]; exact ha)
  have hB0 : BufAt H0 b hb fs pos lim off data := hBI.frame (k0 b (Ne.symm npb)) (k0 hb (Ne.symm nphb))
  have hsb0 : SB H0 sbA va [] := hsbI.frame (k0 sbA (Ne.symm nps)) (k0 va (Ne.symm npv))
  have st0 : H0.statics = h.statics := by rw [eH0]; exact iS
  have so0 : ∀ c, H0.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st0]
  -- (2) STATUS_LINE: the status line, up to its CR
  obtain ⟨H1, r1, sb1, ⟨fs1, B1⟩, h1p, st1, dn1, o1, mi1, str1⟩ := readResumeStatusLine_runs (n := n0) env
    (hRI.sb.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide)]; exact hP.size) (by rw [so0]; exact hsp) hmax (by rw [so0]; exact hP.st) v2
    ⟨npb, nps, npv, nphb, nbs, nbv, nhs, hhv⟩ hsb0 hB0 hsl hscr (by omega) (by simp; omega) (by simpa using hM0)
  simp only [List.nil_append] at sb1
  have sbH : h.get? sbA = some (.obj 2314 sbfs) := sbo
  -- what is unchanged, from h
  have kh1 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H1.get? a = h.get? a := fun a ha hap hab has hav => by
    rw [o1 a hap hab has hav, k0 a hap, iO a ha]
  have stH1 : H1.statics = h.statics := st1.trans st0
  have dnH1 : H1.done = h.done := by rw [dn1, eH0]; exact iD
  have soH1 : ∀ c, H1.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stH1]
  have hS1 : StatesOK H1 vs := hS.keep (fun a fs ha => by
    rw [kh1 a (get?_lt ha) (ne_obj ha hP.obj (by decide)) (ne_obj ha hB.obj (by decide)) (ne_obj ha sbo (by decide))
      (by intro e; rw [e, sbv] at ha; cases ha)]; exact ha)
  have hR1 : FieldReady H1 e0 f loc MAX := hR.keep4 hP.obj hB.obj sbo sbv stH1 dnH1 kh1
  have hrD1 : DigitReady H1 := digitReady_keep4 hrD stH1 dnH1 kh1 hP.obj hB.obj sbo sbv sbsz
  have hl1 : LitOK H1 := by
    refine litOK_keep4 (h := hI) (by rw [eI]; exact litOK_intern hl) (by rw [str1, eH0]; rfl) (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  -- (3) STATUS_LINE_FOUND_CR: the status line's LF
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨H2, r2, ⟨pfs2, S1, va1, d1, h2p, f2_1, hsf2, hu2, f2_2, f2_6, sz2, f2_4, f2_5, ⟨nsb, nva, f2_0, hsb2, gn1, gn2⟩⟩,
    ⟨fs2, B2⟩, k2, -⟩ := readStatusLineFeed_runs env hR1.sb hrD1 hR1.arrays hl1 h1p (by simp; omega)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.size) (setIf_self (by simp; omega))
      (by rw [soH1]; exact hP.st) v3 (by simpa using n12) v4 sb1 (by rw [hlenS]; exact hn0) hpre hdig h100 B1 (by omega)
      (by rw [show pos + n0 + 1 + off = pos + n0 + 1 + off from rfl]; exact hlf)
  rw [hlenS] at f2_5
  have soH2 : ∀ c, H2.staticsOf? c = h.staticsOf? c := fun c => by
    simp only [Heap.staticsOf?, k2.statics, stH1]
  have hP2 : Parser H2 p nsb pfs2 ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) MAX vs :=
    ⟨h2p, f2_0, f2_5, ⟨ws, by rw [soH2]; exact hsp, hmax, D0, hD, hD0⟩, by rw [soH2]; exact hP.st⟩
  have hb1 : b < H1.size := get?_lt B1.obj
  have hhb1 : hb < H1.size := get?_lt B1.fdata
  have nbn : b ≠ nsb := by omega
  have nbv' : b ≠ nva := by omega
  have nhn : hb ≠ nsb := by omega
  have nhv' : hb ≠ nva := by omega
  have hS2 : StatesOK H2 vs := hS1.keep (fun a fs ha => by
    rw [k2.objs a (get?_lt ha) (ne_obj ha h1p (by decide)) (ne_obj ha B1.obj (by decide))]; exact ha)
  -- (4) STATUS_LINE_END: the field's first character
  obtain ⟨H3, r3, af3, sb3, ⟨fs3, B3⟩, st3, dn3, o3, mi3, -⟩ := maybeStartHeaders_char env (k2.sbReady hR1.sb) hP2 v7 hsb2 B2
    (by omega) (by rw [show pos + n0 + 1 + 1 + off = pos + n0 + 2 + off by omega]; exact hc0) (by simp)
    (by simpa using hok) ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
  have hP3 := hP2.after af3 st3
  have hS3 : StatesOK H3 vs := hS2.keep (fun a fs ha => by
    rw [o3 a (ne_obj ha h2p (by decide)) (ne_obj ha B2.obj (by decide)) (by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- (5) HEADER: what the first buffer holds of the rest of the line; it ends there
  obtain ⟨H4, r4, h4p, sb4, ⟨fs4, B4⟩, st4, dn4, o4, mi4, t4⟩ := readResumeHeader_out (n := n) env
    ((k2.sbReady hR1.sb).of_statics st3 dn3) hP3 v8 sb3 B3 ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
    (by intro i hi; rw [show pos + n0 + 1 + 1 + 1 + off + i = pos + n0 + 3 + off + i by omega]; exact hline i hi)
    (by omega) (by simp; omega) (by simpa using hM)
  have hS4 : StatesOK H4 vs := hS3.keep (fun a fs ha => by
    have h3p : H3.get? p = some (.obj 12176 (pfs2.setIfInBounds 6 (.ref (.addr s7)))) := af3
    rw [o4 a (ne_obj ha h3p (by decide)) (ne_obj ha B3.obj (by decide)) (by obtain ⟨_, o, _⟩ := sb3.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := sb3.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  have ex : ∀ a, a < h.size → ∃ o, h.get? a = some o := fun a ha => by
    unfold Heap.size at ha; exact ⟨h.objs[a]'ha, by unfold Heap.get?; exact Array.getElem?_eq_getElem ha⟩
  have kh4 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H4.get? a = h.get? a := fun a ha hap hab has hav => by
    obtain ⟨o, ho⟩ := ex a ha
    have h1a : H1.get? a = some o := (kh1 a ha hap hab has hav).trans ho
    have := get?_lt h1a
    rw [o4 a hap hab (by omega) (by omega), o3 a hap hab (by omega) (by omega),
      k2.objs a this hap hab, kh1 a ha hap hab has hav]
  have st4' : H4.statics = h.statics := by rw [st4, st3, k2.statics, stH1]
  have dn4' : H4.done = h.done := by rw [dn4, dn3, k2.done, dnH1]
  have mi4' : H4.mirrors = h.mirrors := by rw [mi4, mi3, k2.mirrors, mi1, eH0]; exact iM
  have hR4 : FieldReady H4 e0 f loc MAX := hR.keep4 hP.obj hB.obj sbo sbv st4' dn4' kh4
  have so4 : ∀ c, H4.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st4']
  -- the states, along the first call
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q7, o7', k7'⟩ := hS3.at (by omega) v7
  obtain ⟨q7b, o7b, k7b⟩ := hS4.at (by omega) v7
  have n7f : s7 ≠ s12 := by have := hS.ne (by omega) (by omega) (show 7 ≠ 12 by decide) v7 v12; simpa using this
  have hB4e : BufAt H4 b hb fs4 lim lim off data := by
    rw [show pos + n0 + 1 + 1 + 1 + n = lim by omega] at B4; exact B4
  -- the first call: the buffer ends within the line, and parse returns false
  have run1 : Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
      (.returned (some (.int (0#32 &&& 1#32))) H4) := by
    refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
    rw [← eI]
    refine ARun.callRet (requireNonNull2_runs env hI b _) rfl ?_
    refine ARun.jump ?_
    refine iter_0 env hpI (by rw [hp6]; exact v0) o0' k0' hBI (by omega) (by rw [soI]; exact hP.st) v1 ?_
    rw [← eH0]
    refine iter_1 env h0p (setIf_self (by omega)) o1' k1' hB0 (by omega) r1 ?_
    refine iter_2 env h1p (setIf_self (by simp only [Array.size_setIfInBounds]; omega)) o2' k2' B1 (by omega) r2 ?_
    refine iter_4 env h2p f2_6 o4' k4' B2 (by omega) r3 ?_
    refine iter_7 env af3 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o7' k7' B3 (by omega) r4 ?_
    exact iter_out env h4p (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o7b k7b (by omega)
      (by omega) (by omega) (by omega) (by omega) hB4e (by rw [so4]; exact hP.st) v12 n7f
  -- the second call, on the second buffer, in state HEADER: `requireNonNull` interns again
  obtain ⟨jS, jD, jM, jG, jO⟩ := intern_facts H4 "null input"
  obtain ⟨hJ, eJ⟩ : ∃ y, y = (H4.intern "null input").2 := ⟨_, rfl⟩
  rw [← eJ] at jS jD jM jG jO
  have soJ : ∀ c, hJ.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, jS, st4']
  have hJp : hJ.get? p = some (.obj 12176 (pfs2.setIfInBounds 6 (.ref (.addr s7)))) := by
    rw [jO p (get?_lt h4p)]; exact h4p
  have hPJ : Parser hJ p nsb (pfs2.setIfInBounds 6 (.ref (.addr s7))) ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) MAX vs :=
    ⟨hJp, hP3.sb, hP3.size, ⟨ws, by rw [soJ]; exact hsp, hmax, D0, hD, hD0⟩, by rw [soJ]; exact hP.st⟩
  have hSJ : StatesOK hJ vs := hS4.keep (fun a fs ha => by rw [jO a (get?_lt ha)]; exact ha)
  obtain ⟨nsfs, nso, -⟩ := sb4.obj
  obtain ⟨nvd, nvo, -, -⟩ := sb4.arr
  have sbJ := sb4.frame (jO _ (get?_lt nso)) (jO _ (get?_lt nvo))
  -- the second buffer, as it was
  have b2l := get?_lt hB2.obj
  have hb2l := get?_lt hB2.fdata
  have nb2p : b2 ≠ p := ne_obj hB2.obj hP.obj (by decide)
  have nhb2p : hb2 ≠ p := by intro e; have := hB2.fdata; rw [e, hP.obj] at this; cases this
  have nhb2b : hb2 ≠ b := by intro e; have := hB2.fdata; rw [e, hB.obj] at this; cases this
  have nb2hb : b2 ≠ hb := by intro e; have := hB2.obj; rw [e, hB.fdata] at this; cases this
  have k1b : ∀ a o, h.get? a = some o → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → a < H1.size := fun a o ha hap hab has hav =>
    get?_lt (show H1.get? a = some o by rw [kh1 a (get?_lt ha) hap hab has hav]; exact ha)
  have hb2H1 := k1b _ _ hB2.obj nb2p hbb hb2s hb2v
  have hhb2H1 := k1b _ _ hB2.fdata nhb2p nhb2b hhb2s hhb2v
  have nb2n : b2 ≠ nsb := by omega
  have nb2v : b2 ≠ nva := by omega
  have nhb2n : hb2 ≠ nsb := by omega
  have nhb2v : hb2 ≠ nva := by omega
  have kJ : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → hJ.get? a = h.get? a := fun a ha hap hab has hav => by
    obtain ⟨o, ho⟩ := ex a ha
    have e4 : H4.get? a = some o := (kh4 a ha hap hab has hav).trans ho
    rw [jO a (get?_lt e4), kh4 a ha hap hab has hav]
  have BJ2 : BufAt hJ b2 hb2 bfs2 pos2 lim2 off2 data2 :=
    hB2.frame (kJ b2 b2l nb2p hbb hb2s hb2v) (kJ hb2 hb2l nhb2p nhb2b hhb2s hhb2v)
  -- (6) HEADER: the rest of the line, from the second buffer, up to its CR
  have n89 : (s8 : Nat) ≠ s9 := by have := hS.ne (by omega) (by omega) (show 8 ≠ 9 by decide) v8 v9; simpa using this
  have hlen1 : (([] : List Nat) ++ [ubyte data (pos + n0 + 1 + 1 + off)] ++ headerFrom data (pos + n0 + 1 + 1 + 1 + off) n).length
      = 1 + n := by simp [headerFrom_length]; omega
  obtain ⟨G5, r5, af5, sb5, ⟨fs5, B5⟩, st5, dn5, o5, mi5, t5⟩ := readResumeHeader_runs (n := n2) env
    (hR4.sb.of_statics jS jD) hPJ v8 sbJ BJ2 ⟨Ne.symm nb2p, Ne.symm nhb2p, nb2n, nb2v, nhb2n, nhb2v⟩ hline2 hcr'
    (by omega) (by rw [hlen1]; omega) (by rw [hlen1]; exact hM2)
  have hPG5 := hPJ.after af5 st5
  simp only [After] at af5
  rw [setIf_twice] at hPG5 af5
  -- (7) HEADER_FOUND_CR: its LF
  obtain ⟨G6, r6, af6, sb6, ⟨fs6, B6⟩, st6, dn6, o6, mi6, t6⟩ := resumeOrLF_lf env hPG5
    (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v9 (by simpa using n89) v10 sb5 B5 (by omega)
    hlf' ⟨Ne.symm nb2p, Ne.symm nhb2p, nb2n, nb2v⟩
  have hPG6 := hPG5.after af6 st6
  simp only [After] at af6
  rw [setIf_twice] at hPG6 af6
  -- what is unchanged at G6
  have kG6 : ∀ a, a < H4.size → a ≠ p → a ≠ b2 → a ≠ nsb → a ≠ nva → G6.get? a = H4.get? a :=
    fun a ha hap hab has hav => by rw [o6 a hap hab, o5 a hap hab has hav, jO a ha]
  have stG6 : G6.statics = h.statics := by rw [st6, st5, jS, st4']
  have dnG6 : G6.done = h.done := by rw [dn6, dn5, jD, dn4']
  have miG6 : G6.mirrors = h.mirrors := by rw [mi6, mi5, jM, mi4']
  have hb2H4 : H4.get? b2 = h.get? b2 := kh4 b2 b2l nb2p hbb hb2s hb2v
  have hR6 : FieldReady G6 e0 f loc MAX := hR4.keep4 h4p (by rw [hb2H4]; exact hB2.obj) nso nvo
    (by rw [stG6, st4']) (by rw [dnG6, dn4']) kG6
  have hml := get?_lt hm
  have nmp : m ≠ p := ne_obj hm hP.obj (by decide)
  have nmb : m ≠ b := ne_obj hm hB.obj (by decide)
  have nmb2 : m ≠ b2 := ne_obj hm hB2.obj (by decide)
  have nms : m ≠ sbA := ne_obj hm sbo (by decide)
  have nmv : m ≠ va := by intro e; rw [e, sbv] at hm; cases hm
  have hmH1 := k1b _ _ hm nmp nmb nms nmv
  have hmG6 : G6.get? m = some (.obj 3539 mfs) := by
    rw [kG6 m (get?_lt (show H4.get? m = some _ by rw [kh4 m hml nmp nmb nms nmv]; exact hm)) nmp nmb2 (by omega) (by omega),
      kh4 m hml nmp nmb nms nmv]; exact hm
  -- (8) HEADER_FOUND_CR_LF: the CR; the field is filed
  have e2 : pos + n0 + 1 + 1 + off = pos + n0 + 2 + off := by omega
  have e3 : pos + n0 + 1 + 1 + 1 + off = pos + n0 + 3 + off := by omega
  simp only [List.nil_append, List.singleton_append, List.cons_append, e2, e3] at sb6
  obtain ⟨G7, HA, D, r7, hRep, filed, eG7, ⟨fs7, B7⟩, hsb7, s7', d7, mi7, gr7, k7, -⟩ :=
    resumeOrSecondCR_cr env hPG6 (by rw [setIf_other (by decide), f2_4, setIf_other (by decide), setIf_other (by decide)]; exact hp4)
      (by simp only [Array.size_setIfInBounds, sz2]; omega) sb6 (by simp) hR6 hmG6 hm2 hm4 hm5 hm6 hmsz B6 (by omega)
      (by rw [show pos2 + n2 + 1 + 1 + off2 = pos2 + n2 + 2 + off2 by omega]; exact hcr2') v11
      ⟨Ne.symm nb2p, nb2n, nb2v, nhb2n, nhb2v⟩ hfield
  have hAD := hfield D hRep
  -- (9) what the last step needs
  have hApl := filed.parser
  have hpA := get?_lt hApl
  have kA7 : ∀ a, a ≠ p → G7.get? a = HA.get? a := fun a hap => by rw [eG7, get?_put_ne hap]
  have stA : HA.statics = h.statics := by have := s7'; rw [eG7] at this; exact this.trans stG6
  have dnA : HA.done = h.done := by have := d7; rw [eG7] at this; exact this.trans dnG6
  have miA : HA.mirrors = h.mirrors := by have := mi7; rw [eG7] at this; exact this.trans miG6
  have stdA : ∀ c, HA.started c = h.started c := fun c => started_of stA dnA c
  have soA : ∀ c, HA.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stA]
  have toA : ∀ a o, h.get? a = some o → a ≠ p → a ≠ b → a ≠ b2 → a ≠ sbA → a ≠ va → a ≠ m → HA.get? a = some o := by
    intro a o ha hap hab hab2 has hav ham
    have hal := get?_lt ha
    have ha1 := k1b a o ha hap hab has hav
    have e4 : H4.get? a = some o := by rw [kh4 a hal hap hab has hav]; exact ha
    have e6 : G6.get? a = some o := by rw [kG6 a (get?_lt e4) hap hab2 (by omega) (by omega)]; exact e4
    rw [← kA7 a hap, k7 a (get?_lt e6) hap hab2 ham]; exact e6
  have gA : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 → c ≠ 2314 → c ≠ 3539 →
      HA.get? a = some (.obj c fs') := fun ha h1 h2 h3 h4 =>
    toA _ _ ha (ne_obj ha hP.obj h1) (ne_obj ha hB.obj h2) (ne_obj ha hB2.obj h2) (ne_obj ha sbo h3)
      (by intro e; rw [e, sbv] at ha; cases ha) (ne_obj ha hm h4)
  have hOfA : OfReady HA e0 cmp noh := by
    obtain ⟨r1', r2', ⟨svs, s1', s2'⟩, ⟨lws, l1, l2, l3⟩, r5', ⟨hvs', v1', v2'⟩⟩ := hOf
    exact ⟨by rw [stdA]; exact r1', by rw [stdA]; exact r2', ⟨svs, by rw [soA]; exact s1', s2'⟩,
      ⟨lws, by rw [soA]; exact l1, l2, toA _ _ l3 (ne_rarr l3 hP.obj) (ne_rarr l3 hB.obj) (ne_rarr l3 hB2.obj) (ne_rarr l3 sbo)
        (by intro e; rw [e, sbv] at l3; cases l3) (ne_rarr l3 hm)⟩,
      by rw [stdA]; exact r5', ⟨hvs', by rw [soA]; exact v1', v2'⟩⟩
  have hOA : OneReady HA m filt (G6.size + 4) (G6.size + 4 + 4) xE :=
    oneReady_of_filed filed hAD (by omega) hOfA (by rw [stdA]; exact a1) (by rw [stdA]; exact a2) (by rw [stdA]; exact a3)
      (by rw [stdA]; exact a4) (by rw [stdA]; exact a5) (by rw [stdA]; exact a6) (by rw [stdA]; exact a7)
      (by rw [stdA]; exact a8) (by rw [stdA]; exact a9) (by rw [stdA]; exact a10) (by rw [stdA]; exact a11)
      (hR.sb.of_statics stA dnA).str (gA hf (by decide) (by decide) (by decide) (by decide))
      (gA hc (by decide) (by decide) (by decide) (by decide))
      (by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [soA]; exact x1, x2⟩)
      (by rw [miA]; exact hmo) (by rw [miA]; exact hmt) (by rw [miA]; exact hmu) hne
  have hbA : HA.get? b2 = some (.obj 2935 fs7) := by rw [← kA7 b2 nb2p]; exact B7.obj
  have hO7 := hOA.keep (h' := G7) (by rw [eG7]; rfl) (by rw [eG7]; rfl) (by rw [eG7]; rfl)
    (fun a _ hap _ => kA7 a hap) hApl hbA
  have so7 : ∀ c, G7.staticsOf? c = h.staticsOf? c := fun c => by
    rw [eG7]; simp only [Heap.staticsOf?]; exact congrArg (fun st => st.lookup c) stA
  have hP7 : Parser G7 p (G6.size + 2) ((((pfs2.setIfInBounds 6 (.ref (.addr s10))).setIfInBounds 0
      (.ref (.addr (G6.size + 2)))).setIfInBounds 5 (.long (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)))).setIfInBounds 6 (.ref (.addr s11)))
      (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)) MAX vs := by
    refine ⟨by rw [eG7]; exact get?_put_self hpA, ?_, ?_, ⟨ws, by rw [so7]; exact hsp, hmax, D0, hD, hD0⟩,
      by rw [so7]; exact hP.st⟩
    · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
    · rw [setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  -- (10) HEADER_FOUND_CR_LF_CR: the last LF
  obtain ⟨G8, hh, r8, h8p, oh, ⟨fs8, B8⟩, st8, dn8, k8⟩ := resumeOrEndHeaders_lf env hP7
    (by rw [setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), f2_4,
        setIf_other (by decide), setIf_other (by decide)]; exact hp4)
    v12 (by rw [so7]; exact hU) hU10 hO7 B7 (by omega)
    (by rw [show pos2 + n2 + 1 + 1 + 1 + off2 = pos2 + n2 + 3 + off2 by omega]; exact hlf2') (Ne.symm nb2p)
  -- the states along the second call
  have h7p : G7.get? p = some (.obj 12176 ((((pfs2.setIfInBounds 6 (.ref (.addr s10))).setIfInBounds 0
      (.ref (.addr (G6.size + 2)))).setIfInBounds 5 (.long (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)))).setIfInBounds 6 (.ref (.addr s11)))) := by
    rw [eG7]; exact get?_put_self hpA
  have hS5 : StatesOK G5 vs := hSJ.keep (fun a fs ha => by
    rw [o5 a (ne_obj ha hJp (by decide)) (ne_obj ha BJ2.obj (by decide))
      (by obtain ⟨_, o, _⟩ := sbJ.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := sbJ.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  have hS6 : StatesOK G6 vs := hS5.keep (fun a fs ha => by
    rw [o6 a (ne_obj ha af5 (by decide)) (ne_obj ha B5.obj (by decide))]; exact ha)
  have hS7 : StatesOK G7 vs := hS6.keep (fun a fs ha => by
    rw [k7 a (get?_lt ha) (ne_obj ha af6 (by decide)) (ne_obj ha B6.obj (by decide)) (ne_obj ha hmG6 (by decide))]; exact ha)
  have hS8 : StatesOK G8 vs := hS7.keep (fun a fs ha => by
    rw [k8 a (get?_lt ha) (ne_obj ha h7p (by decide)) (ne_obj ha B7.obj (by decide))]; exact ha)
  obtain ⟨p7, op7, kp7⟩ := hSJ.at (by omega) v7
  obtain ⟨p8, op8, kp8⟩ := hS5.at (by omega) v8
  obtain ⟨p10, op10, kp10⟩ := hS6.at (by omega) v10
  obtain ⟨p11, op11, kp11⟩ := hS7.at (by omega) v11
  obtain ⟨p12, op12, kp12⟩ := hS8.at (by omega) v12
  have so8 : G8.staticsOf? 12181 = some vs := by simp only [Heap.staticsOf?, st8]; rw [← Heap.staticsOf?, so7]; exact hP.st
  -- the status line's string, kept from H2
  obtain ⟨sfs, so, sf0, sf1⟩ := hsf2.obj
  have hm2' : H2.get? m = some (.obj 3539 mfs) := by
    rw [k2.objs m hmH1 nmp nmb, kh1 m hml nmp nmb nms nmv]; exact hm
  have back : ∀ a o, H2.get? a = some o → a ≠ p → a ≠ b → a ≠ b2 → a ≠ nsb → a ≠ nva → a ≠ m → G8.get? a = some o := by
    intro a o ha hap hab hab2 han hav ham
    have e3' : H3.get? a = some o := by rw [o3 a hap hab han hav]; exact ha
    have e4' : H4.get? a = some o := by rw [o4 a hap hab han hav]; exact e3'
    have eJ' : hJ.get? a = some o := by rw [jO a (get?_lt e4')]; exact e4'
    have e5' : G5.get? a = some o := by rw [o5 a hap hab2 han hav]; exact eJ'
    have e6' : G6.get? a = some o := by rw [o6 a hap hab2]; exact e5'
    have e7' : G7.get? a = some o := by rw [k7 a (get?_lt e6') hap hab2 ham]; exact e6'
    rw [k8 a (get?_lt e7') hap hab2]; exact e7'
  have nSn : S1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj so o (by decide)
  have nSv : S1 ≠ nva := by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at so; cases so
  have nvn : va1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; intro e; have := hsf2.arr; rw [e, o] at this; cases this
  have nvv : va1 ≠ nva := by
    obtain ⟨dd, o, hdd, _⟩ := hsb2.arr; intro e; have hx := hsf2.arr; rw [e, o] at hx; simp at hx
    have hl1 := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu2, hlenS] at hl1; simp at hl1
    rw [← hx, hdd] at hl1; omega
  have b2H2 : H2.get? b2 = some (.obj 2935 bfs2) := by rw [k2.objs b2 hb2H1 nb2p hbb, kh1 b2 b2l nb2p hbb hb2s hb2v]; exact hB2.obj
  have hsfin : StrFields G8 S1 va1 0#32 d1 :=
    ⟨⟨sfs, back S1 _ so (ne_obj so h2p (by decide)) (ne_obj so B2.obj (by decide)) (ne_obj so b2H2 (by decide)) nSn nSv
      (ne_obj so hm2' (by decide)), sf0, sf1⟩,
      back va1 _ hsf2.arr (ne_iarr hsf2.arr h2p) (ne_iarr hsf2.arr B2.obj) (ne_iarr hsf2.arr b2H2) nvn nvv (ne_iarr hsf2.arr hm2'),
      hsf2.coder01, hsf2.small, hsf2.even⟩
  -- the field's name and value, from what was filed
  have fwd : ∀ a o, HA.get? a = some o → a ≠ p → a ≠ b2 → G8.get? a = some o := by
    intro a o ha hap hab
    have e7 : G7.get? a = some o := by rw [kA7 a hap]; exact ha
    rw [k8 a (get?_lt e7) hap hab]; exact e7
  have sfw : ∀ {a va' : Nat} {dd : Array I32}, StrFields HA a va' 0#32 dd → StrFields G8 a va' 0#32 dd := by
    intro a va' dd hf'
    obtain ⟨ffs', fo, f0', f1'⟩ := hf'.obj
    exact ⟨⟨ffs', fwd a _ fo (ne_obj fo hApl (by decide)) (ne_obj fo hbA (by decide)), f0', f1'⟩,
      fwd va' _ hf'.arr (ne_iarr hf'.arr hApl) (ne_iarr hf'.arr hbA), hf'.coder01, hf'.small, hf'.even⟩
  refine ⟨H4, G8, _, S1, va1, d1, hh, G6.size + 4, D, run1, ?_, h8p, ?_, hsfin, hu2, ?_, ?_, ?_, ?_, hRep, oh,
    sfw filed.name, sfw filed.value, ⟨fs8, by rw [show pos2 + n2 + 4 = pos2 + n2 + 1 + 1 + 1 + 1 by omega]; exact B8⟩⟩
  · refine runs_virtual_of_select h4p rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ H4 _).2 ?_)
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
    rw [← eJ]
    refine ARun.callRet (requireNonNull2_runs env hJ b2 _) rfl ?_
    refine ARun.jump ?_
    refine iter_7 env hJp (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) op7 kp7 BJ2 (by omega) r5 ?_
    refine iter_8 env af5 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) op8 kp8 B5 (by omega) r6 ?_
    refine iter_10 env af6 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) op10 kp10 B6 (by omega) r7 ?_
    refine iter_11 env h7p (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) op11 kp11 B7 (by omega) r8 ?_
    refine iter_fin env h8p ?_ op12 kp12 so8 v12
    rw [setIf_other (by decide), setIf_other (by decide)]
    exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  · repeat rw [setIf_other (by decide)]
    exact f2_1
  · repeat rw [setIf_other (by decide)]
    exact f2_2
  · rw [setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  · exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  · rw [setIf_other (by decide), setIf_other (by decide), v12]
    exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)

/-- **`parse(input)` on a buffer with nothing left**, in a state that waits for input (not one
    of the four that go on without it, nor `FINISHED`): it returns false; nothing changes but the
    string `"null input"` (which `requireNonNull` interns). -/
theorem parse_empty (env : Env) {h : Heap} {p a b hb fin : Nat} {pf fs bfs vs : Array Value} {k lim off : Nat}
    {data : Array I32}
    (hp : h.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : h.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 k))) (hk13 : k < 13) (hk3 : k ≠ 3) (hk6 : k ≠ 6) (hk9 : k ≠ 9)
    (hk12 : k ≠ 12) (hB : BufAt h b hb bfs lim lim off data)
    (hst : h.staticsOf? 12181 = some vs) (hfin : vs[12]? = some (.ref (.addr fin))) (haf : a ≠ fin) :
    Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
      (.returned (some (.int (0#32 &&& 1#32))) (h.intern "null input").2) := by
  obtain ⟨jS, -, -, -, jO⟩ := intern_facts h "null input"
  obtain ⟨hJ, eJ⟩ : ∃ y, y = (h.intern "null input").2 := ⟨_, rfl⟩
  rw [← eJ] at jS jO ⊢
  refine runs_virtual_of_select hp rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
  rw [← eJ]
  refine ARun.callRet (requireNonNull2_runs env hJ b _) rfl ?_
  refine ARun.jump ?_
  exact iter_out env (by rw [jO p (get?_lt hp)]; exact hp) hp6 (by rw [jO a (get?_lt ha)]; exact ha) hk hk13 hk3 hk6 hk9 hk12
    (hB.frame (jO b (get?_lt hB.obj)) (jO hb (get?_lt hB.fdata)))
    (by simp only [Heap.staticsOf?, jS]; exact hst) hfin haf

/-- **`parse(input)` on a parser that has finished the head**: it returns true at once, whatever
    the buffer holds — it reads nothing (`canContinueParsing` is false in `FINISHED`); nothing
    changes but the string `"null input"` (which `requireNonNull` interns). -/
theorem parse_finished (env : Env) {h : Heap} {p a b : Nat} {pf fs vs : Array Value}
    (hp : h.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : h.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int 12#32)) (hst : h.staticsOf? 12181 = some vs) (hfin : vs[12]? = some (.ref (.addr a))) :
    Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
      (.returned (some (.int (1#32 &&& 1#32))) (h.intern "null input").2) := by
  obtain ⟨jS, -, -, -, jO⟩ := intern_facts h "null input"
  obtain ⟨hJ, eJ⟩ : ∃ y, y = (h.intern "null input").2 := ⟨_, rfl⟩
  rw [← eJ] at jS jO ⊢
  refine runs_virtual_of_select hp rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
  rw [← eJ]
  refine ARun.callRet (requireNonNull2_runs env hJ b _) rfl ?_
  refine ARun.jump ?_
  exact iter_fin env (by rw [jO p (get?_lt hp)]; exact hp) hp6 (by rw [jO a (get?_lt ha)]; exact ha) hk
    (by simp only [Heap.staticsOf?, jS]; exact hst) hfin

end Specs.HttpSplit
