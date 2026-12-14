/-
  Specs/HttpFoldLong.lean — a field continued on a second line (obs-fold), its lines of any length
  (issue #16).

  NOT trusted.  As `Specs/HttpFold.lean`, with the builder of a line of any capacity
  (`Specs/HttpLong.lean`): it grows as the line is read, and when the continuation's space is
  appended.
-/
import Specs.HttpFold
import Specs.HttpLong

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpFoldLong

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.HttpHeadOne Specs.HttpTwo
  Specs.HttpFormat Specs.HttpLong
open Specs.JDKInteger (DigitReady decVal)

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on a space or a tab, the field's
    line `cs` in a builder of any capacity: a continuation line. The builder gets one space (its
    array replaced by a larger one at the heap's end when it is full), the state becomes
    `HEADER` (static 7); the buffer moves past the character; nothing is filed. -/
theorem resumeOrSecondCR_spC (env : Env) {h : Heap} {p sbA va b hb cap : Nat} {cs : List Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {x : Ref}
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hr : SBGrowReady h) (hx : vs[7]? = some (.ref x))
    (hsb : SBC h sbA va cs cap) (hgrow : 2 * cap + 2 ≤ softMax)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc : ubyte data (pos + off) = 32 ∨ ubyte data (pos + off) = 9)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ va)
    (hok : MaxOK MAX S (BitVec.ofNat 32 (cs.length + 1))) :
    ∃ h' v, Runs (GenHttp.Prog env) (.invoke (.special «resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      After h' p pfs x ∧ SBC h' sbA v (cs ++ [32]) (capAfter cs.length cap) ∧ (v = va ∨ h.size ≤ v) ∧
      (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧ h'.statics = h.statics ∧ h'.done = h.done ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h.get? a) ∧ h.size ≤ h'.size ∧
      h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  obtain ⟨n1, n2, n3, n4, n6⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  obtain ⟨h1, e1⟩ : ∃ y, y = advanced h b fs pos := ⟨_, rfl⟩
  have k1 : ∀ a, a ≠ b → h1.get? a = h.get? a := fun a ha => by rw [e1, advanced, get?_put_ne ha]
  have s1 : h1.size = h.size := by rw [e1, advanced, size_put]
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [k1 p n1]; exact hP.obj
  have hsb1 : SBC h1 sbA va cs cap := Specs.HttpFormat.SBC.keep hsb (k1 sbA (Ne.symm n3)) (k1 va (Ne.symm n4))
  have hr1 : SBGrowReady h1 := hr.of_statics (by rw [e1]; rfl) (by rw [e1]; rfl)
  obtain ⟨H5, v, hap, hsb5, hv5, hgr5, hk5, hst5', hdn5, hmi5, hstr5⟩ :=
    sbc_append (sbGrowProg_http env) hr1 hsb1 32 (by decide) hgrow
  rw [s1] at hv5 hgr5
  have nps : p ≠ sbA := by obtain ⟨_, o, _⟩ := hsb.obj; intro e; rw [← e, hP.obj] at o; cases o
  have npv : p ≠ va := by obtain ⟨_, o, _⟩ := hsb.arr; intro e; rw [← e, hP.obj] at o; cases o
  have n5 : hb ≠ sbA := by obtain ⟨_, o, _⟩ := hsb.obj; intro e; have := hB.fdata; rw [e, o] at this; cases this
  have hps := get?_lt hP.obj
  have hbl := get?_lt hB.obj
  have hhbl := get?_lt hB.fdata
  have npv' : p ≠ v := by rcases hv5 with e | e <;> first | (subst e; exact npv) | omega
  have h5p : H5.get? p = some (.obj 12176 pfs) := by rw [hk5 p (by rw [s1]; exact hps) nps npv]; exact h1p
  have hsp5 : H5.staticsOf? 12176 = some ws := by
    simp only [Heap.staticsOf?]; rw [hst5', e1]; exact hsp
  have hst5 : H5.staticsOf? 12181 = some vs := by
    simp only [Heap.staticsOf?]; rw [hst5', e1]; exact hP.st
  have hps5 : p < H5.size := get?_lt h5p
  refine ⟨H5.put p (.obj 12176 (pfs.setIfInBounds 6 (.ref x))), v, ?_, get?_put_self hps5, ?_, hv5, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine runs_special («resumeOrSecondCR».at_prog env) rfl ((«resumeOrSecondCR».correct _ _ _ h _).2 ?_)
    simp only [AReaches, «resumeOrSecondCR».step, «resumeOrSecondCR».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b10]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    rw [← e1]
    have hn13 : ubyte data (pos + off) ≠ 13 := by omega
    have hn10 : ubyte data (pos + off) ≠ 10 := by omega
    have e13 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 13 < 256) hn13
    have e10 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 10 < 256) hn10
    simp only [show (13#32 : I32) = BitVec.ofNat 32 13 from rfl, e13, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b17, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, e10,
      Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    have rest : AReaches (GenHttp.Prog env) («resumeOrSecondCR».step (GenHttp.Prog env))
        (.b62 (.addr p) (.addr b) (BitVec.ofNat 32 (ubyte data (pos + off)))) h1
        (.returned none (H5.put p (.obj 12176 (pfs.setIfInBounds 6 (.ref x))))) := by
      simp only [AReaches, «resumeOrSecondCR».step, «resumeOrSecondCR».step_b62]
      have hsp1 : h1.staticsOf? 12176 = some ws := by rw [e1]; simp only [advanced, Heap.put, Heap.staticsOf?]; exact hsp
      refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp1])) ?_
      simp only [Heap.withStatic, Heap.withStatics, hsp1, hD, RetTy.proj, noassert hD0, Bool.cond_true]
      refine ARun.jump ?_
      simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b72, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
      refine ARun.callRet hap rfl ?_
      simp only [Heap.withField, Heap.withObj, h5p, hP.sb, RetTy.proj]
      refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsb5 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
      refine ARun.callRet (checkMax_runs env h5p hP.size hsp5 hmax (by simpa using hok)) rfl ?_
      refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst5])) ?_
      simp only [Heap.withStatic, Heap.withStatics, hst5, hx, RetTy.proj, Heap.withObj, h5p]
      refine ARun.jump ?_
      simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b115]
      exact ARun.halt
    rcases hc with h32 | h9
    · simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b56, h32,
        show (BitVec.ofNat 32 32 : I32) = 32#32 from rfl, decide_true, Bool.cond_true]
      refine ARun.jump ?_
      rw [h32] at rest; exact rest
    · simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b56, h9,
        show decide ((BitVec.ofNat 32 9 : I32) = 32#32) = false by decide, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b59,
        show (BitVec.ofNat 32 9 : I32) = 9#32 from rfl, decide_true, Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      rw [h9] at rest; exact rest
  · exact Specs.HttpFormat.SBC.keep hsb5 (by rw [get?_put_ne (Ne.symm nps)]) (by rw [get?_put_ne (Ne.symm npv')])
  · refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [get?_put_ne (Ne.symm n1), hk5 b (by rw [s1]; exact hbl) n3 n4, e1]
    · rw [get?_put_ne (Ne.symm n2), hk5 hb (by rw [s1]; exact hhbl) n5 n6, e1]
  · simp only [Heap.put]; rw [hst5', e1]; rfl
  · simp only [Heap.put]; rw [hdn5, e1]; rfl
  · intro a ha hap hab has hav
    rw [get?_put_ne hap, hk5 a (by rw [s1]; exact ha) has hav, k1 a hab]
  · rw [size_put]; omega
  · simp only [Heap.put]; rw [hmi5, e1]; rfl
  · simp only [Heap.put]; rw [hstr5, e1]; rfl

open Specs.JDKInteger (DigitReady decVal) in
open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- (Its lines of any length, the builder growing as they are read.) **`parse(input)`** of a whole response head with one header field **continued on a second line**
    (obs-fold), on a new parser: the buffer holds the status line, CR LF, a field's line (its first
    character and `n` more), CR LF, a space or a tab and `n2` more characters, CR LF, CR LF. `parse`
    returns true and the parser holds the status line, the response code, `FINISHED`, no map, and an
    `HttpHeaders` with one field, its line the first line, one space, and the continuation. -/
theorem parse_foldLong (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu : Nat}
    {pos lim off n0 n idx L E : Nat} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64} {MAX mc : I32}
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
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hbig0 : 4 * (16 + n0) + 2 ≤ softMax)
    (hpre : (lineFrom data (pos + off) n0).take 7 = lit)
    (hdig : ∀ c ∈ ((lineFrom data (pos + off) n0).drop 9).take 3, 48 ≤ c ∧ c < 58)
    (h100 : 100 ≤ decVal (((lineFrom data (pos + off) n0).drop 9).take 3))
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10)
    -- the field's line: its first character, n more, CR LF; then CR LF
    (hc0 : ubyte data (pos + n0 + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 2 + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + n0 + 3 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + 3 + off + i) ≠ 10)
    (hcr : ubyte data (pos + n0 + 3 + off + n) = 13) (hlf1 : ubyte data (pos + n0 + 3 + n + 1 + off) = 10)
    -- the continuation line: a space or a tab, n2 more, CR LF; then CR LF
    (hspc : ubyte data (pos + n0 + n + 5 + off) = 32 ∨ ubyte data (pos + n0 + n + 5 + off) = 9)
    (hline2 : ∀ i < n2, ubyte data (pos + n0 + n + 6 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + n + 6 + off + i) ≠ 10)
    (hcr' : ubyte data (pos + n0 + n + 6 + off + n2) = 13) (hlf1' : ubyte data (pos + n0 + n + n2 + 7 + off) = 10)
    (hcr2 : ubyte data (pos + n0 + n + n2 + 8 + off) = 13) (hlf2 : ubyte data (pos + n0 + n + n2 + 9 + off) = 10)
    (hroom : pos + n0 + n + n2 + 9 < lim) (hbigF : n + n2 < 10 ^ 8) (hrG : SBGrowReady h)
    (hok : MaxOK MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1).toInt)
    (hokS : MaxOK MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 (n + 2)))
    (hM2 : (n2 : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (n + 2)).toInt)
    (hfield : ∀ D, Rep D (ubyte data (pos + n0 + 2 + off) :: (headerFrom data (pos + n0 + 3 + off) n ++ 32 :: headerFrom data (pos + n0 + n + 6 + off) n2)) →
      AddPre D idx L E MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0))) :
    ∃ h' pf S1 va1 d1 hh k D, Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.returned (some (.int (1#32 &&& 1#32))) h') ∧
      h'.get? p = some (.obj 12176 pf) ∧ pf[1]? = some (.ref (.addr S1)) ∧
      StrFields h' S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = lineFrom data (pos + off) n0 ∧
      pf[2]? = some (.int (BitVec.ofNat 32 (decVal (((lineFrom data (pos + off) n0).drop 9).take 3)))) ∧
      pf[3]? = some (.ref (.addr hh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = vs[12]? ∧
      Rep D (ubyte data (pos + n0 + 2 + off) :: (headerFrom data (pos + n0 + 3 + off) n ++ 32 :: headerFrom data (pos + n0 + n + 6 + off) n2)) ∧ OneHeader h' hh k (k + 4) xE ∧
      StrFields h' k (k + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) ∧
      StrFields h' (k + 4) (k + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) ∧
      (∃ fs', BufAt h' b hb fs' (pos + n0 + n + n2 + 10) lim off data) := by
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
  have hbigH : 4 * (17 + n) + 2 ≤ softMax := by unfold softMax; omega
  -- (2) STATUS_LINE: the status line, up to its CR
  have hrI : SBGrowReady hI := hrG.of_statics iS iD
  obtain ⟨H1, r1, ⟨vB1, cB1, sb1, hvB1, hcB1⟩, ⟨fs1, B1⟩, h1p, st1, dn1, o1, gr1, mi1, str1⟩ := readResumeStatusLineC (n := n0) env
    (hrI.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide)]; exact hP.size) (by rw [so0]; exact hsp) hmax (by rw [so0]; exact hP.st) v2
    ⟨npb, nps, npv, nphb, nbs, nbv, nhs, hhv⟩ hsb0.toSBC hB0 hsl hscr (by omega) (by simp; unfold softMax at hbig0; omega)
    (by simpa using hM0)
  simp only [List.nil_append] at sb1
  have sbH : h.get? sbA = some (.obj 2314 sbfs) := sbo
  -- what is unchanged, from h
  have kh1 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H1.get? a = h.get? a := fun a ha hap hab has hav => by
    rw [o1 a (by rw [eH0, size_put]; omega) hap hab has hav, k0 a hap, iO a ha]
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
    rw [o1 a (by rw [eH0, size_put]; exact ha) hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  -- (3) STATUS_LINE_FOUND_CR: the status line's LF
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨H2, r2, ⟨pfs2, S1, va1, d1, h2p, f2_1, hsf2, hu2, f2_2, f2_6, sz2, f2_4, f2_5, ⟨nsb, nva, f2_0, hsb2, gn1, gn2, gva⟩⟩,
    ⟨fs2, B2⟩, k2, -⟩ := readStatusLineFeedC env hR1.sb hrD1 hR1.arrays hl1 h1p (by simp; omega)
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
  -- (5) HEADER: the rest of its line, up to its CR
  obtain ⟨H4, r4, af4, ⟨v4b, c4b, sb4, hv4b, hc4b⟩, ⟨fs4, B4⟩, st4, dn4, o4, gr4, mi4, -⟩ := readResumeHeaderC (n := n) env
    (hrG.of_statics (by rw [st3, k2.statics, stH1]) (by rw [dn3, k2.done, dnH1])) hP3 v8 sb3.toSBC B3
    ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
    (by intro i hi; rw [show pos + n0 + 1 + 1 + 1 + off + i = pos + n0 + 3 + off + i by omega]; exact hline i hi)
    (by rw [show pos + n0 + 1 + 1 + 1 + off + n = pos + n0 + 3 + off + n by omega]; exact hcr) (by omega)
    (by simp; unfold softMax at hbigH; omega) (by simpa using hM)
  have nbv4 : b ≠ v4b := by
    rcases hv4b with e | e
    · rw [e]; exact nbv'
    · have := get?_lt B3.obj; omega
  have nhv4 : hb ≠ v4b := by
    rcases hv4b with e | e
    · rw [e]; exact nhv'
    · have := get?_lt B3.fdata; omega
  have hP4 := hP3.after af4 st4
  simp only [After] at af4
  rw [setIf_twice] at hP4 af4
  have hS4 : StatesOK H4 vs := hS3.keep (fun a fs ha => by
    have h3p : H3.get? p = some (.obj 12176 (pfs2.setIfInBounds 6 (.ref (.addr s7)))) := af3
    rw [o4 a (get?_lt ha) (ne_obj ha h3p (by decide)) (ne_obj ha B3.obj (by decide)) (by obtain ⟨_, o, _⟩ := sb3.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := sb3.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- (6) HEADER_FOUND_CR: its LF
  have n89 : (s8 : Nat) ≠ s9 := by have := hS.ne (by omega) (by omega) (show 8 ≠ 9 by decide) v8 v9; simpa using this
  obtain ⟨Ga, ra, afa, sba, ⟨fsa, Ba⟩, sta, dna, oa, mia, -⟩ := resumeOrLF_lfC env hP4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v9
    (by simpa using n89) v10 sb4 B4 (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + off = pos + n0 + 3 + n + 1 + off by omega]; exact hlf1) ⟨npb, nphb, nbn, nbv4⟩
  have hPa := hP4.after afa sta
  simp only [After] at afa
  rw [setIf_twice] at hPa afa
  have hSa : StatesOK Ga vs := hS4.keep (fun a fs ha => by
    rw [oa a (ne_obj ha af4 (by decide)) (ne_obj ha B4.obj (by decide))]; exact ha)
  -- (6b) HEADER_FOUND_CR_LF: a space or a tab, a continuation line
  have hlenA : (([] : List Nat) ++ [ubyte data (pos + n0 + 1 + 1 + off)] ++ headerFrom data (pos + n0 + 1 + 1 + 1 + off) n).length
      = n + 1 := by simp [headerFrom_length]
  have hcapA : ∀ k c, capAfter k c ≤ 2 * c + 2 := by intro k c; unfold capAfter; split <;> omega
  have hc4b' : c4b ≤ 2 * n + 34 := by
    have := hc4b; simp only [List.length_append, List.length_nil, List.length_singleton, List.length_cons] at this; omega
  have hsH1 : h.size ≤ H1.size := by have := gr1; rw [eH0, size_put] at this; omega
  have hsH3 : h.size ≤ H3.size := by obtain ⟨_, o, _⟩ := sb3.obj; have := get?_lt o; omega
  have hsGa : h.size ≤ Ga.size := by obtain ⟨_, o, _⟩ := sba.obj; have := get?_lt o; omega
  have hav4 : ∀ a, a < h.size → a ≠ v4b := fun a ha => by rcases hv4b with e | e <;> omega
  obtain ⟨Gb, vb, rb, afb, sbb, hvb, ⟨fsb, Bb⟩, stb, dnb, ob, grb, mib, -⟩ := resumeOrSecondCR_spC env hPa
    (by simp only [Array.size_setIfInBounds, sz2]; omega)
    (hrG.of_statics (by rw [sta, st4, st3, k2.statics, stH1]) (by rw [dna, dn4, dn3, k2.done, dnH1]))
    v7 sba (by unfold softMax; omega) Ba (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + off = pos + n0 + n + 5 + off by omega]; exact hspc)
    ⟨npb, nphb, nbn, nbv4, nhv4⟩ (by rw [hlenA]; simpa using hokS)
  have hPb := hPa.after afb stb
  simp only [After] at afb
  rw [setIf_twice] at hPb afb
  have hSb : StatesOK Gb vs := hSa.keep (fun a fs ha => by
    rw [ob a (get?_lt ha) (ne_obj ha afa (by decide)) (ne_obj ha Ba.obj (by decide)) (by obtain ⟨_, o, _⟩ := sba.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := sba.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- (6c) HEADER: the rest of the continuation line, up to its CR
  have hbl0 := get?_lt hB.obj
  have hhbl0 := get?_lt hB.fdata
  have nbvb : b ≠ vb := by rcases hvb with e | e <;> omega
  have nhvb : hb ≠ vb := by rcases hvb with e | e <;> omega
  obtain ⟨Gc, rc, afc, ⟨vc, cc, sbc, hvc, hcc⟩, ⟨fsc, Bc⟩, stc, dnc, oc, grc, mic, -⟩ := readResumeHeaderC (n := n2) env
    (hrG.of_statics (by rw [stb, sta, st4, st3, k2.statics, stH1]) (by rw [dnb, dna, dn4, dn3, k2.done, dnH1])) hPb v8 sbb Bb
    ⟨npb, nphb, nbn, nbvb, nhn, nhvb⟩
    (by intro i hi; rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + off + i = pos + n0 + n + 6 + off + i by omega]; exact hline2 i hi)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + off + n2 = pos + n0 + n + 6 + off + n2 by omega]; exact hcr') (by omega)
    (by have := hcapA (([] ++ [ubyte data (pos + n0 + 1 + 1 + off)] ++ headerFrom data (pos + n0 + 1 + 1 + 1 + off) n).length) c4b
        simp [headerFrom_length] at this ⊢; unfold softMax; omega)
    (by simp [headerFrom_length]; rw [show n + 1 + 1 = n + 2 by omega]; exact hM2)
  have hPc := hPb.after afc stc
  simp only [After] at afc
  rw [setIf_twice] at hPc afc
  have hSc : StatesOK Gc vs := hSb.keep (fun a fs ha => by
    rw [oc a (get?_lt ha) (ne_obj ha afb (by decide)) (ne_obj ha Bb.obj (by decide)) (by obtain ⟨_, o, _⟩ := sbb.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := sbb.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- (6d) HEADER_FOUND_CR: its LF
  have hsGb : h.size ≤ Gb.size := by obtain ⟨_, o, _⟩ := sbb.obj; have := get?_lt o; omega
  have nbvc : b ≠ vc := by rcases hvc with e | e <;> omega
  have nhvc : hb ≠ vc := by rcases hvc with e | e <;> omega
  have havb : ∀ a, a < h.size → a ≠ vb := fun a ha => by rcases hvb with e | e <;> first | (rw [e]; exact hav4 a ha) | omega
  obtain ⟨H5, r5, af5, sb5, ⟨fs5, B5⟩, st5, dn5, o5, mi5, -⟩ := resumeOrLF_lfC env hPc (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v9
    (by simpa using n89) v10 sbc Bc (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + n2 + 1 + off = pos + n0 + n + n2 + 7 + off by omega]; exact hlf1') ⟨npb, nphb, nbn, nbvc⟩
  have hP5 := hPc.after af5 st5
  simp only [After] at af5
  rw [setIf_twice] at hP5 af5
  have hS5 : StatesOK H5 vs := hSc.keep (fun a fs ha => by
    rw [o5 a (ne_obj ha afc (by decide)) (ne_obj ha Bc.obj (by decide))]; exact ha)
  -- what is unchanged at H5, from h
  have ex : ∀ a, a < h.size → ∃ o, h.get? a = some o := fun a ha => by
    unfold Heap.size at ha; exact ⟨h.objs[a]'ha, by unfold Heap.get?; exact Array.getElem?_eq_getElem ha⟩
  have kh5 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H5.get? a = h.get? a := fun a ha hap hab has hav => by
    obtain ⟨o, ho⟩ := ex a ha
    have h1a : H1.get? a = some o := (kh1 a ha hap hab has hav).trans ho
    have := get?_lt h1a
    have h2a : H2.get? a = some o := (k2.objs a this hap hab).trans h1a
    have h3a : H3.get? a = some o := (o3 a hap hab (by omega) (by omega)).trans h2a
    have h4a : H4.get? a = some o := (o4 a (get?_lt h3a) hap hab (by omega) (by omega)).trans h3a
    have haa : Ga.get? a = some o := (oa a hap hab).trans h4a
    have hba : Gb.get? a = some o := (ob a (get?_lt haa) hap hab (by omega) (hav4 a ha)).trans haa
    have hca : Gc.get? a = some o := (oc a (get?_lt hba) hap hab (by omega) (havb a ha)).trans hba
    rw [o5 a hap hab, hca, ho]
  have st5' : H5.statics = h.statics := by rw [st5, stc, stb, sta, st4, st3, k2.statics, stH1]
  have dn5' : H5.done = h.done := by rw [dn5, dnc, dnb, dna, dn4, dn3, k2.done, dnH1]
  have mi5' : H5.mirrors = h.mirrors := by rw [mi5, mic, mib, mia, mi4, mi3, k2.mirrors, mi1, eH0]; exact iM
  have hR5 : FieldReady H5 e0 f loc MAX := hR.keep4 hP.obj hB.obj sbo sbv st5' dn5' kh5
  have hml := get?_lt hm
  have nmp : m ≠ p := ne_obj hm hP.obj (by decide)
  have nmb : m ≠ b := ne_obj hm hB.obj (by decide)
  have nms : m ≠ sbA := ne_obj hm sbo (by decide)
  have nmv : m ≠ va := by intro e; rw [e, sbv] at hm; cases hm
  have hm5' : H5.get? m = some (.obj 3539 mfs) := by rw [kh5 m hml nmp nmb nms nmv]; exact hm
  -- (7) HEADER_FOUND_CR_LF: the CR; the field is filed
  have e2 : pos + n0 + 1 + 1 + off = pos + n0 + 2 + off := by omega
  have e3 : pos + n0 + 1 + 1 + off + 1 = pos + n0 + 3 + off := by omega
  have e4 : pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + off = pos + n0 + n + 6 + off := by omega
  simp only [List.nil_append, List.singleton_append, List.append_assoc, List.cons_append, e2, e3, e4] at sb5
  obtain ⟨H6, HA, D, r6, hRep, filed, eH6, ⟨fs6, B6⟩, hsb6, s6, d6, mi6, gr6, k6, -⟩ :=
    Specs.HttpLong.resumeOrSecondCR_crC env hP5 (by rw [setIf_other (by decide), f2_4, setIf_other (by decide), setIf_other (by decide)]; exact hp4)
      (by simp only [Array.size_setIfInBounds, sz2]; omega) sb5 (by simp) hR5 hm5' hm2 hm4 hm5 hm6 hmsz B5 (by omega)
      (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + n2 + 1 + 1 + off = pos + n0 + n + n2 + 8 + off by omega]; exact hcr2) v11
      ⟨npb, nbn, nbvc, nhn, nhvc⟩ hfield
  have hAD := hfield D hRep
  -- (8) what the last step needs
  have hApl := filed.parser
  have hpA := get?_lt hApl
  have kA6 : ∀ a, a ≠ p → H6.get? a = HA.get? a := fun a hap => by rw [eH6, get?_put_ne hap]
  have stA : HA.statics = h.statics := by have := s6; rw [eH6] at this; exact this.trans st5'
  have dnA : HA.done = h.done := by have := d6; rw [eH6] at this; exact this.trans dn5'
  have miA : HA.mirrors = h.mirrors := by have := mi6; rw [eH6] at this; exact this.trans mi5'
  have stdA : ∀ c, HA.started c = h.started c := fun c => started_of stA dnA c
  have soA : ∀ c, HA.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stA]
  have khA : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → a ≠ m → HA.get? a = h.get? a := by
    intro a ha hap hab has hav ham
    obtain ⟨o, ho⟩ := ex a ha
    have h5a : H5.get? a = some o := (kh5 a ha hap hab has hav).trans ho
    rw [← kA6 a hap, k6 a (get?_lt h5a) hap hab ham, kh5 a ha hap hab has hav]
  have gA : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 → c ≠ 2314 → c ≠ 3539 →
      HA.get? a = some (.obj c fs') := fun ha h1 h2 h3 h4 => by
    rw [khA _ (get?_lt ha) (ne_obj ha hP.obj h1) (ne_obj ha hB.obj h2) (ne_obj ha sbo h3)
      (by intro e; rw [e, sbv] at ha; cases ha) (ne_obj ha hm h4)]; exact ha
  have hOfA : OfReady HA e0 cmp noh := by
    obtain ⟨r1', r2', ⟨svs, s1', s2'⟩, ⟨lws, l1, l2, l3⟩, r5', ⟨hvs', v1', v2'⟩⟩ := hOf
    exact ⟨by rw [stdA]; exact r1', by rw [stdA]; exact r2', ⟨svs, by rw [soA]; exact s1', s2'⟩,
      ⟨lws, by rw [soA]; exact l1, l2, by
        rw [khA e0 (get?_lt l3) (ne_rarr l3 hP.obj) (ne_rarr l3 hB.obj) (ne_rarr l3 sbo)
          (by intro e; rw [e, sbv] at l3; cases l3) (ne_rarr l3 hm)]; exact l3⟩,
      by rw [stdA]; exact r5', ⟨hvs', by rw [soA]; exact v1', v2'⟩⟩
  have hOA : OneReady HA m filt (H5.size + 4) (H5.size + 4 + 4) xE :=
    oneReady_of_filed filed hAD (by omega) hOfA (by rw [stdA]; exact a1) (by rw [stdA]; exact a2) (by rw [stdA]; exact a3)
      (by rw [stdA]; exact a4) (by rw [stdA]; exact a5) (by rw [stdA]; exact a6) (by rw [stdA]; exact a7)
      (by rw [stdA]; exact a8) (by rw [stdA]; exact a9) (by rw [stdA]; exact a10) (by rw [stdA]; exact a11)
      (hR.sb.of_statics stA dnA).str (gA hf (by decide) (by decide) (by decide) (by decide))
      (gA hc (by decide) (by decide) (by decide) (by decide))
      (by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [soA]; exact x1, x2⟩)
      (by rw [miA]; exact hmo) (by rw [miA]; exact hmt) (by rw [miA]; exact hmu) hne
  have hbA : HA.get? b = some (.obj 2935 fs6) := by rw [← kA6 b (Ne.symm npb)]; exact B6.obj
  have hO6 := hOA.keep (h' := H6) (by rw [eH6]; rfl) (by rw [eH6]; rfl) (by rw [eH6]; rfl)
    (fun a _ hap _ => kA6 a hap) hApl hbA
  have so6 : ∀ c, H6.staticsOf? c = h.staticsOf? c := fun c => by
    rw [eH6]; simp only [Heap.staticsOf?]; exact congrArg (fun st => st.lookup c) stA
  have hP6 : Parser H6 p (H5.size + 2) ((((pfs2.setIfInBounds 6 (.ref (.addr s10))).setIfInBounds 0
      (.ref (.addr (H5.size + 2)))).setIfInBounds 5 (.long (grown ((S + 32#64) + BitVec.signExtend 64
      (BitVec.ofNat 32 n0)) idx (E - L)))).setIfInBounds 6 (.ref (.addr s11)))
      (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)) MAX vs := by
    refine ⟨by rw [eH6]; exact get?_put_self hpA, ?_, ?_, ⟨ws, by rw [so6]; exact hsp, hmax, D0, hD, hD0⟩,
      by rw [so6]; exact hP.st⟩
    · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
    · rw [setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  -- (9) HEADER_FOUND_CR_LF_CR: the last LF
  obtain ⟨H7, hh, r7, h7p, oh, ⟨fs7, B7⟩, st7, dn7, k7⟩ := resumeOrEndHeaders_lf env hP6
    (by rw [setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), f2_4,
        setIf_other (by decide), setIf_other (by decide)]; exact hp4)
    v12 (by rw [so6]; exact hU) hU10 hO6 B6 (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + n2 + 1 + 1 + 1 + off = pos + n0 + n + n2 + 9 + off by omega]; exact hlf2) npb
  -- the states at the last heaps
  have h6p : H6.get? p = some (.obj 12176 ((((pfs2.setIfInBounds 6 (.ref (.addr s10))).setIfInBounds 0
      (.ref (.addr (H5.size + 2)))).setIfInBounds 5 (.long (grown ((S + 32#64) + BitVec.signExtend 64
      (BitVec.ofNat 32 n0)) idx (E - L)))).setIfInBounds 6 (.ref (.addr s11)))) := by rw [eH6]; exact get?_put_self hpA
  have hS6 : StatesOK H6 vs := hS5.keep (fun a fs ha => by
    rw [k6 a (get?_lt ha) (ne_obj ha af5 (by decide)) (ne_obj ha B5.obj (by decide)) (ne_obj ha hm5' (by decide))]; exact ha)
  have hS7 : StatesOK H7 vs := hS6.keep (fun a fs ha => by
    rw [k7 a (get?_lt ha) (ne_obj ha h6p (by decide)) (ne_obj ha B6.obj (by decide))]; exact ha)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q7, o7', k7'⟩ := hS3.at (by omega) v7
  obtain ⟨q8, o8', k8'⟩ := hS4.at (by omega) v8
  obtain ⟨q10, o10', k10'⟩ := hS5.at (by omega) v10
  obtain ⟨qa, oa', ka'⟩ := hSa.at (by omega) v10
  obtain ⟨qb, ob', kb'⟩ := hSb.at (by omega) v7
  obtain ⟨qc, oc', kc'⟩ := hSc.at (by omega) v8
  obtain ⟨q11, o11', k11'⟩ := hS6.at (by omega) v11
  obtain ⟨q12, o12', k12'⟩ := hS7.at (by omega) v12
  have so7 : H7.staticsOf? 12181 = some vs := by simp only [Heap.staticsOf?, st7]; rw [← Heap.staticsOf?, so6]; exact hP.st
  -- the status line's string, kept from H2
  obtain ⟨sfs, so, sf0, sf1⟩ := hsf2.obj
  have hm2' : H2.get? m = some (.obj 3539 mfs) := by
    obtain ⟨o, ho⟩ := ex m hml
    rw [k2.objs m (get?_lt ((kh1 m hml nmp nmb nms nmv).trans ho)) nmp nmb, kh1 m hml nmp nmb nms nmv]; exact hm
  have back : ∀ a o, H2.get? a = some o → a ≠ p → a ≠ b → a ≠ nsb → a ≠ nva → a ≠ m → H7.get? a = some o := by
    intro a o ha hap hab han hav ham
    have e3 : H3.get? a = some o := by rw [o3 a hap hab han hav]; exact ha
    have e4 : H4.get? a = some o := by rw [o4 a (get?_lt e3) hap hab han hav]; exact e3
    have ea : Ga.get? a = some o := by rw [oa a hap hab]; exact e4
    have nav4 : a ≠ v4b := by
      rcases hv4b with e | e
      · rw [e]; exact hav
      · have := get?_lt e3; omega
    have eb : Gb.get? a = some o := by rw [ob a (get?_lt ea) hap hab han nav4]; exact ea
    have navb : a ≠ vb := by
      rcases hvb with e | e
      · rw [e]; exact nav4
      · have := get?_lt ea; omega
    have ec : Gc.get? a = some o := by rw [oc a (get?_lt eb) hap hab han navb]; exact eb
    have e5 : H5.get? a = some o := by rw [o5 a hap hab]; exact ec
    have e6 : H6.get? a = some o := by rw [k6 a (get?_lt e5) hap hab ham]; exact e5
    rw [k7 a (get?_lt e6) hap hab]; exact e6
  have nSn : S1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj so o (by decide)
  have nSv : S1 ≠ nva := by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at so; cases so
  have nvn : va1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; intro e; have := hsf2.arr; rw [e, o] at this; cases this
  have nvv : va1 ≠ nva := by
    obtain ⟨dd, o, hdd, _⟩ := hsb2.arr; intro e; have hx := hsf2.arr; rw [e, o] at hx; simp at hx
    have hl1 := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu2, hlenS] at hl1; simp at hl1
    rw [← hx, hdd] at hl1; omega
  have hsfin : StrFields H7 S1 va1 0#32 d1 :=
    ⟨⟨sfs, back S1 _ so (ne_obj so h2p (by decide)) (ne_obj so B2.obj (by decide)) nSn nSv (ne_obj so hm2' (by decide)),
      sf0, sf1⟩,
      back va1 _ hsf2.arr (ne_iarr hsf2.arr h2p) (ne_iarr hsf2.arr B2.obj) nvn nvv (ne_iarr hsf2.arr hm2'),
      hsf2.coder01, hsf2.small, hsf2.even⟩
  -- the field's name and value, from what was filed
  have fwd : ∀ a o, HA.get? a = some o → a ≠ p → a ≠ b → H7.get? a = some o := by
    intro a o ha hap hab
    have e6 : H6.get? a = some o := by rw [kA6 a hap]; exact ha
    rw [k7 a (get?_lt e6) hap hab]; exact e6
  have sfw : ∀ {a va' : Nat} {dd : Array I32}, StrFields HA a va' 0#32 dd → StrFields H7 a va' 0#32 dd := by
    intro a va' dd hf'
    obtain ⟨ffs', fo, f0', f1'⟩ := hf'.obj
    exact ⟨⟨ffs', fwd a _ fo (ne_obj fo hApl (by decide)) (ne_obj fo hbA (by decide)), f0', f1'⟩,
      fwd va' _ hf'.arr (ne_iarr hf'.arr hApl) (ne_iarr hf'.arr hbA), hf'.coder01, hf'.small, hf'.even⟩
  refine ⟨H7, _, S1, va1, d1, hh, H5.size + 4, D, ?_, h7p, ?_, hsfin, hu2, ?_, ?_, ?_, ?_, hRep, oh, sfw filed.name,
    sfw filed.value, ⟨fs7, by rw [show pos + n0 + n + n2 + 10 = pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + n2 + 1 + 1 + 1 + 1 by omega]; exact B7⟩⟩
  · refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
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
    refine iter_8 env af4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o8' k8' B4 (by omega) ra ?_
    refine iter_10 env afa (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) oa' ka' Ba (by omega) rb ?_
    refine iter_7 env afb (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) ob' kb' Bb (by omega) rc ?_
    refine iter_8 env afc (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) oc' kc' Bc (by omega) r5 ?_
    refine iter_10 env af5 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o10' k10' B5 (by omega) r6 ?_
    refine iter_11 env h6p (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o11' k11' B6 (by omega) r7 ?_
    refine iter_fin env h7p ?_ o12' k12' so7 v12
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

end Specs.HttpFoldLong
