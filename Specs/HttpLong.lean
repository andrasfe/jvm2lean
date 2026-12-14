/-
  Specs/HttpLong.lean — status lines and header lines of any length (issue #16).

  NOT trusted.  The parser's builder grows when a line does not fit its array
  (`Specs/JDKStringBuilderGrow.lean`: `sbc_append`); here the parser's loops with a builder of any
  capacity (`SBC`), whose array may move to the heap's end as the line is read.
-/
import Specs.HttpBadName

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpLong

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.JDKStartsWith Specs.JDKSubstring

section
variable (h0 : Heap) (p sbA va b hb cap0 : Nat) (cs : List Nat) (pos lim off : Nat) (data : Array I32)

/-- What holds after `j` characters of the line, with a builder of any capacity: they are in the
    builder (its array `va` or a new one), the buffer is `j` on, the parser object and the classes
    are as they were, and every other object below `h0`'s size. -/
structure ReadC (H : Heap) (j : Nat) : Prop where
  sb : ∃ v c, SBC H sbA v (cs ++ lineFrom data (pos + off) j) c ∧ (v = va ∨ h0.size ≤ v) ∧
    c ≤ max cap0 (2 * (cs.length + j))
  buf : ∃ fs, BufAt H b hb fs (pos + j) lim off data
  parser : H.get? p = h0.get? p
  statics : H.statics = h0.statics
  done : H.done = h0.done
  others : ∀ a, a < h0.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H.get? a = h0.get? a
  grows : h0.size ≤ H.size
  mirrors : H.mirrors = h0.mirrors
  strs : H.strings = h0.strings

end

/-- **The loop** of `readResumeStatusLine` with a builder of any capacity (as `status_loop`). -/
theorem status_loopC (env : Env) {h0 : Heap} {p sbA va b hb cap0 : Nat} {cs : List Nat} {pos lim off n : Nat}
    {data : Array I32} {pfs : Array Value} {M : I64} {x : Ref} {vs : Array Value}
    (hr : SBGrowReady h0) (hp : h0.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hst : h0.staticsOf? 12181 = some vs) (hx : vs[2]? = some (.ref x))
    (hne : p ≠ b ∧ p ≠ sbA ∧ p ≠ va ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hlt0 : p < h0.size ∧ b < h0.size ∧ hb < h0.size)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hcr : ubyte data (pos + off + n) = 13) (hroom : pos + n < lim)
    (hbig : 4 * (cap0 + cs.length + n) + 2 ≤ softMax) (hM : (n : Int) ≤ M.toInt) :
    ∀ (k j : Nat) (c : I32) (H : Heap), j + k = n → ReadC h0 p sbA va b hb cap0 cs pos lim off data H j →
      ∃ h', AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step (GenHttp.Prog env))
          (.b17 (.addr p) (.addr b) M (BitVec.ofNat 32 j) c) H (.returned none h') ∧
        (∃ v c, SBC h' sbA v (cs ++ lineFrom data (pos + off) n) c ∧ (v = va ∨ h0.size ≤ v) ∧
          c ≤ max cap0 (2 * (cs.length + n))) ∧
        (∃ fs, BufAt h' b hb fs (pos + n + 1) lim off data) ∧
        h'.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref x))) ∧ h'.statics = h0.statics ∧ h'.done = h0.done ∧
        (∀ a, a < h0.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h0.get? a) ∧ h0.size ≤ h'.size ∧
        h'.mirrors = h0.mirrors ∧ h'.strings = h0.strings := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hne
  obtain ⟨lp, lb, lhb⟩ := hlt0
  have hbig' : 4 * (cap0 + cs.length + n) + 2 ≤ 2147483639 := hbig
  intro k
  induction k with
  | zero =>
    intro j c H hj hR
    simp only [Nat.add_zero] at hj
    subst hj
    obtain ⟨fs, hB⟩ := hR.buf
    obtain ⟨v, cc, hsbv, hv, hcc⟩ := hR.sb
    have hHp : H.get? p = some (.obj 12176 pfs) := hR.parser.trans hp
    have hbyte : ubyte data (pos + j + off) = 13 := by rw [show pos + j + off = pos + off + j by omega]; exact hcr
    have h1p : (advanced H b fs (pos + j)).get? p = some (.obj 12176 pfs) := by simp only [advanced]; rw [get?_put_ne n1]; exact hHp
    have hst1 : (advanced H b fs (pos + j)).staticsOf? 12181 = some vs := by
      simp only [advanced, Heap.put, Heap.staticsOf?]; rw [hR.statics]; exact hst
    have nbv : b ≠ v := by rcases hv with e | e <;> omega
    refine ⟨(advanced H b fs (pos + j)).put p (.obj 12176 (pfs.setIfInBounds 6 (.ref x))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · refine ⟨v, cc, Specs.HttpFormat.SBC.keep hsbv ?_ ?_, hv, hcc⟩
      · simp only [advanced]; rw [get?_put_ne (Ne.symm n2), get?_put_ne (Ne.symm n5)]
      · have nvp : v ≠ p := by rcases hv with e | e <;> omega
        simp only [advanced]; rw [get?_put_ne nvp, get?_put_ne (Ne.symm nbv)]
    · refine ⟨_, (hB.advance (by omega)).frame ?_ ?_⟩
      · rw [get?_put_ne (Ne.symm n1)]
      · rw [get?_put_ne (Ne.symm n4)]
    · exact get?_put_self (get?_lt h1p)
    · simp only [advanced, Heap.put]; exact hR.statics
    · simp only [advanced, Heap.put]; exact hR.done
    · intro a ha hap hab has hav
      rw [get?_put_ne hap]; simp only [advanced]; rw [get?_put_ne hab]; exact hR.others a ha hap hab has hav
    · simp only [advanced, size_put]; exact hR.grows
    · simp only [advanced, Heap.put]; exact hR.mirrors
    · simp only [advanced, Heap.put]; exact hR.strs
  | succ k ih =>
    intro j c H hj hR
    obtain ⟨fs, hB⟩ := hR.buf
    obtain ⟨v, cc, hsbv, hv, hcc⟩ := hR.sb
    have hjn : j < n := by omega
    have hHp : H.get? p = some (.obj 12176 pfs) := hR.parser.trans hp
    obtain ⟨ch, hch⟩ : ∃ ch, ch = ubyte data (pos + off + j) := ⟨_, rfl⟩
    have hbyte : ubyte data (pos + j + off) = ch := by rw [show pos + j + off = pos + off + j by omega, hch]
    obtain ⟨hn13, hn10⟩ := hline j hjn
    rw [← hch] at hn13 hn10
    have nbv : b ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have npv : p ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have nhv : hb ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have h1p : (advanced H b fs (pos + j)).get? p = some (.obj 12176 pfs) := by simp only [advanced]; rw [get?_put_ne n1]; exact hHp
    have hsb1 : SBC (advanced H b fs (pos + j)) sbA v (cs ++ lineFrom data (pos + off) j) cc :=
      Specs.HttpFormat.SBC.keep hsbv (by simp only [advanced]; rw [get?_put_ne (Ne.symm n5)])
        (by simp only [advanced]; rw [get?_put_ne (Ne.symm nbv)])
    have hr1 : SBGrowReady (advanced H b fs (pos + j)) := hr.of_statics (by simp only [advanced, Heap.put]; exact hR.statics)
      (by simp only [advanced, Heap.put]; exact hR.done)
    have hlenj : (cs ++ lineFrom data (pos + off) j).length = cs.length + j := by simp [lineFrom_length]
    obtain ⟨H2, va2, hap, hsb2, hv2, hgr2, hk2, hst2, hdn2, hmi2, hstr2⟩ :=
      sbc_append (sbGrowProg_http env) hr1 hsb1 ch (hch ▸ ubyte_lt _ _) (by have := hsb1.fits; omega)
    have s1 : (advanced H b fs (pos + j)).size = H.size := by simp [advanced, size_put]
    have hR2 : ReadC h0 p sbA va b hb cap0 cs pos lim off data H2 (j + 1) := by
      refine ⟨⟨va2, capAfter (cs ++ lineFrom data (pos + off) j).length cc, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [lineFrom_succ, ← List.append_assoc, ← hch]; exact hsb2
      · rcases hv2 with e | e
        · rw [e]; exact hv
        · right; have := hR.grows; omega
      · have hf := hsb1.fits
        rw [hlenj] at hf ⊢
        unfold capAfter; split <;> omega
      · rw [show pos + (j + 1) = pos + j + 1 by omega]
        exact ⟨_, (hB.advance (by omega)).frame (by rw [hk2 b (by rw [s1]; have := hR.grows; omega) n5 nbv])
          (by rw [hk2 hb (by rw [s1]; have := hR.grows; omega) n7 nhv])⟩
      · rw [hk2 p (by rw [s1]; have := hR.grows; omega) n2 npv]; exact h1p.trans hp.symm
      · rw [hst2]; simp only [advanced, Heap.put]; exact hR.statics
      · rw [hdn2]; simp only [advanced, Heap.put]; exact hR.done
      · intro a ha hap hab has hav
        have nav : a ≠ v := by rcases hv with e | e <;> omega
        rw [hk2 a (by rw [s1]; have := hR.grows; omega) has nav]; simp only [advanced]; rw [get?_put_ne hab]
        exact hR.others a ha hap hab has hav
      · have := hR.grows; rw [s1] at hgr2; omega
      · rw [hmi2]; simp only [advanced, Heap.put]; exact hR.mirrors
      · rw [hstr2]; simp only [advanced, Heap.put]; exact hR.strs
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

/-- **`readResumeStatusLine(input)`** with a builder of any capacity (as
    `readResumeStatusLine_runs`): the line's characters are added to the builder, which grows as
    needed. -/
theorem readResumeStatusLineC (env : Env) {h : Heap} {p sbA va b hb cap : Nat} {cs : List Nat}
    {pos lim off n : Nat} {data : Array I32} {fs pfs ws vs : Array Value} {MAX : I32} {S : I64} {x : Ref}
    (hr : SBGrowReady h) (hp : h.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hp5 : pfs[5]? = some (.long S))
    (hsp : h.staticsOf? 12176 = some ws) (hmax : ws[5]? = some (.int MAX))
    (hst : h.staticsOf? 12181 = some vs) (hx : vs[2]? = some (.ref x))
    (hne : p ≠ b ∧ p ≠ sbA ∧ p ≠ va ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hsb : SBC h sbA va cs cap) (hB : BufAt h b hb fs pos lim off data)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hcr : ubyte data (pos + off + n) = 13) (hroom : pos + n < lim)
    (hbig : 4 * (cap + cs.length + n) + 2 ≤ softMax) (hM : (n : Int) ≤ (readMax MAX S cs.length).toInt) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      (∃ v c, SBC h' sbA v (cs ++ lineFrom data (pos + off) n) c ∧ (v = va ∨ h.size ≤ v) ∧
        c ≤ max cap (2 * (cs.length + n))) ∧
      (∃ fs', BufAt h' b hb fs' (pos + n + 1) lim off data) ∧
      h'.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref x))) ∧ h'.statics = h.statics ∧ h'.done = h.done ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h.get? a) ∧ h.size ≤ h'.size ∧
      h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  have hR : ReadC h p sbA va b hb cap cs pos lim off data h 0 :=
    ⟨⟨va, cap, by simpa [lineFrom] using hsb, Or.inl rfl, by have := hsb.fits; omega⟩, ⟨fs, by simpa using hB⟩, rfl, rfl,
      rfl, fun _ _ _ _ _ _ => rfl, Nat.le_refl _, rfl, rfl⟩
  obtain ⟨h', hrun, rest⟩ := status_loopC env hr hp hp0 hst hx hne ⟨get?_lt hp, get?_lt hB.obj, get?_lt hB.fdata⟩
    hline hcr hroom hbig hM n 0 0#32 h (by omega) hR
  refine ⟨h', runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».correct _ _ _ h _).2 ?_), rest⟩
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hmax, RetTy.proj, Heap.withField, Heap.withObj, hp, hp5, hp0]
  refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsb 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
  exact ARun.jump hrun

/-- `toString()` of a builder of any capacity: with room (`sbc_toString`) or full (`sbc_toString_full`). -/
theorem sbc_toString_any {Q : Program} (hQ : SBGrowProg Q) {h : Heap} (hr : SBReady h) {b va cap : Nat} {cs : List Nat}
    (hsb : SBC h b va cs cap) (hne : cs ≠ []) :
    ∃ h' data', Runs Q (.invoke (.virtual 9779) [.ref (.addr b)] h) (.returned (some (.ref (.addr h.size))) h') ∧
      StrFields h' h.size (h.size + 1) 0#32 data' ∧ fieldUnits 0#32 data' = cs ∧ Frame h h' h.size ∧
      h'.size = h.size + 2 ∧
      ∀ (i : Nat) (hi : i < cs.length), data'[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i]))) := by
  by_cases hlt : cs.length < cap
  · exact sbc_toString hQ.toSBProg hr hsb hne hlt
  · exact sbc_toString_full hQ hr hsb hne (by have := hsb.fits; omega)

/-- **`readStatusLineFeed(input)`** with the status line in a builder of any capacity (as
    `readStatusLineFeed_runs`). -/
theorem readStatusLineFeedC (env : Env) {h : Heap} {p b hb sbA va cap : Nat} {cs : List Nat}
    {pos lim off : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64} {x y z : Ref}
    (hrS : SBReady h) (hrD : DigitReady h) (hA : h.started 5452 = true) (hl : LitOK h)
    (hp : h.get? p = some (.obj 12176 pfs)) (hpsz : 7 ≤ pfs.size) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hp5 : pfs[5]? = some (.long S)) (hp6 : pfs[6]? = some (.ref x))
    (hst : h.staticsOf? 12181 = some vs) (hy : vs[3]? = some (.ref y)) (hxy : x ≠ y) (hz : vs[4]? = some (.ref z))
    (hsb : SBC h sbA va cs cap) (hlen : 12 ≤ cs.length) (hpre : cs.take 7 = lit)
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
  have hshort : cs.length < 2147483640 := by have := hsb.fits; have h2 : cap ≤ 2147483639 := hsb.small; omega
  have hne : cs ≠ [] := by intro e; rw [e] at hlen; simp at hlen
  -- (b6) the LF
  let H1 := advanced h b fs pos
  have k1 : Kept h H1 p b := (Kept.refl h p b).put b _ (Or.inr (Or.inl rfl))
  have h1p : H1.get? p = some (.obj 12176 pfs) := by simp only [H1, advanced]; rw [get?_put_ne npb]; exact hp
  have hsb1 : SBC H1 sbA va cs cap := Specs.HttpFormat.SBC.keep hsb (by simp only [H1, advanced]; rw [get?_put_ne nsb])
    (by simp only [H1, advanced]; rw [get?_put_ne nvb])
  have hs1 : H1.size = h.size := size_put _ _ _
  -- (b30) the line as a string
  obtain ⟨H2, d1, hts, hsf2, hu, fr2, hsz2, hbytes⟩ := sbc_toString_any (sbGrowProg_http env) (k1.sbReady hrS) hsb1 hne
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
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by unfold Heap.started; rw [hst9]; rfl)) ?_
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

/-- An iteration of the loop in a state of ordinal 5 (`STATUS_LINE_END_CR`): its step,
    `maybeEndHeaders` (method 68782). -/
theorem iter_5 (env : Env) {H H' : Heap} {p a b hb : Nat} {pf fs bfs : Array Value} {pos lim off : Nat} {data : Array I32}
    {o : Outcome}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 5))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68782) [.ref (.addr p), .ref (.addr b)] H) (.returned none H'))
    (hnext : AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H' o) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H o := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 5 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 5 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 5 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 5 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 5 : I32) = 4#32) = false by decide, show decide ((BitVec.ofNat 32 5 : I32) = 5#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b28]
  refine ARun.callRet hcall rfl ?_
  exact ARun.jump hnext

/-- **`parse(input)` of a head without fields whose status line has any length** (at least 12
    characters), on a new parser (state `INITIAL`, an empty builder, a new map): the buffer
    holds the line `HTTP/1.x DDD...`, CR LF, CR LF. The builder grows as the line is read;
    `parse` returns true, the parser holds the line as its `statusLine`, `DDD` as its
    `responseCode`, `NO_HEADERS` as its headers, no map, the state `FINISHED`. -/
theorem parse_longNoFields (env : Env) {h : Heap} {p b hb sbA va m e0 cmp noh filt : Nat}
    {pos lim off n0 : Nat} {data : Array I32} {fs pfs vs mfs us : Array Value} {S : I64} {MAX : I32}
    (hrD : DigitReady h) (hl : LitOK h) (hrG : SBGrowReady h)
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hOf : OfReady h e0 cmp noh) (hm : h.get? m = some (.obj 3539 mfs)) (hm4 : mfs[4]? = some (.int 0#32))
    (hB : BufAt h b hb fs pos lim off data)
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hbig : 4 * (16 + n0) + 2 ≤ softMax)
    (hpre : (lineFrom data (pos + off) n0).take 7 = lit)
    (hdig : ∀ c ∈ ((lineFrom data (pos + off) n0).drop 9).take 3, 48 ≤ c ∧ c < 58)
    (h100 : 100 ≤ decVal (((lineFrom data (pos + off) n0).drop 9).take 3))
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10) (hcr2 : ubyte data (pos + n0 + 2 + off) = 13)
    (hlf2 : ubyte data (pos + n0 + 3 + off) = 10) (hroom : pos + n0 + 3 < lim) :
    ∃ h' pf S1 va1 d1, Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.returned (some (.int (1#32 &&& 1#32))) h') ∧
      h'.get? p = some (.obj 12176 pf) ∧ pf[1]? = some (.ref (.addr S1)) ∧
      StrFields h' S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = lineFrom data (pos + off) n0 ∧
      pf[2]? = some (.int (BitVec.ofNat 32 (decVal (((lineFrom data (pos + off) n0).drop 9).take 3)))) ∧
      pf[3]? = some (.ref (.addr noh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = vs[12]? := by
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
  have hrI : SBGrowReady hI := hrG.of_statics iS iD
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
  obtain ⟨H1, r1, ⟨vB1, cB1, sb1, hvB1, hcB1⟩, ⟨fs1, B1⟩, h1p, st1, dn1, o1, gr1, mi1, str1⟩ := readResumeStatusLineC (n := n0) env
    (hrI.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide)]; exact hP.size) (by rw [so0]; exact hsp) hmax (by rw [so0]; exact hP.st) v2
    ⟨npb, nps, npv, nphb, nbs, nbv, nhs, hhv⟩ hsb0.toSBC hB0 hsl hscr (by omega) (by simp; unfold softMax at hbig; omega)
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
  have hrD1 : DigitReady H1 := digitReady_keep4 hrD stH1 dnH1 kh1 hP.obj hB.obj sbo sbv sbsz
  have hl1 : LitOK H1 := by
    refine litOK_keep4 (h := hI) (by rw [eI]; exact litOK_intern hl) (by rw [str1, eH0]; rfl) (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a (by rw [eH0, size_put]; exact ha) hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  -- (3) STATUS_LINE_FOUND_CR: the status line's LF
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨H2, r2, ⟨pfs2, S1, va1, d1, h2p, f2_1, hsf2, hu2, f2_2, f2_6, sz2, f2_4, f2_5, ⟨nsb, nva, f2_0, hsb2, gn1, gn2⟩⟩,
    ⟨fs2, B2⟩, k2, -⟩ := readStatusLineFeedC env (hrG.of_statics stH1 dnH1).toSBReady hrD1
      (by rw [started_of stH1 dnH1]; exact hrG.support) hl1 h1p (by simp; omega)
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
  -- (4) STATUS_LINE_END: the CR of the empty line
  obtain ⟨s5, -, v5, -, -⟩ := hS 5 (by omega)
  obtain ⟨s6, -, v6, -, -⟩ := hS 6 (by omega)
  have n56 : (s5 : Nat) ≠ s6 := by have := hS.ne (by omega) (by omega) (show 5 ≠ 6 by decide) v5 v6; simpa using this
  obtain ⟨H3, r3, af3, sb3, ⟨fs3, B3⟩, st3, dn3, o3⟩ := maybeStartHeaders_cr env hP2 v5 hsb2 B2 (by omega)
    (by rw [show pos + n0 + 1 + 1 + off = pos + n0 + 2 + off by omega]; exact hcr2) ⟨npb, nphb, nbn, nbv'⟩
  have hP3 := hP2.after af3 st3
  have hS3 : StatesOK H3 vs := hS2.keep (fun a fs ha => by
    rw [o3 a (ne_obj ha h2p (by decide)) (ne_obj ha B2.obj (by decide))]; exact ha)
  -- (5) STATUS_LINE_END_CR: its LF
  have kh3 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H3.get? a = h.get? a := fun a ha hap hab has hav => by
    have := gr1; rw [o3 a hap hab, k2.objs a (by rw [show H0.size = hI.size by rw [eH0, size_put]] at this; omega) hap hab,
      kh1 a ha hap hab has hav]
  have st3' : H3.statics = h.statics := by rw [st3, k2.statics, stH1]
  have dn3' : H3.done = h.done := by rw [dn3, k2.done, dnH1]
  have hso3 : ∀ c, H3.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st3']
  have nmp : m ≠ p := ne_obj hm hP.obj (by decide)
  have nmb : m ≠ b := ne_obj hm hB.obj (by decide)
  have nms : m ≠ sbA := ne_obj hm sbo (by decide)
  have nmv : m ≠ va := by intro e; rw [e, sbv] at hm; cases hm
  have hm3 : H3.get? m = some (.obj 3539 mfs) := by rw [kh3 m (get?_lt hm) nmp nmb nms nmv]; exact hm
  have hOf3 : OfReady H3 e0 cmp noh := by
    obtain ⟨a1, a2', ⟨svs, hsvs, hcmp⟩, ⟨lws, hlw, hlw3, he0⟩, a5, ⟨hvs, hhvs, hnoh⟩⟩ := hOf
    refine ⟨by rw [started_of st3' dn3']; exact a1, by rw [started_of st3' dn3']; exact a2',
      ⟨svs, by rw [hso3]; exact hsvs, hcmp⟩, ⟨lws, by rw [hso3]; exact hlw, hlw3, ?_⟩,
      by rw [started_of st3' dn3']; exact a5, ⟨hvs, by rw [hso3]; exact hhvs, hnoh⟩⟩
    rw [kh3 e0 (get?_lt he0) (by intro e; rw [e, hP.obj] at he0; cases he0) (by intro e; rw [e, hB.obj] at he0; cases he0)
      (by intro e; rw [e, sbo] at he0; cases he0) (by intro e; rw [e, sbv] at he0; cases he0)]; exact he0
  obtain ⟨s12, -, v12, -, -⟩ := hS 12 (by omega)
  have hp4' : (pfs2.setIfInBounds 6 (.ref (.addr s5)))[4]? = some (.ref (.addr m)) := by
    rw [setIf_other (by decide), f2_4, setIf_other (by decide), setIf_other (by decide)]; exact hp4
  obtain ⟨H4, r4, h4p, ⟨fs4, B4⟩, keep4, st4, dn4⟩ := maybeEndHeaders_crlf env hP3 hp4' (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega))
    v5 v6 (by simpa using n56) v12 (by rw [hso3]; exact hU) hU10 hOf3 hm3 hm4 B3 (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + off = pos + n0 + 3 + off by omega]; exact hlf2) ⟨npb, nmb⟩
  have hS4 : StatesOK H4 vs := hS3.keep (fun a fs ha => by
    rw [keep4 a (get?_lt ha) (ne_obj ha af3 (by decide)) (ne_obj ha B3.obj (by decide))]; exact ha)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q5, o5', k5'⟩ := hS3.at (by omega) v5
  obtain ⟨q12, o12', k12'⟩ := hS4.at (by omega) v12
  have hso4 : ∀ c, H4.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st4, st3']
  -- the string of the line, at the end
  obtain ⟨sfs, so, s0f, s1f⟩ := hsf2.obj
  have nS1p : S1 ≠ p := by intro e; rw [e, h2p] at so; cases so
  have nS1b : S1 ≠ b := by intro e; rw [e, B2.obj] at so; cases so
  have nvp : va1 ≠ p := by intro e; have := hsf2.arr; rw [e, h2p] at this; cases this
  have nvb : va1 ≠ b := by intro e; have := hsf2.arr; rw [e, B2.obj] at this; cases this
  have hsf4 : StrFields H4 S1 va1 0#32 d1 := by
    have so3 : H3.get? S1 = some (.obj 1 sfs) := by rw [o3 S1 nS1p nS1b]; exact so
    have va3 : H3.get? va1 = some (.iarr .byte d1) := by rw [o3 va1 nvp nvb]; exact hsf2.arr
    exact ⟨⟨sfs, by rw [keep4 S1 (get?_lt so3) nS1p nS1b]; exact so3, s0f, s1f⟩,
      by rw [keep4 va1 (get?_lt va3) nvp nvb]; exact va3, hsf2.coder01, hsf2.small, hsf2.even⟩
  refine ⟨H4, _, S1, va1, d1, ?_, h4p, ?_, hsf4, hu2, ?_, ?_, ?_, ?_⟩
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
    refine iter_5 env af3 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o5' k5' B3 (by omega) r4 ?_
    exact iter_fin env h4p (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o12' k12'
      (by rw [hso4]; exact hP.st) v12
  · repeat rw [setIf_other (by decide)]
    exact f2_1
  · repeat rw [setIf_other (by decide)]
    exact f2_2
  · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  · rw [setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  · rw [v12]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
section

section
variable (h0 : Heap) (p sbA va b hb cap0 : Nat) (cs : List Nat) (pos lim off : Nat) (data : Array I32)

/-- What holds after `j` characters of a header line, with a builder of any capacity. -/
structure ReadHC (H : Heap) (j : Nat) : Prop where
  sb : ∃ v c, SBC H sbA v (cs ++ headerFrom data (pos + off) j) c ∧ (v = va ∨ h0.size ≤ v) ∧
    c ≤ max cap0 (2 * (cs.length + j))
  buf : ∃ fs, BufAt H b hb fs (pos + j) lim off data
  parser : H.get? p = h0.get? p
  statics : H.statics = h0.statics
  done : H.done = h0.done
  others : ∀ a, a < h0.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H.get? a = h0.get? a
  grows : h0.size ≤ H.size
  mirrors : H.mirrors = h0.mirrors
  strs : H.strings = h0.strings

end

/-- **The loop** of `readResumeHeader` with a builder of any capacity (as `header_loop`).

    (Orig.:) The loop of `readResumeHeader` (blocks `b34` to `b76`), by induction on what is left of
    the line: with `j` of its `n` characters read into the builder, it reads the rest (a tab as
    a space), then the CR after them, and sets the state to `HEADER_FOUND_CR` (static 8). -/
theorem header_loopC (env : Env) {h0 : Heap} {p sbA va b hb cap0 : Nat} {cs : List Nat} {pos lim off n : Nat}
    {data : Array I32} {pfs : Array Value} {M : I64} {x : Ref} {vs : Array Value}
    (hr : SBGrowReady h0) (hp : h0.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hst : h0.staticsOf? 12181 = some vs) (hx : vs[8]? = some (.ref x))
    (hne : p ≠ b ∧ p ≠ sbA ∧ p ≠ va ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hlt0 : p < h0.size ∧ b < h0.size ∧ hb < h0.size)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hcr : ubyte data (pos + off + n) = 13) (hroom : pos + n < lim)
    (hbig : 4 * (cap0 + cs.length + n) + 2 ≤ softMax) (hM : (n : Int) ≤ M.toInt) :
    ∀ (k j : Nat) (l5 : Value) (H : Heap), j + k = n → ReadHC h0 p sbA va b hb cap0 cs pos lim off data H j →
      ∃ h', AReaches (GenHttp.Prog env) («readResumeHeader».step (GenHttp.Prog env))
          (.b34 (.addr p) (.addr b) M (BitVec.ofNat 32 j) l5) H (.returned none h') ∧
        (∃ v c, SBC h' sbA v (cs ++ headerFrom data (pos + off) n) c ∧ (v = va ∨ h0.size ≤ v) ∧
          c ≤ max cap0 (2 * (cs.length + n))) ∧ (∃ fs, BufAt h' b hb fs (pos + n + 1) lim off data) ∧
        After h' p pfs x ∧ h'.statics = h0.statics ∧ h'.done = h0.done ∧
        (∀ a, a < h0.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h0.get? a) ∧ h0.size ≤ h'.size ∧
        h'.mirrors = h0.mirrors ∧ h'.strings = h0.strings := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hne
  obtain ⟨lp, lb, lhb⟩ := hlt0
  have hbig' : 4 * (cap0 + cs.length + n) + 2 ≤ 2147483639 := hbig
  intro k
  induction k with
  | zero =>
    intro j l5 H hj hR
    simp only [Nat.add_zero] at hj
    subst hj
    obtain ⟨fs, hB⟩ := hR.buf
    obtain ⟨v, cc, hsbv, hv, hcc⟩ := hR.sb
    have nbv : b ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have npv : p ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have hHp : H.get? p = some (.obj 12176 pfs) := hR.parser.trans hp
    have hbyte : ubyte data (pos + j + off) = 13 := by rw [show pos + j + off = pos + off + j by omega]; exact hcr
    have h1p : (advanced H b fs (pos + j)).get? p = some (.obj 12176 pfs) := by
      simp only [advanced]; rw [get?_put_ne n1]; exact hHp
    have hst1 : (advanced H b fs (pos + j)).staticsOf? 12181 = some vs := by
      simp only [advanced, Heap.put, Heap.staticsOf?]; rw [hR.statics]; exact hst
    refine ⟨(advanced H b fs (pos + j)).put p (.obj 12176 (pfs.setIfInBounds 6 (.ref x))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · refine ⟨v, cc, Specs.HttpFormat.SBC.keep hsbv ?_ ?_, hv, hcc⟩
      · simp only [advanced]; rw [get?_put_ne (Ne.symm n2), get?_put_ne (Ne.symm n5)]
      · simp only [advanced]; rw [get?_put_ne npv.symm, get?_put_ne (Ne.symm nbv)]
    · refine ⟨_, (hB.advance (by omega)).frame ?_ ?_⟩
      · rw [get?_put_ne (Ne.symm n1)]
      · rw [get?_put_ne (Ne.symm n4)]
    · exact get?_put_self (get?_lt h1p)
    · simp only [advanced, Heap.put]; exact hR.statics
    · simp only [advanced, Heap.put]; exact hR.done
    · intro a ha hap hab has hav
      rw [get?_put_ne hap]; simp only [advanced]; rw [get?_put_ne hab]; exact hR.others a ha hap hab has hav
    · simp only [advanced, size_put]; exact hR.grows
    · simp only [advanced, Heap.put]; exact hR.mirrors
    · simp only [advanced, Heap.put]; exact hR.strs
  | succ k ih =>
    intro j l5 H hj hR
    obtain ⟨fs, hB⟩ := hR.buf
    obtain ⟨v, cc, hsbv, hv, hcc⟩ := hR.sb
    have nbv : b ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have npv : p ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have nhv : hb ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have hjn : j < n := by omega
    have hHp : H.get? p = some (.obj 12176 pfs) := hR.parser.trans hp
    obtain ⟨ch, hch⟩ : ∃ ch, ch = ubyte data (pos + off + j) := ⟨_, rfl⟩
    have hbyte : ubyte data (pos + j + off) = ch := by rw [show pos + j + off = pos + off + j by omega, hch]
    have hchl : ch < 256 := hch ▸ ubyte_lt _ _
    obtain ⟨hn13, hn10⟩ := hline j hjn
    rw [← hch] at hn13 hn10
    have h1p : (advanced H b fs (pos + j)).get? p = some (.obj 12176 pfs) := by
      simp only [advanced]; rw [get?_put_ne n1]; exact hHp
    have hsb1 : SBC (advanced H b fs (pos + j)) sbA v (cs ++ headerFrom data (pos + off) j) cc :=
      Specs.HttpFormat.SBC.keep hsbv (by simp only [advanced]; rw [get?_put_ne (Ne.symm n5)])
        (by simp only [advanced]; rw [get?_put_ne (Ne.symm nbv)])
    have hr1 : SBGrowReady (advanced H b fs (pos + j)) := hr.of_statics (by simp only [advanced, Heap.put]; exact hR.statics)
      (by simp only [advanced, Heap.put]; exact hR.done)
    have hlenj : (cs ++ headerFrom data (pos + off) j).length = cs.length + j := by simp [headerFrom_length]
    obtain ⟨H2, va2, hap, hsb2, hv2, hgr2, hk2, hst2, hdn2, hmi2, hstr2⟩ :=
      sbc_append (sbGrowProg_http env) hr1 hsb1 (hdr ch) (hdr_lt hchl) (by have := hsb1.fits; omega)
    have s1 : (advanced H b fs (pos + j)).size = H.size := by simp [advanced, size_put]
    have hR2 : ReadHC h0 p sbA va b hb cap0 cs pos lim off data H2 (j + 1) := by
      refine ⟨⟨va2, capAfter (cs ++ headerFrom data (pos + off) j).length cc, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [headerFrom_succ, ← List.append_assoc, ← hch]; exact hsb2
      · rcases hv2 with e | e
        · rw [e]; exact hv
        · right; have := hR.grows; omega
      · have hf := hsb1.fits
        rw [hlenj] at hf ⊢
        unfold capAfter; split <;> omega
      · rw [show pos + (j + 1) = pos + j + 1 by omega]
        exact ⟨_, (hB.advance (by omega)).frame (by rw [hk2 b (by rw [s1]; have := hR.grows; omega) n5 nbv])
          (by rw [hk2 hb (by rw [s1]; have := hR.grows; omega) n7 nhv])⟩
      · rw [hk2 p (by rw [s1]; have := hR.grows; omega) n2 npv]; exact h1p.trans hp.symm
      · rw [hst2]; simp only [advanced, Heap.put]; exact hR.statics
      · rw [hdn2]; simp only [advanced, Heap.put]; exact hR.done
      · intro a ha hap hab has hav
        have nav : a ≠ v := by rcases hv with e | e <;> omega
        rw [hk2 a (by rw [s1]; have := hR.grows; omega) has nav]; simp only [advanced]; rw [get?_put_ne hab]
        exact hR.others a ha hap hab has hav
      · have := hR.grows; rw [s1] at hgr2; omega
      · rw [hmi2]; simp only [advanced, Heap.put]; exact hR.mirrors
      · rw [hstr2]; simp only [advanced, Heap.put]; exact hR.strs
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

/-- **`readResumeHeader(input)`** with a builder of any capacity (as `readResumeHeader_runs`). -/
theorem readResumeHeaderC (env : Env) {h : Heap} {p sbA va b hb cap : Nat} {cs : List Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off n : Nat} {data : Array I32} {x : Ref}
    (hr : SBGrowReady h) (hP : Parser h p sbA pfs S MAX vs) (hx : vs[8]? = some (.ref x)) (hsb : SBC h sbA va cs cap)
    (hB : BufAt h b hb fs pos lim off data)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hline : ∀ i < n, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hcr : ubyte data (pos + off + n) = 13) (hroom : pos + n < lim)
    (hbig : 4 * (cap + cs.length + n) + 2 ≤ softMax) (hM : (n : Int) ≤ (readMax MAX S cs.length).toInt) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      After h' p pfs x ∧ (∃ v c, SBC h' sbA v (cs ++ headerFrom data (pos + off) n) c ∧ (v = va ∨ h.size ≤ v) ∧
        c ≤ max cap (2 * (cs.length + n))) ∧
      (∃ fs', BufAt h' b hb fs' (pos + n + 1) lim off data) ∧ h'.statics = h.statics ∧ h'.done = h.done ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → h'.get? a = h.get? a) ∧ h.size ≤ h'.size ∧
      h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  have nps : p ≠ sbA := by obtain ⟨_, o, _⟩ := hsb.obj; intro e; rw [← e, hP.obj] at o; cases o
  have npv : p ≠ va := by obtain ⟨_, o, _⟩ := hsb.arr; intro e; rw [← e, hP.obj] at o; cases o
  have hR : ReadHC h p sbA va b hb cap cs pos lim off data h 0 :=
    ⟨⟨va, cap, by simpa [headerFrom, lineFrom] using hsb, Or.inl rfl, by have := hsb.fits; omega⟩, ⟨fs, by simpa using hB⟩,
      rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, Nat.le_refl _, rfl, rfl⟩
  obtain ⟨h', hrun, hsb', hB', hA, hs', hd', ho', hg', hm', hstr'⟩ := header_loopC env hr hP.obj hP.sb hP.st hx
    ⟨n1, nps, npv, n2, n3, n4, n5, n6⟩ ⟨get?_lt hP.obj, get?_lt hB.obj, get?_lt hB.fdata⟩ hline hcr hroom hbig hM n 0 .top h
    (by omega) hR
  refine ⟨h', runs_special («readResumeHeader».at_prog env) rfl ((«readResumeHeader».correct _ _ _ h _).2 ?_),
    hA, hsb', hB', hs', hd', ho', hg', hm', hstr'⟩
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
  refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsb 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
  exact ARun.jump hrun

/-- **`resumeOrLF(input)`** on an LF, with a builder of any capacity (as `resumeOrLF_lf`). -/
theorem resumeOrLF_lfC (env : Env) {h : Heap} {p sbA va b hb cap : Nat} {cs : List Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {x y z : Ref}
    (hP : Parser h p sbA pfs S MAX vs) (hp6 : pfs[6]? = some (.ref y)) (hz : vs[9]? = some (.ref z)) (hyz : y ≠ z)
    (hx : vs[10]? = some (.ref x)) (hsb : SBC h sbA va cs cap)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 10)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «resumeOrLF».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      After h' p pfs x ∧ SBC h' sbA va cs cap ∧ (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧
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
  · refine Specs.HttpFormat.SBC.keep hsb ?_ ?_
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


end

/-- **`resumeOrSecondCR(input)`** on a CR, the field's line in a builder of any capacity (as
    `resumeOrSecondCR_cr`). -/
theorem resumeOrSecondCR_crC (env : Env) {h : Heap} {p sbA va b hb m e0 f loc cap : Nat} {cs : List Nat}
    {pfs vs' fs mfs : Array Value} {S : I64} {MAX mc : I32} {pos lim off : Nat} {data : Array I32} {xcr : Ref}
    {idx L E : Nat}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hpsz : 7 ≤ pfs.size)
    (hsb : SBC h sbA va cs cap) (hne : cs ≠ [])
    (hR : FieldReady h e0 f loc MAX) (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null))
    (hm4 : mfs[4]? = some (.int 0#32)) (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32))
    (hmsz : 8 ≤ mfs.size)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 13)
    (hx11 : vs'[11]? = some (.ref xcr)) (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hpre : ∀ D, Rep D cs → AddPre D idx L E MAX S) :
    ∃ h' HA D, Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      Rep D cs ∧ Filed HA (h.size + 4) p m (pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))) mfs mc S D idx L E ∧
      h' = HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
        (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr))) ∧
      (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧ SB h' (h.size + 2) (h.size + 3) [] ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → h'.get? a = h.get? a) := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  obtain ⟨npb, nbs, nbv, nhs, nhv⟩ := hne'
  have hps := get?_lt hP.obj
  have hms := get?_lt hm
  have npm : p ≠ m := ne_obj hP.obj hm (by decide)
  have nbm : b ≠ m := ne_obj hB.obj hm (by decide)
  -- (1) the CR
  obtain ⟨h1, e1⟩ : ∃ y, y = advanced h b fs pos := ⟨_, rfl⟩
  have s1 : h1.size = h.size := by rw [e1, advanced, size_put]
  have k1 : ∀ x, x ≠ b → h1.get? x = h.get? x := fun x hx => by rw [e1, advanced, get?_put_ne hx]
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [k1 p npb]; exact hP.obj
  have hsb1 : SBC h1 sbA va cs cap := Specs.HttpFormat.SBC.keep hsb (k1 sbA (Ne.symm nbs)) (k1 va (Ne.symm nbv))
  have hr1 : SBReady h1 := hR.sb.of_statics (by rw [e1]; rfl) (by rw [e1]; rfl)
  -- (2) sb.toString()
  obtain ⟨H2, D, hts, hsf2, hu, fr2, hsz2, hbytes⟩ := sbc_toString_any (sbGrowProg_http env) hr1 hsb1 hne
  have hRep : Rep D cs := ⟨hu, hbytes⟩
  have hA := hpre D hRep
  have hr2 : SBReady H2 := hr1.of_statics fr2.statics fr2.done
  -- (3) new StringBuilder(), into field 0
  obtain ⟨fr3, hsz3⟩ := sbMade_frame H2
  obtain ⟨H4, eH4⟩ : ∃ y, y = (sbMade H2).put p (.obj 12176 (pfs.setIfInBounds 0 (.ref (.addr H2.size)))) := ⟨_, rfl⟩
  have sH2 : H2.size = h.size + 2 := by rw [hsz2, s1]
  have sH4 : H4.size = h.size + 4 := by rw [eH4, size_put, hsz3, sH2]
  have k4 : ∀ x, x < h.size → x ≠ p → x ≠ b → H4.get? x = h.get? x := fun x hx hxp hxb => by
    rw [eH4, get?_put_ne hxp, fr3.below x (by omega), fr2.below x (by rw [s1]; exact hx), k1 x hxb]
  have st4 : H4.statics = h.statics ∧ H4.done = h.done ∧ H4.mirrors = h.mirrors := by
    rw [eH4]; refine ⟨?_, ?_, ?_⟩
    · show (sbMade H2).statics = h.statics; rw [fr3.statics, fr2.statics, e1]; rfl
    · show (sbMade H2).done = h.done; rw [fr3.done, fr2.done, e1]; rfl
    · show (sbMade H2).mirrors = h.mirrors; rw [fr3.mirrors, fr2.mirrors, e1]; rfl
  have hR4 : FieldReady H4 e0 f loc MAX := hR.keepG hP.obj hB.obj (by decide) (by decide) (by decide) (by decide)
    st4.1 st4.2.1 (fun x hx hxp hxb => k4 x hx hxp hxb)
  have h4p : H4.get? p = some (.obj 12176 (pfs.setIfInBounds 0 (.ref (.addr H2.size)))) := by
    rw [eH4]; exact get?_put_self (by rw [hsz3]; have := fr2.grows; omega)
  have h4m : H4.get? m = some (.obj 3539 mfs) := by rw [k4 m hms (Ne.symm npm) (Ne.symm nbm)]; exact hm
  have hs4 : StrFields H4 h.size (h.size + 1) 0#32 D := by
    have := hsf2; rw [s1] at this
    exact this.keep (by rw [eH4, get?_put_ne (by omega), fr3.below _ (by omega)])
      (by rw [eH4, get?_put_ne (by omega), fr3.below _ (by omega)])
  -- (4) addHeaderFromString(line)
  obtain ⟨HA, rA, filed, sA, dA, mA, gA, kA⟩ := addHeaderFromString_runs env hR4 h4p
    (by rw [setIf_other (by decide)]; exact hp4) (by rw [setIf_other (by decide)]; exact hP.size) h4m hm2 hm4 hm5 hm6 hmsz
    hs4 hA.bv hA.colon hA.one hA.lt hA.name hA.cut hA.l1 hA.val hA.ok
  rw [sH4, sH2] at filed
  have hAp : HA.get? p = some (.obj 12176 ((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L))))) := filed.parser
  have hpsA : p < HA.size := get?_lt hAp
  refine ⟨HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr))), HA, D, ?_, hRep, filed, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b10]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    rw [hc, ← e1]
    simp only [show decide (BitVec.ofNat 32 13 = 13#32) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b20, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
    refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsb1 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
    have hl0 : 0 < cs.length := by cases cs with | nil => exact absurd rfl hne | cons _ _ => simp
    simp only [show BitVec.sle (BitVec.ofNat 32 cs.length) 0#32 = false by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, Specs.JDKBuffer.sle_ofNat' _ _ (by have := hsb.fits; have h2 : cap ≤ 2147483639 := hsb.small; omega) (by omega)];
      simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b24, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
    refine ARun.callRet hts rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ hr2.sb) ?_
    refine ARun.callRet (rv := none) (sb_new (sbProg_http env) hr2) rfl ?_
    simp only [Heap.withObj, fr3.below p (by have := fr2.grows; omega), fr2.below p (by rw [s1]; exact hps), h1p]
    rw [← eH4]
    rw [s1]
    refine ARun.callRet rA rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b36, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    have hstA : HA.staticsOf? 12181 = some vs' := by simp only [Heap.staticsOf?, sA, st4.1]; exact hP.st
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b39]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hstA])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hstA, hx11, RetTy.proj, Heap.withObj, hAp, sH2]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b115]
    exact ARun.halt
  · have hbl := get?_lt hB.obj
    have hhbl := get?_lt hB.fdata
    have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
    have nmhb : m ≠ hb := by intro e; have := hB.fdata; rw [← e, hm] at this; cases this
    have back : ∀ x, x < h.size → x ≠ p → x ≠ m →
        (HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
          (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr)))).get? x = h1.get? x := fun x hx hxp hxm => by
      rw [get?_put_ne hxp, kA x (by rw [sH4]; omega) hxp hxm, eH4, get?_put_ne hxp, fr3.below x (by omega),
        fr2.below x (by rw [s1]; exact hx)]
    refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [back b hbl (Ne.symm npb) nbm, e1]
    · rw [back hb hhbl (Ne.symm nphb) (Ne.symm nmhb), e1]
  · have hsbm := sbMade_sb H2
    rw [sH2] at hsbm
    refine hsbm.frame ?_ ?_
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
  · simp only [Heap.put]; rw [sA, st4.1]
  · simp only [Heap.put]; rw [dA, st4.2.1]
  · simp only [Heap.put]; rw [mA, st4.2.2]
  · rw [size_put]; have := gA; omega
  · intro a ha hap hab ham
    rw [get?_put_ne hap, kA a (by rw [sH4]; omega) hap ham, k4 a ha hap hab]

end Specs.HttpLong
