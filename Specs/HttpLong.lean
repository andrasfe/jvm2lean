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

end Specs.HttpLong
