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
  Specs.HttpFormat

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

end Specs.HttpLong
