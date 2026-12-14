/-
  Specs/HttpTooLong.lean — a status line longer than the parser allows (issue #16).

  NOT trusted.  `readResumeStatusLine` adds a status line's characters to the builder and, past
  `max = MAX_HTTP_HEADER_SIZE - size - 32 - sb.length()` of them, calls
  `checkMaxHeaderSize(sb.length())`, which throws "Header size too big: s > max".
-/
import Specs.HttpSizeFmt

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpTooLong

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.JDKStartsWith Specs.JDKSubstring Specs.HttpLong Specs.HttpProto Specs.HttpBadStatus Specs.HttpBadName
  Specs.HttpNFE Specs.HttpNum Specs.HttpNumGen Specs.HttpSizeFmt

/-- **The loop** of `readResumeStatusLine` for `L` characters, none a CR or an LF (and no more than
    `max`): from `j` of them read to all `L`, the builder holding them. -/
theorem status_loopTo (env : Env) {h0 : Heap} {p sbA va b hb cap0 : Nat} {cs : List Nat} {pos lim off L : Nat}
    {data : Array I32} {pfs : Array Value} {M : I64}
    (hr : SBGrowReady h0) (hp : h0.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hne : p ≠ b ∧ p ≠ sbA ∧ p ≠ va ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hlt0 : p < h0.size ∧ b < h0.size ∧ hb < h0.size)
    (hline : ∀ i < L, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hroom : pos + L ≤ lim)
    (hbig : 4 * (cap0 + cs.length + L) + 2 ≤ softMax) (hM : (L : Int) ≤ M.toInt) :
    ∀ (k j : Nat) (c : I32) (H : Heap), j + k = L → ReadC h0 p sbA va b hb cap0 cs pos lim off data H j →
      ∃ H' c', ReadC h0 p sbA va b hb cap0 cs pos lim off data H' L ∧
        ∀ o, AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step (GenHttp.Prog env)) (.b17 (.addr p) (.addr b) M (BitVec.ofNat 32 L) c') H' o →
          AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step (GenHttp.Prog env)) (.b17 (.addr p) (.addr b) M (BitVec.ofNat 32 j) c) H o := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hne
  obtain ⟨lp, lb, lhb⟩ := hlt0
  have hbig' : 4 * (cap0 + cs.length + L) + 2 ≤ 2147483639 := hbig
  intro k
  induction k with
  | zero =>
    intro j c H hj hR
    simp only [Nat.add_zero] at hj
    subst hj
    exact ⟨H, c, hR, fun o ho => ho⟩
  | succ k ih =>
    intro j c H hj hR
    obtain ⟨fs, hB⟩ := hR.buf
    obtain ⟨v, cc, hsbv, hv, hcc⟩ := hR.sb
    have hjn : j < L := by omega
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
    obtain ⟨H', c', hR', himp⟩ := ih (j + 1) (BitVec.ofNat 32 ch) H2 (by omega) hR2
    refine ⟨H', c', hR', fun o hrun => ?_⟩
    have hrun := himp o hrun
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


theorem lcmp_over (L : Nat) (hL : L + 1 < 2 ^ 31) :
    lcmpVal (BitVec.signExtend 64 (BitVec.ofNat 32 (L + 1))) (BitVec.ofNat 64 L) = 1#32 := by
  have hmsb : (BitVec.ofNat 32 (L + 1)).msb = false := by simp [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  have e : BitVec.setWidth 64 (BitVec.ofNat 32 (L + 1)) = BitVec.ofNat 64 (L + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [e]
  have h1 : BitVec.slt (BitVec.ofNat 64 (L + 1)) (BitVec.ofNat 64 L) = false := by
    simp [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
  have h2 : decide (BitVec.ofNat 64 (L + 1) = BitVec.ofNat 64 L) = false := by
    simp only [decide_eq_false_iff_not]; intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; omega
  simp only [lcmpVal, h1, h2, Bool.cond_false]

theorem toInt64_small (L : Nat) (hL : L < 2 ^ 31) : (BitVec.ofNat 64 L).toInt = L := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega

/-- `BoxReady` carried over a step that keeps all but the parser, the buffer and the builder. -/
theorem boxReady_keep4 {h H : Heap} {p b sA vA : Nat} {pfs bfs sfs : Array Value} {V : Array I32}
    (hB : BoxReady h) (est : H.statics = h.statics) (edn : H.done = h.done)
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sA → a ≠ vA → H.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs))
    (hsA : h.get? sA = some (.obj 2314 sfs)) (hvA : h.get? vA = some (.iarr .byte V)) : BoxReady H := by
  obtain ⟨⟨s1, s2, s3, s4⟩, hN, hL, hI⟩ := hB
  have hs : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, est]
  have hst : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hs, edn]
  obtain ⟨vs, u, ufs, dg, D, x, us, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hN.st
  have ku : H.get? u = h.get? u := hobj u (get?_lt h3) (fun e => by rw [e, hp] at h3; cases h3)
    (fun e => by rw [e, hb] at h3; cases h3) (fun e => by rw [e, hsA] at h3; cases h3) (fun e => by rw [e, hvA] at h3; cases h3)
  have kd : H.get? dg = h.get? dg := hobj dg (get?_lt h5) (fun e => by rw [e, hp] at h5; cases h5)
    (fun e => by rw [e, hb] at h5; cases h5) (fun e => by rw [e, hsA] at h5; cases h5) (fun e => by rw [e, hvA] at h5; cases h5)
  exact ⟨⟨by simp only [hs]; exact s1, by rw [hst]; exact s2, by simp only [hs]; exact s3, by simp only [hs]; exact s4⟩,
    ⟨by rw [hst]; exact hN.dd, by rw [hst]; exact hN.un, vs, u, ufs, dg, D, x, us, by rw [hs]; exact h1, h2,
      by rw [ku]; exact h3, h4, by rw [kd]; exact h5, h6, h7, h8, h9, h10, by rw [hs]; exact h11, h12⟩,
    by rw [hst]; exact hL, by rw [hst]; exact hI⟩

/-- **`readResumeStatusLine(input)`** on a new parser's empty builder, the buffer holding more
    than `max = MAX_HTTP_HEADER_SIZE - size - 32` characters, none a CR or an LF: after `max + 1`
    of them it calls `checkMaxHeaderSize(max + 1)`, which throws "Header size too big: s > MAX". -/
theorem readResumeStatusLine_tooLong (env : Env) {h : Heap} {p sbA va b hb e0 ia loc f : Nat}
    {pos lim off L sv mv : Nat} {data : Array I32} {fs pfs ws : Array Value} {S : I64}
    (hr : SBGrowReady h) (hp : h.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hp5 : pfs[5]? = some (.long S))
    (hsp : h.staticsOf? 12176 = some ws) (hmax : ws[5]? = some (.int (BitVec.ofNat 32 mv)))
    (hne : p ≠ b ∧ p ≠ sbA ∧ p ≠ va ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hsb : SB h sbA va []) (hB : BufAt h b hb fs pos lim off data)
    (hline : ∀ i < L + 1, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10) (hroom : pos + L < lim)
    (hML : readMax (BitVec.ofNat 32 mv) S 0 = BitVec.ofNat 64 L) (hL : L + 1 < 10 ^ 8)
    (hsS : (S + BitVec.signExtend 64 (BitVec.ofNat 32 (L + 1))) + 32#64 = BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 10 ^ 9)
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hlF : LatinLitOK h sizeFmt) (hBx : BoxReady h) (hC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ decStr sv ++ utf16 " > " ++ decStr mv ∧
      (∀ x, x < h.size → x ≠ p → x ≠ b → x ≠ sbA → x ≠ va → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧
      Y.done = h.done := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hne
  obtain ⟨sbfs, sbo, -⟩ := hsb.obj
  obtain ⟨sbd, sbv, sbsz, -⟩ := hsb.arr
  have hsbC := hsb.toSBC
  have hR0 : ReadC h p sbA va b hb 16 [] pos lim off data h 0 :=
    ⟨⟨va, 16, by simpa [lineFrom] using hsbC, Or.inl rfl, by omega⟩, ⟨fs, by simpa using hB⟩, rfl, rfl,
      rfl, fun _ _ _ _ _ _ => rfl, Nat.le_refl _, rfl, rfl⟩
  obtain ⟨H', c', hR', himp⟩ := status_loopTo env (L := L) (M := readMax (BitVec.ofNat 32 mv) S 0) hr hp hp0
    ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ ⟨get?_lt hp, get?_lt hB.obj, get?_lt hB.fdata⟩ (fun i hi => hline i (by omega))
    (by omega) (by simp only [List.length_nil]; unfold softMax; omega) (by rw [hML, toInt64_small L (by omega)]; exact Int.le_refl _) L 0 0#32 h (by omega) hR0
  -- the last character, one past `max`
  obtain ⟨fsL, hBL⟩ := hR'.buf
  obtain ⟨v, cc, hsbv, hv, hcc⟩ := hR'.sb
  have hHp : H'.get? p = some (.obj 12176 pfs) := hR'.parser.trans hp
  obtain ⟨ch, hch⟩ : ∃ ch, ch = ubyte data (pos + off + L) := ⟨_, rfl⟩
  have hbyte : ubyte data (pos + L + off) = ch := by rw [show pos + L + off = pos + off + L by omega, hch]
  obtain ⟨hn13, hn10⟩ := hline L (by omega)
  rw [← hch] at hn13 hn10
  have nbv : b ≠ v := by rcases hv with e | e <;> have := hR'.grows <;> have := get?_lt hB.obj <;> omega
  have npv : p ≠ v := by rcases hv with e | e <;> have := hR'.grows <;> have := get?_lt hp <;> omega
  have nhv : hb ≠ v := by rcases hv with e | e <;> have := hR'.grows <;> have := get?_lt hB.fdata <;> omega
  have h1p : (advanced H' b fsL (pos + L)).get? p = some (.obj 12176 pfs) := by
    simp only [advanced]; rw [get?_put_ne n1]; exact hHp
  have hsb1 : SBC (advanced H' b fsL (pos + L)) sbA v ([] ++ lineFrom data (pos + off) L) cc :=
    Specs.HttpFormat.SBC.keep hsbv (by simp only [advanced]; rw [get?_put_ne (Ne.symm n5)])
      (by simp only [advanced]; rw [get?_put_ne (Ne.symm nbv)])
  have st1 : (advanced H' b fsL (pos + L)).statics = h.statics := by simp only [advanced, Heap.put]; exact hR'.statics
  have dn1 : (advanced H' b fsL (pos + L)).done = h.done := by simp only [advanced, Heap.put]; exact hR'.done
  have hr1 : SBGrowReady (advanced H' b fsL (pos + L)) := hr.of_statics st1 dn1
  have hlenL : ([] ++ lineFrom data (pos + off) L).length = L := by simp [lineFrom_length]
  obtain ⟨H2, va2, hap, hsb2, hv2, hgr2, hk2, hst2, hdn2, hmi2, hstr2⟩ :=
    sbc_append (sbGrowProg_http env) hr1 hsb1 ch (hch ▸ ubyte_lt _ _) (by have := hcc; simp only [List.length_nil, Nat.zero_add] at this; unfold softMax; omega)
  have s1 : (advanced H' b fsL (pos + L)).size = H'.size := by simp [advanced, size_put]
  have h2p : H2.get? p = some (.obj 12176 pfs) := by
    rw [hk2 p (by rw [s1]; have := hR'.grows; have := get?_lt hp; omega) n2 npv]; exact h1p
  have stH2 : H2.statics = h.statics := by rw [hst2]; exact st1
  have dnH2 : H2.done = h.done := by rw [hdn2]; exact dn1
  have kH2 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H2.get? a = h.get? a := fun a ha hap hab has hav => by
    have nav : a ≠ v := by rcases hv with e | e <;> omega
    rw [hk2 a (by rw [s1]; have := hR'.grows; omega) has nav]; simp only [advanced]; rw [get?_put_ne hab]
    exact hR'.others a ha hap hab has hav
  have strH2 : H2.strings = h.strings := by rw [hstr2]; simp only [advanced, Heap.put]; exact hR'.strs
  have hsH2 : ∀ c, H2.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stH2]
  have hstH2 : ∀ c, H2.started c = h.started c := fun c => by simp [Heap.started, hsH2, dnH2]
  have hlen2 : ([] ++ lineFrom data (pos + off) L ++ [ch]).length = L + 1 := by simp [lineFrom_length]
  -- `checkMaxHeaderSize(sb.length())`
  obtain ⟨Y, e, r, d', fs', hck, hYe, hY1, hsfY, hfu, hkY, hstY, hdnY⟩ := checkMax_throws env (sz := BitVec.ofNat 32 (L + 1))
    h2p hp5 (by rw [hsH2]; exact hsp) hmax hsS hm1 hms hs1 (hPR.of_statics stH2 dnH2)
    (parseReady_keep4 hR stH2 dnH2 kH2 hp hB.obj sbo sbv) (hr.of_statics stH2 dnH2) (hLR.of_statics stH2 dnH2)
    (by simp only [hsH2]; exact hff) (by rw [hstH2]; exact hits) (by rw [hstH2]; exact hfl) (by simp only [hsH2]; exact hpre)
    (latinLit_keep4 hlF (by rw [strH2]) kH2 hp hB.obj sbo sbv sbsz (by rw [sizeFmt_facts.2.1]; decide))
    (boxReady_keep4 hBx stH2 dnH2 kH2 hp hB.obj sbo sbv) (by simp only [hsH2]; exact hC)
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu, fun x hx h1 h2 h3 h4 => by
    rw [hkY x (by have := hR'.grows; rw [s1] at hgr2; omega), kH2 x hx h1 h2 h3 h4], by rw [hstY, stH2], by rw [hdnY, dnH2]⟩
  -- the run
  have hrun : AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step (GenHttp.Prog env))
      (.b17 (.addr p) (.addr b) (readMax (BitVec.ofNat 32 mv) S 0) (BitVec.ofNat 32 L) c') H' (.threw e Y) := by
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b17]
    refine ARun.callRet (hasRemaining_runs (bufProg_http env) hBL) rfl ?_
    simp only [show decide (pos + L < lim) = true by simp; omega, Bool.cond_true,
      show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b20]
    refine ARun.callRet (get_runs env hBL (by omega)) rfl ?_
    have e13 := ofNat_ne_of_lt (hch ▸ ubyte_lt data (pos + off + L)) (by decide : 13 < 256) hn13
    have e10 := ofNat_ne_of_lt (hch ▸ ubyte_lt data (pos + off + L)) (by decide : 10 < 256) hn10
    simp only [hbyte]
    simp only [show (13#32 : I32) = BitVec.ofNat 32 13 from rfl, e13, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b27, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, e10, Bool.not_false,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b31, Heap.withField, Heap.withObj, h1p, hp0, RetTy.proj]
    refine ARun.callRet hap rfl ?_
    simp only [ofNat_add, hML, lcmp_over L (by omega), show BitVec.sle (1#32 : I32) 0#32 = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b42, Heap.withField, Heap.withObj, h2p, hp0, RetTy.proj]
    refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsb2 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
    rw [hlen2]
    exact ARun.callThrew hck ARun.halt
  refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readResumeStatusLine».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hmax, RetTy.proj, Heap.withField, Heap.withObj, hp, hp5, hp0]
  refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsbC 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
  exact ARun.jump (himp _ hrun)

/-- An iteration of the loop in a state of ordinal 1 (`STATUS_LINE`) whose step throws. -/
theorem iter_1_threw (env : Env) {H H' : Heap} {p a b hb e : Nat} {pf fs bfs : Array Value} {pos lim off : Nat} {data : Array I32}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 1))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68788) [.ref (.addr p), .ref (.addr b)] H) (.threw e H')) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H (.threw e H') := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 1 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 1 : I32) = 1#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b16]
  exact ARun.callThrew hcall ARun.halt


/-- **`parse(input)` on a status line too long**, on a new parser (state `INITIAL`, an empty
    builder): the buffer holds more than `max = MAX_HTTP_HEADER_SIZE - size - 32` characters, none a
    CR or an LF. `parse` throws a new `ProtocolException` whose message is `Header size too big: `,
    `s`, ` > `, `MAX_HTTP_HEADER_SIZE` (`s = MAX + 1`; both numbers below 10^9). -/
theorem parse_tooLong (env : Env) {h : Heap} {p b hb sbA va e0 ia loc f : Nat}
    {pos lim off L sv mv : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64}
    (hlF : LatinLitOK h sizeFmt) (hBx : BoxReady h) (hC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32))
    (hr : SBGrowReady h) (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hP : Parser h p sbA pfs S (BitVec.ofNat 32 mv) vs) (hpsz : 7 ≤ pfs.size)
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hB : BufAt h b hb fs pos lim off data)
    (hline : ∀ i < L + 1, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10) (hroom : pos + L < lim)
    (hML : readMax (BitVec.ofNat 32 mv) S 0 = BitVec.ofNat 64 L) (hL : L + 1 < 10 ^ 8)
    (hsS : (S + BitVec.signExtend 64 (BitVec.ofNat 32 (L + 1))) + 32#64 = BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 10 ^ 9) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ decStr sv ++ utf16 " > " ++ decStr mv := by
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
  have hrI : SBGrowReady hI := hr.of_statics iS iD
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
  -- (2) STATUS_LINE: the line is too long
  have dn0 : H0.done = h.done := by rw [eH0]; exact iD
  have kh0 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H0.get? a = h.get? a := fun a ha hap _ _ _ => by
    rw [k0 a hap, iO a ha]
  have hstr0 : ∀ u, u ≠ utf16 "null input" → H0.strings.lookup u = h.strings.lookup u := fun u hu => by
    rw [eH0]; show hI.strings.lookup _ = _; rw [eI, intern_lookup' hu]
  obtain ⟨Y, e, r, d', fs', hrun1, hYe, hY1, hsfY, hfu, -, -, -⟩ := readResumeStatusLine_tooLong env (L := L)
    (hrI.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide)]; exact hP.size) (by rw [so0]; exact hsp) hmax
    ⟨npb, nps, npv, nphb, nbs, nbv, nhs, hhv⟩ hsb0 hB0 hline hroom hML hL hsS hm1 hms hs1
    (hPR.of_statics st0 dn0) (parseReady_keep4 hR st0 dn0 kh0 hP.obj hB.obj sbo sbv) (hLR.of_statics st0 dn0)
    (by simp only [so0]; exact hff) (by rw [started_of st0 dn0]; exact hits) (by rw [started_of st0 dn0]; exact hfl)
    (by simp only [so0]; exact hpre)
    (latinLit_keep4 hlF (hstr0 _ (by decide)) kh0 hP.obj hB.obj sbo sbv sbsz (by rw [sizeFmt_facts.2.1]; decide))
    (boxReady_keep4 hBx st0 dn0 kh0 hP.obj hB.obj sbo sbv) (by simp only [so0]; exact hC)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu⟩
  refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
  rw [← eI]
  refine ARun.callRet (requireNonNull2_runs env hI b _) rfl ?_
  refine ARun.jump ?_
  refine iter_0 env hpI (by rw [hp6]; exact v0) o0' k0' hBI (by omega) (by rw [soI]; exact hP.st) v1 ?_
  rw [← eH0]
  exact iter_1_threw env h0p (setIf_self (by omega)) o1' k1' hB0 (by omega) hrun1

end Specs.HttpTooLong
