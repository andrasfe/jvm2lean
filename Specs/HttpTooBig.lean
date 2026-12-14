/-
  Specs/HttpTooBig.lean — a header field that takes the head over the size limit (issue #16).

  NOT trusted.  `addHeaderFromString` adds the field's name, value and 32 to the head's size with
  `newSize`, which throws "Header size too big: s > max" when the sum is above the limit.
-/
import Specs.HttpTooLong

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpTooBig

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.JDKStartsWith Specs.JDKSubstring Specs.HttpLong Specs.HttpProto Specs.HttpBadStatus Specs.HttpBadName
  Specs.HttpNFE Specs.HttpNum Specs.HttpSizeFmt Specs.HttpTooLong
open GenHttp.jdk_internal_net_http_Http1HeaderParser

/-- **`addHeaderFromString(line)`** on a line `name: value` whose name is a token and whose value
    has only allowed characters, the head's size with the field (`size + name + value + 32`, a
    number `s` of three digits) above `MAX_HTTP_HEADER_SIZE` (`m`, three digits, at least 128):
    `newSize` throws "Header size too big: s > m", and so does `addHeaderFromString`. -/
theorem addHeaderFromString_tooBig (env : Env) {h : Heap} {p m s sva e0 f loc e0' ia loc' f' sv mv : Nat} {S : I64} {mc : I32}
    {pfs mfs : Array Value} {D : Array I32} {idx L E : Nat}
    (hR : FieldReady h e0 f loc (BitVec.ofNat 32 mv))
    (hp : h.get? p = some (.obj 12176 pfs)) (hp4 : pfs[4]? = some (.ref (.addr m))) (hp5 : pfs[5]? = some (.long S))
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null)) (hm4 : mfs[4]? = some (.int 0#32))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32)) (hmsz : 8 ≤ mfs.size)
    (hs : StrFields h s sva 0#32 D) (hbv : ByteVals D)
    (hcolon : ubyte D idx = 58) (hidx : 1 ≤ idx) (hidxn : idx + 1 < D.size)
    (hname : ∀ i < idx, ubyte D i ∈ tchars ∧ NoCap (ubyte D i))
    (hcut : Cut (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) (hL : 1 ≤ L)
    (hval : ∀ i, L ≤ i → i < E → vchar (ubyte D (idx + 1 + i)))
    (hsS : grown S idx (E - L) = BitVec.ofNat 64 sv) (hm1 : 128 ≤ mv) (hmsv : mv < sv) (hs1 : sv < 1000)
    (hrG : SBGrowReady h) (hPR : ProtoReady h) (hPa : ParseReady h e0' ia) (hLR : LocaleReady h loc')
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f')))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hlF : LatinLitOK h sizeFmt) (hBx : BoxReady h) (hIC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «addHeaderFromString».id) [.ref (.addr p), .ref (.addr s)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ dig3 sv ++ utf16 " > " ++ dig3 mv ∧
      (∀ x, x < h.size → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  have hps := get?_lt hp
  have hms := get?_lt hm
  have npm : p ≠ m := by intro e; rw [e, hm] at hp; cases hp
  have hn := hs.small
  obtain ⟨ws, hws, hw5, Dz, hw6, hDz⟩ := hR.parser
  -- (1) the colon
  have hidx' := colon_at hcolon (by omega) (fun i hi e => colon_not_tchar (e ▸ (hname i hi).1))
  have hio := indexOf_units (strProg_http env) hR.sb.str hs hbv 58#32 (by decide)
  rw [hidx'] at hio
  -- (2) the name
  obtain ⟨hA, hsubA, hfA, frA, hszA, hunA⟩ :=
    Specs.JDKSubstring.substring_runs (subProg_http env) hR.sb hs 0 idx (Or.inr (by omega)) (by omega) (by omega)
  have hsA : StrFields hA s sva 0#32 D := hs.keep (frA.below s (get?_lt (hs.obj.choose_spec.1)))
    (frA.below sva (get?_lt hs.arr))
  have hpA : hA.get? p = some (.obj 12176 pfs) := by rw [frA.below p hps]; exact hp
  have hmA : hA.get? m = some (.obj 3539 mfs) := by rw [frA.below m hms]; exact hm
  have hRA : FieldReady hA e0 f loc (BitVec.ofNat 32 mv) := hR.keep hp hm frA.statics frA.done (fun x hx _ _ => frA.below x hx)
  have hNs : (Specs.JDKSubstring.ranged D 0 idx).size = idx := by rw [ranged_size]; omega
  have hNu : ∀ i < idx, ubyte (Specs.JDKSubstring.ranged D 0 idx) i = ubyte D i := by
    intro i hi; rw [ubyte_ranged _ _ _ _ (by omega) (by omega)]; simp
  have hNt : ∀ c ∈ fieldUnits 0#32 (Specs.JDKSubstring.ranged D 0 idx), c ∈ tchars := by
    intro c hc; obtain ⟨i, hi, rfl⟩ := mem_units hc; rw [hNs] at hi; rw [hNu i hi]; exact (hname i hi).1
  have hEmpty := isEmpty_runs env hfA (by omega)
  have hValidN := isValidName_runs env hRA.sb.str hRA.tchar hfA (by omega) hNt
  -- (3) the value
  obtain ⟨hB, hsubB, hfB, frB, hszB, hunB⟩ := substring1_runs env hRA.sb hsA (idx + 1) (by omega) hidxn
  have hpB : hB.get? p = some (.obj 12176 pfs) := by rw [frB.below p (by rw [hszA]; omega)]; exact hpA
  have hmB : hB.get? m = some (.obj 3539 mfs) := by rw [frB.below m (by rw [hszA]; omega)]; exact hmA
  have hRB : FieldReady hB e0 f loc (BitVec.ofNat 32 mv) := hRA.keep hpA hmA frB.statics frB.done (fun x hx _ _ => frB.below x hx)
  have hfAB : StrFields hB h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hfA.keep (frB.below _ (by rw [hszA]; omega)) (frB.below _ (by rw [hszA]; omega))
  obtain ⟨hC, htrim, hfC, frC, hszC, hunC⟩ := trim_cut env hRB.sb hfB hcut (Or.inl (by omega))
  have hpC : hC.get? p = some (.obj 12176 pfs) := by rw [frC.below p (by rw [hszB, hszA]; omega)]; exact hpB
  have hmC : hC.get? m = some (.obj 3539 mfs) := by rw [frC.below m (by rw [hszB, hszA]; omega)]; exact hmB
  have hRC : FieldReady hC e0 f loc (BitVec.ofNat 32 mv) := hRB.keep hpB hmB frC.statics frC.done (fun x hx _ _ => frC.below x hx)
  have hfAC : StrFields hC h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hfAB.keep (frC.below _ (by rw [hszB, hszA]; omega)) (frC.below _ (by rw [hszB, hszA]; omega))
  have hunAC : Specs.JDKSubstring.Unhashed hC h.size := by
    obtain ⟨fs, o, r⟩ := hunA
    exact ⟨fs, by rw [frC.below _ (by rw [hszB, hszA]; omega), frB.below _ (by rw [hszA]; omega)]; exact o, r⟩
  have hVs : (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E).size = E - L := by
    rw [ranged_size]
  have hVu : ∀ i < E - L, ubyte (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) i =
      ubyte D (idx + 1 + (L + i)) := by
    intro i hi
    have hle := hcut.le; rw [ranged_size] at hle
    rw [ubyte_ranged _ _ _ _ hi (by rw [ranged_size]; omega), ubyte_ranged _ _ _ _ (by omega) (by omega)]
  have hVv : ∀ c ∈ fieldUnits 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E),
      vchar c := by
    intro c hc; obtain ⟨i, hi, rfl⟩ := mem_units hc; rw [hVs] at hi; rw [hVu i hi]
    exact hval (L + i) (by omega) (by omega)
  have hValidV := isValidValue_runs env hRC.sb.str hRC.vchar hfC hVv
  -- (4) the size; the parser keeps it
  have hszB' : hB.size = h.size + 4 := by rw [hszB, hszA]
  have hszC' : hC.size = h.size + 6 := by rw [hszC, hszB']
  -- (5) `newSize(size, name.length(), value.length())` throws
  have stC : hC.statics = h.statics := frC.statics.trans (frB.statics.trans frA.statics)
  have dnC : hC.done = h.done := frC.done.trans (frB.done.trans frA.done)
  have kC : ∀ x, x < h.size → hC.get? x = h.get? x := fun x hx => by
    rw [frC.below x (by rw [hszB']; omega), frB.below x (by rw [hszA]; omega), frA.below x hx]
  have gC : Grown h hC := ⟨stC, dnC, kC, by rw [hszC']; omega, by rw [frC.mirrors, frB.mirrors, frA.mirrors]⟩
  have strC : hC.strings = h.strings := by rw [frC.strings, frB.strings, frA.strings]
  have hsC : ∀ c, hC.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stC]
  have hstC : ∀ c, hC.started c = h.started c := fun c => by simp [Heap.started, hsC, dnC]
  obtain ⟨Y, e, r, d', fs', hthrow, hYe, hY1, hsfY, hfu, hkY, hstY, hdnY⟩ := newSize_throws env (nl := idx) (vl := E - L)
    (by rw [hsC]; exact hws) hw5 hsS hm1 hmsv hs1 (hPR.of_statics stC dnC) (hPa.keep stC dnC kC) (hrG.of_statics stC dnC)
    (hLR.of_statics stC dnC) (by simp only [hsC]; exact hff) (by rw [hstC]; exact hits) (by rw [hstC]; exact hfl)
    (by simp only [hsC]; exact hpre) (LatinLitOK.mono hlF gC (by rw [strC])) (hBx.keep stC dnC kC)
    (by simp only [hsC]; exact hIC)
  refine ⟨Y, e, r, d', fs', runs_special («addHeaderFromString».at_prog env) rfl ((«addHeaderFromString».correct _ _ _ h _).2 ?_),
    hYe, hY1, hsfY, hfu, fun x hx => by rw [hkY x (by rw [hszC']; omega), kC x hx], by rw [hstY, stC], by rw [hdnY, dnC]⟩
  simp only [AReaches, «addHeaderFromString».step, «addHeaderFromString».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hws])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hws, hw6, RetTy.proj, noassert hDz, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b10]
  refine ARun.callRet hio rfl ?_
  have hni : decide (indexResult (some idx) = (-1#32 : I32)) = false := by
    apply decide_eq_false; simp only [indexResult]; intro e
    have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; omega
  rw [hni]
  simp only [Bool.not_false, Bool.cond_true, indexResult]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b18]
  refine ARun.callRet (show Runs _ (.invoke _ [_, .int (BitVec.ofNat 32 0), _] h) _ from hsubA) rfl ?_
  refine ARun.callRet hEmpty rfl ?_
  simp only [decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b27]
  refine ARun.callRet hValidN rfl ?_
  simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b40, Specs.JDKBuffer.ofNat_add]
  refine ARun.callRet hsubB rfl ?_
  rw [hszA]
  refine ARun.callRet (show Runs _ (.invoke _ [.ref (.addr (h.size + 2))] hB) _ by rw [← hszA]; exact htrim) rfl ?_
  rw [hszB']
  refine ARun.callRet (show Calls _ _ _ [.ref (.addr (h.size + 4))] hC _ by rw [← hszB']; exact hValidV) rfl ?_
  simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  have hlenN := length_runs (strProg_http env) hRC.sb.str hfAC
  rw [show (fieldUnits 0#32 (Specs.JDKSubstring.ranged D 0 idx)).length = idx by
    rw [fieldUnits_length (Or.inl rfl)]; simpa using hNs] at hlenN
  have hfC' := hfC; rw [hszB'] at hfC'
  have hlenV := length_runs (strProg_http env) hRC.sb.str hfC'
  rw [show (fieldUnits 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)).length = E - L by
    rw [fieldUnits_length (Or.inl rfl)]; simpa using hVs] at hlenV
  have hwsC : hC.staticsOf? 12176 = some ws := by
    simp only [Heap.staticsOf?, frC.statics, frB.statics, frA.statics]; exact hws
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b64, Heap.withField, Heap.withObj, hpC, hp5, RetTy.proj]
  refine ARun.callRet hlenN rfl ?_
  refine ARun.callRet hlenV rfl ?_
  exact ARun.callThrew hthrow ARun.halt

/-- **The loop** of `readResumeHeader` for `L` characters, none a CR or an LF (and no more than
    `max`): from `j` of them read to all `L`. -/
theorem header_loopTo (env : Env) {h0 : Heap} {p sbA va b hb cap0 : Nat} {cs : List Nat} {pos lim off L : Nat}
    {data : Array I32} {pfs : Array Value} {M : I64}
    (hr : SBGrowReady h0) (hp : h0.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hne : p ≠ b ∧ p ≠ sbA ∧ p ≠ va ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hlt0 : p < h0.size ∧ b < h0.size ∧ hb < h0.size)
    (hline : ∀ i < L, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hroom : pos + L ≤ lim)
    (hbig : 4 * (cap0 + cs.length + L) + 2 ≤ softMax) (hM : (L : Int) ≤ M.toInt) :
    ∀ (k j : Nat) (l5 : Value) (H : Heap), j + k = L → ReadHC h0 p sbA va b hb cap0 cs pos lim off data H j →
      ∃ H' l5', ReadHC h0 p sbA va b hb cap0 cs pos lim off data H' L ∧
        ∀ o, AReaches (GenHttp.Prog env) («readResumeHeader».step (GenHttp.Prog env)) (.b34 (.addr p) (.addr b) M (BitVec.ofNat 32 L) l5') H' o →
          AReaches (GenHttp.Prog env) («readResumeHeader».step (GenHttp.Prog env)) (.b34 (.addr p) (.addr b) M (BitVec.ofNat 32 j) l5) H o := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hne
  obtain ⟨lp, lb, lhb⟩ := hlt0
  have hbig' : 4 * (cap0 + cs.length + L) + 2 ≤ 2147483639 := hbig
  intro k
  induction k with
  | zero =>
    intro j l5 H hj hR
    simp only [Nat.add_zero] at hj
    subst hj
    exact ⟨H, l5, hR, fun o ho => ho⟩
  | succ k ih =>
    intro j l5 H hj hR
    obtain ⟨fs, hB⟩ := hR.buf
    obtain ⟨v, cc, hsbv, hv, hcc⟩ := hR.sb
    have nbv : b ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have npv : p ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have nhv : hb ≠ v := by rcases hv with e | e <;> have := hR.grows <;> omega
    have hjn : j < L := by omega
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
    obtain ⟨H', l5', hR', himp⟩ := ih (j + 1) (.int (BitVec.ofNat 32 (hdr ch))) H2 (by omega) hR2
    refine ⟨H', l5', hR', fun o hrun0 => ?_⟩
    have hrun := himp o hrun0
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


/-- **`readResumeHeader(input)`** on a builder of a new header line (its characters `cs`), the
    buffer holding more than `max = MAX_HTTP_HEADER_SIZE - size - 32 - cs.length` characters, none a
    CR or an LF (the one past `max` not a tab): after `max + 1` of them it calls
    `checkMaxHeaderSize(sb.length())`, which throws "Header size too big: s > MAX". -/
theorem readResumeHeader_tooLong (env : Env) {h : Heap} {p sbA va b hb e0 ia loc f : Nat} {cs : List Nat}
    {pos lim off L sv mv : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64}
    (hr : SBGrowReady h) (hP : Parser h p sbA pfs S (BitVec.ofNat 32 mv) vs)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hsb : SB h sbA va cs) (hB : BufAt h b hb fs pos lim off data)
    (hline : ∀ i < L + 1, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (h9 : ubyte data (pos + off + L) ≠ 9) (hroom : pos + L < lim)
    (hML : readMax (BitVec.ofNat 32 mv) S cs.length = BitVec.ofNat 64 L) (hL : cs.length + L + 1 < 1000)
    (hsS : (S + BitVec.signExtend 64 (BitVec.ofNat 32 (cs.length + L + 1))) + 32#64 = BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 1000)
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hlF : LatinLitOK h sizeFmt) (hBx : BoxReady h) (hC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ dig3 sv ++ utf16 " > " ++ dig3 mv ∧
      (∀ x, x < h.size → x ≠ p → x ≠ b → x ≠ sbA → x ≠ va → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧
      Y.done = h.done := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  have hp := hP.obj
  have hp0 := hP.sb
  have hp5 := hP.size
  obtain ⟨sbfs, sbo, -⟩ := hsb.obj
  obtain ⟨sbd, sbv, sbsz, -⟩ := hsb.arr
  have nps : p ≠ sbA := by intro e; rw [← e, hp] at sbo; cases sbo
  have npv : p ≠ va := by intro e; rw [← e, hp] at sbv; cases sbv
  have hsbC := hsb.toSBC
  have hlen16 : cs.length ≤ 16 := by have := hsbC.fits; omega
  have hR0 : ReadHC h p sbA va b hb 16 cs pos lim off data h 0 :=
    ⟨⟨va, 16, by simpa [headerFrom, lineFrom] using hsbC, Or.inl rfl, by omega⟩, ⟨fs, by simpa using hB⟩, rfl, rfl,
      rfl, fun _ _ _ _ _ _ => rfl, Nat.le_refl _, rfl, rfl⟩
  obtain ⟨H', l5', hR', himp⟩ := header_loopTo env (L := L) (M := readMax (BitVec.ofNat 32 mv) S cs.length) hr hp hp0
    ⟨n1, nps, npv, n2, n3, n4, n5, n6⟩ ⟨get?_lt hp, get?_lt hB.obj, get?_lt hB.fdata⟩ (fun i hi => hline i (by omega))
    (by omega) (by unfold softMax; omega) (by rw [hML, toInt64_small L (by omega)]; exact Int.le_refl _) L 0 .top h
    (by omega) hR0
  -- the last character, one past `max`
  obtain ⟨fsL, hBL⟩ := hR'.buf
  obtain ⟨v, cc, hsbv, hv, hcc⟩ := hR'.sb
  have hHp : H'.get? p = some (.obj 12176 pfs) := hR'.parser.trans hp
  obtain ⟨ch, hch⟩ : ∃ ch, ch = ubyte data (pos + off + L) := ⟨_, rfl⟩
  have hbyte : ubyte data (pos + L + off) = ch := by rw [show pos + L + off = pos + off + L by omega, hch]
  have hchl : ch < 256 := hch ▸ ubyte_lt _ _
  obtain ⟨hn13, hn10⟩ := hline L (by omega)
  rw [← hch] at hn13 hn10 h9
  have nbv : b ≠ v := by rcases hv with e | e <;> have := hR'.grows <;> have := get?_lt hB.obj <;> omega
  have npv' : p ≠ v := by rcases hv with e | e <;> have := hR'.grows <;> have := get?_lt hp <;> omega
  have h1p : (advanced H' b fsL (pos + L)).get? p = some (.obj 12176 pfs) := by
    simp only [advanced]; rw [get?_put_ne n1]; exact hHp
  have hsb1 : SBC (advanced H' b fsL (pos + L)) sbA v (cs ++ headerFrom data (pos + off) L) cc :=
    Specs.HttpFormat.SBC.keep hsbv (by simp only [advanced]; rw [get?_put_ne (Ne.symm n3)])
      (by simp only [advanced]; rw [get?_put_ne (Ne.symm nbv)])
  have st1 : (advanced H' b fsL (pos + L)).statics = h.statics := by simp only [advanced, Heap.put]; exact hR'.statics
  have dn1 : (advanced H' b fsL (pos + L)).done = h.done := by simp only [advanced, Heap.put]; exact hR'.done
  have hr1 : SBGrowReady (advanced H' b fsL (pos + L)) := hr.of_statics st1 dn1
  have hh : hdr ch = ch := by simp [hdr, h9]
  obtain ⟨H2, va2, hap, hsb2, hv2, hgr2, hk2, hst2, hdn2, hmi2, hstr2⟩ :=
    sbc_append (sbGrowProg_http env) hr1 hsb1 ch hchl (by have := hcc; unfold softMax; omega)
  have s1 : (advanced H' b fsL (pos + L)).size = H'.size := by simp [advanced, size_put]
  have h2p : H2.get? p = some (.obj 12176 pfs) := by
    rw [hk2 p (by rw [s1]; have := hR'.grows; have := get?_lt hp; omega) nps npv']; exact h1p
  have stH2 : H2.statics = h.statics := by rw [hst2]; exact st1
  have dnH2 : H2.done = h.done := by rw [hdn2]; exact dn1
  have kH2 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H2.get? a = h.get? a := fun a ha hap hab has hav => by
    have nav : a ≠ v := by rcases hv with e | e <;> omega
    rw [hk2 a (by rw [s1]; have := hR'.grows; omega) has nav]; simp only [advanced]; rw [get?_put_ne hab]
    exact hR'.others a ha hap hab has hav
  have strH2 : H2.strings = h.strings := by rw [hstr2]; simp only [advanced, Heap.put]; exact hR'.strs
  have hsH2 : ∀ c, H2.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stH2]
  have hstH2 : ∀ c, H2.started c = h.started c := fun c => by simp [Heap.started, hsH2, dnH2]
  have hlen2 : (cs ++ headerFrom data (pos + off) L ++ [ch]).length = cs.length + L + 1 := by simp [headerFrom_length]; omega
  -- `checkMaxHeaderSize(sb.length())`
  obtain ⟨Y, e, r, d', fs', hck, hYe, hY1, hsfY, hfu, hkY, hstY, hdnY⟩ :=
    checkMax_throws env (sz := BitVec.ofNat 32 (cs.length + L + 1))
    h2p hp5 (by rw [hsH2]; exact hsp) hmax hsS hm1 hms hs1 (hPR.of_statics stH2 dnH2)
    (parseReady_keep4 hR stH2 dnH2 kH2 hp hB.obj sbo sbv) (hr.of_statics stH2 dnH2) (hLR.of_statics stH2 dnH2)
    (by simp only [hsH2]; exact hff) (by rw [hstH2]; exact hits) (by rw [hstH2]; exact hfl) (by simp only [hsH2]; exact hpre)
    (latinLit_keep4 hlF (by rw [strH2]) kH2 hp hB.obj sbo sbv sbsz (by rw [sizeFmt_facts.2.1]; decide))
    (boxReady_keep4 hBx stH2 dnH2 kH2 hp hB.obj sbo sbv) (by simp only [hsH2]; exact hC)
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu, fun x hx h1 h2 h3 h4 => by
    rw [hkY x (by have := hR'.grows; rw [s1] at hgr2; omega), kH2 x hx h1 h2 h3 h4], by rw [hstY, stH2], by rw [hdnY, dnH2]⟩
  -- the run
  have hrun : AReaches (GenHttp.Prog env) («readResumeHeader».step (GenHttp.Prog env))
      (.b34 (.addr p) (.addr b) (readMax (BitVec.ofNat 32 mv) S cs.length) (BitVec.ofNat 32 L) l5') H' (.threw e Y) := by
    simp only [AReaches, «readResumeHeader».step, «readResumeHeader».step_b34]
    refine ARun.callRet (hasRemaining_runs (bufProg_http env) hBL) rfl ?_
    simp only [show decide (pos + L < lim) = true by simp; omega, Bool.cond_true,
      show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b37]
    refine ARun.callRet (get_runs env hBL (by omega)) rfl ?_
    have e13 := ofNat_ne_of_lt hchl (by decide : 13 < 256) hn13
    have e10 := ofNat_ne_of_lt hchl (by decide : 10 < 256) hn10
    have e9 := ofNat_ne_of_lt hchl (by decide : 9 < 256) h9
    simp only [hbyte]
    simp only [show (13#32 : I32) = BitVec.ofNat 32 13 from rfl, e13, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b48, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, e10, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b55, show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, e9, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b60, Heap.withField, Heap.withObj, h1p, hp0, RetTy.proj]
    refine ARun.callRet hap rfl ?_
    simp only [ofNat_add, hML, lcmp_over L (by omega), show BitVec.sle (1#32 : I32) 0#32 = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«readResumeHeader».step, «readResumeHeader».step_b71, Heap.withField, Heap.withObj, h2p, hp0, RetTy.proj]
    refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsb2 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
    rw [hlen2]
    exact ARun.callThrew hck ARun.halt
  refine runs_special («readResumeHeader».at_prog env) rfl ((«readResumeHeader».correct _ _ _ h _).2 ?_)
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
  simp only [Heap.withStatic, Heap.withStatics, hsp, hmax, RetTy.proj, Heap.withField, Heap.withObj, hp, hp5, hp0]
  refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsbC 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
  exact ARun.jump (himp _ hrun)

end Specs.HttpTooBig
