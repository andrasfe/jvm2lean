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
  Specs.HttpNFE Specs.HttpNum Specs.HttpNumGen Specs.HttpSizeFmt Specs.HttpTooLong
open GenHttp.jdk_internal_net_http_Http1HeaderParser

/-- **`addHeaderFromString(line)`** on a line `name: value` whose name is a token and whose value
    has only allowed characters, the head's size with the field (`size + name + value + 32`, a
    number `s` below 10^9) above `MAX_HTTP_HEADER_SIZE` (`m`, at least 128):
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
    (hsS : grown S idx (E - L) = BitVec.ofNat 64 sv) (hm1 : 128 ≤ mv) (hmsv : mv < sv) (hs1 : sv < 10 ^ 9)
    (hrG : SBGrowReady h) (hPR : ProtoReady h) (hPa : ParseReady h e0' ia) (hLR : LocaleReady h loc')
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f')))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hlF : LatinLitOK h sizeFmt) (hBx : BoxReady h) (hIC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «addHeaderFromString».id) [.ref (.addr p), .ref (.addr s)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ decStr sv ++ utf16 " > " ++ decStr mv ∧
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
    (hML : readMax (BitVec.ofNat 32 mv) S cs.length = BitVec.ofNat 64 L) (hL : cs.length + L + 1 < 10 ^ 8)
    (hsS : (S + BitVec.signExtend 64 (BitVec.ofNat 32 (cs.length + L + 1))) + 32#64 = BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 10 ^ 9)
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hlF : LatinLitOK h sizeFmt) (hBx : BoxReady h) (hC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ decStr sv ++ utf16 " > " ++ decStr mv ∧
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

/-- An iteration of the loop in state `HEADER` whose step throws. -/
theorem iter_7_threw (env : Env) {H H' : Heap} {p a b hb e : Nat} {pf fs bfs : Array Value} {pos lim off : Nat} {data : Array I32}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 7))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68787) [.ref (.addr p), .ref (.addr b)] H) (.threw e H')) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H (.threw e H') := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 7 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 4#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 5#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 6#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 7#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b32]
  exact ARun.callThrew hcall ARun.halt

/-- **`parse(input)` on a header line too long**, on a new parser: the buffer holds a good status
    line, CR LF, and a field's line of more than `max = MAX_HTTP_HEADER_SIZE - size - 32` characters
    (none a CR or an LF). `parse` throws a new `ProtocolException` whose message is
    `Header size too big: `, `s`, ` > `, `MAX_HTTP_HEADER_SIZE` (both numbers below 10^9). -/
theorem parse_headerTooLong (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu e0' ia locF fF : Nat}
    {pos lim off n0 L sv mv : Nat} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64} {mc : I32}
    {xE : Ref}
    (hrD : DigitReady h) (hl : LitOK h) (hR : FieldReady h e0 f loc (BitVec.ofNat 32 mv))
    (hP : Parser h p sbA pfs S (BitVec.ofNat 32 mv) vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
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
    (hM0 : (n0 : Int) ≤ (readMax (BitVec.ofNat 32 mv) S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10)
    -- the field's line: its first character, then more than max characters, none a CR or an LF
    (hc0 : ubyte data (pos + n0 + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 2 + off) ≠ 10)
    (hline : ∀ i < L + 1, ubyte data (pos + n0 + 3 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + 3 + off + i) ≠ 10)
    (h9 : ubyte data (pos + n0 + 3 + off + L) ≠ 9) (hroom : pos + n0 + 3 + L < lim)
    (hok : MaxOK (BitVec.ofNat 32 mv) ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hML : readMax (BitVec.ofNat 32 mv) ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1 = BitVec.ofNat 64 L) (hLb : L + 2 < 10 ^ 8)
    (hsS : (((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) + BitVec.signExtend 64 (BitVec.ofNat 32 (1 + L + 1))) + 32#64 =
      BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 10 ^ 9)
    (hrG : SBGrowReady h) (hlF : LatinLitOK h sizeFmt) (hPR : ProtoReady h) (hPa : ParseReady h e0' ia)
    (hLR : LocaleReady h locF) (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr fF)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hBx : BoxReady h) (hIC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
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
  have hRI : FieldReady hI e0 f loc (BitVec.ofNat 32 mv) := hR.keep hP.obj hm iS iD (fun x hx _ _ => iO x hx)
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
  have hR1 : FieldReady H1 e0 f loc (BitVec.ofNat 32 mv) := hR.keep4 hP.obj hB.obj sbo sbv stH1 dnH1 kh1
  have hrD1 : DigitReady H1 := digitReady_keep4 hrD stH1 dnH1 kh1 hP.obj hB.obj sbo sbv sbsz
  have hl1 : LitOK H1 := by
    refine litOK_keep4 (h := hI) (by rw [eI]; exact litOK_intern hl) (by rw [str1, eH0]; rfl) (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  -- (3) STATUS_LINE_FOUND_CR: the status line's LF
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨H2, r2, ⟨pfs2, S1, va1, d1, h2p, f2_1, hsf2, hu2, f2_2, f2_6, sz2, f2_4, f2_5, ⟨nsb, nva, f2_0, hsb2, gn1, gn2⟩⟩,
    ⟨fs2, B2⟩, k2, lk2⟩ := readStatusLineFeed_runs env hR1.sb hrD1 hR1.arrays hl1 h1p (by simp; omega)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.size) (setIf_self (by simp; omega))
      (by rw [soH1]; exact hP.st) v3 (by simpa using n12) v4 sb1 (by rw [hlenS]; exact hn0) hpre hdig h100 B1 (by omega)
      (by rw [show pos + n0 + 1 + off = pos + n0 + 1 + off from rfl]; exact hlf)
  rw [hlenS] at f2_5
  have soH2 : ∀ c, H2.staticsOf? c = h.staticsOf? c := fun c => by
    simp only [Heap.staticsOf?, k2.statics, stH1]
  have hP2 : Parser H2 p nsb pfs2 ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 mv) vs :=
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
  obtain ⟨H3, r3, af3, sb3, ⟨fs3, B3⟩, st3, dn3, o3, mi3, str3⟩ := maybeStartHeaders_char env (k2.sbReady hR1.sb) hP2 v7 hsb2 B2
    (by omega) (by rw [show pos + n0 + 1 + 1 + off = pos + n0 + 2 + off by omega]; exact hc0) (by simp)
    (by simpa using hok) ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
  have hP3 := hP2.after af3 st3
  have hS3 : StatesOK H3 vs := hS2.keep (fun a fs ha => by
    rw [o3 a (ne_obj ha h2p (by decide)) (ne_obj ha B2.obj (by decide)) (by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- what is unchanged at H3, from h
  have ex : ∀ a, a < h.size → ∃ o, h.get? a = some o := fun a ha => by
    unfold Heap.size at ha; exact ⟨h.objs[a]'ha, by unfold Heap.get?; exact Array.getElem?_eq_getElem ha⟩
  have kh3 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H3.get? a = h.get? a := fun a ha hap hab has hav => by
    obtain ⟨o, ho⟩ := ex a ha
    have h1a : H1.get? a = some o := (kh1 a ha hap hab has hav).trans ho
    have := get?_lt h1a
    rw [o3 a hap hab (by omega) (by omega), k2.objs a this hap hab, kh1 a ha hap hab has hav]
  have st3' : H3.statics = h.statics := by rw [st3, k2.statics, stH1]
  have dn3' : H3.done = h.done := by rw [dn3, k2.done, dnH1]
  have hs3 : ∀ c, H3.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st3']
  have hst3 : ∀ c, H3.started c = h.started c := fun c => by simp [Heap.started, hs3, dn3']
  have hstr3 : H3.strings.lookup (utf16 sizeFmt) = h.strings.lookup (utf16 sizeFmt) := by
    rw [str3, lk2 _ (by decide), str1, eH0]
    show hI.strings.lookup _ = _
    rw [eI, intern_lookup' (by decide)]
  -- (5) HEADER: the line is too long
  simp only [List.nil_append] at sb3
  obtain ⟨Y, e, r, d', fs', r4, hYe, hY1, hsfY, hfu, -, -, -⟩ := readResumeHeader_tooLong env (L := L)
    (hrG.of_statics st3' dn3') hP3 ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩ sb3 B3
    (by intro i hi; rw [show pos + n0 + 1 + 1 + 1 + off + i = pos + n0 + 3 + off + i by omega]; exact hline i hi)
    (by rw [show pos + n0 + 1 + 1 + 1 + off + L = pos + n0 + 3 + off + L by omega]; exact h9) (by omega)
    (by simpa using hML) (by simp; omega) (by simpa using hsS) hm1 hms hs1
    (hPR.of_statics st3' dn3') (parseReady_keep4 hPa st3' dn3' kh3 hP.obj hB.obj sbo sbv) (hLR.of_statics st3' dn3')
    (by simp only [hs3]; exact hff) (by rw [hst3]; exact hits) (by rw [hst3]; exact hfl) (by simp only [hs3]; exact hpre5)
    (latinLit_keep4 hlF hstr3 kh3 hP.obj hB.obj sbo sbv sbsz (by rw [sizeFmt_facts.2.1]; decide))
    (boxReady_keep4 hBx st3' dn3' kh3 hP.obj hB.obj sbo sbv) (by simp only [hs3]; exact hIC)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q7, o7', k7'⟩ := hS3.at (by omega) v7
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu⟩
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
  exact iter_7_threw env af3 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o7' k7' B3 (by omega) r4

/-- **`maybeStartHeaders(input)`, another character `c`**, the head with it over the limit
    (`size + cs.length + 1 + 32`, a number `s` below 10^9, above `MAX_HTTP_HEADER_SIZE`, `m`):
    `c` goes into the builder and `checkMaxHeaderSize(sb.length())` throws. -/
theorem maybeStartHeaders_tooBig (env : Env) {h : Heap} {p sbA va b hb e0 ia loc f sv mv : Nat} {cs : List Nat}
    {pfs vs fs : Array Value} {S : I64} {pos lim off : Nat} {data : Array I32}
    (hr : SBGrowReady h) (hP : Parser h p sbA pfs S (BitVec.ofNat 32 mv) vs) (hsb : SB h sbA va cs)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc : ubyte data (pos + off) ≠ 13 ∧ ubyte data (pos + off) ≠ 10) (hroom : cs.length + 1 < 16)
    (hsS : (S + BitVec.signExtend 64 (BitVec.ofNat 32 (cs.length + 1))) + 32#64 = BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 10 ^ 9)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hlF : LatinLitOK h sizeFmt) (hBx : BoxReady h) (hC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «maybeStartHeaders».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ decStr sv ++ utf16 " > " ++ decStr mv ∧
      (∀ x, x < h.size → x ≠ p → x ≠ b → x ≠ sbA → x ≠ va → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧
      Y.done = h.done := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  obtain ⟨sbfs, sbo, -⟩ := hsb.obj
  obtain ⟨sbd, sbv, sbsz, -⟩ := hsb.arr
  have nps : p ≠ sbA := by intro e; rw [← e, hP.obj] at sbo; cases sbo
  have npv : p ≠ va := by intro e; rw [← e, hP.obj] at sbv; cases sbv
  obtain ⟨hn13, hn10⟩ := hc
  have h1p : (advanced h b fs pos).get? p = some (.obj 12176 pfs) := by rw [get?_put_ne n1]; exact hP.obj
  have hsb1 : SB (advanced h b fs pos) sbA va cs := hsb.frame (by rw [get?_put_ne (Ne.symm n3)]) (by rw [get?_put_ne (Ne.symm n4)])
  have hr1 : SBReady (advanced h b fs pos) := hr.toSBReady.of_statics rfl rfl
  obtain ⟨H2, hap, hsb2, hfr2, -, honly⟩ := sb_append (sbProg_http env) hr1 hsb1 _ (ubyte_lt _ _) hroom
  have h2p : H2.get? p = some (.obj 12176 pfs) := (honly p nps npv).trans h1p
  have stH2 : H2.statics = h.statics := by rw [hfr2.statics]; rfl
  have dnH2 : H2.done = h.done := by rw [hfr2.done]; rfl
  have kH2 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H2.get? a = h.get? a := fun a _ _ hab has hav => by
    rw [honly a has hav, get?_put_ne hab]
  have strH2 : H2.strings = h.strings := by rw [hfr2.strings]; rfl
  have hsH2 : ∀ c, H2.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stH2]
  have hstH2 : ∀ c, H2.started c = h.started c := fun c => by simp [Heap.started, hsH2, dnH2]
  have hlen : (cs ++ [ubyte data (pos + off)]).length = cs.length + 1 := by simp
  obtain ⟨Y, e, r, d', fs', hck, hYe, hY1, hsfY, hfu, hkY, hstY, hdnY⟩ :=
    checkMax_throws env (sz := BitVec.ofNat 32 (cs.length + 1))
    h2p hP.size (by rw [hsH2]; exact hsp) hmax hsS hm1 hms hs1 (hPR.of_statics stH2 dnH2)
    (parseReady_keep4 hR stH2 dnH2 kH2 hP.obj hB.obj sbo sbv) (hr.of_statics stH2 dnH2) (hLR.of_statics stH2 dnH2)
    (by simp only [hsH2]; exact hff) (by rw [hstH2]; exact hits) (by rw [hstH2]; exact hfl) (by simp only [hsH2]; exact hpre)
    (latinLit_keep4 hlF (by rw [strH2]) kH2 hP.obj hB.obj sbo sbv sbsz (by rw [sizeFmt_facts.2.1]; decide))
    (boxReady_keep4 hBx stH2 dnH2 kH2 hP.obj hB.obj sbo sbv) (by simp only [hsH2]; exact hC)
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu, fun x hx h1 h2 h3 h4 => by
    rw [hkY x (by have := hfr2.grows; simp only [advanced, size_put] at this; omega), kH2 x hx h1 h2 h3 h4],
    by rw [hstY, stH2], by rw [hdnY, dnH2]⟩
  refine runs_special («maybeStartHeaders».at_prog env) rfl ((«maybeStartHeaders».correct _ _ _ h _).2 ?_)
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
  rw [hlen]
  exact ARun.callThrew hck ARun.halt

/-- An iteration of the loop in state `STATUS_LINE_END` whose step throws. -/
theorem iter_4_threw (env : Env) {H H' : Heap} {p a b hb e : Nat} {pf fs bfs : Array Value} {pos lim off : Nat} {data : Array I32}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 4))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68783) [.ref (.addr p), .ref (.addr b)] H) (.threw e H')) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H (.threw e H') := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 4 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 4 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 4 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 4 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 4 : I32) = 4#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b24]
  exact ARun.callThrew hcall ARun.halt

/-- **`parse(input)` on a status line near the limit**, on a new parser: the buffer holds a good
    status line of `n0` characters (within the status line's own limit) and CR LF, and a field's
    first character; the head with it is over the limit (`n0 + 65 > MAX_HTTP_HEADER_SIZE`).
    `maybeStartHeaders` throws "Header size too big: s > MAX", and so does `parse`. -/
theorem parse_statusNearLimit (env : Env) {h : Heap} {p b hb sbA va e0' ia locF fF sv mv : Nat}
    {pos lim off n0 : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64}
    (hrD : DigitReady h) (hl : LitOK h) (hrG : SBGrowReady h)
    (hP : Parser h p sbA pfs S (BitVec.ofNat 32 mv) vs) (hpsz : 7 ≤ pfs.size)
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hB : BufAt h b hb fs pos lim off data)
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hbig : 4 * (16 + n0) + 2 ≤ softMax)
    (hpre : (lineFrom data (pos + off) n0).take 7 = lit)
    (hdig : ∀ c ∈ ((lineFrom data (pos + off) n0).drop 9).take 3, 48 ≤ c ∧ c < 58)
    (h100 : 100 ≤ decVal (((lineFrom data (pos + off) n0).drop 9).take 3))
    (hM0 : (n0 : Int) ≤ (readMax (BitVec.ofNat 32 mv) S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10)
    (hc0 : ubyte data (pos + n0 + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 2 + off) ≠ 10) (hroom : pos + n0 + 2 < lim)
    (hsS : (((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) + BitVec.signExtend 64 (BitVec.ofNat 32 1)) + 32#64 =
      BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 10 ^ 9)
    (hlF : LatinLitOK h sizeFmt) (hPR : ProtoReady h) (hPa : ParseReady h e0' ia)
    (hLR : LocaleReady h locF) (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr fF)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hBx : BoxReady h) (hIC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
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
  obtain ⟨H2, r2, ⟨pfs2, S1, va1, d1, h2p, f2_1, hsf2, hu2, f2_2, f2_6, sz2, f2_4, f2_5, ⟨nsb, nva, f2_0, hsb2, gn1, gn2, gva⟩⟩,
    ⟨fs2, B2⟩, k2, lk2⟩ := readStatusLineFeedC env (hrG.of_statics stH1 dnH1).toSBReady hrD1
      (by rw [started_of stH1 dnH1]; exact hrG.support) hl1 h1p (by simp; omega)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.size) (setIf_self (by simp; omega))
      (by rw [soH1]; exact hP.st) v3 (by simpa using n12) v4 sb1 (by rw [hlenS]; exact hn0) hpre hdig h100 B1 (by omega)
      (by rw [show pos + n0 + 1 + off = pos + n0 + 1 + off from rfl]; exact hlf)
  rw [hlenS] at f2_5
  have soH2 : ∀ c, H2.staticsOf? c = h.staticsOf? c := fun c => by
    simp only [Heap.staticsOf?, k2.statics, stH1]
  have hP2 : Parser H2 p nsb pfs2 ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 mv) vs :=
    ⟨h2p, f2_0, f2_5, ⟨ws, by rw [soH2]; exact hsp, hmax, D0, hD, hD0⟩, by rw [soH2]; exact hP.st⟩
  have hb1 : b < H1.size := get?_lt B1.obj
  have hhb1 : hb < H1.size := get?_lt B1.fdata
  have nbn : b ≠ nsb := by omega
  have nbv' : b ≠ nva := by omega
  have nhn : hb ≠ nsb := by omega
  have nhv' : hb ≠ nva := by omega
  have hS2 : StatesOK H2 vs := hS1.keep (fun a fs ha => by
    rw [k2.objs a (get?_lt ha) (ne_obj ha h1p (by decide)) (ne_obj ha B1.obj (by decide))]; exact ha)
  -- what is unchanged at H2, from h
  have kh2 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H2.get? a = h.get? a := fun a ha hap hab has hav => by
    have := gr1; rw [k2.objs a (by rw [show H0.size = hI.size by rw [eH0, size_put]] at this; omega) hap hab,
      kh1 a ha hap hab has hav]
  have st2' : H2.statics = h.statics := by rw [k2.statics, stH1]
  have dn2' : H2.done = h.done := by rw [k2.done, dnH1]
  have hstr2 : H2.strings.lookup (utf16 sizeFmt) = h.strings.lookup (utf16 sizeFmt) := by
    rw [lk2 _ (by decide), str1, eH0]
    show hI.strings.lookup _ = _
    rw [eI, intern_lookup' (by decide)]
  -- (4) STATUS_LINE_END: the field's first character; the head is over the limit
  obtain ⟨Y, e, r, d', fs', r3, hYe, hY1, hsfY, hfu, -, -, -⟩ := maybeStartHeaders_tooBig env (cs := [])
    (hrG.of_statics st2' dn2') hP2 hsb2 B2 (by omega)
    (by rw [show pos + n0 + 1 + 1 + off = pos + n0 + 2 + off by omega]; exact hc0) (by simp) (by simpa using hsS)
    hm1 hms hs1 ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
    (hPR.of_statics st2' dn2') (parseReady_keep4 hPa st2' dn2' kh2 hP.obj hB.obj sbo sbv) (hLR.of_statics st2' dn2')
    (by simp only [soH2]; exact hff) (by rw [started_of st2' dn2']; exact hits) (by rw [started_of st2' dn2']; exact hfl)
    (by simp only [soH2]; exact hpre5)
    (latinLit_keep4 hlF hstr2 kh2 hP.obj hB.obj sbo sbv sbsz (by rw [sizeFmt_facts.2.1]; decide))
    (boxReady_keep4 hBx st2' dn2' kh2 hP.obj hB.obj sbo sbv) (by simp only [soH2]; exact hIC)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu⟩
  refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
  rw [← eI]
  refine ARun.callRet (requireNonNull2_runs env hI b _) rfl ?_
  refine ARun.jump ?_
  refine iter_0 env hpI (by rw [hp6]; exact v0) o0' k0' hBI (by omega) (by rw [soI]; exact hP.st) v1 ?_
  rw [← eH0]
  refine iter_1 env h0p (setIf_self (by omega)) o1' k1' hB0 (by omega) r1 ?_
  refine iter_2 env h1p (setIf_self (by simp only [Array.size_setIfInBounds]; omega)) o2' k2' B1 (by omega) r2 ?_
  exact iter_4_threw env h2p f2_6 o4' k4' B2 (by omega) r3

end Specs.HttpTooBig
