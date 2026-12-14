/-
  Specs/HttpTooBig2.lean — the size limit at the next field's line (issue #16).

  NOT trusted.  `resumeOrSecondCR` (state `HEADER_FOUND_CR_LF`) on the first character of a
  field's line after another field's line: the previous line is filed (`addHeaderFromString`
  adds its name, value and 32 to the head's size), the character goes into a new builder, and
  `checkMaxHeaderSize(sb.length())` throws "Header size too big: s > max" when the head with it is
  over the limit.  And a space or a tab after a field line's CR LF (`resumeOrSecondCR`, a continuation
  line) or right after its CR (`resumeOrLF`), the line at the limit: the space takes it over.
-/
import Specs.HttpTooBig

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpTooBig2

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.JDKStartsWith Specs.JDKSubstring Specs.HttpLong Specs.HttpProto Specs.HttpBadStatus Specs.HttpBadName
  Specs.HttpNFE Specs.HttpNum Specs.HttpNumGen Specs.HttpSizeFmt Specs.HttpTooLong Specs.HttpTooBig
open GenHttp.jdk_internal_net_http_Http1HeaderParser

/-! ### What a step that changes the parser, the buffer and the map keeps -/

/-- `ParseReady` carried over a step that changed, of the objects there were, at most the parser,
    the buffer and the parser's map. -/
theorem parseReady_keep3m {h H : Heap} {p b m e0 ia : Nat} {pfs bfs mfs : Array Value}
    (hR : ParseReady h e0 ia) (est : H.statics = h.statics) (edn : H.done = h.done)
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → H.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs))
    (hm : h.get? m = some (.obj 3539 mfs)) : ParseReady H e0 ia := by
  have hs : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, est]
  have hst : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hs, edn]
  have kk : ∀ {x : Nat} {o : HeapObj}, h.get? x = some o → (∀ fs, o ≠ .obj 12176 fs) → (∀ fs, o ≠ .obj 2935 fs) →
      (∀ fs, o ≠ .obj 3539 fs) → H.get? x = some o := by
    intro x o hx h1 h2 h3
    rw [hobj x (get?_lt hx) (fun e => by rw [e, hp] at hx; exact h1 pfs (Option.some.inj hx).symm)
      (fun e => by rw [e, hb] at hx; exact h2 bfs (Option.some.inj hx).symm)
      (fun e => by rw [e, hm] at hx; exact h3 mfs (Option.some.inj hx).symm)]; exact hx
  obtain ⟨⟨s1, s2, s3, s4⟩, m', f, l, fx, sp, cv, lr, lt, lw⟩ := hR
  obtain ⟨ws, hws, hw3, he0⟩ := lr
  obtain ⟨a1, a2, vs, fs, hv, hv2, hia⟩ := lt
  obtain ⟨vs', ia', fs', ba, B, hv', hv2', hia', hv4, hba, hB1, hB2, hB3⟩ := lw
  exact ⟨⟨by simp only [hs]; exact s1, by rw [hst]; exact s2, by simp only [hs]; exact s3, by simp only [hs]; exact s4⟩,
    by rw [hst]; exact m', by rw [hst]; exact f, by rw [hst]; exact l, by rw [hst]; exact fx, by rw [hst]; exact sp,
    by rw [hst]; exact cv, ⟨ws, by rw [hs]; exact hws, hw3, kk he0 (by simp) (by simp) (by simp)⟩,
    ⟨by rw [hst]; exact a1, by rw [hst]; exact a2, vs, fs, by rw [hs]; exact hv, hv2,
      kk hia (by simp) (by simp) (by simp)⟩,
    ⟨vs', ia', fs', ba, B, by rw [hs]; exact hv', hv2', kk hia' (by simp) (by simp) (by simp), hv4,
      kk hba (by simp) (by simp) (by simp), hB1, hB2, hB3⟩⟩

/-- ... `LatinLitOK` (the strings unchanged). -/
theorem latinLit_keep3m {h H : Heap} {p b m : Nat} {s : String} {pfs bfs mfs : Array Value}
    (hl : LatinLitOK h s) (hstr : H.strings.lookup (utf16 s) = h.strings.lookup (utf16 s))
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → H.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs))
    (hm : h.get? m = some (.obj 3539 mfs)) : LatinLitOK H s := by
  unfold LatinLitOK; rw [hstr]
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · exact Or.inl hn
  · obtain ⟨fs, ho, f0, f1⟩ := hf.obj
    have ea : H.get? a = h.get? a :=
      hobj a (get?_lt ho) (ne_obj ho hp (by decide)) (ne_obj ho hb (by decide)) (ne_obj ho hm (by decide))
    have ev : H.get? va = h.get? va :=
      hobj va (get?_lt hf.arr) (ne_iarr hf.arr hp) (ne_iarr hf.arr hb) (ne_iarr hf.arr hm)
    exact Or.inr ⟨a, va, hs, ⟨⟨fs, by rw [ea]; exact ho, f0, f1⟩, by rw [ev]; exact hf.arr,
      hf.coder01, hf.small, hf.even⟩⟩

/-- ... `BoxReady`. -/
theorem boxReady_keep3m {h H : Heap} {p b m : Nat} {pfs bfs mfs : Array Value}
    (hB : BoxReady h) (est : H.statics = h.statics) (edn : H.done = h.done)
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → H.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs))
    (hm : h.get? m = some (.obj 3539 mfs)) : BoxReady H := by
  obtain ⟨⟨s1, s2, s3, s4⟩, hN, hL, hI⟩ := hB
  have hs : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, est]
  have hst : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hs, edn]
  obtain ⟨vs, u, ufs, dg, D, x, us, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hN.st
  have ku : H.get? u = h.get? u := hobj u (get?_lt h3) (fun e => by rw [e, hp] at h3; cases h3)
    (fun e => by rw [e, hb] at h3; cases h3) (fun e => by rw [e, hm] at h3; cases h3)
  have kd : H.get? dg = h.get? dg := hobj dg (get?_lt h5) (fun e => by rw [e, hp] at h5; cases h5)
    (fun e => by rw [e, hb] at h5; cases h5) (fun e => by rw [e, hm] at h5; cases h5)
  exact ⟨⟨by simp only [hs]; exact s1, by rw [hst]; exact s2, by simp only [hs]; exact s3, by simp only [hs]; exact s4⟩,
    ⟨by rw [hst]; exact hN.dd, by rw [hst]; exact hN.un, vs, u, ufs, dg, D, x, us, by rw [hs]; exact h1, h2,
      by rw [ku]; exact h3, h4, by rw [kd]; exact h5, h6, h7, h8, h9, h10, by rw [hs]; exact h11, h12⟩,
    by rw [hst]; exact hL, by rw [hst]; exact hI⟩

/-! ### `resumeOrSecondCR` on the next field's first character -/

/-- **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on the first character of the next
    field's line (not CR, LF, space or tab), with the previous field's line `cs` in the builder
    and the parser's map new: the previous line is filed (`addHeaderFromString`; the head's size
    becomes `grown S idx (E - L)`), a new builder gets the character, and the head with it is over
    the limit (`size + 1 + 32`, a number `s` below 10^9, above `MAX_HTTP_HEADER_SIZE`, `m`):
    `checkMaxHeaderSize(sb.length())` throws "Header size too big: s > m", and so does
    `resumeOrSecondCR`. -/
theorem resumeOrSecondCR_charTooBig (env : Env) {h : Heap} {p sbA va b hb m e0 f loc e0' ia loc' f' sv mv : Nat}
    {cs : List Nat} {pfs vs' fs mfs : Array Value} {S : I64} {mc : I32} {pos lim off : Nat} {data : Array I32}
    {idx L E : Nat}
    (hP : Parser h p sbA pfs S (BitVec.ofNat 32 mv) vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hpsz : 7 ≤ pfs.size)
    (hsb : SB h sbA va cs) (hne : cs ≠ [])
    (hR : FieldReady h e0 f loc (BitVec.ofNat 32 mv)) (hm : h.get? m = some (.obj 3539 mfs))
    (hm2 : mfs[2]? = some (.ref .null)) (hm4 : mfs[4]? = some (.int 0#32)) (hm5 : mfs[5]? = some (.int mc))
    (hm6 : mfs[6]? = some (.int 0#32)) (hmsz : 8 ≤ mfs.size)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc : ubyte data (pos + off) ≠ 13 ∧ ubyte data (pos + off) ≠ 10 ∧ ubyte data (pos + off) ≠ 32 ∧ ubyte data (pos + off) ≠ 9)
    (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hpre : ∀ D, Rep D cs → AddPre D idx L E (BitVec.ofNat 32 mv) S)
    (hsS : (grown S idx (E - L) + BitVec.signExtend 64 (BitVec.ofNat 32 1)) + 32#64 = BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 10 ^ 9)
    (hrG : SBGrowReady h) (hPR : ProtoReady h) (hPa : ParseReady h e0' ia) (hLR : LocaleReady h loc')
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f')))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hlF : LatinLitOK h sizeFmt) (hBx : BoxReady h) (hIC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ decStr sv ++ utf16 " > " ++ decStr mv := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  obtain ⟨npb, nbs, nbv, nhs, nhv⟩ := hne'
  obtain ⟨hn13, hn10, hn32, hn9⟩ := hc
  have hps := get?_lt hP.obj
  have hms' := get?_lt hm
  have npm : p ≠ m := ne_obj hP.obj hm (by decide)
  have nbm : b ≠ m := ne_obj hB.obj hm (by decide)
  -- (1) the character
  obtain ⟨h1, e1⟩ : ∃ y, y = advanced h b fs pos := ⟨_, rfl⟩
  have s1 : h1.size = h.size := by rw [e1, advanced, size_put]
  have k1 : ∀ x, x ≠ b → h1.get? x = h.get? x := fun x hx => by rw [e1, advanced, get?_put_ne hx]
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [k1 p npb]; exact hP.obj
  have hsb1 : SB h1 sbA va cs := hsb.frame (k1 sbA (Ne.symm nbs)) (k1 va (Ne.symm nbv))
  have hr1 : SBReady h1 := hR.sb.of_statics (by rw [e1]; rfl) (by rw [e1]; rfl)
  -- (2) the previous line: sb.toString()
  obtain ⟨H2, D, hts, hsf2, hu, fr2, hsz2, hbytes⟩ := sb_toString (sbProg_http env) hr1 hsb1 hne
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
  have str4 : H4.strings = h.strings := by
    rw [eH4]; show (sbMade H2).strings = h.strings; rw [fr3.strings, fr2.strings, e1]; rfl
  have hR4 : FieldReady H4 e0 f loc (BitVec.ofNat 32 mv) := hR.keepG hP.obj hB.obj (by decide) (by decide) (by decide)
    (by decide) st4.1 st4.2.1 (fun x hx hxp hxb => k4 x hx hxp hxb)
  have h4p : H4.get? p = some (.obj 12176 (pfs.setIfInBounds 0 (.ref (.addr H2.size)))) := by
    rw [eH4]; exact get?_put_self (by rw [hsz3]; have := fr2.grows; omega)
  have h4m : H4.get? m = some (.obj 3539 mfs) := by rw [k4 m hms' (Ne.symm npm) (Ne.symm nbm)]; exact hm
  have hs4 : StrFields H4 h.size (h.size + 1) 0#32 D := by
    have := hsf2; rw [s1] at this
    exact this.keep (by rw [eH4, get?_put_ne (by omega), fr3.below _ (by omega)])
      (by rw [eH4, get?_put_ne (by omega), fr3.below _ (by omega)])
  have hsbN4 : SB H4 (h.size + 2) (h.size + 3) [] := by
    have := sbMade_sb H2; rw [sH2] at this
    exact this.frame (by rw [eH4, get?_put_ne (by omega)]) (by rw [eH4, get?_put_ne (by omega)])
  -- (4) addHeaderFromString(line)
  obtain ⟨HA, rA, filed, sA, dA, mA, gA, kA, strA⟩ := addHeaderFromString_runs env hR4 h4p
    (by rw [setIf_other (by decide)]; exact hp4) (by rw [setIf_other (by decide)]; exact hP.size) h4m hm2 hm4 hm5 hm6 hmsz
    hs4 hA.bv hA.colon hA.one hA.lt hA.name hA.cut hA.l1 hA.val hA.ok
  rw [sH4, sH2] at filed
  have hApl := filed.parser
  have hsbA : SB HA (h.size + 2) (h.size + 3) [] :=
    hsbN4.frame (kA _ (by omega) (by omega) (by omega)) (kA _ (by omega) (by omega) (by omega))
  have hrA : SBReady HA := hR.sb.of_statics (sA.trans st4.1) (dA.trans st4.2.1)
  -- (5) sb.append(c)
  obtain ⟨H5, hap, hsb5, hfr5, hsz5, honly⟩ :=
    sb_append (sbProg_http env) hrA hsbA (ubyte data (pos + off)) (ubyte_lt _ _) (by simp)
  have nps2 : p ≠ h.size + 2 := by omega
  have npv3 : p ≠ h.size + 3 := by omega
  have h5p : H5.get? p = some (.obj 12176 ((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L))))) := by rw [honly p nps2 npv3]; exact hApl
  have stH5 : H5.statics = h.statics := by rw [hfr5.statics, sA, st4.1]
  have dnH5 : H5.done = h.done := by rw [hfr5.done, dA, st4.2.1]
  have strH5 : H5.strings = h.strings := by rw [hfr5.strings, strA, str4]
  have hsH5 : ∀ c, H5.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stH5]
  have hstH5 : ∀ c, H5.started c = h.started c := fun c => by simp [Heap.started, hsH5, dnH5]
  have kH5 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → H5.get? a = h.get? a := fun a ha hap hab ham => by
    rw [honly a (by omega) (by omega), kA a (by rw [sH4]; omega) hap ham, k4 a ha hap hab]
  -- (6) checkMaxHeaderSize(sb.length()): over the limit
  obtain ⟨Y, e, r, d', fs', hck, hYe, hY1, hsfY, hfu, -, -, -⟩ :=
    checkMax_throws env (sz := BitVec.ofNat 32 1) h5p (setIf_self (by simp; omega)) (by rw [hsH5]; exact hsp) hmax hsS
    hm1 hms hs1 (hPR.of_statics stH5 dnH5) (parseReady_keep3m hPa stH5 dnH5 kH5 hP.obj hB.obj hm)
    (hrG.of_statics stH5 dnH5) (hLR.of_statics stH5 dnH5) (by simp only [hsH5]; exact hff)
    (by rw [hstH5]; exact hits) (by rw [hstH5]; exact hfl) (by simp only [hsH5]; exact hpre5)
    (latinLit_keep3m hlF (by rw [strH5]) kH5 hP.obj hB.obj hm) (boxReady_keep3m hBx stH5 dnH5 kH5 hP.obj hB.obj hm)
    (by simp only [hsH5]; exact hIC)
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu⟩
  refine runs_special («resumeOrSecondCR».at_prog env) rfl ((«resumeOrSecondCR».correct _ _ _ h _).2 ?_)
  simp only [AReaches, «resumeOrSecondCR».step, «resumeOrSecondCR».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b10]
  refine ARun.callRet (get_runs env hB hlt) rfl ?_
  rw [← e1]
  have e13 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 13 < 256) hn13
  have e10 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 10 < 256) hn10
  have e32 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 32 < 256) hn32
  have e9 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 9 < 256) hn9
  simp only [show (13#32 : I32) = BitVec.ofNat 32 13 from rfl, e13, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b17, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, e10,
    Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b56, show (32#32 : I32) = BitVec.ofNat 32 32 from rfl, e32,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b59, show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, e9,
    Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b86, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
  refine ARun.callRet (sb_length (sbProg_http env) hsb1 9767 (sbProg_http env).sbLengthSel) rfl ?_
  have hl0 : 0 < cs.length := by cases cs with | nil => exact absurd rfl hne | cons _ _ => simp
  simp only [show BitVec.sle (BitVec.ofNat 32 cs.length) 0#32 = false by
    rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, Specs.JDKBuffer.sle_ofNat' _ _ (by have := hsb.short; omega) (by omega)];
    simp; omega, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b90, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
  refine ARun.callRet hts rfl ?_
  refine ARun.initOk (init_of ⟨_, rfl⟩ hr2.sb) ?_
  refine ARun.callRet (rv := none) (sb_new (sbProg_http env) hr2) rfl ?_
  simp only [Heap.withObj, fr3.below p (by have := fr2.grows; omega), fr2.below p (by rw [s1]; exact hps), h1p]
  rw [← eH4, s1]
  refine ARun.callRet rA rfl ?_
  refine ARun.jump ?_
  simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b102, Heap.withField, Heap.withObj, hApl,
    setIf_other (show 5 ≠ 0 by decide), setIf_self (show 0 < pfs.size by omega), RetTy.proj, sH2]
  refine ARun.callRet hap rfl ?_
  simp only [Heap.withField, Heap.withObj, h5p, setIf_other (show 5 ≠ 0 by decide),
    setIf_self (show 0 < pfs.size by omega), RetTy.proj]
  refine ARun.callRet (sb_length (sbProg_http env) hsb5 9767 (sbProg_http env).sbLengthSel) rfl ?_
  exact ARun.callThrew hck ARun.halt

/-- **`parse(input)` on a second field over the limit**, on a new parser (state `INITIAL`, an empty
    builder, a new map): the buffer holds a good status line, CR LF, a field's line `name: value`
    (within the limits), CR LF, and the first character of a next field's line; the head with the
    first field (`size`, as `newSize` adds it) and that character is over the limit
    (`size + 1 + 32 > MAX_HTTP_HEADER_SIZE`). `resumeOrSecondCR` throws "Header size too big: s > MAX"
    (both numbers below 10^9), and so does `parse`. -/
theorem parse_secondFieldTooBig (env : Env) {h : Heap} {p b hb sbA va m e0 f loc e0' ia locF fF sv mv : Nat}
    {pos lim off n0 n idx L E : Nat} {data : Array I32} {fs pfs vs mfs : Array Value} {S : I64} {mc : I32}
    (hrD : DigitReady h) (hl : LitOK h) (hR : FieldReady h e0 f loc (BitVec.ofNat 32 mv))
    (hP : Parser h p sbA pfs S (BitVec.ofNat 32 mv) vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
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
    -- the field's line: its first character, n more, CR LF; then the next field's first character
    (hc0 : ubyte data (pos + n0 + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 2 + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + n0 + 3 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + 3 + off + i) ≠ 10)
    (hcr : ubyte data (pos + n0 + 3 + off + n) = 13) (hlf1 : ubyte data (pos + n0 + 3 + n + 1 + off) = 10)
    (hc1 : ubyte data (pos + n0 + 3 + n + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 3 + n + 2 + off) ≠ 10 ∧
      ubyte data (pos + n0 + 3 + n + 2 + off) ≠ 32 ∧ ubyte data (pos + n0 + 3 + n + 2 + off) ≠ 9)
    (hroom : pos + n0 + n + 5 < lim) (hn16 : n + 1 < 16)
    (hok : MaxOK (BitVec.ofNat 32 mv) ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax (BitVec.ofNat 32 mv) ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1).toInt)
    (hfield : ∀ D, Rep D (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) →
      AddPre D idx L E (BitVec.ofNat 32 mv) ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)))
    (hsS : (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L) +
      BitVec.signExtend 64 (BitVec.ofNat 32 1)) + 32#64 = BitVec.ofNat 64 sv)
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
  -- (0) `requireNonNull(input, "null input")`: the string is interned
  obtain ⟨iS, iD, iM, iG, iO⟩ := intern_facts h "null input"
  obtain ⟨hI, eI⟩ : ∃ y, y = (h.intern "null input").2 := ⟨_, rfl⟩
  rw [← eI] at iS iD iM iG iO
  have soI : ∀ c, hI.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, iS]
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
  -- (5) HEADER: the rest of its line, up to its CR
  obtain ⟨H4, r4, af4, sb4, ⟨fs4, B4⟩, st4, dn4, o4, mi4, str4⟩ := readResumeHeader_runs (n := n) env
    ((k2.sbReady hR1.sb).of_statics st3 dn3) hP3 v8 sb3 B3 ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
    (by intro i hi; rw [show pos + n0 + 1 + 1 + 1 + off + i = pos + n0 + 3 + off + i by omega]; exact hline i hi)
    (by rw [show pos + n0 + 1 + 1 + 1 + off + n = pos + n0 + 3 + off + n by omega]; exact hcr) (by omega)
    (by simp; omega) (by simpa using hM)
  have hP4 := hP3.after af4 st4
  simp only [After] at af4
  rw [setIf_twice] at hP4 af4
  have hS4 : StatesOK H4 vs := hS3.keep (fun a fs ha => by
    have h3p : H3.get? p = some (.obj 12176 (pfs2.setIfInBounds 6 (.ref (.addr s7)))) := af3
    rw [o4 a (ne_obj ha h3p (by decide)) (ne_obj ha B3.obj (by decide)) (by obtain ⟨_, o, _⟩ := sb3.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := sb3.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- (6) HEADER_FOUND_CR: its LF
  have n89 : (s8 : Nat) ≠ s9 := by have := hS.ne (by omega) (by omega) (show 8 ≠ 9 by decide) v8 v9; simpa using this
  obtain ⟨H5, r5, af5, sb5, ⟨fs5, B5⟩, st5, dn5, o5, mi5, str5⟩ := resumeOrLF_lf env hP4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v9
    (by simpa using n89) v10 sb4 B4 (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + off = pos + n0 + 3 + n + 1 + off by omega]; exact hlf1) ⟨npb, nphb, nbn, nbv'⟩
  have hP5 := hP4.after af5 st5
  simp only [After] at af5
  rw [setIf_twice] at hP5 af5
  -- what is unchanged at H5, from h
  have ex : ∀ a, a < h.size → ∃ o, h.get? a = some o := fun a ha => by
    unfold Heap.size at ha; exact ⟨h.objs[a]'ha, by unfold Heap.get?; exact Array.getElem?_eq_getElem ha⟩
  have kh5 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H5.get? a = h.get? a := fun a ha hap hab has hav => by
    obtain ⟨o, ho⟩ := ex a ha
    have h1a : H1.get? a = some o := (kh1 a ha hap hab has hav).trans ho
    have := get?_lt h1a
    rw [o5 a hap hab, o4 a hap hab (by omega) (by omega), o3 a hap hab (by omega) (by omega),
      k2.objs a this hap hab, kh1 a ha hap hab has hav]
  have st5' : H5.statics = h.statics := by rw [st5, st4, st3, k2.statics, stH1]
  have dn5' : H5.done = h.done := by rw [dn5, dn4, dn3, k2.done, dnH1]
  have so5 : ∀ c, H5.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st5']
  have hst5 : ∀ c, H5.started c = h.started c := fun c => started_of st5' dn5' c
  have hstr5 : H5.strings.lookup (utf16 sizeFmt) = h.strings.lookup (utf16 sizeFmt) := by
    rw [str5, str4, str3, lk2 _ (by decide), str1, eH0]
    show hI.strings.lookup _ = _
    rw [eI, intern_lookup' (by decide)]
  have hR5 : FieldReady H5 e0 f loc (BitVec.ofNat 32 mv) := hR.keep4 hP.obj hB.obj sbo sbv st5' dn5' kh5
  have hml := get?_lt hm
  have nmp : m ≠ p := ne_obj hm hP.obj (by decide)
  have nmb : m ≠ b := ne_obj hm hB.obj (by decide)
  have nms : m ≠ sbA := ne_obj hm sbo (by decide)
  have nmv : m ≠ va := by intro e; rw [e, sbv] at hm; cases hm
  have hm5' : H5.get? m = some (.obj 3539 mfs) := by rw [kh5 m hml nmp nmb nms nmv]; exact hm
  -- (7) HEADER_FOUND_CR_LF: the next field's first character; the field is filed, and the head is
  -- over the limit
  have e2 : pos + n0 + 1 + 1 + off = pos + n0 + 2 + off := by omega
  have e3 : pos + n0 + 1 + 1 + off + 1 = pos + n0 + 3 + off := by omega
  simp only [List.nil_append, List.singleton_append, e2, e3] at sb5
  obtain ⟨Y, e, r, d', fs', r6, hYe, hY1, hsfY, hfu⟩ :=
    resumeOrSecondCR_charTooBig env hP5
      (by rw [setIf_other (by decide), f2_4, setIf_other (by decide), setIf_other (by decide)]; exact hp4)
      (by simp only [Array.size_setIfInBounds, sz2]; omega) sb5 (by simp) hR5 hm5' hm2 hm4 hm5 hm6 hmsz B5 (by omega)
      (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + off = pos + n0 + 3 + n + 2 + off by omega]; exact hc1)
      ⟨npb, nbn, nbv', nhn, nhv'⟩ hfield hsS hm1 hms hs1 (hrG.of_statics st5' dn5') (hPR.of_statics st5' dn5')
      (parseReady_keep4 hPa st5' dn5' kh5 hP.obj hB.obj sbo sbv) (hLR.of_statics st5' dn5')
      (by simp only [so5]; exact hff) (by rw [hst5]; exact hits) (by rw [hst5]; exact hfl) (by simp only [so5]; exact hpre5)
      (latinLit_keep4 hlF hstr5 kh5 hP.obj hB.obj sbo sbv sbsz (by rw [sizeFmt_facts.2.1]; decide))
      (boxReady_keep4 hBx st5' dn5' kh5 hP.obj hB.obj sbo sbv) (by simp only [so5]; exact hIC)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q7, o7', k7'⟩ := hS3.at (by omega) v7
  obtain ⟨q8, o8', k8'⟩ := hS4.at (by omega) v8
  have hS5 : StatesOK H5 vs := hS4.keep (fun a fs ha => by
    rw [o5 a (ne_obj ha af4 (by decide)) (ne_obj ha B4.obj (by decide))]; exact ha)
  obtain ⟨q10, o10', k10'⟩ := hS5.at (by omega) v10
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
  refine iter_7 env af3 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o7' k7' B3 (by omega) r4 ?_
  refine iter_8 env af4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o8' k8' B4 (by omega) r5 ?_
  exact iter_10_threw env af5 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o10' k10' B5 (by omega) r6

/-! ### A continuation line at the limit -/

/-- **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on a space or a tab, the field's line
    `cs` in a builder of any capacity, the head with the line and one more character over the limit
    (`size + cs.length + 1 + 32`, a number `s` below 10^9, above `MAX_HTTP_HEADER_SIZE`, `m`):
    the builder gets one space and `checkMaxHeaderSize(sb.length())` throws "Header size too big:
    s > m". What the check needs is said of a heap `h0` from before the head's builder was made: in
    `h`, what was in `h0` is kept but for the parser, the buffer and a first builder. -/
theorem resumeOrSecondCR_spTooBigC (env : Env) {h0 h : Heap} {p sbA va b hb cap sb0 va0 e0 ia loc f sv mv : Nat}
    {cs : List Nat} {pfs vs fs pfs0 bfs0 sfs0 : Array Value} {V0 : Array I32} {S : I64} {pos lim off : Nat}
    {data : Array I32}
    (hP : Parser h p sbA pfs S (BitVec.ofNat 32 mv) vs) (hr : SBGrowReady h)
    (hsb : SBC h sbA va cs cap) (hgrow : 2 * cap + 2 ≤ softMax)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc : ubyte data (pos + off) = 32 ∨ ubyte data (pos + off) = 9)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ va)
    (hsS : (S + BitVec.signExtend 64 (BitVec.ofNat 32 (cs.length + 1))) + 32#64 = BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 10 ^ 9)
    (hk : ∀ a, a < h0.size → a ≠ p → a ≠ b → a ≠ sb0 → a ≠ va0 → h.get? a = h0.get? a)
    (hst : h.statics = h0.statics) (hdn : h.done = h0.done)
    (hstr : h.strings.lookup (utf16 sizeFmt) = h0.strings.lookup (utf16 sizeFmt))
    (hnew : h0.size ≤ sbA ∧ h0.size ≤ va) (hsz : h0.size ≤ h.size)
    (hp0 : h0.get? p = some (.obj 12176 pfs0)) (hb0 : h0.get? b = some (.obj 2935 bfs0))
    (hs0 : h0.get? sb0 = some (.obj 2314 sfs0)) (hv0 : h0.get? va0 = some (.iarr .byte V0)) (hV0 : V0.size = 16)
    (hPR : ProtoReady h0) (hR : ParseReady h0 e0 ia) (hLR : LocaleReady h0 loc)
    (hff : ∃ cs, h0.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h0.started 3419 = true) (hfl : h0.started 3532 = true)
    (hpre : ∃ ps, h0.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hlF : LatinLitOK h0 sizeFmt) (hBx : BoxReady h0)
    (hC : ∃ cs, h0.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ decStr sv ++ utf16 " > " ++ decStr mv := by
  obtain ⟨n1, n2, n3, n4, n6⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  obtain ⟨h1, e1⟩ : ∃ y, y = advanced h b fs pos := ⟨_, rfl⟩
  have k1 : ∀ a, a ≠ b → h1.get? a = h.get? a := fun a ha => by rw [e1, advanced, get?_put_ne ha]
  have s1 : h1.size = h.size := by rw [e1, advanced, size_put]
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [k1 p n1]; exact hP.obj
  have hsb1 : SBC h1 sbA va cs cap := Specs.HttpFormat.SBC.keep hsb (k1 sbA (Ne.symm n3)) (k1 va (Ne.symm n4))
  have hr1 : SBGrowReady h1 := hr.of_statics (by rw [e1]; rfl) (by rw [e1]; rfl)
  obtain ⟨H2, va2, hap, hsb2, hv2, hgr2, hk2, hst2, hdn2, hmi2, hstr2⟩ :=
    sbc_append (sbGrowProg_http env) hr1 hsb1 32 (by decide) hgrow
  have nps : p ≠ sbA := by obtain ⟨_, o, _⟩ := hsb.obj; intro e; rw [← e, hP.obj] at o; cases o
  have npv : p ≠ va := by obtain ⟨_, o, _⟩ := hsb.arr; intro e; rw [← e, hP.obj] at o; cases o
  have hps := get?_lt hP.obj
  have h2p : H2.get? p = some (.obj 12176 pfs) := by rw [hk2 p (by rw [s1]; exact hps) nps npv]; exact h1p
  have stH2 : H2.statics = h0.statics := by rw [hst2, e1]; exact hst
  have dnH2 : H2.done = h0.done := by rw [hdn2, e1]; exact hdn
  have strH2 : H2.strings.lookup (utf16 sizeFmt) = h0.strings.lookup (utf16 sizeFmt) := by
    rw [hstr2, e1]; exact hstr
  have kH2 : ∀ a, a < h0.size → a ≠ p → a ≠ b → a ≠ sb0 → a ≠ va0 → H2.get? a = h0.get? a := fun a ha hap hab has hav => by
    rw [hk2 a (by rw [s1]; omega) (by omega) (by omega), k1 a hab, hk a ha hap hab has hav]
  have hsH2 : ∀ c, H2.staticsOf? c = h0.staticsOf? c := fun c => by simp [Heap.staticsOf?, stH2]
  have hstH2 : ∀ c, H2.started c = h0.started c := fun c => by simp [Heap.started, hsH2, dnH2]
  have hsp2 : H2.staticsOf? 12176 = some ws := by
    simp only [Heap.staticsOf?]; rw [hst2, e1]; exact hsp
  have hlen2 : (cs ++ [32]).length = cs.length + 1 := by simp
  obtain ⟨Y, e, r, d', fs', hck, hYe, hY1, hsfY, hfu, -, -, -⟩ :=
    checkMax_throws env (sz := BitVec.ofNat 32 (cs.length + 1)) h2p hP.size hsp2 hmax hsS hm1 hms hs1
    (hPR.of_statics stH2 dnH2) (parseReady_keep4 hR stH2 dnH2 kH2 hp0 hb0 hs0 hv0) (hr.of_statics (by rw [hst2, e1]; rfl) (by rw [hdn2, e1]; rfl))
    (hLR.of_statics stH2 dnH2) (by simp only [hsH2]; exact hff) (by rw [hstH2]; exact hits) (by rw [hstH2]; exact hfl)
    (by simp only [hsH2]; exact hpre)
    (latinLit_keep4 hlF strH2 kH2 hp0 hb0 hs0 hv0 hV0 (by rw [sizeFmt_facts.2.1]; decide))
    (boxReady_keep4 hBx stH2 dnH2 kH2 hp0 hb0 hs0 hv0) (by simp only [hsH2]; exact hC)
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu⟩
  refine runs_special («resumeOrSecondCR».at_prog env) rfl ((«resumeOrSecondCR».correct _ _ _ h _).2 ?_)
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
      (.b62 (.addr p) (.addr b) (BitVec.ofNat 32 (ubyte data (pos + off)))) h1 (.threw e Y) := by
    simp only [AReaches, «resumeOrSecondCR».step, «resumeOrSecondCR».step_b62]
    have hsp1 : h1.staticsOf? 12176 = some ws := by rw [e1]; simp only [advanced, Heap.put, Heap.staticsOf?]; exact hsp
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp1])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp1, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«resumeOrSecondCR».step, «resumeOrSecondCR».step_b72, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
    refine ARun.callRet hap rfl ?_
    simp only [Heap.withField, Heap.withObj, h2p, hP.sb, RetTy.proj]
    refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsb2 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
    rw [hlen2]
    exact ARun.callThrew hck ARun.halt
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


/-- **`parse(input)` on a continuation line at the limit**, on a new parser: the buffer holds a good
    status line, CR LF, a field's line of `n + 1` characters (read without going over the limit),
    CR LF, and a space or a tab; the head with the line and one more character is over the limit
    (`size + n + 2 + 32 > MAX_HTTP_HEADER_SIZE`, which, the line being within the limit, is
    `MAX + 1`). `resumeOrSecondCR` appends the space and `checkMaxHeaderSize` throws "Header size
    too big: s > MAX" (both numbers below 10^9), and so does `parse`. -/
theorem parse_foldTooBig (env : Env) {h : Heap} {p b hb sbA va e0' ia locF fF sv mv : Nat}
    {pos lim off n0 n : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64}
    (hrD : DigitReady h) (hl : LitOK h)
    (hP : Parser h p sbA pfs S (BitVec.ofNat 32 mv) vs) (hpsz : 7 ≤ pfs.size)
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hB : BufAt h b hb fs pos lim off data)
    -- the status line, its CR LF
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hbig0 : 4 * (16 + n0) + 2 ≤ softMax)
    (hpre : (lineFrom data (pos + off) n0).take 7 = lit)
    (hdig : ∀ c ∈ ((lineFrom data (pos + off) n0).drop 9).take 3, 48 ≤ c ∧ c < 58)
    (h100 : 100 ≤ decVal (((lineFrom data (pos + off) n0).drop 9).take 3))
    (hM0 : (n0 : Int) ≤ (readMax (BitVec.ofNat 32 mv) S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10)
    -- the field's line: its first character, n more, CR LF; then a space or a tab
    (hc0 : ubyte data (pos + n0 + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 2 + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + n0 + 3 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + 3 + off + i) ≠ 10)
    (hcr : ubyte data (pos + n0 + 3 + off + n) = 13) (hlf1 : ubyte data (pos + n0 + 3 + n + 1 + off) = 10)
    (hsp : ubyte data (pos + n0 + 3 + n + 2 + off) = 32 ∨ ubyte data (pos + n0 + 3 + n + 2 + off) = 9)
    (hroom : pos + n0 + n + 5 < lim) (hbigH : 4 * (17 + n) + 2 ≤ softMax) (hrG : SBGrowReady h)
    (hok : MaxOK (BitVec.ofNat 32 mv) ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax (BitVec.ofNat 32 mv) ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1).toInt)
    (hsS : (((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) + BitVec.signExtend 64 (BitVec.ofNat 32 (n + 2))) +
      32#64 = BitVec.ofNat 64 sv)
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
  obtain ⟨ws, hsp0, hmax, D0, hD, hD0⟩ := hP.cls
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
  -- (0) `requireNonNull(input, "null input")`: the string is interned
  obtain ⟨iS, iD, iM, iG, iO⟩ := intern_facts h "null input"
  obtain ⟨hI, eI⟩ : ∃ y, y = (h.intern "null input").2 := ⟨_, rfl⟩
  rw [← eI] at iS iD iM iG iO
  have soI : ∀ c, hI.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, iS]
  have hSI : StatesOK hI vs := hS.keep (fun a fs ha => by rw [iO a (get?_lt ha)]; exact ha)
  have hpI : hI.get? p = some (.obj 12176 pfs) := by rw [iO p (get?_lt hP.obj)]; exact hP.obj
  have hBI : BufAt hI b hb fs pos lim off data :=
    hB.frame (iO b (get?_lt hB.obj)) (iO hb (get?_lt hB.fdata))
  have hsbI : SB hI sbA va [] := hsb.frame (iO sbA (get?_lt sbo)) (iO va (get?_lt sbv))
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
  have sH0 : H0.size = hI.size := by rw [eH0, size_put]
  -- (2) STATUS_LINE: the status line, up to its CR
  have hrI : SBGrowReady hI := hrG.of_statics iS iD
  obtain ⟨H1, r1, ⟨vB1, cB1, sb1, hvB1, hcB1⟩, ⟨fs1, B1⟩, h1p, st1, dn1, o1, gr1, mi1, str1⟩ := readResumeStatusLineC (n := n0) env
    (hrI.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide)]; exact hP.size) (by rw [so0]; exact hsp0) hmax (by rw [so0]; exact hP.st) v2
    ⟨npb, nps, npv, nphb, nbs, nbv, nhs, hhv⟩ hsb0.toSBC hB0 hsl hscr (by omega) (by simp; unfold softMax at hbig0; omega)
    (by simpa using hM0)
  simp only [List.nil_append] at sb1
  -- what is unchanged, from h
  have kh1 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H1.get? a = h.get? a := fun a ha hap hab has hav => by
    rw [o1 a (by rw [sH0]; omega) hap hab has hav, k0 a hap, iO a ha]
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
    rw [o1 a (by rw [sH0]; exact ha) hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  -- (3) STATUS_LINE_FOUND_CR: the status line's LF
  have hlenS := lineFrom_length data (pos + off) n0
  have hRS1 : SBReady H1 := (hrG.of_statics stH1 dnH1).toSBReady
  obtain ⟨H2, r2, ⟨pfs2, S1, va1, d1, h2p, f2_1, hsf2, hu2, f2_2, f2_6, sz2, f2_4, f2_5, ⟨nsb, nva, f2_0, hsb2, gn1, gn2, gva⟩⟩,
    ⟨fs2, B2⟩, k2, lk2⟩ := readStatusLineFeedC env hRS1 hrD1 (by rw [started_of stH1 dnH1]; exact hrG.support) hl1 h1p (by simp; omega)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.size) (setIf_self (by simp; omega))
      (by rw [soH1]; exact hP.st) v3 (by simpa using n12) v4 sb1 (by rw [hlenS]; exact hn0) hpre hdig h100 B1 (by omega)
      (by rw [show pos + n0 + 1 + off = pos + n0 + 1 + off from rfl]; exact hlf)
  rw [hlenS] at f2_5
  have soH2 : ∀ c, H2.staticsOf? c = h.staticsOf? c := fun c => by
    simp only [Heap.staticsOf?, k2.statics, stH1]
  have hP2 : Parser H2 p nsb pfs2 ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 mv) vs :=
    ⟨h2p, f2_0, f2_5, ⟨ws, by rw [soH2]; exact hsp0, hmax, D0, hD, hD0⟩, by rw [soH2]; exact hP.st⟩
  have hb1 : b < H1.size := get?_lt B1.obj
  have hhb1 : hb < H1.size := get?_lt B1.fdata
  have nbn : b ≠ nsb := by omega
  have nbv' : b ≠ nva := by omega
  have nhn : hb ≠ nsb := by omega
  have nhv' : hb ≠ nva := by omega
  have hS2 : StatesOK H2 vs := hS1.keep (fun a fs ha => by
    rw [k2.objs a (get?_lt ha) (ne_obj ha h1p (by decide)) (ne_obj ha B1.obj (by decide))]; exact ha)
  -- (4) STATUS_LINE_END: the field's first character
  obtain ⟨H3, r3, af3, sb3, ⟨fs3, B3⟩, st3, dn3, o3, mi3, str3⟩ := maybeStartHeaders_char env (k2.sbReady hRS1) hP2 v7 hsb2 B2
    (by omega) (by rw [show pos + n0 + 1 + 1 + off = pos + n0 + 2 + off by omega]; exact hc0) (by simp)
    (by simpa using hok) ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
  have hP3 := hP2.after af3 st3
  have hS3 : StatesOK H3 vs := hS2.keep (fun a fs ha => by
    rw [o3 a (ne_obj ha h2p (by decide)) (ne_obj ha B2.obj (by decide)) (by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  have hn3 : nsb < H3.size := by obtain ⟨_, o, _⟩ := sb3.obj; exact get?_lt o
  -- (5) HEADER: the rest of its line, up to its CR
  obtain ⟨H4, r4, af4, ⟨v4b, c4b, sb4, hv4b, hc4b⟩, ⟨fs4, B4⟩, st4, dn4, o4, gr4, mi4, str4⟩ := readResumeHeaderC (n := n) env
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
  obtain ⟨H5, r5, af5, sb5, ⟨fs5, B5⟩, st5, dn5, o5, mi5, str5⟩ := resumeOrLF_lfC env hP4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v9
    (by simpa using n89) v10 sb4 B4 (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + off = pos + n0 + 3 + n + 1 + off by omega]; exact hlf1) ⟨npb, nphb, nbn, nbv4⟩
  have hP5 := hP4.after af5 st5
  simp only [After] at af5
  rw [setIf_twice] at hP5 af5
  have hS5 : StatesOK H5 vs := hS4.keep (fun a fs ha => by
    rw [o5 a (ne_obj ha af4 (by decide)) (ne_obj ha B4.obj (by decide))]; exact ha)
  -- what is unchanged at H5, from h
  have ex : ∀ a, a < h.size → ∃ o, h.get? a = some o := fun a ha => by
    unfold Heap.size at ha; exact ⟨h.objs[a]'ha, by unfold Heap.get?; exact Array.getElem?_eq_getElem ha⟩
  have kh5 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H5.get? a = h.get? a := fun a ha hap hab has hav => by
    obtain ⟨o, ho⟩ := ex a ha
    have h1a : H1.get? a = some o := (kh1 a ha hap hab has hav).trans ho
    have := get?_lt h1a
    have h2a : H2.get? a = some o := (k2.objs a this hap hab).trans h1a
    have h3a : H3.get? a = some o := (o3 a hap hab (by omega) (by omega)).trans h2a
    rw [o5 a hap hab, o4 a (get?_lt h3a) hap hab (by omega) (by omega), h3a, ho]
  have st5' : H5.statics = h.statics := by rw [st5, st4, st3, k2.statics, stH1]
  have dn5' : H5.done = h.done := by rw [dn5, dn4, dn3, k2.done, dnH1]
  have hstr5 : H5.strings.lookup (utf16 sizeFmt) = h.strings.lookup (utf16 sizeFmt) := by
    rw [str5, str4, str3, lk2 _ (by decide), str1, eH0]
    show hI.strings.lookup _ = _
    rw [eI, intern_lookup' (by decide)]
  have hn5 : nsb < H5.size := by obtain ⟨_, o, _⟩ := sb5.obj; exact get?_lt o
  -- (7) HEADER_FOUND_CR_LF: the space; the head is over the limit
  have e2 : pos + n0 + 1 + 1 + off = pos + n0 + 2 + off := by omega
  have e3 : pos + n0 + 1 + 1 + off + 1 = pos + n0 + 3 + off := by omega
  simp only [List.nil_append, List.singleton_append, e2, e3] at sb5
  obtain ⟨Y, e, r, d', fs', r6, hYe, hY1, hsfY, hfu⟩ :=
    resumeOrSecondCR_spTooBigC env (h0 := h) hP5 (hrG.of_statics st5' dn5') sb5
      (by unfold softMax at hbigH ⊢; simp at hc4b; omega) B5 (by omega)
      (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + off = pos + n0 + 3 + n + 2 + off by omega]; exact hsp)
      ⟨npb, nphb, nbn, nbv4, nhv4⟩
      (by rw [show (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n).length + 1 = n + 2 by
            simp [headerFrom_length]]; exact hsS)
      hm1 hms hs1 kh5 st5' dn5' hstr5
      ⟨by have := iG; rw [← sH0] at this; omega, by rcases hv4b with e' | e' <;> omega⟩ (by have := iG; omega)
      hP.obj hB.obj sbo sbv sbsz hPR hPa hLR hff hits hfl hpre5 hlF hBx hIC
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q7, o7', k7'⟩ := hS3.at (by omega) v7
  obtain ⟨q8, o8', k8'⟩ := hS4.at (by omega) v8
  obtain ⟨q10, o10', k10'⟩ := hS5.at (by omega) v10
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
  refine iter_7 env af3 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o7' k7' B3 (by omega) r4 ?_
  refine iter_8 env af4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o8' k8' B4 (by omega) r5 ?_
  exact iter_10_threw env af5 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o10' k10' B5 (by omega) r6

/-- **`resumeOrLF(input)`** (state `HEADER_FOUND_CR`) on a space or a tab after the field line's CR,
    the line `cs` in a builder of any capacity, the head with the line and one more character over
    the limit: the builder gets one space and `checkMaxHeaderSize(sb.length())` throws "Header size
    too big: s > m" (as `resumeOrSecondCR_spTooBigC`). -/
theorem resumeOrLF_spTooBigC (env : Env) {h0 h : Heap} {p sbA va b hb cap sb0 va0 e0 ia loc f sv mv : Nat}
    {cs : List Nat} {pfs vs fs pfs0 bfs0 sfs0 : Array Value} {V0 : Array I32} {S : I64} {pos lim off : Nat}
    {data : Array I32} {y z : Ref}
    (hP : Parser h p sbA pfs S (BitVec.ofNat 32 mv) vs) (hp6 : pfs[6]? = some (.ref y)) (hz : vs[9]? = some (.ref z))
    (hyz : y ≠ z) (hr : SBGrowReady h)
    (hsb : SBC h sbA va cs cap) (hgrow : 2 * cap + 2 ≤ softMax)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc : ubyte data (pos + off) = 32 ∨ ubyte data (pos + off) = 9)
    (hne : p ≠ b ∧ p ≠ hb ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ va)
    (hsS : (S + BitVec.signExtend 64 (BitVec.ofNat 32 (cs.length + 1))) + 32#64 = BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 10 ^ 9)
    (hk : ∀ a, a < h0.size → a ≠ p → a ≠ b → a ≠ sb0 → a ≠ va0 → h.get? a = h0.get? a)
    (hst : h.statics = h0.statics) (hdn : h.done = h0.done)
    (hstr : h.strings.lookup (utf16 sizeFmt) = h0.strings.lookup (utf16 sizeFmt))
    (hnew : h0.size ≤ sbA ∧ h0.size ≤ va) (hsz : h0.size ≤ h.size)
    (hp0 : h0.get? p = some (.obj 12176 pfs0)) (hb0 : h0.get? b = some (.obj 2935 bfs0))
    (hs0 : h0.get? sb0 = some (.obj 2314 sfs0)) (hv0 : h0.get? va0 = some (.iarr .byte V0)) (hV0 : V0.size = 16)
    (hPR : ProtoReady h0) (hR : ParseReady h0 e0 ia) (hLR : LocaleReady h0 loc)
    (hff : ∃ cs, h0.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h0.started 3419 = true) (hfl : h0.started 3532 = true)
    (hpre : ∃ ps, h0.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hlF : LatinLitOK h0 sizeFmt) (hBx : BoxReady h0)
    (hC : ∃ cs, h0.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «resumeOrLF».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ decStr sv ++ utf16 " > " ++ decStr mv := by
  obtain ⟨n1, n2, n3, n4, n6⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  obtain ⟨h1, e1⟩ : ∃ y, y = advanced h b fs pos := ⟨_, rfl⟩
  have k1 : ∀ a, a ≠ b → h1.get? a = h.get? a := fun a ha => by rw [e1, advanced, get?_put_ne ha]
  have s1 : h1.size = h.size := by rw [e1, advanced, size_put]
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [k1 p n1]; exact hP.obj
  have hsb1 : SBC h1 sbA va cs cap := Specs.HttpFormat.SBC.keep hsb (k1 sbA (Ne.symm n3)) (k1 va (Ne.symm n4))
  have hr1 : SBGrowReady h1 := hr.of_statics (by rw [e1]; rfl) (by rw [e1]; rfl)
  obtain ⟨H2, va2, hap, hsb2, hv2, hgr2, hk2, hst2, hdn2, hmi2, hstr2⟩ :=
    sbc_append (sbGrowProg_http env) hr1 hsb1 32 (by decide) hgrow
  have nps : p ≠ sbA := by obtain ⟨_, o, _⟩ := hsb.obj; intro e; rw [← e, hP.obj] at o; cases o
  have npv : p ≠ va := by obtain ⟨_, o, _⟩ := hsb.arr; intro e; rw [← e, hP.obj] at o; cases o
  have hps := get?_lt hP.obj
  have h2p : H2.get? p = some (.obj 12176 pfs) := by rw [hk2 p (by rw [s1]; exact hps) nps npv]; exact h1p
  have stH2 : H2.statics = h0.statics := by rw [hst2, e1]; exact hst
  have dnH2 : H2.done = h0.done := by rw [hdn2, e1]; exact hdn
  have strH2 : H2.strings.lookup (utf16 sizeFmt) = h0.strings.lookup (utf16 sizeFmt) := by
    rw [hstr2, e1]; exact hstr
  have kH2 : ∀ a, a < h0.size → a ≠ p → a ≠ b → a ≠ sb0 → a ≠ va0 → H2.get? a = h0.get? a := fun a ha hap hab has hav => by
    rw [hk2 a (by rw [s1]; omega) (by omega) (by omega), k1 a hab, hk a ha hap hab has hav]
  have hsH2 : ∀ c, H2.staticsOf? c = h0.staticsOf? c := fun c => by simp [Heap.staticsOf?, stH2]
  have hstH2 : ∀ c, H2.started c = h0.started c := fun c => by simp [Heap.started, hsH2, dnH2]
  have hsp2 : H2.staticsOf? 12176 = some ws := by
    simp only [Heap.staticsOf?]; rw [hst2, e1]; exact hsp
  have hlen2 : (cs ++ [32]).length = cs.length + 1 := by simp
  obtain ⟨Y, e, r, d', fs', hck, hYe, hY1, hsfY, hfu, -, -, -⟩ :=
    checkMax_throws env (sz := BitVec.ofNat 32 (cs.length + 1)) h2p hP.size hsp2 hmax hsS hm1 hms hs1
    (hPR.of_statics stH2 dnH2) (parseReady_keep4 hR stH2 dnH2 kH2 hp0 hb0 hs0 hv0) (hr.of_statics (by rw [hst2, e1]; rfl) (by rw [hdn2, e1]; rfl))
    (hLR.of_statics stH2 dnH2) (by simp only [hsH2]; exact hff) (by rw [hstH2]; exact hits) (by rw [hstH2]; exact hfl)
    (by simp only [hsH2]; exact hpre)
    (latinLit_keep4 hlF strH2 kH2 hp0 hb0 hs0 hv0 hV0 (by rw [sizeFmt_facts.2.1]; decide))
    (boxReady_keep4 hBx stH2 dnH2 kH2 hp0 hb0 hs0 hv0) (by simp only [hsH2]; exact hC)
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu⟩
  refine runs_special («resumeOrLF».at_prog env) rfl ((«resumeOrLF».correct _ _ _ h _).2 ?_)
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
  rw [← e1]
  have hn10 : ubyte data (pos + off) ≠ 10 := by omega
  have e10 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 10 < 256) hn10
  refine ARun.jump ?_
  simp only [«resumeOrLF».step, «resumeOrLF».step_b23, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, e10,
    Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  have rest : AReaches (GenHttp.Prog env) («resumeOrLF».step (GenHttp.Prog env))
      (.b37 (.addr p) (.addr b) (BitVec.ofNat 32 (ubyte data (pos + off)))) h1 (.threw e Y) := by
    simp only [AReaches, «resumeOrLF».step, «resumeOrLF».step_b37, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
    refine ARun.callRet hap rfl ?_
    simp only [Heap.withField, Heap.withObj, h2p, hP.sb, RetTy.proj]
    refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsb2 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
    rw [hlen2]
    exact ARun.callThrew hck ARun.halt
  rcases hc with h32 | h9
  · simp only [«resumeOrLF».step, «resumeOrLF».step_b31, h32,
      show (BitVec.ofNat 32 32 : I32) = 32#32 from rfl, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    rw [h32] at rest; exact rest
  · simp only [«resumeOrLF».step, «resumeOrLF».step_b31, h9,
      show decide ((BitVec.ofNat 32 9 : I32) = 32#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«resumeOrLF».step, «resumeOrLF».step_b34,
      show (BitVec.ofNat 32 9 : I32) = 9#32 from rfl, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    rw [h9] at rest; exact rest

/-- An iteration of the loop in a state of ordinal 8 whose step (`resumeOrLF`) throws: `parse`
    throws the same. -/
theorem iter_8_threw (env : Env) {H H' : Heap} {p a b hb e : Nat} {pf fs bfs : Array Value} {pos lim off : Nat}
    {data : Array I32}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 8))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68792) [.ref (.addr p), .ref (.addr b)] H) (.threw e H')) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H (.threw e H') := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 8 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 4#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 5#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 6#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 7#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 8#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b36]
  exact ARun.callThrew hcall ARun.halt

/-- **`parse(input)` on a space after a field line's CR at the limit**, on a new parser: the buffer
    holds a good status line, CR LF, a field's line of `n + 1` characters (read without going over the
    limit), CR, and a space or a tab; the head with the line and one more character is over the limit
    (`size + n + 2 + 32 > MAX_HTTP_HEADER_SIZE`, which, the line being within the limit, is
    `MAX + 1`). `resumeOrLF` appends the space and `checkMaxHeaderSize` throws "Header size
    too big: s > MAX" (both numbers below 10^9), and so does `parse`. -/
theorem parse_crSpTooBig (env : Env) {h : Heap} {p b hb sbA va e0' ia locF fF sv mv : Nat}
    {pos lim off n0 n : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64}
    (hrD : DigitReady h) (hl : LitOK h)
    (hP : Parser h p sbA pfs S (BitVec.ofNat 32 mv) vs) (hpsz : 7 ≤ pfs.size)
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hB : BufAt h b hb fs pos lim off data)
    -- the status line, its CR LF
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hbig0 : 4 * (16 + n0) + 2 ≤ softMax)
    (hpre : (lineFrom data (pos + off) n0).take 7 = lit)
    (hdig : ∀ c ∈ ((lineFrom data (pos + off) n0).drop 9).take 3, 48 ≤ c ∧ c < 58)
    (h100 : 100 ≤ decVal (((lineFrom data (pos + off) n0).drop 9).take 3))
    (hM0 : (n0 : Int) ≤ (readMax (BitVec.ofNat 32 mv) S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10)
    -- the field's line: its first character, n more, CR; then a space or a tab
    (hc0 : ubyte data (pos + n0 + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 2 + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + n0 + 3 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + 3 + off + i) ≠ 10)
    (hcr : ubyte data (pos + n0 + 3 + off + n) = 13)
    (hsp : ubyte data (pos + n0 + 3 + n + 1 + off) = 32 ∨ ubyte data (pos + n0 + 3 + n + 1 + off) = 9)
    (hroom : pos + n0 + n + 4 < lim) (hbigH : 4 * (17 + n) + 2 ≤ softMax) (hrG : SBGrowReady h)
    (hok : MaxOK (BitVec.ofNat 32 mv) ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax (BitVec.ofNat 32 mv) ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1).toInt)
    (hsS : (((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) + BitVec.signExtend 64 (BitVec.ofNat 32 (n + 2))) +
      32#64 = BitVec.ofNat 64 sv)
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
  obtain ⟨ws, hsp0, hmax, D0, hD, hD0⟩ := hP.cls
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
  -- (0) `requireNonNull(input, "null input")`: the string is interned
  obtain ⟨iS, iD, iM, iG, iO⟩ := intern_facts h "null input"
  obtain ⟨hI, eI⟩ : ∃ y, y = (h.intern "null input").2 := ⟨_, rfl⟩
  rw [← eI] at iS iD iM iG iO
  have soI : ∀ c, hI.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, iS]
  have hSI : StatesOK hI vs := hS.keep (fun a fs ha => by rw [iO a (get?_lt ha)]; exact ha)
  have hpI : hI.get? p = some (.obj 12176 pfs) := by rw [iO p (get?_lt hP.obj)]; exact hP.obj
  have hBI : BufAt hI b hb fs pos lim off data :=
    hB.frame (iO b (get?_lt hB.obj)) (iO hb (get?_lt hB.fdata))
  have hsbI : SB hI sbA va [] := hsb.frame (iO sbA (get?_lt sbo)) (iO va (get?_lt sbv))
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
  have sH0 : H0.size = hI.size := by rw [eH0, size_put]
  -- (2) STATUS_LINE: the status line, up to its CR
  have hrI : SBGrowReady hI := hrG.of_statics iS iD
  obtain ⟨H1, r1, ⟨vB1, cB1, sb1, hvB1, hcB1⟩, ⟨fs1, B1⟩, h1p, st1, dn1, o1, gr1, mi1, str1⟩ := readResumeStatusLineC (n := n0) env
    (hrI.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide)]; exact hP.size) (by rw [so0]; exact hsp0) hmax (by rw [so0]; exact hP.st) v2
    ⟨npb, nps, npv, nphb, nbs, nbv, nhs, hhv⟩ hsb0.toSBC hB0 hsl hscr (by omega) (by simp; unfold softMax at hbig0; omega)
    (by simpa using hM0)
  simp only [List.nil_append] at sb1
  -- what is unchanged, from h
  have kh1 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H1.get? a = h.get? a := fun a ha hap hab has hav => by
    rw [o1 a (by rw [sH0]; omega) hap hab has hav, k0 a hap, iO a ha]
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
    rw [o1 a (by rw [sH0]; exact ha) hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  -- (3) STATUS_LINE_FOUND_CR: the status line's LF
  have hlenS := lineFrom_length data (pos + off) n0
  have hRS1 : SBReady H1 := (hrG.of_statics stH1 dnH1).toSBReady
  obtain ⟨H2, r2, ⟨pfs2, S1, va1, d1, h2p, f2_1, hsf2, hu2, f2_2, f2_6, sz2, f2_4, f2_5, ⟨nsb, nva, f2_0, hsb2, gn1, gn2, gva⟩⟩,
    ⟨fs2, B2⟩, k2, lk2⟩ := readStatusLineFeedC env hRS1 hrD1 (by rw [started_of stH1 dnH1]; exact hrG.support) hl1 h1p (by simp; omega)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.size) (setIf_self (by simp; omega))
      (by rw [soH1]; exact hP.st) v3 (by simpa using n12) v4 sb1 (by rw [hlenS]; exact hn0) hpre hdig h100 B1 (by omega)
      (by rw [show pos + n0 + 1 + off = pos + n0 + 1 + off from rfl]; exact hlf)
  rw [hlenS] at f2_5
  have soH2 : ∀ c, H2.staticsOf? c = h.staticsOf? c := fun c => by
    simp only [Heap.staticsOf?, k2.statics, stH1]
  have hP2 : Parser H2 p nsb pfs2 ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 mv) vs :=
    ⟨h2p, f2_0, f2_5, ⟨ws, by rw [soH2]; exact hsp0, hmax, D0, hD, hD0⟩, by rw [soH2]; exact hP.st⟩
  have hb1 : b < H1.size := get?_lt B1.obj
  have hhb1 : hb < H1.size := get?_lt B1.fdata
  have nbn : b ≠ nsb := by omega
  have nbv' : b ≠ nva := by omega
  have nhn : hb ≠ nsb := by omega
  have nhv' : hb ≠ nva := by omega
  have hS2 : StatesOK H2 vs := hS1.keep (fun a fs ha => by
    rw [k2.objs a (get?_lt ha) (ne_obj ha h1p (by decide)) (ne_obj ha B1.obj (by decide))]; exact ha)
  -- (4) STATUS_LINE_END: the field's first character
  obtain ⟨H3, r3, af3, sb3, ⟨fs3, B3⟩, st3, dn3, o3, mi3, str3⟩ := maybeStartHeaders_char env (k2.sbReady hRS1) hP2 v7 hsb2 B2
    (by omega) (by rw [show pos + n0 + 1 + 1 + off = pos + n0 + 2 + off by omega]; exact hc0) (by simp)
    (by simpa using hok) ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
  have hP3 := hP2.after af3 st3
  have hS3 : StatesOK H3 vs := hS2.keep (fun a fs ha => by
    rw [o3 a (ne_obj ha h2p (by decide)) (ne_obj ha B2.obj (by decide)) (by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  have hn3 : nsb < H3.size := by obtain ⟨_, o, _⟩ := sb3.obj; exact get?_lt o
  -- (5) HEADER: the rest of its line, up to its CR
  obtain ⟨H4, r4, af4, ⟨v4b, c4b, sb4, hv4b, hc4b⟩, ⟨fs4, B4⟩, st4, dn4, o4, gr4, mi4, str4⟩ := readResumeHeaderC (n := n) env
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
  -- what is unchanged at H4, from h
  have n89 : (s8 : Nat) ≠ s9 := by have := hS.ne (by omega) (by omega) (show 8 ≠ 9 by decide) v8 v9; simpa using this
  have ex : ∀ a, a < h.size → ∃ o, h.get? a = some o := fun a ha => by
    unfold Heap.size at ha; exact ⟨h.objs[a]'ha, by unfold Heap.get?; exact Array.getElem?_eq_getElem ha⟩
  have kh4 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H4.get? a = h.get? a := fun a ha hap hab has hav => by
    obtain ⟨o, ho⟩ := ex a ha
    have h1a : H1.get? a = some o := (kh1 a ha hap hab has hav).trans ho
    have := get?_lt h1a
    have h2a : H2.get? a = some o := (k2.objs a this hap hab).trans h1a
    have h3a : H3.get? a = some o := (o3 a hap hab (by omega) (by omega)).trans h2a
    rw [o4 a (get?_lt h3a) hap hab (by omega) (by omega), h3a, ho]
  have st4' : H4.statics = h.statics := by rw [st4, st3, k2.statics, stH1]
  have dn4' : H4.done = h.done := by rw [dn4, dn3, k2.done, dnH1]
  have hstr4 : H4.strings.lookup (utf16 sizeFmt) = h.strings.lookup (utf16 sizeFmt) := by
    rw [str4, str3, lk2 _ (by decide), str1, eH0]
    show hI.strings.lookup _ = _
    rw [eI, intern_lookup' (by decide)]
  have hn4 : nsb < H4.size := by obtain ⟨_, o, _⟩ := sb4.obj; exact get?_lt o
  -- (6) HEADER_FOUND_CR: the space; the head is over the limit
  have e2 : pos + n0 + 1 + 1 + off = pos + n0 + 2 + off := by omega
  have e3 : pos + n0 + 1 + 1 + off + 1 = pos + n0 + 3 + off := by omega
  simp only [List.nil_append, List.singleton_append, e2, e3] at sb4
  obtain ⟨Y, e, r, d', fs', r5, hYe, hY1, hsfY, hfu⟩ :=
    resumeOrLF_spTooBigC env (h0 := h) hP4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v9
      (by simpa using n89) (hrG.of_statics st4' dn4') sb4
      (by unfold softMax at hbigH ⊢; simp at hc4b; omega) B4 (by omega)
      (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + off = pos + n0 + 3 + n + 1 + off by omega]; exact hsp)
      ⟨npb, nphb, nbn, nbv4, nhv4⟩
      (by rw [show (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n).length + 1 = n + 2 by
            simp [headerFrom_length]]; exact hsS)
      hm1 hms hs1 kh4 st4' dn4' hstr4
      ⟨by have := iG; rw [← sH0] at this; omega, by rcases hv4b with e' | e' <;> omega⟩ (by have := iG; omega)
      hP.obj hB.obj sbo sbv sbsz hPR hPa hLR hff hits hfl hpre5 hlF hBx hIC
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q7, o7', k7'⟩ := hS3.at (by omega) v7
  obtain ⟨q8, o8', k8'⟩ := hS4.at (by omega) v8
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
  refine iter_7 env af3 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o7' k7' B3 (by omega) r4 ?_
  exact iter_8_threw env af4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o8' k8' B4 (by omega) r5

end Specs.HttpTooBig2
