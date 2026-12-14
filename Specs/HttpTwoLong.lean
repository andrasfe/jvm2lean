/-
  Specs/HttpTwoLong.lean — a head with two fields, its lines of any length (issue #16).

  NOT trusted.  As `Specs/HttpTwo.lean`, with the builder of a line of any capacity
  (`Specs/HttpLong.lean`): it grows as the line is read.
-/
import Specs.HttpTwo
import Specs.HttpLong

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpTwoLong

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.HttpHeadOne Specs.HttpTwo
  Specs.HttpFormat Specs.HttpLong

open Specs.JDKInteger (DigitReady decVal)

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- (With the previous line in a builder of any capacity.) **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on the first character of the next
    field's line (not CR, LF, space or tab), with the previous field's line `cs` in the builder
    and the parser's map new: the previous line is filed (`addHeaderFromString`), a new builder
    gets the character, the state becomes `HEADER` (static 7); the buffer moves past it. -/
theorem resumeOrSecondCR_charC (env : Env) {h : Heap} {p sbA va b hb m e0 f loc cap : Nat} {cs : List Nat}
    {pfs vs' fs mfs : Array Value} {S : I64} {MAX mc : I32} {pos lim off : Nat} {data : Array I32} {xh : Ref}
    {idx L E : Nat}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hpsz : 7 ≤ pfs.size)
    (hsb : SBC h sbA va cs cap) (hne : cs ≠ [])
    (hR : FieldReady h e0 f loc MAX) (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null))
    (hm4 : mfs[4]? = some (.int 0#32)) (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32))
    (hmsz : 8 ≤ mfs.size)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc : ubyte data (pos + off) ≠ 13 ∧ ubyte data (pos + off) ≠ 10 ∧ ubyte data (pos + off) ≠ 32 ∧ ubyte data (pos + off) ≠ 9)
    (hx7 : vs'[7]? = some (.ref xh)) (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hpre : ∀ D, Rep D cs → AddPre D idx L E MAX S)
    (hok2 : MaxOK MAX (grown S idx (E - L)) (BitVec.ofNat 32 1)) :
    ∃ h' HA D, Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      Rep D cs ∧ Filed HA (h.size + 4) p m (pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))) mfs mc S D idx L E ∧
      h'.get? p = some (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
        (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xh))) ∧
      (∀ a, a ≠ p → a ≠ h.size + 2 → a ≠ h.size + 3 → h'.get? a = HA.get? a) ∧
      (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧ SB h' (h.size + 2) (h.size + 3) [ubyte data (pos + off)] ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → h'.get? a = h.get? a) := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  obtain ⟨npb, nbs, nbv, nhs, nhv⟩ := hne'
  obtain ⟨hn13, hn10, hn32, hn9⟩ := hc
  have hps := get?_lt hP.obj
  have hms := get?_lt hm
  have npm : p ≠ m := ne_obj hP.obj hm (by decide)
  have nbm : b ≠ m := ne_obj hB.obj hm (by decide)
  -- (1) the character
  obtain ⟨h1, e1⟩ : ∃ y, y = advanced h b fs pos := ⟨_, rfl⟩
  have s1 : h1.size = h.size := by rw [e1, advanced, size_put]
  have k1 : ∀ x, x ≠ b → h1.get? x = h.get? x := fun x hx => by rw [e1, advanced, get?_put_ne hx]
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [k1 p npb]; exact hP.obj
  have hsb1 : SBC h1 sbA va cs cap := Specs.HttpFormat.SBC.keep hsb (k1 sbA (Ne.symm nbs)) (k1 va (Ne.symm nbv))
  have hr1 : SBReady h1 := hR.sb.of_statics (by rw [e1]; rfl) (by rw [e1]; rfl)
  -- (2) the previous line: sb.toString()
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
  have hsbN4 : SB H4 (h.size + 2) (h.size + 3) [] := by
    have := sbMade_sb H2; rw [sH2] at this
    exact this.frame (by rw [eH4, get?_put_ne (by omega)]) (by rw [eH4, get?_put_ne (by omega)])
  -- (4) addHeaderFromString(line)
  obtain ⟨HA, rA, filed, sA, dA, mA, gA, kA, strA⟩ := addHeaderFromString_runs env hR4 h4p
    (by rw [setIf_other (by decide)]; exact hp4) (by rw [setIf_other (by decide)]; exact hP.size) h4m hm2 hm4 hm5 hm6 hmsz
    hs4 hA.bv hA.colon hA.one hA.lt hA.name hA.cut hA.l1 hA.val hA.ok
  rw [sH4, sH2] at filed
  have hApl := filed.parser
  have hpsA : p < HA.size := get?_lt hApl
  have hsbA : SB HA (h.size + 2) (h.size + 3) [] :=
    hsbN4.frame (kA _ (by omega) (by omega) (by omega)) (kA _ (by omega) (by omega) (by omega))
  have hrA : SBReady HA := hR.sb.of_statics (sA.trans st4.1) (dA.trans st4.2.1)
  -- (5) sb.append(c); checkMaxHeaderSize(sb.length())
  obtain ⟨H5, hap, hsb5, hfr5, hsz5, honly⟩ :=
    sb_append (sbProg_http env) hrA hsbA (ubyte data (pos + off)) (ubyte_lt _ _) (by simp)
  have nps2 : p ≠ h.size + 2 := by omega
  have npv3 : p ≠ h.size + 3 := by omega
  have h5p : H5.get? p = some (.obj 12176 ((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L))))) := by rw [honly p nps2 npv3]; exact hApl
  have hsp5 : H5.staticsOf? 12176 = some ws := by
    simp only [Heap.staticsOf?]; rw [hfr5.statics, sA, st4.1]; exact hsp
  have hst5 : H5.staticsOf? 12181 = some vs' := by
    simp only [Heap.staticsOf?]; rw [hfr5.statics, sA, st4.1]; exact hP.st
  have hps5 : p < H5.size := get?_lt h5p
  refine ⟨H5.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xh))), HA, D, ?_, hRep, filed, get?_put_self hps5, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b10]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    rw [← e1]
    have e13 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 13 < 256) hn13
    have e10 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 10 < 256) hn10
    have e32 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 32 < 256) hn32
    have e9 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 9 < 256) hn9
    simp only [show (13#32 : I32) = BitVec.ofNat 32 13 from rfl, e13, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b17, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, e10, Bool.not_false,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b56, show (32#32 : I32) = BitVec.ofNat 32 32 from rfl, e32, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b59, show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, e9, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b86, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
    refine ARun.callRet (sbc_length (sbGrowProg_http env).toSBProg hsb1 9767 (sbGrowProg_http env).toSBProg.sbLengthSel) rfl ?_
    have hl0 : 0 < cs.length := by cases cs with | nil => exact absurd rfl hne | cons _ _ => simp
    simp only [show BitVec.sle (BitVec.ofNat 32 cs.length) 0#32 = false by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, Specs.JDKBuffer.sle_ofNat' _ _ (by have := hsb.fits; have h2 : cap ≤ 2147483639 := hsb.small; omega) (by omega)];
      simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b90, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
    refine ARun.callRet hts rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ hr2.sb) ?_
    refine ARun.callRet (rv := none) (sb_new (sbProg_http env) hr2) rfl ?_
    simp only [Heap.withObj, fr3.below p (by have := fr2.grows; omega), fr2.below p (by rw [s1]; exact hps), h1p]
    rw [← eH4, s1]
    refine ARun.callRet rA rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b102, Heap.withField, Heap.withObj, hApl, setIf_other (show 5 ≠ 0 by decide),
      setIf_self (show 0 < pfs.size by omega), RetTy.proj, sH2]
    refine ARun.callRet hap rfl ?_
    simp only [Heap.withField, Heap.withObj, h5p, setIf_other (show 5 ≠ 0 by decide),
      setIf_self (show 0 < pfs.size by omega), RetTy.proj]
    refine ARun.callRet (sb_length (sbProg_http env) hsb5 9767 (sbProg_http env).sbLengthSel) rfl ?_
    refine ARun.callRet (checkMax_runs env h5p (setIf_self (by simp; omega)) hsp5 hmax (by simpa using hok2)) rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst5])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst5, hx7, RetTy.proj, Heap.withObj, h5p]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b115]
    exact ARun.halt
  · intro a hap h2 h3; rw [get?_put_ne hap, honly a h2 h3]
  · have back : ∀ x, x < h.size → x ≠ p → x ≠ m →
        (H5.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
          (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xh)))).get? x = h1.get? x := fun x hx hxp hxm => by
      rw [get?_put_ne hxp, honly x (by omega) (by omega), kA x (by rw [sH4]; omega) hxp hxm, eH4, get?_put_ne hxp,
        fr3.below x (by omega), fr2.below x (by rw [s1]; exact hx)]
    have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
    have nmhb : m ≠ hb := by intro e; have := hB.fdata; rw [← e, hm] at this; cases this
    refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [back b (get?_lt hB.obj) (Ne.symm npb) nbm, e1]
    · rw [back hb (get?_lt hB.fdata) (Ne.symm nphb) (Ne.symm nmhb), e1]
  · exact hsb5.frame (by rw [get?_put_ne (by omega)]) (by rw [get?_put_ne (by omega)])
  · simp only [Heap.put]; rw [hfr5.statics, sA, st4.1]
  · simp only [Heap.put]; rw [hfr5.done, dA, st4.2.1]
  · simp only [Heap.put]; rw [hfr5.mirrors, mA, st4.2.2]
  · rw [size_put, hsz5]; have := gA; omega
  · intro a ha hap hab ham
    rw [get?_put_ne hap, honly a (by omega) (by omega), kA a (by rw [sH4]; omega) hap ham, k4 a ha hap hab]

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- (With the previous line in a builder of any capacity.) **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on a CR, with the field's line `cs`
    in the builder and the parser's map new: the line is filed (`addHeaderFromString`), the
    builder is a new one, the state becomes `HEADER_FOUND_CR_LF_CR` (static 11); the buffer moves
    past the CR. -/
theorem resumeOrSecondCR_cr2C (env : Env) {h : Heap} {p sbA va b hb m e0 f loc cap tb : Nat} {cs : List Nat}
    {pfs vs' fs mfs : Array Value} {S : I64} {MAX mc sz thr : I32} {pos lim off : Nat} {data : Array I32} {xcr : Ref}
    {idx L E : Nat} {d : Array Ref}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hpsz : 7 ≤ pfs.size)
    (hsb : SBC h sbA va cs cap) (hne : cs ≠ [])
    (hR : FieldReady h e0 f loc MAX) (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb)))
    (hm4 : mfs[4]? = some (.int sz)) (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int thr))
    (hthr : BitVec.slt thr sz = false) (hmsz : 7 ≤ mfs.size) (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 13)
    (hx11 : vs'[11]? = some (.ref xcr)) (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hpre : ∀ D, Rep D cs → AddPre D idx L E MAX S ∧
      d[((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom D 0 idx))).toNat]? = some .null) :
    ∃ h' HA D, Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      Rep D cs ∧ Filed2 HA (h.size + 4) p m tb (pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))) mfs mc sz S D idx L E d ∧
      h' = HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
        (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr))) ∧
      (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧ SB h' (h.size + 2) (h.size + 3) [] ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → a ≠ tb → h'.get? a = h.get? a) := by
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
  obtain ⟨hA, hemp⟩ := hpre D hRep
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
  have htbs := get?_lt htb
  have ntp : tb ≠ p := by intro e; rw [e, hP.obj] at htb; cases htb
  have ntb : tb ≠ b := by intro e; rw [e, hB.obj] at htb; cases htb
  have h4t : H4.get? tb = some (.rarr (.cls 3548) d) := by rw [k4 tb htbs ntp ntb]; exact htb
  obtain ⟨HA, rA, filed, sA, dA, mA, gA, kA⟩ := addHeaderFromString_more env hR4 h4p
    (by rw [setIf_other (by decide)]; exact hp4) (by rw [setIf_other (by decide)]; exact hP.size) h4m hm2 hm4 hm5 hm6 hthr hmsz
    h4t hd hemp hs4 hA.bv hA.colon hA.one hA.lt hA.name hA.cut hA.l1 hA.val hA.ok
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
    have back : ∀ x, x < h.size → x ≠ p → x ≠ m → x ≠ tb →
        (HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
          (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr)))).get? x = h1.get? x := fun x hx hxp hxm hxt => by
      rw [get?_put_ne hxp, kA x (by rw [sH4]; omega) hxp hxm hxt, eH4, get?_put_ne hxp, fr3.below x (by omega),
        fr2.below x (by rw [s1]; exact hx)]
    refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [back b hbl (Ne.symm npb) nbm (Ne.symm ntb), e1]
    · rw [back hb hhbl (Ne.symm nphb) (Ne.symm nmhb) (by intro e; have := hB.fdata; rw [e, htb] at this; cases this), e1]
  · have hsbm := sbMade_sb H2
    rw [sH2] at hsbm
    refine hsbm.frame ?_ ?_
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
  · simp only [Heap.put]; rw [sA, st4.1]
  · simp only [Heap.put]; rw [dA, st4.2.1]
  · simp only [Heap.put]; rw [mA, st4.2.2]
  · rw [size_put]; have := gA; omega
  · intro a ha hap hab ham hat
    rw [get?_put_ne hap, kA a (by rw [sH4]; omega) hap ham hat, k4 a ha hap hab]

/-! ### Comparing two names without regard to case (`StringLatin1.compareToCI`) -/

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- (The first line in a builder of any capacity, the second one of any length.) **The second field and the end of the head**: from `HEADER_FOUND_CR_LF` with the first field's
    line `cs1` in the builder and the parser's map new, on a buffer holding the second field's
    line (its first character, then `n2` more, no CR or LF among them), CR LF, CR LF, the
    parser's five steps (`resumeOrSecondCR`, `readResumeHeader`, `resumeOrLF`,
    `resumeOrSecondCR`, `resumeOrEndHeaders`) file both fields and leave the parser `FINISHED`,
    with no map and as its headers an `HttpHeaders` with the two fields: the field of the lower
    bucket of the map's table first. The names are to differ (`hpair`), and to hash to different
    buckets of a table of 16. -/
theorem fieldsTwo_runsC (env : Env) {h : Heap} {p sbA va b hb m e0 f loc cmp noh filt mo mt mu ia cap1 : Nat} {cs1 : List Nat}
    {pos lim off n2 idx1 L1 E1 idx2 L2 E2 : Nat} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64}
    {MAX mc : I32} {x7 x8 x9 x10 xcr fin xE : Ref}
    (hR : FieldReady h e0 f loc MAX) (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size)
    (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hx7 : vs[7]? = some (.ref x7)) (hx8 : vs[8]? = some (.ref x8)) (hx9 : vs[9]? = some (.ref x9))
    (hx10 : vs[10]? = some (.ref x10)) (h89 : x8 ≠ x9) (hx11 : vs[11]? = some (.ref xcr)) (hfin : vs[12]? = some (.ref fin))
    (hsb : SBC h sbA va cs1 cap1) (hcs1 : cs1 ≠ []) (hrG : SBGrowReady h)
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hOf : OfReady h e0 cmp noh) (a1 : h.started 12763 = true) (a2 : h.started 2251 = true)
    (a3 : h.started 11886 = true) (a4 : h.started 3417 = true) (a5 : h.started 3582 = true)
    (a6 : h.started 3588 = true) (a7 : h.started 3424 = true) (a8 : h.started 2322 = true)
    (a9 : h.started 3745 = true) (a10 : h.started 3440 = true) (a11 : h.started 3467 = true)
    (hLR : LatinReady h ia) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hX : EmptyIs h xE) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo)
    (hmt : h.mirrors.lookup (.cls 3742) = some mt) (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu)
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null)) (hm4 : mfs[4]? = some (.int 0#32))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32)) (hmsz : 8 ≤ mfs.size)
    (hB : BufAt h b hb fs pos lim off data) (hroom : pos + n2 + 4 < lim)
    (hc1 : ubyte data (pos + off) ≠ 13 ∧ ubyte data (pos + off) ≠ 10 ∧ ubyte data (pos + off) ≠ 32 ∧ ubyte data (pos + off) ≠ 9)
    (hline : ∀ i < n2, ubyte data (pos + 1 + off + i) ≠ 13 ∧ ubyte data (pos + 1 + off + i) ≠ 10)
    (hcr : ubyte data (pos + 1 + off + n2) = 13) (hlf : ubyte data (pos + n2 + 2 + off) = 10)
    (hcr2 : ubyte data (pos + n2 + 3 + off) = 13) (hlf2 : ubyte data (pos + n2 + 4 + off) = 10)
    (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hpre1 : ∀ D, Rep D cs1 → AddPre D idx1 L1 E1 MAX S)
    (hok2 : MaxOK MAX (grown S idx1 (E1 - L1)) (BitVec.ofNat 32 1)) (hbig2 : 4 * (17 + n2) + 2 ≤ softMax)
    (hM2 : (n2 : Int) ≤ (readMax MAX (grown S idx1 (E1 - L1)) 1).toInt)
    (hpre2 : ∀ D, Rep D (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) →
      AddPre D idx2 L2 E2 MAX (grown S idx1 (E1 - L1)))
    (hpair : ∀ D1 D2, Rep D1 cs1 → Rep D2 (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) →
      bucketOf D1 idx1 ≠ bucketOf D2 idx2 ∧
      ∃ kk, kk < idx1 ∧ kk < idx2 ∧ (∀ i < kk, ubyte D1 i = ubyte D2 i) ∧ ubyte D1 kk ≠ ubyte D2 kk) :
    ∃ g4 g5 g6 g7 g8,
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none g4) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] g4) (.returned none g5) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrLF».id) [.ref (.addr p), .ref (.addr b)] g5) (.returned none g6) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] g6) (.returned none g7) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrEndHeaders».id) [.ref (.addr p), .ref (.addr b)] g7) (.returned none g8) ∧
      (∃ pf4 fs4', g4.get? p = some (.obj 12176 pf4) ∧ pf4[6]? = some (.ref x7) ∧ BufAt g4 b hb fs4' (pos + 1) lim off data) ∧
      (∃ pf5 fs5', g5.get? p = some (.obj 12176 pf5) ∧ pf5[6]? = some (.ref x8) ∧
        BufAt g5 b hb fs5' (pos + n2 + 2) lim off data) ∧
      (∃ pf6 fs6', g6.get? p = some (.obj 12176 pf6) ∧ pf6[6]? = some (.ref x10) ∧
        BufAt g6 b hb fs6' (pos + n2 + 3) lim off data) ∧
      (∃ pf7 fs7', g7.get? p = some (.obj 12176 pf7) ∧ pf7[6]? = some (.ref xcr) ∧
        BufAt g7 b hb fs7' (pos + n2 + 4) lim off data) ∧
      (∀ a sfs, h.get? a = some (.obj 12181 sfs) → g4.get? a = some (.obj 12181 sfs) ∧ g5.get? a = some (.obj 12181 sfs) ∧
        g6.get? a = some (.obj 12181 sfs) ∧ g7.get? a = some (.obj 12181 sfs) ∧ g8.get? a = some (.obj 12181 sfs)) ∧
      ∃ pf hh k1 k2 D1 D2, g8.get? p = some (.obj 12176 pf) ∧ pf[1]? = pfs[1]? ∧ pf[2]? = pfs[2]? ∧
        pf[3]? = some (.ref (.addr hh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = some (.ref fin) ∧
        Rep D1 cs1 ∧ Rep D2 (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) ∧
        (∃ ka kb left, ((bucketOf D1 idx1 < bucketOf D2 idx2 ∧ ka = k1 ∧ kb = k2) ∨
            (bucketOf D2 idx2 < bucketOf D1 idx1 ∧ ka = k2 ∧ kb = k1)) ∧ TwoHeader g8 hh ka (ka + 4) kb (kb + 4) left xE) ∧
        StrFields g8 k1 (k1 + 1) 0#32 (Specs.JDKSubstring.ranged D1 0 idx1) ∧
        StrFields g8 (k1 + 4) (k1 + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D1 (idx1 + 1) D1.size) L1 E1) ∧
        StrFields g8 k2 (k2 + 1) 0#32 (Specs.JDKSubstring.ranged D2 0 idx2) ∧
        StrFields g8 (k2 + 4) (k2 + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D2 (idx2 + 1) D2.size) L2 E2) ∧
        (∃ fs', BufAt g8 b hb fs' (pos + n2 + 5) lim off data) ∧
        (∀ a o, h.get? a = some o → a ≠ p → a ≠ b → a ≠ m → g8.get? a = some o) ∧ g8.statics = h.statics := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  obtain ⟨npb, nbs, nbv, nhs, nhv⟩ := hne'
  have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
  have hps := get?_lt hP.obj
  have hbl := get?_lt hB.obj
  have hhbl := get?_lt hB.fdata
  have hml := get?_lt hm
  have npm : p ≠ m := ne_obj hP.obj hm (by decide)
  have nbm : b ≠ m := ne_obj hB.obj hm (by decide)
  have nhm : hb ≠ m := by intro e; have := hB.fdata; rw [e, hm] at this; cases this
  -- (1) the first character of the second line: the first field is filed
  obtain ⟨g4, HA, D1, r4, hRep1, filed1, g4p, g4k, ⟨fs4, hB4⟩, sb4, st4, dn4, mi4, gr4, k4⟩ :=
    resumeOrSecondCR_charC env hP hp4 hpsz hsb hcs1 hR hm hm2 hm4 hm5 hm6 hmsz hB (by omega) hc1 hx7
      ⟨npb, nbs, nbv, nhs, nhv⟩ hpre1 hok2
  have hA1 := hpre1 D1 hRep1
  have hso4 : ∀ c, g4.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st4]
  have P4 : Parser g4 p (h.size + 2) (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx1 (E1 - L1)))).setIfInBounds 6 (.ref x7)) (grown S idx1 (E1 - L1)) MAX vs := by
    refine ⟨g4p, ?_, ?_, ⟨ws, by rw [hso4]; exact hsp, hmax, D0, hD, hD0⟩, by rw [hso4]; exact hP.st⟩
    · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by omega)
    · rw [setIf_other (by decide)]; exact setIf_self (by simp; omega)
  have hr4 : SBReady g4 := hR.sb.of_statics st4 dn4
  have hsz4 : ∀ a o, HA.get? a = some o → a ≠ p → a ≠ h.size + 2 → a ≠ h.size + 3 → a < g4.size :=
    fun a o ha h1 h2 h3 => get?_lt ((g4k a h1 h2 h3).trans ha)
  -- (2) the rest of the second line, to its CR
  obtain ⟨g5, r5, af5, ⟨v5, c5, sb5, hv5, hc5⟩, ⟨fs5, hB5⟩, s5, d5, o5, gr5, m5, -⟩ := readResumeHeaderC (n := n2) env
    (hrG.of_statics st4 dn4) P4 hx8 sb4.toSBC hB4
    ⟨npb, nphb, by omega, by omega, by omega, by omega⟩ hline hcr (by omega) (by simp; unfold softMax at hbig2; omega)
    (by simpa using hM2)
  have nbv5 : b ≠ v5 := by rcases hv5 with e | e <;> have := gr4 <;> omega
  have nhv5 : hb ≠ v5 := by rcases hv5 with e | e <;> have := gr4 <;> omega
  have P5 := P4.after af5 s5
  -- (3) its LF
  obtain ⟨g6, r6, af6, sb6, ⟨fs6, hB6⟩, s6, d6, o6, m6, -⟩ := resumeOrLF_lfC env P5 (setIf_self (by simp; omega)) hx9 h89 hx10
    sb5 hB5 (by omega) (by rw [show pos + 1 + n2 + 1 + off = pos + n2 + 2 + off by omega]; exact hlf)
    ⟨npb, nphb, by omega, nbv5⟩
  have P6 := P5.after af6 s6
  simp only [After] at af6
  simp only [setIf_twice] at P6 af6
  -- (4) the CR after it: the second field is filed, into the first's table
  have kHA6 : ∀ a, a < g4.size → a ≠ p → a ≠ b → a ≠ h.size + 2 → a ≠ h.size + 3 → g6.get? a = HA.get? a :=
    fun a hs hap hab h2 h3 => by rw [o6 a hap hab, o5 a hs hap hab h2 h3, g4k a hap h2 h3]
  have kh6 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → g6.get? a = h.get? a := fun a ha hap hab ham => by
    rw [o6 a hap hab, o5 a (by omega) hap hab (by omega) (by omega), k4 a ha hap hab ham]
  have hR6 : FieldReady g6 e0 f loc MAX := hR.keep3 hP.obj hB.obj hm (s6.trans (s5.trans st4)) (d6.trans (d5.trans dn4)) kh6
  have hm6' : g6.get? m = some (.obj 3539 (mapAfter mfs (h.size + 4 + 6) mc)) := by
    rw [kHA6 m (by omega) (Ne.symm npm) (Ne.symm nbm) (by omega) (by omega)]; exact filed1.map
  have htb6 : g6.get? (h.size + 4 + 6) = some (.rarr (.cls 3548) ((Array.replicate 16 .null).setIfInBounds
      (bucketOf D1 idx1) (.addr (h.size + 4 + 8)))) := by
    rw [kHA6 _ (hsz4 _ _ filed1.table (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)]; exact filed1.table
  have M2 : (mapAfter mfs (h.size + 4 + 6) mc)[2]? = some (.ref (.addr (h.size + 4 + 6))) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have M4 : (mapAfter mfs (h.size + 4 + 6) mc)[4]? = some (.int (0#32 + 1#32)) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have M5 : (mapAfter mfs (h.size + 4 + 6) mc)[5]? = some (.int (mc + 1#32)) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have M6 : (mapAfter mfs (h.size + 4 + 6) mc)[6]? = some (.int 12#32) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have hpre2' : ∀ D, Rep D ([ubyte data (pos + off)] ++ headerFrom data (pos + 1 + off) n2) →
      AddPre D idx2 L2 E2 MAX (grown S idx1 (E1 - L1)) ∧
      ((Array.replicate 16 Ref.null).setIfInBounds (bucketOf D1 idx1) (.addr (h.size + 4 + 8)))[
        ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom D 0 idx2))).toNat]? = some .null := by
    intro D hD
    have hD' : Rep D (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) := by simpa using hD
    refine ⟨hpre2 D hD', ?_⟩
    have hlt := and15_lt (spread (hashFrom 0#32 (lineFrom D 0 idx2)))
    rw [Array.getElem?_setIfInBounds_ne (hpair D1 D hRep1 hD').1, Array.getElem?_replicate]
    simp only [hlt, ↓reduceIte]
  obtain ⟨g7, HA2, D2, r7, hRep2, filed2, eg7, ⟨fs7, hB7⟩, sb7, s7, d7, mi7, gr7, k7⟩ :=
    resumeOrSecondCR_cr2C env P6 (by (repeat rw [setIf_other (by decide)]); exact hp4)
      (by simp; omega) sb6 (by simp) hR6 hm6' M2 M4 M5 M6 (by decide) (by simp [mapAfter]; omega) htb6 (by simp) hB6
      (by omega) (by rw [show pos + 1 + n2 + 1 + 1 + off = pos + n2 + 3 + off by omega]; exact hcr2) hx11
      ⟨npb, by omega, nbv5, by omega, nhv5⟩ hpre2'
  have hRep2' : Rep D2 (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) := by simpa using hRep2
  have hA2 := hpre2 D2 hRep2'
  obtain ⟨hne12, kk, hk1, hk2, heq, hdiff⟩ := hpair D1 D2 hRep1 hRep2'
  -- (5) what the last step needs: both fields, the classes
  have kA2 : ∀ a, a ≠ p → g7.get? a = HA2.get? a := fun a hap => by rw [eg7, get?_put_ne hap]
  have fwd1 : ∀ a o, HA.get? a = some o → h.size + 4 ≤ a → a ≠ h.size + 4 + 6 → HA2.get? a = some o := by
    intro a o ha h4 h6
    have e6 : g6.get? a = some o := by
      rw [kHA6 a (hsz4 a o ha (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)]; exact ha
    rw [← kA2 a (by omega), k7 a (get?_lt e6) (by omega) (by omega) (by omega) h6]; exact e6
  have sfw1 : ∀ {a va' : Nat} {dd : Array I32}, StrFields HA a va' 0#32 dd → h.size + 4 ≤ a → h.size + 4 ≤ va' →
      a ≠ h.size + 4 + 6 → va' ≠ h.size + 4 + 6 → StrFields HA2 a va' 0#32 dd := by
    intro a va' dd hf' h1 h2 h3 h4
    obtain ⟨ffs', fo, f0', f1'⟩ := hf'.obj
    exact ⟨⟨ffs', fwd1 a _ fo h1 h3, f0', f1'⟩, fwd1 va' _ hf'.arr h2 h4, hf'.coder01, hf'.small, hf'.even⟩
  have back : ∀ a o, h.get? a = some o → a ≠ p → a ≠ b → a ≠ m → HA2.get? a = some o := by
    intro a o ha hap hab ham
    have e6 : g6.get? a = some o := by rw [kh6 a (get?_lt ha) hap hab ham]; exact ha
    rw [← kA2 a hap, k7 a (get?_lt e6) hap hab ham (by have := get?_lt ha; omega)]; exact e6
  have stA2 : HA2.statics = h.statics := by have := s7; rw [eg7] at this; exact this.trans (s6.trans (s5.trans st4))
  have dnA2 : HA2.done = h.done := by have := d7; rw [eg7] at this; exact this.trans (d6.trans (d5.trans dn4))
  have miA2 : HA2.mirrors = h.mirrors := by have := mi7; rw [eg7] at this; exact this.trans (m6.trans (m5.trans mi4))
  have stdA : ∀ c, HA2.started c = h.started c := fun c => started_of stA2 dnA2 c
  have soA : ∀ c, HA2.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stA2]
  have hOfA : OfReady HA2 e0 cmp noh := by
    obtain ⟨r1', r2', ⟨svs, s1', s2'⟩, ⟨lws, l1, l2, l3⟩, r5', ⟨hvs', v1, v2⟩⟩ := hOf
    exact ⟨by rw [stdA]; exact r1', by rw [stdA]; exact r2', ⟨svs, by rw [soA]; exact s1', s2'⟩,
      ⟨lws, by rw [soA]; exact l1, l2, back e0 _ l3 (ne_rarr l3 hP.obj) (ne_rarr l3 hB.obj) (ne_rarr l3 hm)⟩,
      by rw [stdA]; exact r5', ⟨hvs', by rw [soA]; exact v1, v2⟩⟩
  have hLRA : LatinReady HA2 ia := by
    obtain ⟨l1, l2, lvs, lfs, l3, l4, l5⟩ := hLR
    exact ⟨by rw [stdA]; exact l1, by rw [stdA]; exact l2, lvs, lfs, by rw [soA]; exact l3, l4,
      back ia _ l5 (ne_obj l5 hP.obj (by decide)) (ne_obj l5 hB.obj (by decide)) (ne_obj l5 hm (by decide))⟩
  obtain ⟨left, hcase⟩ := twoReady_of_filed2 (n1 := h.size + 4) (H := HA2)
    (fwd1 _ _ filed1.node (by omega) (by omega)) (sfw1 filed1.name (by omega) (by omega) (by omega) (by omega))
    (fwd1 _ _ filed1.list (by omega) (by omega)) (fwd1 _ _ filed1.elems (by omega) (by omega))
    (sfw1 filed1.value (by omega) (by omega) (by omega) (by omega)) filed2 (by omega) hA1 hA2 hne12 hk1 hk2 heq hdiff
    hOfA (by rw [stdA]; exact a1) (by rw [stdA]; exact a2) (by rw [stdA]; exact a3)
    (by rw [stdA]; exact a4) (by rw [stdA]; exact a5) (by rw [stdA]; exact a6) (by rw [stdA]; exact a7)
    (by rw [stdA]; exact a8) (by rw [stdA]; exact a9) (by rw [stdA]; exact a10) (by rw [stdA]; exact a11)
    (hR.sb.of_statics stA2 dnA2).str hLRA
    (back filt _ hf (ne_obj hf hP.obj (by decide)) (ne_obj hf hB.obj (by decide)) (ne_obj hf hm (by decide)))
    (back cmp _ hc (ne_obj hc hP.obj (by decide)) (ne_obj hc hB.obj (by decide)) (ne_obj hc hm (by decide)))
    (by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [soA]; exact x1, x2⟩)
    (by rw [miA2]; exact hmo) (by rw [miA2]; exact hmt) (by rw [miA2]; exact hmu) hne
  obtain ⟨ka, kb, hord, hT⟩ : ∃ ka kb, ((bucketOf D1 idx1 < bucketOf D2 idx2 ∧ ka = h.size + 4 ∧ kb = g6.size + 4) ∨
      (bucketOf D2 idx2 < bucketOf D1 idx1 ∧ ka = g6.size + 4 ∧ kb = h.size + 4)) ∧
      TwoReady HA2 m filt ka (ka + 4) kb (kb + 4) left xE := by
    rcases hcase with ⟨hlt, hT⟩ | ⟨hgt, hT⟩
    · exact ⟨_, _, Or.inl ⟨hlt, rfl, rfl⟩, hT⟩
    · exact ⟨_, _, Or.inr ⟨hgt, rfl, rfl⟩, hT⟩
  have hbA2 : HA2.get? b = some (.obj 2935 fs7) := by rw [← kA2 b (Ne.symm npb)]; exact hB7.obj
  have hO7 := hT.keep (h' := g7) (by rw [eg7]; rfl) (by rw [eg7]; rfl) (by rw [eg7]; rfl)
    (fun a _ hap _ => kA2 a hap) filed2.parser hbA2
  -- (6) the final LF
  have hso7 : ∀ c, g7.staticsOf? c = h.staticsOf? c := fun c => by
    rw [eg7]; simp only [Heap.staticsOf?]; exact congrArg (fun st => st.lookup c) stA2
  have hpA := get?_lt filed2.parser
  have P7 : Parser g7 p (g6.size + 2) ((((((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx1 (E1 - L1)))).setIfInBounds 6 (.ref x10)).setIfInBounds 0 (.ref (.addr (g6.size + 2)))).setIfInBounds 5
      (.long (grown (grown S idx1 (E1 - L1)) idx2 (E2 - L2)))).setIfInBounds 6 (.ref xcr))
      (grown (grown S idx1 (E1 - L1)) idx2 (E2 - L2)) MAX vs := by
    refine ⟨by rw [eg7]; exact get?_put_self hpA, ?_, ?_, ⟨ws, by rw [hso7]; exact hsp, hmax, D0, hD, hD0⟩,
      by rw [hso7]; exact hP.st⟩
    · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp; omega)
    · rw [setIf_other (by decide)]; exact setIf_self (by simp; omega)
  obtain ⟨g8, hh, r8, g8p, oh, ⟨fs8, hB8⟩, s8, d8, k8⟩ := resumeOrEndHeaders_lf2 env P7
    (by (repeat rw [setIf_other (by decide)]); exact hp4) hfin (by rw [hso7]; exact hU) hU10 hO7 hB7 (by omega)
    (by rw [show pos + 1 + n2 + 1 + 1 + 1 + off = pos + n2 + 4 + off by omega]; exact hlf2) npb
  have sfw8 : ∀ {a va' : Nat} {dd : Array I32}, StrFields HA2 a va' 0#32 dd → StrFields g8 a va' 0#32 dd := by
    intro a va' dd hf'
    obtain ⟨ffs', fo, f0', f1'⟩ := hf'.obj
    have go : ∀ x o, HA2.get? x = some o → x ≠ p → x ≠ b → g8.get? x = some o := fun x o hx hxp hxb => by
      have e7 : g7.get? x = some o := by rw [kA2 x hxp]; exact hx
      rw [k8 x (get?_lt e7) hxp hxb]; exact e7
    exact ⟨⟨ffs', go a _ fo (ne_obj fo filed2.parser (by decide)) (ne_obj fo hbA2 (by decide)), f0', f1'⟩,
      go va' _ hf'.arr (ne_iarr hf'.arr filed2.parser) (ne_iarr hf'.arr hbA2), hf'.coder01, hf'.small, hf'.even⟩
  have st12181 : ∀ a sfs, h.get? a = some (.obj 12181 sfs) → g4.get? a = some (.obj 12181 sfs) ∧
      g5.get? a = some (.obj 12181 sfs) ∧ g6.get? a = some (.obj 12181 sfs) ∧ g7.get? a = some (.obj 12181 sfs) ∧
      g8.get? a = some (.obj 12181 sfs) := by
    intro a sfs ha
    have hal := get?_lt ha
    have hap : a ≠ p := ne_obj ha hP.obj (by decide)
    have hab : a ≠ b := ne_obj ha hB.obj (by decide)
    have ham : a ≠ m := ne_obj ha hm (by decide)
    have e4 : g4.get? a = some (.obj 12181 sfs) := by rw [k4 a hal hap hab ham]; exact ha
    have e5 : g5.get? a = some (.obj 12181 sfs) := by rw [o5 a (by omega) hap hab (by omega) (by omega)]; exact e4
    have e6 : g6.get? a = some (.obj 12181 sfs) := by rw [o6 a hap hab]; exact e5
    have e7 : g7.get? a = some (.obj 12181 sfs) := by rw [kA2 a hap]; exact back a _ ha hap hab ham
    exact ⟨e4, e5, e6, e7, by rw [k8 a (get?_lt e7) hap hab]; exact e7⟩
  refine ⟨g4, g5, g6, g7, g8, r4, r5, r6, r7, r8, ⟨_, _, g4p, setIf_self (by simp; omega), hB4⟩,
    ⟨_, _, af5, setIf_self (by simp; omega), by rw [show pos + n2 + 2 = pos + 1 + n2 + 1 by omega]; exact hB5⟩,
    ⟨_, _, af6, setIf_self (by simp; omega), by rw [show pos + n2 + 3 = pos + 1 + n2 + 1 + 1 by omega]; exact hB6⟩,
    ⟨_, _, P7.obj, setIf_self (by simp; omega), by rw [show pos + n2 + 4 = pos + 1 + n2 + 1 + 1 + 1 by omega]; exact hB7⟩,
    st12181, _, hh, h.size + 4, g6.size + 4, D1, D2, g8p, ?_, ?_, ?_, ?_, ?_,
    hRep1, hRep2', ⟨ka, kb, left, hord, oh⟩, sfw8 (sfw1 filed1.name (by omega) (by omega) (by omega) (by omega)),
    sfw8 (sfw1 filed1.value (by omega) (by omega) (by omega) (by omega)), sfw8 filed2.name, sfw8 filed2.value,
    ⟨fs8, by rw [show pos + n2 + 5 = pos + 1 + n2 + 1 + 1 + 1 + 1 by omega]; exact hB8⟩, ?_, ?_⟩
  · repeat rw [setIf_other (by decide)]
  · repeat rw [setIf_other (by decide)]
  · rw [setIf_other (by decide)]; exact setIf_self (by simp; omega)
  · exact setIf_self (by simp; omega)
  · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp; omega)
  · intro a o ha hap hab ham
    have e7 : g7.get? a = some o := by rw [kA2 a hap]; exact back a o ha hap hab ham
    rw [k8 a (get?_lt e7) hap hab]; exact e7
  · rw [s8, eg7]; exact stA2

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`parse(input)` of a head with two fields, its lines of any length** (as `parse_twoFields`; the
    builders grow as the lines are read). **`parse(input)`** (virtual) on a whole head with **two header fields**, from `INITIAL`: as
    `parse_oneField`, with a second field's line after the first's CR LF. It returns true; the
    parser is `FINISHED` with the status line and code, no map, and as its headers an
    `HttpHeaders` with both fields (`TwoHeader`, the field of the lower bucket at the root); the
    buffer is past the head. The names are to differ and to fall in different buckets
    (`hpair`). -/
theorem parse_twoFieldsLong (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu ia : Nat}
    {pos lim off n0 n n2 idx L E idx2 L2 E2 : Nat} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64} {MAX mc : I32}
    {xE : Ref}
    (hrD : DigitReady h) (hl : LitOK h) (hR : FieldReady h e0 f loc MAX)
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hOf : OfReady h e0 cmp noh) (a1 : h.started 12763 = true) (a2 : h.started 2251 = true)
    (a3 : h.started 11886 = true) (a4 : h.started 3417 = true) (a5 : h.started 3582 = true)
    (a6 : h.started 3588 = true) (a7 : h.started 3424 = true) (a8 : h.started 2322 = true)
    (a9 : h.started 3745 = true) (a10 : h.started 3440 = true) (a11 : h.started 3467 = true)
    (hLR : LatinReady h ia) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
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
    -- the second field's line: its first character, n2 more, CR LF; then CR LF
    (hc1 : ubyte data (pos + n0 + n + 5 + off) ≠ 13 ∧ ubyte data (pos + n0 + n + 5 + off) ≠ 10 ∧ ubyte data (pos + n0 + n + 5 + off) ≠ 32 ∧
      ubyte data (pos + n0 + n + 5 + off) ≠ 9)
    (hline2 : ∀ i < n2, ubyte data (pos + n0 + n + 5 + 1 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + n + 5 + 1 + off + i) ≠ 10)
    (hcr2 : ubyte data (pos + n0 + n + 5 + 1 + off + n2) = 13) (hlf2 : ubyte data (pos + n0 + n + 5 + n2 + 2 + off) = 10)
    (hcr3 : ubyte data (pos + n0 + n + 5 + n2 + 3 + off) = 13) (hlf3 : ubyte data (pos + n0 + n + 5 + n2 + 4 + off) = 10)
    (hroom : pos + n0 + n + n2 + 9 < lim) (hbigH : 4 * (17 + n) + 2 ≤ softMax) (hrG : SBGrowReady h)
    (hok : MaxOK MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1).toInt)
    (hfield : ∀ D, Rep D (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) → AddPre D idx L E MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)))
    (hok2 : MaxOK MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)) (BitVec.ofNat 32 1)) (hbig2 : 4 * (17 + n2) + 2 ≤ softMax)
    (hM2 : (n2 : Int) ≤ (readMax MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)) 1).toInt)
    (hfield2 : ∀ D, Rep D (ubyte data (pos + n0 + n + 5 + off) :: headerFrom data (pos + n0 + n + 5 + 1 + off) n2) → AddPre D idx2 L2 E2 MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)))
    (hpair : ∀ D1 D2, Rep D1 (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) → Rep D2 (ubyte data (pos + n0 + n + 5 + off) :: headerFrom data (pos + n0 + n + 5 + 1 + off) n2) →
      bucketOf D1 idx ≠ bucketOf D2 idx2 ∧
      ∃ kk, kk < idx ∧ kk < idx2 ∧ (∀ i < kk, ubyte D1 i = ubyte D2 i) ∧ ubyte D1 kk ≠ ubyte D2 kk) :
    ∃ h' pf S1 va1 d1 hh k1 k2 D1 D2, Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.returned (some (.int (1#32 &&& 1#32))) h') ∧
      h'.get? p = some (.obj 12176 pf) ∧ pf[1]? = some (.ref (.addr S1)) ∧
      StrFields h' S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = lineFrom data (pos + off) n0 ∧
      pf[2]? = some (.int (BitVec.ofNat 32 (decVal (((lineFrom data (pos + off) n0).drop 9).take 3)))) ∧
      pf[3]? = some (.ref (.addr hh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = vs[12]? ∧
      Rep D1 (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) ∧ Rep D2 (ubyte data (pos + n0 + n + 5 + off) :: headerFrom data (pos + n0 + n + 5 + 1 + off) n2) ∧
      (∃ ka kb left, ((bucketOf D1 idx < bucketOf D2 idx2 ∧ ka = k1 ∧ kb = k2) ∨
          (bucketOf D2 idx2 < bucketOf D1 idx ∧ ka = k2 ∧ kb = k1)) ∧ TwoHeader h' hh ka (ka + 4) kb (kb + 4) left xE) ∧
      StrFields h' k1 (k1 + 1) 0#32 (Specs.JDKSubstring.ranged D1 0 idx) ∧
      StrFields h' (k1 + 4) (k1 + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D1 (idx + 1) D1.size) L E) ∧
      StrFields h' k2 (k2 + 1) 0#32 (Specs.JDKSubstring.ranged D2 0 idx2) ∧
      StrFields h' (k2 + 4) (k2 + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D2 (idx2 + 1) D2.size) L2 E2) ∧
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
  obtain ⟨H5, r5, af5, sb5, ⟨fs5, B5⟩, st5, dn5, o5, mi5, -⟩ := resumeOrLF_lfC env hP4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v9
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
  have mi5' : H5.mirrors = h.mirrors := by rw [mi5, mi4, mi3, k2.mirrors, mi1, eH0]; exact iM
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
  simp only [List.nil_append, List.singleton_append, e2, e3] at sb5
  -- (7) the readiness facts, after the first line
  have stdg : ∀ c, H5.started c = h.started c := fun c => started_of st5' dn5' c
  have sog : ∀ c, H5.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st5']
  have kept5 : ∀ a o, h.get? a = some o → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H5.get? a = some o :=
    fun a o ha hap hab has hav => by rw [kh5 a (get?_lt ha) hap hab has hav]; exact ha
  have hOf5 : OfReady H5 e0 cmp noh := by
    obtain ⟨r1', r2', ⟨svs, s1', s2'⟩, ⟨lws, l1, l2, l3⟩, r5', ⟨hvs', v1', v2'⟩⟩ := hOf
    exact ⟨by rw [stdg]; exact r1', by rw [stdg]; exact r2', ⟨svs, by rw [sog]; exact s1', s2'⟩,
      ⟨lws, by rw [sog]; exact l1, l2, kept5 e0 _ l3 (ne_rarr l3 hP.obj) (ne_rarr l3 hB.obj) (ne_rarr l3 sbo)
        (by intro e; rw [e, sbv] at l3; cases l3)⟩,
      by rw [stdg]; exact r5', ⟨hvs', by rw [sog]; exact v1', v2'⟩⟩
  have hLR5 : LatinReady H5 ia := by
    obtain ⟨l1, l2, lvs, lfs, l3, l4, l5⟩ := hLR
    exact ⟨by rw [stdg]; exact l1, by rw [stdg]; exact l2, lvs, lfs, by rw [sog]; exact l3, l4,
      kept5 ia _ l5 (ne_obj l5 hP.obj (by decide)) (ne_obj l5 hB.obj (by decide)) (ne_obj l5 sbo (by decide))
        (by intro e; rw [e, sbv] at l5; cases l5)⟩
  have g5f : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 → c ≠ 2314 →
      H5.get? a = some (.obj c fs') := fun ha h1 h2 h3 =>
    kept5 _ _ ha (ne_obj ha hP.obj h1) (ne_obj ha hB.obj h2) (ne_obj ha sbo h3) (by intro e; rw [e, sbv] at ha; cases ha)
  rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 = pos + n0 + n + 5 by omega] at B5
  -- (8) the second field, and the end of the head
  obtain ⟨g4, g5, g6, g7, g8, r6, r7, r8, r9, r10, ⟨pf4, _, g4p, g4p6, B6⟩, ⟨pf5, _, g5p, g5p6, B7⟩, ⟨pf6, _, g6p, g6p6, B8⟩,
    ⟨pf7, _, g7p, g7p6, B9⟩, st12181, pf, hh, kn1, kn2, D1, D2, g8p, pf1, pf2, pf3, pf4', pf6', hRep1, hRep2, hTH, n1s, v1s,
    n2s, v2s, ⟨fs10, B10⟩, back8, st8⟩ := fieldsTwo_runsC (pos := pos + n0 + n + 5) (n2 := n2) env hR5 hP5
      (by simp only [Array.size_setIfInBounds, sz2]; omega)
      (by rw [setIf_other (by decide), f2_4, setIf_other (by decide), setIf_other (by decide)]; exact hp4)
      v7 v8 v9 v10 (by simpa using n89) v11 v12 sb5 (by simp) (hrG.of_statics st5' dn5') (by rw [sog]; exact hU) hU10 hOf5
      (by rw [stdg]; exact a1) (by rw [stdg]; exact a2) (by rw [stdg]; exact a3)
      (by rw [stdg]; exact a4) (by rw [stdg]; exact a5) (by rw [stdg]; exact a6) (by rw [stdg]; exact a7)
      (by rw [stdg]; exact a8) (by rw [stdg]; exact a9) (by rw [stdg]; exact a10) (by rw [stdg]; exact a11) hLR5
      (g5f hf (by decide) (by decide) (by decide)) (g5f hc (by decide) (by decide) (by decide))
      (by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [sog]; exact x1, x2⟩)
      (by rw [mi5']; exact hmo) (by rw [mi5']; exact hmt) (by rw [mi5']; exact hmu) hne hm5' hm2 hm4 hm5 hm6 hmsz B5
      (by omega) hc1 hline2 hcr2 hlf2 hcr3 hlf3 ⟨npb, nbn, nbv4, nhn, nhv4⟩ hfield hok2 hbig2 hM2 hfield2 hpair
  -- the states at the last heaps
  have hS6 : StatesOK g4 vs := hS5.keep (fun a fs ha => (st12181 a fs ha).1)
  have hS7 : StatesOK g5 vs := hS5.keep (fun a fs ha => (st12181 a fs ha).2.1)
  have hS8 : StatesOK g6 vs := hS5.keep (fun a fs ha => (st12181 a fs ha).2.2.1)
  have hS9 : StatesOK g7 vs := hS5.keep (fun a fs ha => (st12181 a fs ha).2.2.2.1)
  have hS10 : StatesOK g8 vs := hS5.keep (fun a fs ha => (st12181 a fs ha).2.2.2.2)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1''⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q7, o7', k7'⟩ := hS3.at (by omega) v7
  obtain ⟨q8, o8', k8'⟩ := hS4.at (by omega) v8
  obtain ⟨q10, o10', k10'⟩ := hS5.at (by omega) v10
  obtain ⟨r7', p7', j7'⟩ := hS6.at (by omega) v7
  obtain ⟨r8', p8', j8'⟩ := hS7.at (by omega) v8
  obtain ⟨r10', p10', j10'⟩ := hS8.at (by omega) v10
  obtain ⟨r11', p11', j11'⟩ := hS9.at (by omega) v11
  obtain ⟨r12', p12', j12'⟩ := hS10.at (by omega) v12
  have so8 : g8.staticsOf? 12181 = some vs := by simp only [Heap.staticsOf?, st8]; rw [← Heap.staticsOf?, sog]; exact hP.st
  -- the status line's string, kept from H2
  obtain ⟨sfs, so, sf0, sf1⟩ := hsf2.obj
  have hm2' : H2.get? m = some (.obj 3539 mfs) := by
    obtain ⟨o, ho⟩ := ex m hml
    rw [k2.objs m (get?_lt ((kh1 m hml nmp nmb nms nmv).trans ho)) nmp nmb, kh1 m hml nmp nmb nms nmv]; exact hm
  have back : ∀ a o, H2.get? a = some o → a ≠ p → a ≠ b → a ≠ nsb → a ≠ nva → a ≠ m → g8.get? a = some o := by
    intro a o ha hap hab han hav ham
    have e3' : H3.get? a = some o := by rw [o3 a hap hab han hav]; exact ha
    have e4' : H4.get? a = some o := by rw [o4 a (get?_lt e3') hap hab han hav]; exact e3'
    have e5' : H5.get? a = some o := by rw [o5 a hap hab]; exact e4'
    exact back8 a o e5' hap hab ham
  have nSn : S1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj so o (by decide)
  have nSv : S1 ≠ nva := by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at so; cases so
  have nvn : va1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; intro e; have := hsf2.arr; rw [e, o] at this; cases this
  have nvv : va1 ≠ nva := by
    obtain ⟨dd, o, hdd, _⟩ := hsb2.arr; intro e; have hx := hsf2.arr; rw [e, o] at hx; simp at hx
    have hl1 := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu2, hlenS] at hl1; simp at hl1
    rw [← hx, hdd] at hl1; omega
  have hsfin : StrFields g8 S1 va1 0#32 d1 :=
    ⟨⟨sfs, back S1 _ so (ne_obj so h2p (by decide)) (ne_obj so B2.obj (by decide)) nSn nSv (ne_obj so hm2' (by decide)),
      sf0, sf1⟩,
      back va1 _ hsf2.arr (ne_iarr hsf2.arr h2p) (ne_iarr hsf2.arr B2.obj) nvn nvv (ne_iarr hsf2.arr hm2'),
      hsf2.coder01, hsf2.small, hsf2.even⟩
  refine ⟨g8, pf, S1, va1, d1, hh, kn1, kn2, D1, D2, ?_, g8p, ?_, hsfin, hu2, ?_, pf3, pf4', by rw [pf6']; exact v12.symm,
    hRep1, hRep2, hTH, n1s, v1s, n2s, v2s,
    ⟨fs10, by rw [show pos + n0 + n + n2 + 10 = pos + n0 + n + 5 + n2 + 5 by omega]; exact B10⟩⟩
  · refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
    rw [← eI]
    refine ARun.callRet (requireNonNull2_runs env hI b _) rfl ?_
    refine ARun.jump ?_
    refine iter_0 env hpI (by rw [hp6]; exact v0) o0' k0' hBI (by omega) (by rw [soI]; exact hP.st) v1 ?_
    rw [← eH0]
    refine iter_1 env h0p (setIf_self (by omega)) o1' k1'' hB0 (by omega) r1 ?_
    refine iter_2 env h1p (setIf_self (by simp only [Array.size_setIfInBounds]; omega)) o2' k2' B1 (by omega) r2 ?_
    refine iter_4 env h2p f2_6 o4' k4' B2 (by omega) r3 ?_
    refine iter_7 env af3 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o7' k7' B3 (by omega) r4 ?_
    refine iter_8 env af4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o8' k8' B4 (by omega) r5 ?_
    refine iter_10 env af5 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o10' k10' B5 (by omega) r6 ?_
    refine iter_7 env g4p g4p6 p7' j7' B6 (by omega) r7 ?_
    refine iter_8 env g5p g5p6 p8' j8' B7 (by omega) r8 ?_
    refine iter_10 env g6p g6p6 p10' j10' B8 (by omega) r9 ?_
    refine iter_11 env g7p g7p6 p11' j11' B9 (by omega) r10 ?_
    exact iter_fin env g8p pf6' p12' j12' so8 v12
  · rw [pf1, setIf_other (by decide)]; repeat rw [setIf_other (by decide)]
    exact f2_1
  · rw [pf2, setIf_other (by decide)]; repeat rw [setIf_other (by decide)]
    exact f2_2

end Specs.HttpTwoLong
