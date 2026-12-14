/-
  Specs/HttpBadTrail.lean — `parse(input)` on a status line whose CR is not followed by an LF
  (issue #16).

  NOT trusted.  `readStatusLineFeed` reads the character after the status line's CR; when it is not
  an LF it throws `protocolException("Bad trailing char, \"%s\", when parsing status line, \"%s\"",
  c, sb.toString())`: a `Character` and the line so far.  From Specs/HttpTwoArg.lean (two arguments)
  and Specs/HttpChar.lean (`%s` of a `Character`).
-/
import Specs.HttpBadValue

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpBadTrail

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto Specs.HttpCaps Specs.HttpLong Specs.HttpBadStatus Specs.HttpBadName Specs.HttpChar
  Specs.HttpTwoArg Specs.HttpBadValue

/-- The format of the error after the status line's CR. -/
abbrev trailFmt : String := "Bad trailing char, \"%s\", when parsing status line, \"%s\""

theorem trailFmt_facts : strCoder (utf16 trailFmt) = 0#32 ∧ (strBytes (utf16 trailFmt)).size = 55 ∧
    scanFrom (strBytes (utf16 trailFmt)) 37#32 0 55 = some 20 ∧ latin1At (strBytes (utf16 trailFmt)) 21 = 115 ∧
    scanFrom (strBytes (utf16 trailFmt)) 37#32 22 33 = some 52 ∧ latin1At (strBytes (utf16 trailFmt)) 53 = 115 ∧
    scanFrom (strBytes (utf16 trailFmt)) 37#32 54 1 = none ∧
    lineFrom (strBytes (utf16 trailFmt)) 0 20 = utf16 "Bad trailing char, \"" ∧
    lineFrom (strBytes (utf16 trailFmt)) 22 30 = utf16 "\", when parsing status line, \"" ∧
    lineFrom (strBytes (utf16 trailFmt)) 54 1 = utf16 "\"" := by
  decide +kernel

/-- **`readStatusLineFeed(input)`** (state `STATUS_LINE_FOUND_CR`) on a character other than LF
    (below 128), the line `cs` in a builder of any capacity: it throws a new `ProtocolException`
    whose message is `Bad trailing char, "`, the character, `", when parsing status line, "`, the
    line, `"`. -/
theorem readStatusLineFeed_badTrailing (env : Env) {h : Heap} {p b hb sbA va cap co e0 ia loc f : Nat} {cs : List Nat}
    {pos lim off : Nat} {data : Array I32} {fs pfs vs : Array Value} {x y : Ref}
    (hp : h.get? p = some (.obj 12176 pfs)) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hp6 : pfs[6]? = some (.ref x)) (hst : h.staticsOf? 12181 = some vs) (hy : vs[3]? = some (.ref y)) (hxy : x ≠ y)
    (hsb : SBC h sbA va cs cap) (hne : cs ≠ [])
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc10 : ubyte data (pos + off) ≠ 10) (hc128 : ubyte data (pos + off) < 128)
    (hC : CharCached h (ubyte data (pos + off)) co)
    (hr : SBGrowReady h) (hlF : LatinLitOK h trailFmt) (hPR : ProtoReady h) (hPa : ParseReady h e0 ia)
    (hLR : LocaleReady h loc) (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hL : 32 * (16 + 55 + 1 + cs.length) + 64 ≤ softMax) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Bad trailing char, \"" ++ [ubyte data (pos + off)] ++
        utf16 "\", when parsing status line, \"" ++ cs ++ utf16 "\"" ∧
      (∀ z, z < h.size → z ≠ b → Y.get? z = h.get? z) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  obtain ⟨cc, ecc⟩ : ∃ y, y = ubyte data (pos + off) := ⟨_, rfl⟩
  rw [← ecc] at hc10 hc128 hC ⊢
  have npb : p ≠ b := fun e => by have := hp; rw [e, hB.obj] at this; cases this
  obtain ⟨sfs, sbo, -, -, -, -⟩ := hsb.obj
  obtain ⟨sd, sbv, -, -⟩ := hsb.arr
  have nsb : sbA ≠ b := fun e => by rw [e, hB.obj] at sbo; cases sbo
  have nvb : va ≠ b := fun e => by rw [e, hB.obj] at sbv; cases sbv
  -- (1) the character
  obtain ⟨h1, e1⟩ : ∃ z, z = advanced h b fs pos := ⟨_, rfl⟩
  have s1 : h1.size = h.size := by rw [e1, advanced, size_put]
  have kb1 : ∀ z, z ≠ b → h1.get? z = h.get? z := fun z hz => by rw [e1, advanced, get?_put_ne hz]
  have k1 : Kept h h1 p b := ⟨by rw [e1]; rfl, by rw [e1]; rfl, fun z _ _ hzb => kb1 z hzb, by omega, by rw [e1]; rfl⟩
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [kb1 p npb]; exact hp
  have hC1 : CharCached h1 cc co := hC.keep k1.statics k1.done (fun z _ hty => kb1 z (fun e => by
    subst e; rcases hty _ hB.obj with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
  have hsb1 : SBC h1 sbA va cs cap := Specs.HttpFormat.SBC.keep hsb (kb1 sbA nsb) (kb1 va nvb)
  -- (2) the format interned, `new Object[2]`, `Character.valueOf(c)` into it
  obtain ⟨cF, hszF, hscan, hlat, hmidF, hlat2, hrest, hPf, hMf, hQf⟩ := trailFmt_facts
  obtain ⟨vF, hsfF, stF, dnF, belowF, grF, -⟩ := intern_latin cF (by rw [hszF]; decide)
    (k1.latinLit (by rw [e1]; rfl) hlF hp hB.obj)
  obtain ⟨F, eF⟩ : ∃ z, z = (h1.intern trailFmt).2 := ⟨_, rfl⟩
  obtain ⟨fr, efr⟩ : ∃ z, z = (h1.intern trailFmt).1 := ⟨_, rfl⟩
  rw [← eF, ← efr] at hsfF; rw [← eF] at stF dnF belowF grF
  obtain ⟨A, eA⟩ : ∃ z, z = F.alloc (.rarr (.cls 0) (Array.replicate (BitVec.toNat 2#32) Ref.null)) := ⟨_, rfl⟩
  have hsFA : F.size < A.size := by rw [eA, size_alloc]; omega
  have kFA : ∀ z, z < F.size → A.get? z = F.get? z := fun z hz => by rw [eA]; exact get?_alloc_lt hz
  have kA1 : ∀ z, z < h1.size → A.get? z = h1.get? z := fun z hz => by rw [kFA z (by omega), belowF z hz]
  have stA : A.statics = h.statics := by rw [eA]; exact stF.trans k1.statics
  have dnA : A.done = h.done := by rw [eA]; exact dnF.trans k1.done
  have hCA : CharCached A cc co := hC1.keep (by rw [stA, k1.statics]) (by rw [dnA, k1.done]) (fun z hz _ => kA1 z hz)
  have hCA' := hCA
  have hcoh : co < h.size := by
    obtain ⟨-, -, vs0, ca0, cache0, cfs0, -, -, -, -, -, hco0, -⟩ := hC
    exact get?_lt hco0
  obtain ⟨-, -, vsC, caC, cacheC, cfs, -, -, -, -, -, hcoA, hc0⟩ := hCA
  obtain ⟨A1, eA1⟩ : ∃ z, z = A.put F.size (.rarr (.cls 0) ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds
      (BitVec.toNat 0#32) (.addr co))) := ⟨_, rfl⟩
  have sA1 : A1.size = F.size + 1 := by rw [eA1, size_put, eA, size_alloc]
  have kA1A : ∀ z, z ≠ F.size → A1.get? z = A.get? z := fun z hz => by rw [eA1, get?_put_ne hz]
  have stA1 : A1.statics = h.statics := by rw [eA1]; exact stA
  have dnA1 : A1.done = h.done := by rw [eA1]; exact dnA
  have hg1 := grF
  -- (3) the line so far: `sb.toString()`
  have hsbA1 : SBC A1 sbA va cs cap := Specs.HttpFormat.SBC.keep hsb1
    (by rw [kA1A _ (by have := get?_lt sbo; omega), kA1 _ (by have := get?_lt sbo; omega)])
    (by rw [kA1A _ (by have := get?_lt sbv; omega), kA1 _ (by have := get?_lt sbv; omega)])
  obtain ⟨A2, dS, hts, hsfS, huS, frS, hszS, hbS⟩ :=
    sbc_toString_any (sbGrowProg_http env) (hr.toSBReady.of_statics stA1 dnA1) hsbA1 hne
  have hdS : dS.size = cs.length := by
    have := fieldUnits_length (data := dS) (Or.inl rfl); rw [huS] at this; simpa using this.symm
  obtain ⟨A3, eA3⟩ : ∃ z, z = A2.put F.size (.rarr (.cls 0) #[.addr co, .addr A1.size]) := ⟨_, rfl⟩
  have kA3 : ∀ z, z ≠ F.size → A3.get? z = A2.get? z := fun z hz => by rw [eA3, get?_put_ne hz]
  have st3 : A3.statics = h.statics := by rw [eA3]; show A2.statics = h.statics; rw [frS.statics]; exact stA1
  have dn3 : A3.done = h.done := by rw [eA3]; show A2.done = h.done; rw [frS.done]; exact dnA1
  have hs3 : ∀ c, A3.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st3]
  have hst3 : ∀ c, A3.started c = h.started c := fun c => by simp [Heap.started, hs3, dn3]
  have kh3 : ∀ z, z < h.size → z ≠ b → A3.get? z = h.get? z := fun z hz hzb => by
    rw [kA3 z (by omega), frS.below z (by omega), kA1A z (by omega), kA1 z (by omega), kb1 z hzb]
  have hco3 : A3.get? co = some (.obj 2183 cfs) := by
    rw [kA3 co (by omega), frS.below co (by omega), kA1A co (by omega)]; exact hcoA
  have hsfS3 : StrFields A3 A1.size (A1.size + 1) 0#32 dS := Specs.HttpFormat.StrFields.keep hsfS
    (kA3 _ (by omega)) (kA3 _ (by omega))
  have hsfF3 : StrFields A3 fr vF 0#32 (strBytes (utf16 trailFmt)) := Specs.HttpFormat.StrFields.keep hsfF
    (by rw [kA3 _ (by have := get?_lt hsfF.obj.choose_spec.1; omega), frS.below _ (by have := get?_lt hsfF.obj.choose_spec.1; omega),
      kA1A _ (by have := get?_lt hsfF.obj.choose_spec.1; omega), kFA _ (get?_lt hsfF.obj.choose_spec.1)])
    (by rw [kA3 _ (by have := get?_lt hsfF.arr; omega), frS.below _ (by have := get?_lt hsfF.arr; omega),
      kA1A _ (by have := get?_lt hsfF.arr; omega), kFA _ (get?_lt hsfF.arr)])
  have har3 : A3.get? F.size = some (.rarr (.cls 0) #[.addr co, .addr A1.size]) := by
    rw [eA3]; exact get?_put_self (by have := frS.grows; omega)
  have k31 : ∀ z, z < h1.size → A3.get? z = h1.get? z := fun z hz => by
    rw [kA3 z (by omega), frS.below z (by omega), kA1A z (by omega), kA1 z hz]
  have hR3 : StringReady A3 := (hr.toSBReady.of_statics st3 dn3).str
  obtain ⟨ss3, so3, -, -⟩ := hsfS3.obj
  obtain ⟨Y, r, d', fs', hpe, hYa, hY1, hsfY, hfu, hszY, hkY, hstY, hdnY⟩ :=
    protocolExceptionTwoGen env (p := p) (n := 20) (n2 := 52) (hPR.of_statics st3 dn3)
    ((k1.parseReady hPa hp hB.obj).keep (by rw [st3, k1.statics]) (by rw [dn3, k1.done]) k31)
    (hr.of_statics st3 dn3) (hLR.of_statics st3 dn3) (by simp only [hs3]; exact hff) (by rw [hst3]; exact hits)
    (by rw [hst3]; exact hfl) (by simp only [hs3]; exact hpre5)
    hsfF3 (byteVals_strBytes cF) (by rw [hszF]; exact hscan) (by decide) hlat (by rw [hszF]; exact hmidF) (by decide) hlat2
    (by rw [hszF]; decide) (by rw [hszF]; exact hrest)
    hco3 (by kernel_rfl) (by decide) (charTS env hR3 hco3 cc (by omega) hc0)
    so3 (by kernel_rfl) (by decide)
    (strTS env hsfS3 (byteVals_of hdS hbS)) har3 rfl rfl (by simp)
    (by rw [hszF, List.length_singleton, lineFrom_length, hdS]; simpa using hL)
  have hQ' : lineFrom (strBytes (utf16 trailFmt)) (52 + 2) ((strBytes (utf16 trailFmt)).size - (52 + 2)) = utf16 "\"" := by
    rw [hszF]; exact hQf
  have hM' : lineFrom (strBytes (utf16 trailFmt)) (20 + 2) (52 - (20 + 2)) = utf16 "\", when parsing status line, \"" := hMf
  have g3 : h.size < A3.size := by rw [eA3, size_put]; have := frS.grows; omega
  refine ⟨Y, A3.size, r, d', fs', ?_, hYa, hY1, hsfY,
    by rw [hfu, hPf, hM', hQ', lineFrom_bytes hdS hsb.chars hbS],
    fun z hz hzb => by rw [hkY z (by omega), kh3 z hz hzb], by rw [hstY, st3], by rw [hdnY, dn3]⟩
  have hsub : (GenHttp.Prog env).subTy (.cls 2183) (.cls 0) = true := by kernel_rfl
  have hsub1 : (GenHttp.Prog env).subTy (.cls 1) (.cls 0) = true := by kernel_rfl
  have hst_h : h.started 12181 = true := by simp [Heap.started, hst]
  refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b0, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hst_h) ?_
  simp only [Heap.withStatic, Heap.withStatics, hst, hy, RetTy.proj, show decide (x = y) = false from decide_eq_false hxy,
    Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b6]
  refine ARun.callRet (get_runs env hB hlt) rfl ?_
  rw [← ecc, ← e1]
  refine ARun.jump ?_
  have e10 := ofNat_ne_of_lt (show cc < 256 by omega) (by decide : 10 < 256) hc10
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b9, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, e10, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b13, show BitVec.slt (2#32 : I32) 0#32 = false by decide, Bool.cond_false]
  rw [← eF, ← efr, ← eA]
  refine ARun.callRet (charValueOf_runs env hCA' (by omega)) rfl ?_
  simp only [Heap.withRArr]
  rw [show A.get? F.size = some (.rarr (.cls 0) (Array.replicate (BitVec.toNat 2#32) Ref.null)) by
    rw [eA]; exact get?_alloc_self _ _]
  simp only [show inBounds 0#32 (Array.replicate (BitVec.toNat 2#32) Ref.null).size = true by decide, Bool.cond_true,
    Heap.withAssignable, Heap.tyOf?, hcoA, hsub]
  rw [← eA1]
  have hA1p : A1.get? p = some (.obj 12176 pfs) := by
    rw [kA1A p (by have := get?_lt hp; omega), kA1 p (by rw [s1]; exact get?_lt hp)]; exact h1p
  simp only [Heap.withField, Heap.withObj, hA1p, hp0, RetTy.proj]
  refine ARun.callRet hts rfl ?_
  rw [show A2.get? F.size = some (.rarr (.cls 0) ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds
      (BitVec.toNat 0#32) (.addr co))) by rw [frS.below _ (by omega), eA1]; exact get?_put_self hsFA]
  obtain ⟨ss, so, -, -⟩ := hsfS.obj
  have e2 : ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds (BitVec.toNat 0#32) (Ref.addr co)).setIfInBounds
      (BitVec.toNat 1#32) (Ref.addr A1.size) = #[.addr co, .addr A1.size] := rfl
  simp only [show inBounds 1#32 ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds (BitVec.toNat 0#32)
      (Ref.addr co)).size = true by simp only [Array.size_setIfInBounds]; decide, Bool.cond_true,
    Heap.withAssignable, Heap.tyOf?, so, hsub1, e2]
  rw [← eA3]
  refine ARun.callRet hpe rfl ?_
  simp only [Heap.withObj, hYa]
  exact ARun.halt

/-- **`parse(input)` on a status line whose CR is not followed by an LF**, on a new parser (state
    `INITIAL`, an empty builder): the buffer holds the line (1 to 15 characters), CR, a character
    other than LF (below 128). `parse` throws a new `ProtocolException` whose message is
    `Bad trailing char, "`, the character, `", when parsing status line, "`, the line, `"`. -/
theorem parse_badTrailing (env : Env) {h : Heap} {p b hb sbA va e0 ia loc f co : Nat}
    {pos lim off n0 : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64} {MAX : I32}
    (hl : LitOK h) (hlF : LatinLitOK h trailFmt)
    (hr : SBGrowReady h) (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size)
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hB : BufAt h b hb fs pos lim off data)
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 1 ≤ n0) (hn016 : n0 < 16)
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hc10 : ubyte data (pos + n0 + 1 + off) ≠ 10) (hc128 : ubyte data (pos + n0 + 1 + off) < 128)
    (hC : CharCached h (ubyte data (pos + n0 + 1 + off)) co) (hroom : pos + n0 + 1 < lim) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Bad trailing char, \"" ++ [ubyte data (pos + n0 + 1 + off)] ++
        utf16 "\", when parsing status line, \"" ++ lineFrom data (pos + off) n0 ++ utf16 "\"" := by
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
  -- (2) STATUS_LINE: the status line, up to its CR
  obtain ⟨H1, r1, sb1, ⟨fs1, B1⟩, h1p, st1, dn1, o1, mi1, str1⟩ := readResumeStatusLine_runs (n := n0) env
    (hrI.toSBReady.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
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
  have hl1 : LitOK H1 := by
    refine litOK_keep4 (h := hI) (by rw [eI]; exact litOK_intern hl) (by rw [str1, eH0]; rfl) (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  have hstr1 : H1.strings.lookup (utf16 trailFmt) = h.strings.lookup (utf16 trailFmt) := by
    rw [str1, eH0]
    show hI.strings.lookup _ = _
    rw [eI, intern_lookup' (by decide)]
  have hlF1 : LatinLitOK H1 trailFmt := latinLit_keep4 hlF hstr1 kh1 hP.obj hB.obj sbo sbv sbsz (by rw [trailFmt_facts.2.1]; decide)
  have hR1 : ParseReady H1 e0 ia := parseReady_keep4 hR stH1 dnH1 kh1 hP.obj hB.obj sbo sbv
  have hC1 : CharCached H1 (ubyte data (pos + n0 + 1 + off)) co := hC.keep stH1 dnH1 (fun z hz hty => kh1 z hz
    (by intro e; subst e; rcases hty _ hP.obj with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ hB.obj with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ sbo with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ sbv with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨s3, -, v3, -, -⟩ := hS 3 (by omega)
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  have hne : lineFrom data (pos + off) n0 ≠ [] := by intro e; have := congrArg List.length e; simp [lineFrom_length] at this; omega
  obtain ⟨Y, e, r, d', fs', hrun2, hYe, hY1, hsfY, hfu, -, -, -⟩ := readStatusLineFeed_badTrailing env h1p
    (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb) (setIf_self (by simp; omega))
    (by rw [soH1]; exact hP.st) v3 (by simpa using n12) sb1.toSBC hne B1 (by omega) hc10 hc128 hC1
    (hr.of_statics stH1 dnH1) hlF1 (hPR.of_statics stH1 dnH1) hR1 (hLR.of_statics stH1 dnH1)
    (by simp only [soH1]; exact hff) (by rw [started_of stH1 dnH1]; exact hits) (by rw [started_of stH1 dnH1]; exact hfl)
    (by simp only [soH1]; exact hpre) (by rw [hlenS]; unfold softMax; omega)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu⟩
  refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
  rw [← eI]
  refine ARun.callRet (requireNonNull2_runs env hI b _) rfl ?_
  refine ARun.jump ?_
  refine iter_0 env hpI (by rw [hp6]; exact v0) o0' k0' hBI (by omega) (by rw [soI]; exact hP.st) v1 ?_
  rw [← eH0]
  refine iter_1 env h0p (setIf_self (by omega)) o1' k1' hB0 (by omega) r1 ?_
  exact iter_2_threw env h1p (setIf_self (by simp only [Array.size_setIfInBounds]; omega)) o2' k2' B1 (by omega) hrun2

end Specs.HttpBadTrail
