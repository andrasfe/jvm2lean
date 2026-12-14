/-
  Specs/HttpBadName.lean — `parse(input)` on a header field whose name is not a token (issue #16).

  NOT trusted.  `addHeaderFromString(line)` cuts the name before the first `:`; when
  `Utils.isValidName(name)` is false (a character that is not a `tchar`), it throws
  `protocolException("Invalid header name \"%s\"", name)`.  From Specs/HttpHeaderField.lean (the
  name's loop), Specs/HttpHeaderAdd.lean (the line's first steps) and Specs/HttpProto.lean (the
  exception).
-/
import Specs.HttpBadStatus

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpBadName

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto Specs.HttpBadStatus

/-- `Utils.tchar` (static 30) is false at the character `c`. -/
def TcharNot (h : Heap) (c : Nat) : Prop :=
  ∃ us t T, h.staticsOf? 12763 = some us ∧ us[30]? = some (.ref (.addr t)) ∧ h.get? t = some (.iarr .bool T) ∧
    T.getD c 0#32 = 0#32

open GenHttp.jdk_internal_net_http_common_Utils in
theorem name_loop_bad (env : Env) {h : Heap} {a va t j : Nat} {data : Array I32} {us : Array Value} {T : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 0#32 data)
    (hsU : h.staticsOf? 12763 = some us) (hus : us[30]? = some (.ref (.addr t))) (ht : h.get? t = some (.iarr .bool T))
    (hT : T.size = 256) (hj : j < data.size)
    (hgood : ∀ i < j, ∀ c, (fieldUnits 0#32 data)[i]? = some c → T.getD c 0#32 ≠ 0#32)
    (hbad : ∀ c, (fieldUnits 0#32 data)[j]? = some c → T.getD c 0#32 = 0#32) :
    ∀ k i (l2 : Value), i + k = j →
      AReaches (GenHttp.Prog env) («isValidName».step (GenHttp.Prog env)) (.b2 (.addr a) (BitVec.ofNat 32 i) l2) h
        (.returned (some (.int (0#32 &&& 1#32))) h) := by
  have hs := hf.small
  have hlenU : (fieldUnits 0#32 data).length = data.size := by rw [fieldUnits_length (Or.inl rfl)]; rfl
  have hlen := length_runs (strProg_http env) hr hf
  rw [hlenU] at hlen
  have step : ∀ i (l2 : Value), i < data.size → ∀ c, (fieldUnits 0#32 data)[i]? = some c →
      ∀ o, ARun (GenHttp.Prog env) («isValidName».step (GenHttp.Prog env))
        (Heap.withStatic h 12763 30 RetTy.ref (fun o => AStep.halt o) (fun x2' =>
          Heap.withIArr h x2' isByteKind
            (AStep.sys SysExn.nullPointer SysMsg.none h 1 (fun e6' h7' => AStep.halt (Outcome.threw e6' h7')))
            (fun o => AStep.halt o)
            (fun _ _ d5' =>
              bif inBounds (BitVec.ofNat 32 c) (Array.size d5') then
                bif !decide ((Array.getD d5' (BitVec.toNat (BitVec.ofNat 32 c)) 0#32) = 0#32) then
                  AStep.jump («isValidName».St.b19 (.addr a) (BitVec.ofNat 32 i) (BitVec.ofNat 32 c)) h
                else
                  AStep.jump («isValidName».St.b17 (.addr a) (BitVec.ofNat 32 i) (BitVec.ofNat 32 c)) h
              else
                AStep.sys SysExn.arrayIndex (aioobeMsg (BitVec.ofNat 32 c) (Array.size d5')) h 1 (fun e8' h9' =>
                  AStep.halt (Outcome.threw e8' h9'))))) o →
      AReaches (GenHttp.Prog env) («isValidName».step (GenHttp.Prog env)) (.b2 (.addr a) (BitVec.ofNat 32 i) l2) h o := by
    intro i l2 hi c hc o hk
    obtain ⟨c', hc', hca⟩ := charAt_runs (strProg_http env) hr hf i (by omega)
    rw [hc] at hc'; cases hc'
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    simp only [AReaches, «isValidName».step, «isValidName».step_b2]
    refine ARun.callRet hlen rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' data.size i hs (by omega), show decide (data.size ≤ i) = false by simp; omega,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b6]
    refine ARun.callRet hca rfl ?_
    have hslt : BitVec.slt 255#32 (BitVec.ofNat 32 c) = false := by
      rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp; omega
    simp only [hslt, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b13]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsU])) ?_
    exact hk
  intro k
  induction k with
  | zero =>
    intro i l2 hi
    simp only [Nat.add_zero] at hi
    subst hi
    obtain ⟨c, hc, -⟩ := charAt_runs (strProg_http env) hr hf i (by omega)
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    refine step i l2 hj c hc _ ?_
    have hin : inBounds (BitVec.ofNat 32 c) T.size = true := by
      simp only [inBounds, hT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp [BitVec.toNat_ofNat]; omega
    have hget : T.getD (BitVec.ofNat 32 c).toNat 0#32 = 0#32 := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]; exact hbad c hc
    simp only [Heap.withStatic, Heap.withStatics, hsU, hus, RetTy.proj, Heap.withIArr, ht, isByteKind, Bool.cond_true,
      hin, hget, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b17]
    exact ARun.halt
  | succ k ih =>
    intro i l2 hi
    obtain ⟨c, hc, -⟩ := charAt_runs (strProg_http env) hr hf i (by omega)
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    refine step i l2 (by omega) c hc _ ?_
    have hin : inBounds (BitVec.ofNat 32 c) T.size = true := by
      simp only [inBounds, hT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp [BitVec.toNat_ofNat]; omega
    have hget : (T.getD (BitVec.ofNat 32 c).toNat 0#32 = 0#32) = False := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]; simpa using hgood i (by omega) c hc
    simp only [Heap.withStatic, Heap.withStatics, hsU, hus, RetTy.proj, Heap.withIArr, ht, isByteKind, Bool.cond_true,
      hin, hget, decide_false, Bool.not_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b19, Specs.JDKBuffer.ofNat_add]
    exact ARun.jump (ih (i + 1) _ (by omega))

open GenHttp.jdk_internal_net_http_common_Utils in
/-- **`Utils.isValidName(name)`** of a `LATIN1` string with a character that is not a `tchar`
    (at `j`; the ones before it are): false. -/
theorem isValidName_bad (env : Env) {h : Heap} {a va j : Nat} {data : Array I32}
    (hr : StringReady h) (hT : TcharTable h) (hN : TcharNot h (ubyte data j)) (hf : StrFields h a va 0#32 data)
    (hj : j < data.size) (hgood : ∀ i < j, ubyte data i ∈ tchars) :
    Calls (GenHttp.Prog env) 12763 «isValidName».id [.ref (.addr a)] h (.returned (some (.int (0#32 &&& 1#32))) h) := by
  obtain ⟨us, t, T, hsU, hus, ht, hT256, hTc⟩ := hT
  obtain ⟨us', t', T', hsU', hus', ht', hT0⟩ := hN
  rw [hsU] at hsU'; cases hsU'; rw [hus] at hus'; cases hus'; rw [ht] at ht'; cases ht'
  have hunit : ∀ i, i < data.size → (fieldUnits 0#32 data)[i]? = some (ubyte data i) := by
    intro i hi
    simp only [fieldUnits, decide_true, Bool.cond_true, List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem hi, Option.map_some, ubyte, Array.getD, hi, dite_true]
    rfl
  rw [«isValidName».calls_iff env _ h (by simp [Heap.started, hsU])]
  simp only [AReaches, «isValidName».step, «isValidName».step_b0]
  refine ARun.jump (name_loop_bad env hr hf hsU hus ht hT256 hj ?_ ?_ j 0 .top (by omega))
  · intro i hi c hc; rw [hunit i (by omega)] at hc; cases hc; exact hTc _ (hgood i hi)
  · intro c hc; rw [hunit j hj] at hc; cases hc; exact hT0

/-- The format of a header name's error. -/
abbrev nameFmt : String := "Invalid header name \"%s\""

theorem nameFmt_facts : strCoder (utf16 nameFmt) = 0#32 ∧ (strBytes (utf16 nameFmt)).size = 24 ∧
    scanFrom (strBytes (utf16 nameFmt)) 37#32 0 24 = some 21 ∧ latin1At (strBytes (utf16 nameFmt)) 22 = 115 ∧
    scanFrom (strBytes (utf16 nameFmt)) 37#32 23 1 = none ∧
    lineFrom (strBytes (utf16 nameFmt)) 0 21 = utf16 "Invalid header name \"" ∧
    lineFrom (strBytes (utf16 nameFmt)) 23 1 = utf16 "\"" := by
  decide +kernel

theorem LatinLitOK.frame {h h' : Heap} {s : String} (hl : LatinLitOK h s) (fr : Frame h h' h.size) : LatinLitOK h' s := by
  unfold LatinLitOK
  rw [fr.strings]
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · exact Or.inl hn
  · obtain ⟨fs, ho, f0, f1⟩ := hf.obj
    exact Or.inr ⟨a, va, hs, ⟨⟨fs, by rw [fr.below a (get?_lt ho)]; exact ho, f0, f1⟩,
      by rw [fr.below va (get?_lt hf.arr)]; exact hf.arr, hf.coder01, hf.small, hf.even⟩⟩

theorem lineFrom_ranged0 (D : Array I32) (n : Nat) (hn : n ≤ D.size) :
    lineFrom (Specs.JDKSubstring.ranged D 0 n) 0 n = lineFrom D 0 n := by
  simp only [lineFrom]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [Nat.zero_add, ubyte_ranged _ _ _ _ (by omega) hn]; simp

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`addHeaderFromString(line)`** on a header line whose name (before its first `:`) has a
    character that is not a `tchar` (at `j`; the ones before it are): it throws a new
    `ProtocolException` whose message is `Invalid header name "`, the name, `"`. -/
theorem addHeaderFromString_badName (env : Env) {h : Heap} {p s sva e0 f loc e0' ia loc' f' : Nat} {MAX : I32}
    {pfs : Array Value} {D : Array I32} {idx j : Nat}
    (hR : FieldReady h e0 f loc MAX) (hrG : SBGrowReady h) (hlF : LatinLitOK h nameFmt) (hPR : ProtoReady h)
    (hPa : ParseReady h e0' ia) (hLR : LocaleReady h loc')
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f')))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hp : h.get? p = some (.obj 12176 pfs))
    (hs : StrFields h s sva 0#32 D) (hbv : ByteVals D)
    (hcolon : ubyte D idx = 58) (hidxn : idx < D.size) (hnoc : ∀ i < idx, ubyte D i ≠ 58)
    (hj : j < idx) (hgood : ∀ i < j, ubyte D i ∈ tchars) (hN : TcharNot h (ubyte D j))
    (hL : 8 * (16 + 24 + idx) + 16 ≤ softMax) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «addHeaderFromString».id) [.ref (.addr p), .ref (.addr s)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid header name \"" ++ lineFrom D 0 idx ++ utf16 "\"" ∧
      (∀ x, x < h.size → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  have hps := get?_lt hp
  obtain ⟨ws, hws, hw5, Dz, hw6, hDz⟩ := hR.parser
  -- (1) the colon
  have hidx' := colon_at hcolon hidxn hnoc
  have hio := indexOf_units (strProg_http env) hR.sb.str hs hbv 58#32 (by decide)
  rw [hidx'] at hio
  -- (2) the name
  obtain ⟨hA, hsubA, hfA, frA, hszA, -⟩ :=
    Specs.JDKSubstring.substring_runs (subProg_http env) hR.sb hs 0 idx (Or.inr (by omega)) (by omega) (by omega)
  have hpA : hA.get? p = some (.obj 12176 pfs) := by rw [frA.below p hps]; exact hp
  have hNs : (Specs.JDKSubstring.ranged D 0 idx).size = idx := by rw [ranged_size]; omega
  have hNu : ∀ i < idx, ubyte (Specs.JDKSubstring.ranged D 0 idx) i = ubyte D i := by
    intro i hi; rw [ubyte_ranged _ _ _ _ (by omega) (by omega)]; simp
  have hEmpty := isEmpty_runs env hfA (by omega)
  have hsA : ∀ c, hA.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, frA.statics]
  have hstA : ∀ c, hA.started c = h.started c := fun c => by simp [Heap.started, hsA, frA.done]
  have hNA : TcharNot hA (ubyte (Specs.JDKSubstring.ranged D 0 idx) j) := by
    obtain ⟨us, t, T, h1, h2, h3, h4⟩ := hN
    exact ⟨us, t, T, by rw [hsA]; exact h1, h2, by rw [frA.below t (get?_lt h3)]; exact h3, by rw [hNu j hj]; exact h4⟩
  have hTA : TcharTable hA := by
    obtain ⟨us, t, T, h1, h2, h3, h4, h5⟩ := hR.tchar
    exact ⟨us, t, T, by rw [hsA]; exact h1, h2, by rw [frA.below t (get?_lt h3)]; exact h3, h4, h5⟩
  have hValidN := isValidName_bad env (hR.sb.of_statics frA.statics frA.done).str hTA hNA hfA (by omega)
    (fun i hi => by rw [hNu i (by omega)]; exact hgood i hi)
  -- (3) the error: the format interned, `new Object[] {name}`
  obtain ⟨cF, hszF, hscan, hlat, hrest, hP, hQ⟩ := nameFmt_facts
  obtain ⟨vF, hsfF, stF, dnF, belowF, grF, -⟩ := intern_latin cF (by rw [hszF]; decide) (LatinLitOK.frame hlF frA)
  obtain ⟨F, eF⟩ : ∃ y, y = (hA.intern nameFmt).2 := ⟨_, rfl⟩
  obtain ⟨fr, efr⟩ : ∃ y, y = (hA.intern nameFmt).1 := ⟨_, rfl⟩
  rw [← eF, ← efr] at hsfF; rw [← eF] at stF dnF belowF grF
  obtain ⟨H8a, eH8a⟩ : ∃ y, y = F.alloc (.rarr (.cls 0) (Array.replicate (BitVec.toNat 1#32) Ref.null)) := ⟨_, rfl⟩
  obtain ⟨H8, eH8⟩ : ∃ y, y = H8a.put F.size (.rarr (.cls 0) #[.addr h.size]) := ⟨_, rfl⟩
  have hsFa : F.size < H8a.size := by rw [eH8a, size_alloc]; omega
  have keepF : ∀ z, z < F.size → H8a.get? z = F.get? z := fun z hz => by rw [eH8a]; exact get?_alloc_lt hz
  have keep8 : ∀ z, z < F.size → H8.get? z = F.get? z := fun z hz => by rw [eH8, get?_put_ne (by omega)]; exact keepF z hz
  have kA8 : ∀ z, z < hA.size → H8.get? z = hA.get? z := fun z hz => by rw [keep8 z (by omega), belowF z hz]
  have kh8 : ∀ z, z < h.size → H8.get? z = h.get? z := fun z hz => by rw [kA8 z (by omega), frA.below z hz]
  have st8 : H8.statics = h.statics := by rw [eH8, eH8a]; exact stF.trans frA.statics
  have dn8 : H8.done = h.done := by rw [eH8, eH8a]; exact dnF.trans frA.done
  have hs8 : ∀ c, H8.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st8]
  have hst8 : ∀ c, H8.started c = h.started c := fun c => by simp [Heap.started, hs8, dn8]
  have hfN8a : StrFields H8a h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    Specs.HttpFormat.StrFields.keep hfA (by rw [keepF _ (by omega), belowF _ (by omega)])
      (by rw [keepF _ (by omega), belowF _ (by omega)])
  have hfN8 : StrFields H8 h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    Specs.HttpFormat.StrFields.keep hfA (kA8 _ (by omega)) (kA8 _ (by omega))
  have hsfF8 : StrFields H8 fr vF 0#32 (strBytes (utf16 nameFmt)) := Specs.HttpFormat.StrFields.keep hsfF
    (keep8 _ (get?_lt hsfF.obj.choose_spec.1)) (keep8 _ (get?_lt hsfF.arr))
  have har8 : H8.get? F.size = some (.rarr (.cls 0) #[.addr h.size]) := by rw [eH8]; exact get?_put_self hsFa
  obtain ⟨Y, r, d', fs', hpe, hYa, hY1, hsfY, hfu, hszY, hkY, hstY, hdnY⟩ :=
    protocolException_oneSpec env (p := p) (n := 21) (hPR.of_statics st8 dn8) (hPa.keep st8 dn8 kh8)
    (hrG.of_statics st8 dn8) (hLR.of_statics st8 dn8) (by simp only [hs8]; exact hff) (by rw [hst8]; exact hits)
    (by rw [hst8]; exact hfl) (by simp only [hs8]; exact hpre5)
    hsfF8 (byteVals_strBytes cF) (by rw [hszF]; exact hscan) (by decide) hlat (by rw [hszF]; decide) (by rw [hszF]; exact hrest)
    hfN8 (Specs.HttpTwo.byteVals_ranged hbv 0 idx (by omega) (by omega)) har8 rfl (by simp) (by rw [hszF, hNs]; exact hL)
  obtain ⟨sfs8, so8, -, -⟩ := hfN8a.obj
  have hsub : (GenHttp.Prog env).subTy (.cls 1) (.cls 0) = true := by kernel_rfl
  have e1 : (Array.replicate (BitVec.toNat 1#32) Ref.null).setIfInBounds (BitVec.toNat 0#32) (Ref.addr h.size) =
      #[.addr h.size] := rfl
  have hQ' : lineFrom (strBytes (utf16 nameFmt)) (21 + 2) ((strBytes (utf16 nameFmt)).size - (21 + 2)) = utf16 "\"" := by
    rw [hszF]; exact hQ
  have g8 : h.size < H8.size := by rw [eH8, size_put, eH8a, size_alloc]; have := grF; omega
  refine ⟨Y, H8.size, r, d', fs', ?_, hYa, hY1, hsfY, by rw [hfu, hP, hQ', hNs, lineFrom_ranged0 D idx (by omega)],
    fun x hx => by rw [hkY x (by omega), kh8 x hx], by rw [hstY, st8], by rw [hdnY, dn8]⟩
  refine runs_special («addHeaderFromString».at_prog env) rfl ((«addHeaderFromString».correct _ _ _ h _).2 ?_)
  simp only [AReaches, «addHeaderFromString».step, «addHeaderFromString».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hws])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hws, hw6, RetTy.proj, noassert hDz, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b10]
  refine ARun.callRet hio rfl ?_
  have hni : decide (indexResult (some idx) = (-1#32 : I32)) = false := by
    apply decide_eq_false; simp only [indexResult]; intro e
    have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; have := hs.small; omega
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
  simp only [show decide ((0#32 &&& 1#32 : I32) = 0#32) = true by decide, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b30, show BitVec.slt (1#32 : I32) 0#32 = false by decide,
    Bool.cond_false]
  rw [← eF, ← efr, ← eH8a]
  simp only [Heap.withRArr]
  rw [show H8a.get? F.size = some (.rarr (.cls 0) (Array.replicate (BitVec.toNat 1#32) Ref.null)) by
    rw [eH8a]; exact get?_alloc_self _ _]
  simp only [show inBounds 0#32 (Array.replicate (BitVec.toNat 1#32) Ref.null).size = true by decide, Bool.cond_true,
    Heap.withAssignable, Heap.tyOf?, so8, hsub, e1]
  rw [← eH8]
  refine ARun.callRet hpe rfl ?_
  simp only [Heap.withObj, hYa]
  exact ARun.halt

end Specs.HttpBadName
