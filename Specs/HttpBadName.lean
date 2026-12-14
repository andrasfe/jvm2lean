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

/-- What `addHeaderFromString` meets on a line `D` whose name is not a token: its first `:` at
    `idx`, before it a character `c0` (at `j`) that is not a `tchar`, the ones before that `tchar`s. -/
structure BadNamePre (D : Array I32) (idx j c0 : Nat) : Prop where
  bv : ByteVals D
  colon : ubyte D idx = 58
  lt : idx < D.size
  noc : ∀ i < idx, ubyte D i ≠ 58
  hj : j < idx
  good : ∀ i < j, ubyte D i ∈ tchars
  bad : ubyte D j = c0

theorem _root_.Specs.HttpStatusLine.Kept.latinLit {h H : Heap} {p b : Nat} {s : String} {pfs bfs : Array Value}
    (k : Kept h H p b) (hstr : H.strings = h.strings) (hl : LatinLitOK h s)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs)) : LatinLitOK H s := by
  unfold LatinLitOK
  rw [hstr]
  rcases hl with hn | ⟨a, va', hs, hf⟩
  · exact Or.inl hn
  · obtain ⟨fs0, hobj0, _⟩ := hf.obj
    have nap : a ≠ p := fun e => by rw [e, hp] at hobj0; cases hobj0
    have nab : a ≠ b := fun e => by rw [e, hb] at hobj0; cases hobj0
    have nvp : va' ≠ p := fun e => by have := hf.arr; rw [e, hp] at this; cases this
    have nvb : va' ≠ b := fun e => by have := hf.arr; rw [e, hb] at this; cases this
    exact Or.inr ⟨a, va', hs, k.strFields hf nap nab nvp nvb⟩

theorem lineFrom_rep {D : Array I32} {cs : List Nat} (hR : Rep D cs) (n : Nat) (hn : n ≤ cs.length)
    (hch : ∀ c ∈ cs, c < 256) : lineFrom D 0 n = cs.take n := by
  obtain ⟨hu, hb⟩ := hR
  have hsz : D.size = cs.length := by
    have := fieldUnits_length (data := D) (Or.inl rfl); rw [hu] at this; simpa using this.symm
  have hall := lineFrom_bytes hsz hch hb
  rw [← hall]
  apply List.ext_getElem (by simp [lineFrom_length]; omega)
  intro i h1 h2
  simp [lineFrom]

/-- **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on a CR, with a field's line `cs`
    in the builder whose name is not a token: `addHeaderFromString` throws
    `ProtocolException("Invalid header name \"...\"")`, and so does `resumeOrSecondCR`. -/
theorem resumeOrSecondCR_badName (env : Env) {h : Heap} {p sbA va b hb m e0 f loc e0' ia loc' f' : Nat} {cs : List Nat}
    {pfs vs' fs mfs : Array Value} {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {idx j c0 : Nat}
    (hP : Parser h p sbA pfs S MAX vs') (hpsz : 7 ≤ pfs.size)
    (hsb : SB h sbA va cs) (hne : cs ≠ [])
    (hR : FieldReady h e0 f loc MAX) (hm : h.get? m = some (.obj 3539 mfs))
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 13)
    (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hrG : SBGrowReady h) (hlF : LatinLitOK h nameFmt) (hPR : ProtoReady h)
    (hPa : ParseReady h e0' ia) (hLR : LocaleReady h loc')
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f')))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hN : TcharNot h c0) (hpre : ∀ D, Rep D cs → BadNamePre D idx j c0) (hL : 8 * (16 + 24 + idx) + 16 ≤ softMax) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid header name \"" ++ cs.take idx ++ utf16 "\"" := by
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
  have hsb1 : SB h1 sbA va cs := hsb.frame (k1 sbA (Ne.symm nbs)) (k1 va (Ne.symm nbv))
  have hr1 : SBReady h1 := hR.sb.of_statics (by rw [e1]; rfl) (by rw [e1]; rfl)
  -- (2) sb.toString()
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
  have hR4 : FieldReady H4 e0 f loc MAX := hR.keepG hP.obj hB.obj (by decide) (by decide) (by decide) (by decide)
    st4.1 st4.2.1 (fun x hx hxp hxb => k4 x hx hxp hxb)
  have h4p : H4.get? p = some (.obj 12176 (pfs.setIfInBounds 0 (.ref (.addr H2.size)))) := by
    rw [eH4]; exact get?_put_self (by rw [hsz3]; have := fr2.grows; omega)
  have h4m : H4.get? m = some (.obj 3539 mfs) := by rw [k4 m hms (Ne.symm npm) (Ne.symm nbm)]; exact hm
  have hs4 : StrFields H4 h.size (h.size + 1) 0#32 D := by
    have := hsf2; rw [s1] at this
    exact this.keep (by rw [eH4, get?_put_ne (by omega), fr3.below _ (by omega)])
      (by rw [eH4, get?_put_ne (by omega), fr3.below _ (by omega)])
  -- (4) addHeaderFromString(line) throws
  have k4' : Kept h H4 p b := ⟨st4.1, st4.2.1, fun x hx hxp hxb => k4 x hx hxp hxb, by rw [sH4]; omega, st4.2.2⟩
  have str4 : H4.strings = h.strings := by
    rw [eH4]; show (sbMade H2).strings = h.strings; rw [fr3.strings, fr2.strings, e1]; rfl
  have hs4' : ∀ c, H4.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st4.1]
  have hst4' : ∀ c, H4.started c = h.started c := fun c => by simp [Heap.started, hs4', st4.2.1]
  have hN4 : TcharNot H4 c0 := by
    obtain ⟨us, t, T, h1, h2, h3, h4⟩ := hN
    exact ⟨us, t, T, by rw [hs4']; exact h1, h2,
      by rw [k4 t (get?_lt h3) (by intro e; rw [e, hP.obj] at h3; cases h3) (by intro e; rw [e, hB.obj] at h3; cases h3)]; exact h3,
      h4⟩
  obtain ⟨Y, e, r, d', fs', rA, hYe, hY1, hsfY, hfu, -, -, -⟩ := addHeaderFromString_badName env hR4
    (hrG.of_statics st4.1 st4.2.1) (k4'.latinLit str4 hlF hP.obj hB.obj) (hPR.of_statics st4.1 st4.2.1)
    (k4'.parseReady hPa hP.obj hB.obj) (hLR.of_statics st4.1 st4.2.1) (by simp only [hs4']; exact hff)
    (by rw [hst4']; exact hits) (by rw [hst4']; exact hfl) (by simp only [hs4']; exact hpre5) h4p hs4
    hA.bv hA.colon hA.lt hA.noc hA.hj hA.good (by rw [hA.bad]; exact hN4) hL
  have hidxl : idx ≤ cs.length := by
    have := hA.lt; obtain ⟨hu, -⟩ := hRep
    have hsz := fieldUnits_length (data := D) (Or.inl rfl); rw [hu] at hsz; simp at hsz; omega
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, by rw [hfu, lineFrom_rep hRep idx hidxl hsb.chars]⟩
  refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».correct _ _ _ h _).2 ?_)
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
  refine ARun.callRet (sb_length (sbProg_http env) hsb1 9767 (sbProg_http env).sbLengthSel) rfl ?_
  have hl0 : 0 < cs.length := by cases cs with | nil => exact absurd rfl hne | cons _ _ => simp
  simp only [show BitVec.sle (BitVec.ofNat 32 cs.length) 0#32 = false by
    rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, Specs.JDKBuffer.sle_ofNat' _ _ (by have := hsb.short; omega) (by omega)];
    simp; omega, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b24, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
  refine ARun.callRet hts rfl ?_
  refine ARun.initOk (init_of ⟨_, rfl⟩ hr2.sb) ?_
  refine ARun.callRet (rv := none) (sb_new (sbProg_http env) hr2) rfl ?_
  simp only [Heap.withObj, fr3.below p (by have := fr2.grows; omega), fr2.below p (by rw [s1]; exact hps), h1p]
  rw [← eH4]
  rw [s1]
  exact ARun.callThrew rA ARun.halt

/-- An iteration of the loop in a state of ordinal 10 whose step (`resumeOrSecondCR`) throws:
    `parse` throws the same. -/
theorem iter_10_threw (env : Env) {H H' : Heap} {p a b hb e : Nat} {pf fs bfs : Array Value} {pos lim off : Nat}
    {data : Array I32}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 10))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68793) [.ref (.addr p), .ref (.addr b)] H) (.threw e H')) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H (.threw e H') := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 10 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 4#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 5#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 6#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 7#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 8#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 9#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 10#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b40]
  exact ARun.callThrew hcall ARun.halt

theorem latinLit_keep4 {h H : Heap} {p b sA vA : Nat} {s : String} {pfs bfs sfs : Array Value} {V : Array I32}
    (hl : LatinLitOK h s) (hstr : H.strings.lookup (utf16 s) = h.strings.lookup (utf16 s))
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sA → a ≠ vA → H.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs))
    (hsA : h.get? sA = some (.obj 2314 sfs)) (hvA : h.get? vA = some (.iarr .byte V)) (hV : V.size = 16)
    (hsz : (strBytes (utf16 s)).size ≠ 16) : LatinLitOK H s := by
  unfold LatinLitOK; rw [hstr]
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · exact Or.inl hn
  · obtain ⟨fs, ho, f0, f1⟩ := hf.obj
    have nvv : va ≠ vA := by
      intro e; have := hf.arr; rw [e, hvA] at this; simp at this; subst this; exact hsz hV
    exact Or.inr ⟨a, va, hs, ⟨⟨fs, by rw [hobj a (get?_lt ho) (ne_obj ho hp (by decide)) (ne_obj ho hb (by decide))
      (ne_obj ho hsA (by decide)) (by intro e; rw [e, hvA] at ho; cases ho)]; exact ho, f0, f1⟩,
      by rw [hobj va (get?_lt hf.arr) (ne_iarr hf.arr hp) (ne_iarr hf.arr hb) (ne_iarr hf.arr hsA) nvv]; exact hf.arr,
      hf.coder01, hf.small, hf.even⟩⟩

/-- **`parse(input)` on a head whose field's name is not a token**, on a new parser (state
    `INITIAL`, an empty builder, a new map): the buffer holds a good status line, CR LF, the
    field's line (its name, before the first `:`, with a character that is not a `tchar`), CR LF,
    CR. `parse` throws a new `ProtocolException` whose message is `Invalid header name "`, the
    name, `"`. -/
theorem parse_badName (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu e0' ia locF fF c0 j : Nat}
    {pos lim off n0 n idx L E : Nat} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64} {MAX mc : I32}
    {xE : Ref}
    (hrD : DigitReady h) (hl : LitOK h) (hR : FieldReady h e0 f loc MAX)
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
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
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10)
    -- the field's line: its first character, n more, CR LF; then CR LF
    (hc0 : ubyte data (pos + n0 + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 2 + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + n0 + 3 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + 3 + off + i) ≠ 10)
    (hcr : ubyte data (pos + n0 + 3 + off + n) = 13) (hlf1 : ubyte data (pos + n0 + 3 + n + 1 + off) = 10)
    (hcr2 : ubyte data (pos + n0 + 3 + n + 2 + off) = 13) (hlf2 : ubyte data (pos + n0 + 3 + n + 3 + off) = 10)
    (hroom : pos + n0 + n + 6 < lim) (hn16 : n + 1 < 16)
    (hok : MaxOK MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1).toInt)
    (hbad : ∀ D, Rep D (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) → BadNamePre D idx j c0)
    (hrG : SBGrowReady h) (hlF : LatinLitOK h nameFmt) (hPR : ProtoReady h) (hPa : ParseReady h e0' ia)
    (hLR : LocaleReady h locF) (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr fF)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hN : TcharNot h c0) (hL : 8 * (16 + 24 + idx) + 16 ≤ softMax) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid header name \"" ++
        (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n).take idx ++ utf16 "\"" := by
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
  have hR1 : FieldReady H1 e0 f loc MAX := hR.keep4 hP.obj hB.obj sbo sbv stH1 dnH1 kh1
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
  have hS5 : StatesOK H5 vs := hS4.keep (fun a fs ha => by
    rw [o5 a (ne_obj ha af4 (by decide)) (ne_obj ha B4.obj (by decide))]; exact ha)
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
  have hstr5 : H5.strings.lookup (utf16 nameFmt) = h.strings.lookup (utf16 nameFmt) := by
    rw [str5, str4, str3, lk2 _ (by decide), str1, eH0]
    show hI.strings.lookup _ = _
    rw [eI, intern_lookup' (by decide)]
  have hs5 : ∀ c, H5.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st5']
  have hst5 : ∀ c, H5.started c = h.started c := fun c => by simp [Heap.started, hs5, dn5']
  have hlF5 : LatinLitOK H5 nameFmt := latinLit_keep4 hlF hstr5 kh5 hP.obj hB.obj sbo sbv sbsz (by rw [nameFmt_facts.2.1]; decide)
  have hN5 : TcharNot H5 c0 := by
    obtain ⟨us, t, T, h1, h2, h3, h4⟩ := hN
    exact ⟨us, t, T, by rw [hs5]; exact h1, h2,
      by rw [kh5 t (get?_lt h3) (ne_iarr h3 hP.obj) (ne_iarr h3 hB.obj) (ne_iarr h3 sbo)
        (by intro e; rw [e, sbv] at h3; cases h3)]; exact h3, h4⟩
  obtain ⟨Y, e, r, d', fs', r6, hYe, hY1, hsfY, hfu⟩ :=
    resumeOrSecondCR_badName env hP5 (by simp only [Array.size_setIfInBounds, sz2]; omega) sb5 (by simp) hR5 hm5' B5 (by omega)
      (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + off = pos + n0 + 3 + n + 2 + off by omega]; exact hcr2)
      ⟨npb, nbn, nbv', nhn, nhv'⟩ (hrG.of_statics st5' dn5') hlF5 (hPR.of_statics st5' dn5')
      (parseReady_keep4 hPa st5' dn5' kh5 hP.obj hB.obj sbo sbv) (hLR.of_statics st5' dn5')
      (by simp only [hs5]; exact hff) (by rw [hst5]; exact hits) (by rw [hst5]; exact hfl) (by simp only [hs5]; exact hpre5)
      hN5 hbad hL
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

end Specs.HttpBadName
