/-
  Specs/HttpTwoArg.lean — `String.format` of a message with two `%s` (issue #16).

  NOT trusted.  `Formatter.format(l, "P%sM%sQ", args)` with two arguments of known `toString()`,
  for the parser's messages with two arguments.
-/
import Specs.HttpChar

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpTwoArg

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto Specs.HttpCaps Specs.HttpLong Specs.HttpBadStatus Specs.HttpBadName Specs.HttpChar

theorem max_le_sum (a b : Nat) : max a b ≤ a + b := by omega

theorem bound_step {c L : Nat} (h : 2 * c + 2 ≤ 2147483639) (hL : L ≤ 2147483639) : c + max (L - c) (c + 2) ≤ softMax := by
  show _ ≤ 2147483639; omega

/-- **`formatter.format(l, "P%sM%sQ", args)`** with two arguments as `format_oneSpecGen` takes one:
    the builder then holds `cs`, `P`, the first's string, `M`, the second's, `Q`. -/
theorem format_twoSpecGen (env : Env) {h : Heap} {fm b va cap s sva a a2 ar e0 ia n n2 ca ca2 : Nat} {ffs afs afs2 : Array Value}
    {cs units units2 : List Nat} {fdata : Array I32} {argv : Array Ref} (l : Ref)
    (hfm : h.get? fm = some (.obj 3527 ffs)) (hfa : ffs[0]? = some (.ref (.addr b)))
    (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hsb : SBC h b va cs cap) (hf : StrFields h s sva 0#32 fdata) (hfb : ByteVals fdata)
    (hpct : scanFrom fdata 37#32 0 fdata.size = some n) (hn0 : 0 < n) (hsl : latin1At fdata (n + 1) = 115)
    (hmid : scanFrom fdata 37#32 (n + 2) (fdata.size - (n + 2)) = some n2) (hn12 : n + 2 < n2)
    (hsl2 : latin1At fdata (n2 + 1) = 115)
    (hn2 : n2 + 2 < fdata.size) (hrest : scanFrom fdata 37#32 (n2 + 2) (fdata.size - (n2 + 2)) = none)
    (ha : h.get? a = some (.obj ca afs)) (hnf : (GenHttp.Prog env).subTy (.cls ca) (.cls 3526) = false) (hca : ca ≠ 2314)
    (hts : ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → x ≠ b → x ≠ va → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = units)
    (ha2 : h.get? a2 = some (.obj ca2 afs2)) (hnf2 : (GenHttp.Prog env).subTy (.cls ca2) (.cls 3526) = false) (hca2 : ca2 ≠ 2314)
    (hts2 : ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → x ≠ b → x ≠ va → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a2)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = units2)
    (har : h.get? ar = some (.rarr (.cls 0) argv)) (ha0 : argv[0]? = some (.addr a)) (ha1 : argv[1]? = some (.addr a2))
    (hargs : argv.size < 2 ^ 31)
    (hsv : sva ≠ va)
    (hL : 32 * (cap + cs.length + fdata.size + units.length + units2.length) + 64 ≤ softMax) :
    ∃ h' va' cap', Runs (GenHttp.Prog env) (.invoke (.virtual 18202) [.ref (.addr fm), .ref l, .ref (.addr s), .ref (.addr ar)] h)
        (.returned (some (.ref (.addr fm))) h') ∧
      SBC h' b va' (cs ++ lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) (n2 - (n + 2)) ++ units2 ++
        lineFrom fdata (n2 + 2) (fdata.size - (n2 + 2))) cap' ∧
      h.size ≤ h'.size ∧ (∀ x, x < h.size → x ≠ b → x ≠ va → h'.get? x = h.get? x) ∧
      h'.statics = h.statics ∧ h'.done = h.done := by
  have hL' : 32 * (cap + cs.length + fdata.size + units.length + units2.length) + 64 ≤ 2147483639 := hL
  have hfits := hsb.fits
  obtain ⟨bfs, hbo, -, -, -, -⟩ := hsb.obj
  obtain ⟨vd, hvo, -, -⟩ := hsb.arr
  obtain ⟨sfs, hso, -, -⟩ := hf.obj
  have hao := ha
  have hao2 := ha2
  have hsvo := hf.arr
  have ne_of : ∀ {x y : Nat} {o1 o2 : HeapObj}, h.get? x = some o1 → h.get? y = some o2 → o1 ≠ o2 → x ≠ y := by
    intro x y o1 o2 e1 e2 hne e; rw [e, e2] at e1; exact hne (Option.some.inj e1).symm
  have hbs := get?_lt hbo
  have hvs := get?_lt hvo
  have hfms := get?_lt hfm
  have hss := get?_lt hso
  have hsvs := get?_lt hsvo
  have has := get?_lt hao
  have has2 := get?_lt hao2
  have hars := get?_lt har
  have fmb : fm ≠ b := ne_of hfm hbo (by simp)
  have fmv : fm ≠ va := ne_of hfm hvo (by simp)
  have sb : s ≠ b := ne_of hso hbo (by simp)
  have sv : s ≠ va := ne_of hso hvo (by simp)
  have svb : sva ≠ b := ne_of hsvo hbo (by simp)
  have ab : a ≠ b := ne_of hao hbo (by simp; intro e; exact absurd e hca)
  have av : a ≠ va := ne_of hao hvo (by simp)
  have ab2 : a2 ≠ b := ne_of hao2 hbo (by simp; intro e; exact absurd e hca2)
  have av2 : a2 ≠ va := ne_of hao2 hvo (by simp)
  have arb : ar ≠ b := ne_of har hbo (by simp)
  have arv : ar ≠ va := ne_of har hvo (by simp)
  -- parse
  obtain ⟨H1, arr, hparse, ⟨lf, hlf, hlf1, hlf2, mc, hlf0⟩, hea, hasz, hp0, hp1, hp2, hp3, hp4, hfx1, hsp, hfx2, hsp2, hfx3,
    hsz1, hk1, hst1, hdn1⟩ := parse_twoSpec env hR hf hpct hn0 hsl hmid hn12 hsl2 hn2 hrest
  obtain ⟨m, hm⟩ : ∃ m, n2 - (n + 2) = m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, fdata.size - (n2 + 2) = q := ⟨_, rfl⟩
  have hm' : n2 = n + 2 + m := by omega
  have hq' : fdata.size = n2 + 2 + q := by omega
  rw [hm, hq]
  have hits1 : H1.started 3419 = true := by simpa [Heap.started, Heap.staticsOf?, hst1, hdn1] using hits
  obtain ⟨H2, eH2⟩ : ∃ y, y = H1.alloc (.obj 3419 (itrOf 0#32 (-1#32) mc h.size)) := ⟨_, rfl⟩
  have sH2 : H2.size = h.size + 8 := by rw [eH2, size_alloc, hsz1]
  have k2 : ∀ x, x < H1.size → H2.get? x = H1.get? x := fun x hx => by rw [eH2]; exact get?_alloc_lt hx
  have k2h : ∀ x, x < h.size → H2.get? x = h.get? x := fun x hx => by rw [k2 x (by omega)]; exact hk1 x hx
  have hit2 : H2.get? (h.size + 7) = some (.obj 3419 (itrOf 0#32 (-1#32) mc h.size)) := by
    rw [eH2, ← hsz1]; exact get?_alloc_self _ _
  have st2 : H2.statics = h.statics := by rw [eH2]; exact hst1
  have dn2 : H2.done = h.done := by rw [eH2]; exact hdn1
  have I0 : FmtInv H2 H2 b va (h.size + 7) va := ⟨fun _ _ _ _ _ => rfl, Or.inl rfl, Nat.le_refl _, rfl, rfl⟩
  have stG : ∀ {G : Heap}, G.statics = H2.statics → G.done = H2.done → ∀ c, G.started c = h.started c := by
    intro G e1 e2 c; simp [Heap.started, Heap.staticsOf?, e1, e2, st2, dn2]
  have preG : ∀ {G : Heap}, G.statics = H2.statics → ∃ ps, G.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f) := by
    intro G e1; simpa [Heap.staticsOf?, e1, st2] using hpre
  have rG : ∀ {G : Heap}, G.statics = H2.statics → G.done = H2.done → SBGrowReady G := fun e1 e2 =>
    hr.of_statics (by rw [e1, st2]) (by rw [e2, dn2])
  -- the objects below `H2`'s size that the loop reads
  have kI : ∀ {G v}, FmtInv H2 G b va (h.size + 7) v → ∀ x, x < h.size → x ≠ b → x ≠ va → G.get? x = h.get? x :=
    fun I x hx h1 h2 => by rw [I.keep x (by omega) h1 h2 (by omega)]; exact k2h x hx
  have kN : ∀ {G v}, FmtInv H2 G b va (h.size + 7) v → ∀ x, h.size ≤ x → x < h.size + 7 → G.get? x = H1.get? x :=
    fun I x h1 h2 => by rw [I.keep x (by omega) (by omega) (by omega) (by omega)]; exact k2 x (by omega)
  have hel : ∀ {G v}, FmtInv H2 G b va (h.size + 7) v → G.get? h.size = some (.obj 3417 lf) :=
    fun I => by rw [kN I h.size (Nat.le_refl _) (by omega)]; exact hlf
  have hea' : ∀ {G v}, FmtInv H2 G b va (h.size + 7) v → G.get? (h.size + 2) = some (.rarr (.cls 0) arr) :=
    fun I => by rw [kN I (h.size + 2) (by omega) (by omega)]; exact hea
  have g0 : arr.getD 0 .null = .addr (h.size + 1) := by simp [Array.getD_eq_getD_getElem?, hp0]
  have g1 : arr.getD 1 .null = .addr (h.size + 3) := by simp [Array.getD_eq_getD_getElem?, hp1]
  have g2 : arr.getD 2 .null = .addr (h.size + 4) := by simp [Array.getD_eq_getD_getElem?, hp2]
  have g3 : arr.getD 3 .null = .addr (h.size + 5) := by simp [Array.getD_eq_getD_getElem?, hp3]
  have g4 : arr.getD 4 .null = .addr (h.size + 6) := by simp [Array.getD_eq_getD_getElem?, hp4]
  have ga1 : argv.getD 1 .null = .addr a2 := by simp [Array.getD_eq_getD_getElem?, ha1]
  have ga : argv.getD 0 .null = .addr a := by simp [Array.getD_eq_getD_getElem?, ha0]
  have hj1 : argv.size > 1 := by
    rcases Nat.lt_or_ge 1 argv.size with e | e
    · exact e
    · simp [Array.getElem?_eq_none (show argv.size ≤ 1 by omega)] at ha1
  have hlen1 : (cs ++ lineFrom fdata 0 n).length = cs.length + n := by simp [lineFrom_length]
  have hlen2 : (cs ++ lineFrom fdata 0 n ++ units).length = cs.length + n + units.length := by
    simp [lineFrom_length]; omega
  have hlen3 : (cs ++ lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) m).length =
      cs.length + n + units.length + m := by simp [lineFrom_length]; omega
  have hlen4 : (cs ++ lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) m ++ units2).length =
      cs.length + n + units.length + m + units2.length := by simp [lineFrom_length]; omega
  -- piece 1: `P`
  obtain ⟨G1, eG1⟩ : ∃ y, y = H2.put (h.size + 7) (.obj 3419 (itrOf (BitVec.ofNat 32 (0 + 1)) (BitVec.ofNat 32 0) mc h.size)) := ⟨_, rfl⟩
  have I0' : FmtInv H2 G1 b va (h.size + 7) va := by rw [eG1]; exact I0.put_it _
  have hfxG1 : G1.get? (h.size + 1) = some (.obj 3531 (fixedOf s 0 n)) := by rw [kN I0' _ (by omega) (by omega)]; exact hfx1
  have hsbG1 : SBC G1 b va cs cap := Specs.HttpFormat.SBC.keep hsb (by rw [eG1, get?_put_ne (by omega)]; exact k2h b hbs)
    (by rw [eG1, get?_put_ne (by omega)]; exact k2h va hvs)
  have hfG1 : StrFields G1 s sva 0#32 fdata := Specs.HttpFormat.StrFields.keep hf (kI I0' s hss sb sv) (kI I0' sva hsvs svb hsv)
  obtain ⟨G1', v1, c1, hrun1, hsb1, hc1, hv1, hsz1', hk1', hst1', hdn1', -, -⟩ :=
    fixedPrint_runs env .null l hfxG1 (by rw [kI I0' fm hfms fmb fmv]; exact hfm) hfa (rG I0'.statics I0'.done) hsbG1 hfG1 hfb
      (Nat.zero_le n) (by omega) (preG I0'.statics) (bound_step (by omega) (by simp only [Nat.sub_zero]; omega))
  simp only [Nat.sub_zero] at hsb1 hc1
  replace hc1 := Nat.le_trans hc1 (max_le_sum _ _)
  have I1 : FmtInv H2 G1' b va (h.size + 7) v1 := I0'.print hk1' hv1 hsz1' hst1' hdn1'
  have hit1 : G1'.get? (h.size + 7) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (0 + 1)) (BitVec.ofNat 32 0) mc h.size)) := by
    rw [hk1' _ (by have := I0'.size; omega) (by omega) (by omega), eG1]; exact get?_put_self (by rw [sH2]; omega)
  -- piece 2: the first `%s`
  obtain ⟨G2, eG2⟩ : ∃ y, y = G1'.put (h.size + 7) (.obj 3419 (itrOf (BitVec.ofNat 32 (1 + 1)) (BitVec.ofNat 32 1) mc h.size)) := ⟨_, rfl⟩
  have I1' : FmtInv H2 G2 b va (h.size + 7) v1 := by rw [eG2]; exact I1.put_it _
  have v1ne := I1.v_ne (by omega) (by omega)
  have hsbG2 : SBC G2 b v1 (cs ++ lineFrom fdata 0 n) c1 := Specs.HttpFormat.SBC.keep hsb1 (by rw [eG2, get?_put_ne (by omega)])
    (by rw [eG2, get?_put_ne v1ne])
  obtain ⟨G2t, st', sva', dt, hrunT, hfrT, hsfT, hbvT, hunT⟩ := hts G2 (by rw [I1'.statics, st2]) (by rw [I1'.done, dn2])
    (fun x hx hxb hxv => kI I1' x hx hxb hxv)
  have hdt : dt.size = units.length := by rw [← hunT, lineFrom_length]
  obtain ⟨G2', v2, c2, hrun2, hsb2, hc2, hv2, hsz2', hk2', hst2', hdn2', -, -⟩ :=
    specPrint_gen env l (by rw [kN I1' (h.size + 3) (by omega) (by omega)]; exact hsp)
      (by rw [kI I1' fm hfms fmb fmv]; exact hfm) hfa (by rw [kI I1' a has ab av]; exact hao) hnf
      (by rw [stG I1'.statics I1'.done]; exact hfl) hrunT hfrT (rG I1'.statics I1'.done) hsbG2 hsfT hbvT
      (bound_step (by omega) (by rw [hlen1, hdt]; omega)) (by rw [hlen1, hdt]; omega)
  rw [hunT] at hsb2
  rw [hdt] at hc2
  replace hc2 := Nat.le_trans hc2 (max_le_sum _ _)
  have I2 : FmtInv H2 G2' b va (h.size + 7) v2 := I1'.print hk2' hv2 hsz2' hst2' hdn2'
  have hit2' : G2'.get? (h.size + 7) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (1 + 1)) (BitVec.ofNat 32 1) mc h.size)) := by
    rw [hk2' _ (by have := I1'.size; omega) (by omega) v1ne.symm, eG2]
    exact get?_put_self (by have := I1.size; omega)
  -- piece 3: `M`
  obtain ⟨G3, eG3⟩ : ∃ y, y = G2'.put (h.size + 7) (.obj 3419 (itrOf (BitVec.ofNat 32 (2 + 1)) (BitVec.ofNat 32 2) mc h.size)) := ⟨_, rfl⟩
  have I2' : FmtInv H2 G3 b va (h.size + 7) v2 := by rw [eG3]; exact I2.put_it _
  have v2ne := I2.v_ne (by omega) (by omega)
  have hsbG3 : SBC G3 b v2 (cs ++ lineFrom fdata 0 n ++ units) c2 :=
    Specs.HttpFormat.SBC.keep hsb2 (by rw [eG3, get?_put_ne (by omega)]) (by rw [eG3, get?_put_ne v2ne])
  have hfG3 : StrFields G3 s sva 0#32 fdata := Specs.HttpFormat.StrFields.keep hf (kI I2' s hss sb sv) (kI I2' sva hsvs svb hsv)
  obtain ⟨G3', v3, c3, hrun3, hsb3, hc3, hv3, hsz3', hk3', hst3', hdn3', -, -⟩ :=
    fixedPrint_runs env .null l (by rw [kN I2' (h.size + 4) (by omega) (by omega)]; exact hfx2)
      (by rw [kI I2' fm hfms fmb fmv]; exact hfm) hfa (rG I2'.statics I2'.done) hsbG3 hfG3 hfb
      (by omega) (by omega) (preG I2'.statics) (bound_step (by omega) (by rw [hlen2]; omega))
  rw [hm] at hsb3 hc3
  replace hc3 := Nat.le_trans hc3 (max_le_sum _ _)
  have I3 : FmtInv H2 G3' b va (h.size + 7) v3 := I2'.print hk3' hv3 hsz3' hst3' hdn3'
  have hit3 : G3'.get? (h.size + 7) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (2 + 1)) (BitVec.ofNat 32 2) mc h.size)) := by
    rw [hk3' _ (by have := I2'.size; omega) (by omega) v2ne.symm, eG3]
    exact get?_put_self (by have := I2.size; omega)
  -- piece 4: the second `%s`
  obtain ⟨G4, eG4⟩ : ∃ y, y = G3'.put (h.size + 7) (.obj 3419 (itrOf (BitVec.ofNat 32 (3 + 1)) (BitVec.ofNat 32 3) mc h.size)) := ⟨_, rfl⟩
  have I3' : FmtInv H2 G4 b va (h.size + 7) v3 := by rw [eG4]; exact I3.put_it _
  have v3ne := I3.v_ne (by omega) (by omega)
  have hsbG4 : SBC G4 b v3 (cs ++ lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) m) c3 :=
    Specs.HttpFormat.SBC.keep hsb3 (by rw [eG4, get?_put_ne (by omega)]) (by rw [eG4, get?_put_ne v3ne])
  obtain ⟨G4t, st4', sva4', dt4, hrunT4, hfrT4, hsfT4, hbvT4, hunT4⟩ := hts2 G4 (by rw [I3'.statics, st2]) (by rw [I3'.done, dn2])
    (fun x hx hxb hxv => kI I3' x hx hxb hxv)
  have hdt4 : dt4.size = units2.length := by rw [← hunT4, lineFrom_length]
  obtain ⟨G4', v4, c4, hrun4, hsb4, hc4, hv4, hsz4', hk4', hst4', hdn4', -, -⟩ :=
    specPrint_gen env l (by rw [kN I3' (h.size + 5) (by omega) (by omega)]; exact hsp2)
      (by rw [kI I3' fm hfms fmb fmv]; exact hfm) hfa (by rw [kI I3' a2 has2 ab2 av2]; exact hao2) hnf2
      (by rw [stG I3'.statics I3'.done]; exact hfl) hrunT4 hfrT4 (rG I3'.statics I3'.done) hsbG4 hsfT4 hbvT4
      (bound_step (by omega) (by rw [hlen3, hdt4]; omega)) (by rw [hlen3, hdt4]; omega)
  rw [hunT4] at hsb4
  rw [hdt4] at hc4
  replace hc4 := Nat.le_trans hc4 (max_le_sum _ _)
  have I4 : FmtInv H2 G4' b va (h.size + 7) v4 := I3'.print hk4' hv4 hsz4' hst4' hdn4'
  have hit4 : G4'.get? (h.size + 7) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (3 + 1)) (BitVec.ofNat 32 3) mc h.size)) := by
    rw [hk4' _ (by have := I3'.size; omega) (by omega) v3ne.symm, eG4]
    exact get?_put_self (by have := I3.size; omega)
  -- piece 5: `Q`
  obtain ⟨G5, eG5⟩ : ∃ y, y = G4'.put (h.size + 7) (.obj 3419 (itrOf (BitVec.ofNat 32 (4 + 1)) (BitVec.ofNat 32 4) mc h.size)) := ⟨_, rfl⟩
  have I4' : FmtInv H2 G5 b va (h.size + 7) v4 := by rw [eG5]; exact I4.put_it _
  have v4ne := I4.v_ne (by omega) (by omega)
  have hsbG5 : SBC G5 b v4 (cs ++ lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) m ++ units2) c4 :=
    Specs.HttpFormat.SBC.keep hsb4 (by rw [eG5, get?_put_ne (by omega)]) (by rw [eG5, get?_put_ne v4ne])
  have hfG5 : StrFields G5 s sva 0#32 fdata := Specs.HttpFormat.StrFields.keep hf (kI I4' s hss sb sv) (kI I4' sva hsvs svb hsv)
  obtain ⟨G5', v5, c5, hrun5, hsb5, hc5, hv5, hsz5', hk5', hst5', hdn5', -, -⟩ :=
    fixedPrint_runs env .null l (by rw [kN I4' (h.size + 6) (by omega) (by omega)]; exact hfx3)
      (by rw [kI I4' fm hfms fmb fmv]; exact hfm) hfa (rG I4'.statics I4'.done) hsbG5 hfG5 hfb
      (by omega) (Nat.le_refl _) (preG I4'.statics) (bound_step (by omega) (by rw [hlen4]; omega))
  clear hc5
  rw [hq] at hsb5
  have I5 : FmtInv H2 G5' b va (h.size + 7) v5 := I4'.print hk5' hv5 hsz5' hst5' hdn5'
  have hit5 : G5'.get? (h.size + 7) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (4 + 1)) (BitVec.ofNat 32 4) mc h.size)) := by
    rw [hk5' _ (by have := I4'.size; omega) (by omega) v4ne.symm, eG5]
    exact get?_put_self (by have := I4.size; omega)
  refine ⟨G5', v5, c5, ?_, by simpa only [List.append_assoc] using hsb5, by have := I5.size; omega,
    fun x hx h1 h2 => kI I5 x hx h1 h2, by rw [I5.statics, st2], by rw [I5.done, dn2]⟩
  -- the run
  refine runs_virtual_of_select hfm (show (GenHttp.Prog env).select 3527 18202 = some 18202 by kernel_rfl)
    (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».at_prog env) rfl ((GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b0]
  refine ARun.callRet (ensureOpen_runs env hfm hfa) rfl ?_
  refine ARun.callRet hparse rfl ?_
  refine ARun.callRet (iterator_runs env hlf hlf0 hits1) rfl ?_
  rw [← eH2, hsz1]
  refine ARun.jump ?_
  refine fmtLoop_fixed env (c := 0) (k := 5) hit2 (hel I0) hlf0 hlf1 hlf2 (hea' I0) (by omega) (by omega) (by omega) (by omega)
    g0 (by rw [kN I0 (h.size + 1) (by omega) (by omega)]; exact hfx1) (by omega) (by rw [← eG1]; exact hrun1) ?_
  refine fmtLoop_spec env (c := 1) (k := 5) (j := 0) hit1 (hel I1) hlf0 hlf1 hlf2 (hea' I1) (by omega) (by omega) (by omega)
    (by omega) g1 (by rw [kN I1 (h.size + 3) (by omega) (by omega)]; exact hsp) (by omega) rfl
    (by rw [kI I1 ar hars arb arv]; exact har) (by omega) (by decide) (by omega) hargs (by rw [ga, ← eG2]; exact hrun2) ?_
  refine fmtLoop_fixed env (c := 2) (k := 5) hit2' (hel I2) hlf0 hlf1 hlf2 (hea' I2) (by omega) (by omega) (by omega) (by omega)
    g2 (by rw [kN I2 (h.size + 4) (by omega) (by omega)]; exact hfx2) (by omega) (by rw [← eG3]; exact hrun3) ?_
  refine fmtLoop_spec env (c := 3) (k := 5) (j := 1) hit3 (hel I3) hlf0 hlf1 hlf2 (hea' I3) (by omega) (by omega) (by omega)
    (by omega) g3 (by rw [kN I3 (h.size + 5) (by omega) (by omega)]; exact hsp2) (by omega) rfl
    (by rw [kI I3 ar hars arb arv]; exact har) (by omega) (by decide) hj1 hargs (by rw [ga1, ← eG4]; exact hrun4) ?_
  refine fmtLoop_fixed env (c := 4) (k := 5) hit4 (hel I4) hlf0 hlf1 hlf2 (hea' I4) (by omega) (by omega) (by omega) (by omega)
    g4 (by rw [kN I4 (h.size + 6) (by omega) (by omega)]; exact hfx3) (by omega) (by rw [← eG5]; exact hrun5) ?_
  exact fmtLoop_end env hit5 (hel I5) hlf2

/-- **`String.format("P%sM%sQ", args)`** with two arguments of known `toString()`. -/
theorem stringFormatTwoGen (env : Env) {h : Heap} {s sva a a2 ar e0 ia n n2 loc f ca ca2 : Nat} {afs afs2 : Array Value}
    {fdata : Array I32} {units units2 : List Nat} {argv : Array Ref}
    (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hf : StrFields h s sva 0#32 fdata) (hfb : ByteVals fdata)
    (hpct : scanFrom fdata 37#32 0 fdata.size = some n) (hn0 : 0 < n) (hsl : latin1At fdata (n + 1) = 115)
    (hmid : scanFrom fdata 37#32 (n + 2) (fdata.size - (n + 2)) = some n2) (hn12 : n + 2 < n2)
    (hsl2 : latin1At fdata (n2 + 1) = 115)
    (hn2 : n2 + 2 < fdata.size) (hrest : scanFrom fdata 37#32 (n2 + 2) (fdata.size - (n2 + 2)) = none)
    (ha : h.get? a = some (.obj ca afs)) (hnf : (GenHttp.Prog env).subTy (.cls ca) (.cls 3526) = false) (hca : ca ≠ 2314)
    (hts : ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = units)
    (ha2 : h.get? a2 = some (.obj ca2 afs2)) (hnf2 : (GenHttp.Prog env).subTy (.cls ca2) (.cls 3526) = false) (hca2 : ca2 ≠ 2314)
    (hts2 : ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a2)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = units2)
    (har : h.get? ar = some (.rarr (.cls 0) argv)) (ha0 : argv[0]? = some (.addr a)) (ha1 : argv[1]? = some (.addr a2))
    (hargs : argv.size < 2 ^ 31)
    (hL : 32 * (16 + fdata.size + units.length + units2.length) + 64 ≤ softMax) :
    ∃ h' r data', Calls (GenHttp.Prog env) 1 9608 [.ref (.addr s), .ref (.addr ar)] h (.returned (some (.ref (.addr r))) h') ∧
      StrFields h' r (r + 1) 0#32 data' ∧
      fieldUnits 0#32 data' = lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) (n2 - (n + 2)) ++ units2 ++
        lineFrom fdata (n2 + 2) (fdata.size - (n2 + 2)) ∧
      h.size ≤ h'.size ∧ (∀ x, x < h.size → h'.get? x = h.get? x) ∧ h'.statics = h.statics ∧ h'.done = h.done := by
  obtain ⟨H, eH⟩ : ∃ y, y = h.alloc (.obj 3527 #[.ref .null, .ref .null, .ref .null]) := ⟨_, rfl⟩
  have sH : H.size = h.size + 1 := by rw [eH, size_alloc]
  have hfmH : H.get? h.size = some (.obj 3527 #[.ref .null, .ref .null, .ref .null]) := by rw [eH]; exact get?_alloc_self _ _
  obtain ⟨K, eK⟩ : ∃ y, y = (sbMade H).put h.size (.obj 3527 #[.ref (.addr H.size), .ref (.addr loc), .ref .null]) := ⟨_, rfl⟩
  obtain ⟨frM, sM⟩ := sbMade_frame H
  have sK : K.size = h.size + 3 := by rw [eK, size_put, sM, sH]
  have stK : K.statics = h.statics := by rw [eK, PipeIO.statics_put, frM.statics, eH]; rfl
  have dnK : K.done = h.done := by rw [eK]; show (sbMade H).done = h.done; rw [frM.done, eH]; rfl
  have kK : ∀ x, x < h.size → K.get? x = h.get? x := fun x hx => by
    rw [eK, get?_put_ne (by omega), frM.below x (by omega), eH, get?_alloc_lt hx]
  have hfmK : K.get? h.size = some (.obj 3527 #[.ref (.addr H.size), .ref (.addr loc), .ref .null]) := by
    rw [eK]; exact get?_put_self (by rw [sM]; omega)
  have hsbK : SBC K H.size (H.size + 1) [] 16 :=
    Specs.HttpFormat.SBC.keep (sbMade_sb H).toSBC (by rw [eK, get?_put_ne (by omega)]) (by rw [eK, get?_put_ne (by omega)])
  have hsK : ∀ c, K.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stK]
  have hstK : ∀ c, K.started c = h.started c := fun c => by simp [Heap.started, hsK, dnK]
  have hrK : SBGrowReady K := hr.of_statics stK dnK
  have hfK : StrFields K s sva 0#32 fdata := Specs.HttpFormat.StrFields.keep hf (kK s (get?_lt hf.obj.choose_spec.1)) (kK sva (get?_lt hf.arr))
  have hsvs := get?_lt hf.arr
  obtain ⟨K', va', cap', hfmt, hsb', hsz', hk', hst', hdn'⟩ :=
    format_twoSpecGen env (.addr loc) hfmK rfl (hR.keep stK dnK kK) hrK (by rw [hstK]; exact hits) (by rw [hstK]; exact hfl)
      (by simp only [hsK]; exact hpre) hsbK hfK hfb hpct hn0 hsl hmid hn12 hsl2 hn2 hrest (by rw [kK a (get?_lt ha)]; exact ha) hnf hca
      (fun G e1 e2 hk => hts G (e1.trans stK) (e2.trans dnK) (fun x hx => (hk x (by omega) (by omega) (by omega)).trans (kK x hx)))
      (by rw [kK a2 (get?_lt ha2)]; exact ha2) hnf2 hca2
      (fun G e1 e2 hk => hts2 G (e1.trans stK) (e2.trans dnK) (fun x hx => (hk x (by omega) (by omega) (by omega)).trans (kK x hx)))
      (by rw [kK ar (get?_lt har)]; exact har) ha0 ha1 hargs (by omega) (by simpa using hL)
  have hne : ([] ++ lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) (n2 - (n + 2)) ++ units2 ++
      lineFrom fdata (n2 + 2) (fdata.size - (n2 + 2))) ≠ [] := by
    intro e; have := congrArg List.length e; simp [lineFrom_length] at this; omega
  obtain ⟨K'', d', hts, hsf, hfu, hfr, hsz''⟩ :=
    fmtToString_runs env (by rw [hk' h.size (by omega) (by omega) (by omega)]; exact hfmK) rfl (hrK.of_statics hst' hdn') hsb' hne
  refine ⟨K'', K'.size, d', ?_, hsf, by rw [hfu]; simp, by have := hfr.grows; omega,
    fun x hx => by rw [hfr.below x (by omega), hk' x (by omega) (by omega) (by omega), kK x hx],
    by rw [hfr.statics, hst', stK], by rw [hfr.done, hdn', dnK]⟩
  rw [GenHttp.java_lang_String.«format_Ljava_lang_StringALjava_lang_Object_Ljava_lang_String».calls_iff env _ _ h hR.str.started1]
  simp only [AReaches, GenHttp.java_lang_String.«format_Ljava_lang_StringALjava_lang_Object_Ljava_lang_String».step, GenHttp.java_lang_String.«format_Ljava_lang_StringALjava_lang_Object_Ljava_lang_String».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hR.formatter) ?_
  rw [show (GenHttp.Prog env).fieldsOf 3527 = #[.ref .null, .ref .null, .ref .null] by kernel_rfl, ← eH]
  refine ARun.callRet (formatterInit_runs env hfmH (hLR.of_statics (by rw [eH]; rfl) (by rw [eH]; rfl)) (by rw [eH]; exact hff)
    (hr.toSBReady.of_statics (by rw [eH]; rfl) (by rw [eH]; rfl))) rfl ?_
  rw [← eK]
  refine ARun.callRet (rv := some (.ref (.addr h.size))) (h2 := K') ?_ rfl ?_
  · refine runs_virtual_of_select hfmK (show (GenHttp.Prog env).select 3527 18201 = some 18201 by kernel_rfl)
      (GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».at_prog env) rfl ((GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».correct _ _ _ _ K _).2 ?_)
    simp only [AReaches, GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b0, Heap.withField, Heap.withObj, hfmK, RetTy.proj,
      show (#[Value.ref (.addr H.size), .ref (.addr loc), .ref .null])[1]? = some (.ref (.addr loc)) from rfl]
    exact ARun.callRet hfmt rfl ARun.halt
  refine ARun.callRet hts rfl ?_
  exact ARun.halt

/-- **`protocolException("P%sM%sQ", args)`** with two arguments of known `toString()`. -/
theorem protocolExceptionTwoGen (env : Env) {h : Heap} {p s sva a a2 ar e0 ia n n2 loc f ca ca2 : Nat} {afs afs2 : Array Value}
    {fdata : Array I32} {units units2 : List Nat} {argv : Array Ref}
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hf : StrFields h s sva 0#32 fdata) (hfb : ByteVals fdata)
    (hpct : scanFrom fdata 37#32 0 fdata.size = some n) (hn0 : 0 < n) (hsl : latin1At fdata (n + 1) = 115)
    (hmid : scanFrom fdata 37#32 (n + 2) (fdata.size - (n + 2)) = some n2) (hn12 : n + 2 < n2)
    (hsl2 : latin1At fdata (n2 + 1) = 115)
    (hn2 : n2 + 2 < fdata.size) (hrest : scanFrom fdata 37#32 (n2 + 2) (fdata.size - (n2 + 2)) = none)
    (ha : h.get? a = some (.obj ca afs)) (hnf : (GenHttp.Prog env).subTy (.cls ca) (.cls 3526) = false) (hca : ca ≠ 2314)
    (hts : ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = units)
    (ha2 : h.get? a2 = some (.obj ca2 afs2)) (hnf2 : (GenHttp.Prog env).subTy (.cls ca2) (.cls 3526) = false) (hca2 : ca2 ≠ 2314)
    (hts2 : ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a2)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = units2)
    (har : h.get? ar = some (.rarr (.cls 0) argv)) (ha0 : argv[0]? = some (.addr a)) (ha1 : argv[1]? = some (.addr a2))
    (hargs : argv.size < 2 ^ 31)
    (hL : 32 * (16 + fdata.size + units.length + units2.length) + 64 ≤ softMax) :
    ∃ Y r data' fs', Runs (GenHttp.Prog env) (.invoke (.special 68786) [.ref (.addr p), .ref (.addr s), .ref (.addr ar)] h)
        (.returned (some (.ref (.addr h.size))) Y) ∧
      Y.get? h.size = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧
      StrFields Y r (r + 1) 0#32 data' ∧
      fieldUnits 0#32 data' = lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) (n2 - (n + 2)) ++ units2 ++
        lineFrom fdata (n2 + 2) (fdata.size - (n2 + 2)) ∧
      h.size < Y.size ∧ (∀ x, x < h.size → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  obtain ⟨H, eH⟩ : ∃ y, y = h.alloc (.obj 11404 pNew) := ⟨_, rfl⟩
  have sH : H.size = h.size + 1 := by rw [eH, size_alloc]
  have kH : ∀ x, x < h.size → H.get? x = h.get? x := fun x hx => by rw [eH]; exact get?_alloc_lt hx
  have hpH : H.get? h.size = some (.obj 11404 pNew) := by rw [eH]; exact get?_alloc_self _ _
  have stH : H.statics = h.statics := by rw [eH]; rfl
  have dnH : H.done = h.done := by rw [eH]; rfl
  have hsH : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stH]
  have hstH : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hsH, dnH]
  obtain ⟨K, r, d', hcall, hsf, hfu, hszK, hkK, hstK, hdnK⟩ :=
    stringFormatTwoGen env (hR.keep stH dnH kH) (hr.of_statics stH dnH) (hLR.of_statics stH dnH)
      (by simp only [hsH]; exact hff) (by rw [hstH]; exact hits) (by rw [hstH]; exact hfl) (by simp only [hsH]; exact hpre)
      (Specs.HttpFormat.StrFields.keep hf (kH s (get?_lt hf.obj.choose_spec.1)) (kH sva (get?_lt hf.arr))) hfb hpct hn0 hsl hmid hn12 hsl2 hn2 hrest
      (by rw [kH a (get?_lt ha)]; exact ha) hnf hca
      (fun G e1 e2 hk => hts G (e1.trans stH) (e2.trans dnH) (fun x hx => (hk x (by omega)).trans (kH x hx)))
      (by rw [kH a2 (get?_lt ha2)]; exact ha2) hnf2 hca2
      (fun G e1 e2 hk => hts2 G (e1.trans stH) (e2.trans dnH) (fun x hx => (hk x (by omega)).trans (kH x hx)))
      (by rw [kH ar (get?_lt har)]; exact har) ha0 ha1 hargs hL
  have hpK : K.get? h.size = some (.obj 11404 pNew) := by rw [hkK h.size (by omega)]; exact hpH
  obtain ⟨tw, u, s3, hst, ht1, ht2, ht3⟩ := hPR.thr
  have hsK : ∀ c, K.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, hstK, stH]
  obtain ⟨Y, hinit, fs', hYa, hY1, hYk, hYs, hYst, hYdn, -⟩ := protoInit_runs env (msg := .addr r) hpK
    (by simp [Heap.started, hsK, hst]) (by rw [hsK]; exact hst) ht1 ht2 ht3
  obtain ⟨sfs, hro, -, -⟩ := hsf.obj
  have hrne : r ≠ h.size := by intro e; rw [e, hpK] at hro; cases hro
  have hr1ne : r + 1 ≠ h.size := by intro e; have := hsf.arr; rw [e, hpK] at this; cases this
  refine ⟨Y, r, d', fs', ?_, hYa, hY1, Specs.HttpFormat.StrFields.keep hsf (hYk r (get?_lt hro) hrne)
    (hYk (r + 1) (get?_lt hsf.arr) hr1ne), hfu, by omega,
    fun x hx => by rw [hYk x (by omega) (by omega), hkK x (by omega), kH x hx],
    by rw [hYst, hstK, stH], by rw [hYdn, hdnK, dnH]⟩
  refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».correct _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hPR.pe) ?_
  rw [show (GenHttp.Prog env).fieldsOf 11404 = pNew by kernel_rfl, ← eH]
  refine ARun.callRet hcall rfl ?_
  refine ARun.callRet (rv := none) hinit rfl ?_
  exact ARun.halt

end Specs.HttpTwoArg
