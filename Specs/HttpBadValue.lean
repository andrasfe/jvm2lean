/-
  Specs/HttpBadValue.lean — `parse(input)` on a header field whose value has a character it may
  not have (issue #16).

  NOT trusted.  `addHeaderFromString(line)` cuts the value after the first `:` and trims it; when
  `Utils.isValidValue(value)` is false (a control character, or DEL), it throws
  `protocolException("Invalid header value \"%s: %s\"", name, value)`.  From
  Specs/HttpHeaderField.lean (the value's loop), Specs/HttpHeaderAdd.lean (the line's steps) and
  Specs/HttpTwoArg.lean (the exception with two arguments).
-/
import Specs.HttpTwoArg

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpBadValue

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto Specs.HttpCaps Specs.HttpLong Specs.HttpBadStatus Specs.HttpBadName Specs.HttpChar
  Specs.HttpTwoArg

/-- `Utils.fieldvchar` (static 31) is false at the character `c`. -/
def VcharNot (h : Heap) (c : Nat) : Prop :=
  ∃ us t T, h.staticsOf? 12763 = some us ∧ us[31]? = some (.ref (.addr t)) ∧ h.get? t = some (.iarr .bool T) ∧
    T.getD c 0#32 = 0#32

open GenHttp.jdk_internal_net_http_common_Utils in
theorem value_loop_bad (env : Env) {h : Heap} {a va t j : Nat} {data : Array I32} {us : Array Value} {T : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 0#32 data)
    (hsU : h.staticsOf? 12763 = some us) (hus : us[31]? = some (.ref (.addr t))) (ht : h.get? t = some (.iarr .bool T))
    (hT : T.size = 256) (hTc : ∀ c, 33 ≤ c → c < 256 → c ≠ 127 → T.getD c 0#32 ≠ 0#32) (hj : j < data.size)
    (hgood : ∀ i < j, ∀ c, (fieldUnits 0#32 data)[i]? = some c → vchar c)
    (hbad : ∀ c, (fieldUnits 0#32 data)[j]? = some c → c ≠ 32 ∧ c ≠ 9 ∧ T.getD c 0#32 = 0#32) :
    ∀ k i (l2 : Value), i + k = j →
      AReaches (GenHttp.Prog env) («isValidValue».step (GenHttp.Prog env)) (.b2 (.addr a) (BitVec.ofNat 32 i) l2) h
        (.returned (some (.int (0#32 &&& 1#32))) h) := by
  have hs := hf.small
  have hlenU : (fieldUnits 0#32 data).length = data.size := by rw [fieldUnits_length (Or.inl rfl)]; rfl
  have hlen := length_runs (strProg_http env) hr hf
  rw [hlenU] at hlen
  intro k
  induction k with
  | zero =>
    intro i l2 hi
    simp only [Nat.add_zero] at hi
    subst hi
    obtain ⟨c, hc, hca⟩ := charAt_runs (strProg_http env) hr hf i (by omega)
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    obtain ⟨h32, h9, h0⟩ := hbad c hc
    simp only [AReaches, «isValidValue».step, «isValidValue».step_b2]
    refine ARun.callRet hlen rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' data.size i hs (by omega), show decide (data.size ≤ i) = false by simp; omega,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b6]
    refine ARun.callRet hca rfl ?_
    simp only [show (255#32 : I32) = BitVec.ofNat 32 255 from rfl, Specs.JDKBuffer.sle_ofNat' c 255 (by omega) (by omega),
      show decide (c ≤ 255) = true by simp; omega, Bool.cond_true]
    refine ARun.jump ?_
    have e32 := ofNat_ne_of_lt hc256 (by decide : 32 < 256) h32
    have e9 := ofNat_ne_of_lt hc256 (by decide : 9 < 256) h9
    simp only [«isValidValue».step, «isValidValue».step_b15, show (32#32 : I32) = BitVec.ofNat 32 32 from rfl, e32,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b18, show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, e9,
      Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b22]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsU])) ?_
    have hin : inBounds (BitVec.ofNat 32 c) T.size = true := by
      simp only [inBounds, hT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp [BitVec.toNat_ofNat]; omega
    have hget : T.getD (BitVec.ofNat 32 c).toNat 0#32 = 0#32 := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]; exact h0
    simp only [Heap.withStatic, Heap.withStatics, hsU, hus, RetTy.proj, Heap.withIArr, ht, isByteKind, Bool.cond_true,
      hin, hget, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b26]
    exact ARun.halt
  | succ k ih =>
    intro i l2 hi
    have hjn : i < data.size := by omega
    obtain ⟨c, hc, hca⟩ := charAt_runs (strProg_http env) hr hf i (by omega)
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    have hv := hgood i (by omega) c hc
    simp only [AReaches, «isValidValue».step, «isValidValue».step_b2]
    refine ARun.callRet hlen rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' data.size i hs (by omega), show decide (data.size ≤ i) = false by simp; omega,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b6]
    refine ARun.callRet hca rfl ?_
    simp only [show (255#32 : I32) = BitVec.ofNat 32 255 from rfl, Specs.JDKBuffer.sle_ofNat' c 255 (by omega) (by omega),
      show decide (c ≤ 255) = true by simp; omega, Bool.cond_true]
    refine ARun.jump ?_
    have hnext : ARun (GenHttp.Prog env) («isValidValue».step (GenHttp.Prog env))
        («isValidValue».step (GenHttp.Prog env) (.b2 (.addr a) (BitVec.ofNat 32 i + 1#32) (.int (BitVec.ofNat 32 c))) h)
        (.returned (some (.int (0#32 &&& 1#32))) h) := by
      rw [Specs.JDKBuffer.ofNat_add]; exact ih (i + 1) _ (by omega)
    simp only [«isValidValue».step, «isValidValue».step_b15]
    by_cases h32 : c = 32
    · subst h32
      simp only [show decide (BitVec.ofNat 32 32 = 32#32) = true by decide, Bool.cond_true]
      refine ARun.jump ?_
      simp only [«isValidValue».step, «isValidValue».step_b28]
      exact ARun.jump hnext
    · have e32 := ofNat_ne_of_lt hc256 (by decide : 32 < 256) h32
      simp only [show (32#32 : I32) = BitVec.ofNat 32 32 from rfl, e32, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«isValidValue».step, «isValidValue».step_b18]
      by_cases h9 : c = 9
      · subst h9
        simp only [show decide (BitVec.ofNat 32 9 = 9#32) = true by decide, Bool.not_true, Bool.cond_false]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b21]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b28]
        exact ARun.jump hnext
      · have e9 := ofNat_ne_of_lt hc256 (by decide : 9 < 256) h9
        have hvis : 33 ≤ c ∧ c ≠ 127 := by
          rcases hv with e | e | e
          · exact absurd e h32
          · exact absurd e h9
          · exact e
        simp only [show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, e9, Bool.not_false, Bool.cond_true]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b22]
        refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsU])) ?_
        have hin : inBounds (BitVec.ofNat 32 c) T.size = true := by
          simp only [inBounds, hT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp [BitVec.toNat_ofNat]; omega
        have hget : (T.getD (BitVec.ofNat 32 c).toNat 0#32 = 0#32) = False := by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]
          simpa using hTc c hvis.1 hc256 hvis.2
        simp only [Heap.withStatic, Heap.withStatics, hsU, hus, RetTy.proj, Heap.withIArr, ht, isByteKind, Bool.cond_true,
          hin, hget, decide_false, Bool.not_false]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b28]
        exact ARun.jump hnext


open GenHttp.jdk_internal_net_http_common_Utils in
/-- **`Utils.isValidValue(value)`** of a `LATIN1` string with a character that is neither a space,
    a tab, nor marked in `Utils.fieldvchar` (at `j`; the ones before it are spaces, tabs or
    visible): false. -/
theorem isValidValue_bad (env : Env) {h : Heap} {a va j : Nat} {data : Array I32}
    (hr : StringReady h) (hT : VcharTable h) (hN : VcharNot h (ubyte data j)) (hf : StrFields h a va 0#32 data)
    (hj : j < data.size) (hgood : ∀ i < j, vchar (ubyte data i)) (h32 : ubyte data j ≠ 32) (h9 : ubyte data j ≠ 9) :
    Calls (GenHttp.Prog env) 12763 «isValidValue».id [.ref (.addr a)] h (.returned (some (.int (0#32 &&& 1#32))) h) := by
  obtain ⟨us, t, T, hsU, hus, ht, hT256, hTc⟩ := hT
  obtain ⟨us', t', T', hsU', hus', ht', hT0⟩ := hN
  rw [hsU] at hsU'; cases hsU'; rw [hus] at hus'; cases hus'; rw [ht] at ht'; cases ht'
  have hunit : ∀ i, i < data.size → (fieldUnits 0#32 data)[i]? = some (ubyte data i) := by
    intro i hi
    simp only [fieldUnits, decide_true, Bool.cond_true, List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem hi, Option.map_some, ubyte, Array.getD, hi, dite_true]
    rfl
  rw [«isValidValue».calls_iff env _ h (by simp [Heap.started, hsU])]
  simp only [AReaches, «isValidValue».step, «isValidValue».step_b0]
  refine ARun.jump (value_loop_bad env hr hf hsU hus ht hT256 hTc hj ?_ ?_ j 0 .top (by omega))
  · intro i hi c hc; rw [hunit i (by omega)] at hc; cases hc; exact hgood i hi
  · intro c hc; rw [hunit j hj] at hc; cases hc; exact ⟨h32, h9, hT0⟩

/-- The format of a header value's error. -/
abbrev valueFmt : String := "Invalid header value \"%s: %s\""

theorem valueFmt_facts : strCoder (utf16 valueFmt) = 0#32 ∧ (strBytes (utf16 valueFmt)).size = 29 ∧
    scanFrom (strBytes (utf16 valueFmt)) 37#32 0 29 = some 22 ∧ latin1At (strBytes (utf16 valueFmt)) 23 = 115 ∧
    scanFrom (strBytes (utf16 valueFmt)) 37#32 24 5 = some 26 ∧ latin1At (strBytes (utf16 valueFmt)) 27 = 115 ∧
    scanFrom (strBytes (utf16 valueFmt)) 37#32 28 1 = none ∧
    lineFrom (strBytes (utf16 valueFmt)) 0 22 = utf16 "Invalid header value \"" ∧
    lineFrom (strBytes (utf16 valueFmt)) 24 2 = utf16 ": " ∧
    lineFrom (strBytes (utf16 valueFmt)) 28 1 = utf16 "\"" := by
  decide +kernel

/-- A string is its own `toString()`, in every heap that keeps it (in the form `stringFormatTwoGen`
    takes). -/
theorem strTS (env : Env) {h : Heap} {a va : Nat} {data : Array I32} (hf : StrFields h a va 0#32 data) (hbv : ByteVals data) :
    ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → G.get? x = h.get? x) →
      ∃ G1 s' sva' data', Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data' ∧ ByteVals data' ∧ lineFrom data' 0 data'.size = lineFrom data 0 data.size := by
  intro G _ _ hk
  obtain ⟨fs, ho, -, -⟩ := hf.obj
  have hfG : StrFields G a va 0#32 data := Specs.HttpFormat.StrFields.keep hf (hk a (get?_lt ho)) (hk va (get?_lt hf.arr))
  obtain ⟨fs', ho', -, -⟩ := hfG.obj
  exact ⟨G, a, va, data, strToString_runs env ho', ⟨rfl, rfl, fun _ _ => rfl, Nat.le_refl _, rfl, rfl⟩, hfG, hbv, rfl⟩

theorem lineFrom_ranged2 (D : Array I32) (a L E : Nat) (hLE : L ≤ E) (hE : E ≤ D.size - a) (ha : a ≤ D.size) :
    lineFrom (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D a D.size) L E) 0 (E - L) = lineFrom D (a + L) (E - L) := by
  simp only [lineFrom]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [Nat.zero_add, ubyte_ranged _ _ _ _ (by omega) (by rw [ranged_size]; omega), ubyte_ranged _ _ _ _ (by omega) (by omega)]
  congr 1; omega

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`addHeaderFromString(line)`** on a header line whose name is a token and whose value, cut of
    the spaces around it, has a forbidden character (at `j`; the ones before it are spaces, tabs or
    visible): it throws a new `ProtocolException` whose message is `Invalid header value "`, the
    name, `: `, the value, `"`. -/
theorem addHeaderFromString_badValue (env : Env) {h : Heap} {p m s sva e0 f loc e0' ia loc' f' : Nat} {MAX : I32} {S : I64}
    {pfs mfs : Array Value} {D : Array I32} {idx L E j : Nat}
    (hR : FieldReady h e0 f loc MAX) (hrG : SBGrowReady h) (hlF : LatinLitOK h valueFmt) (hPR : ProtoReady h)
    (hPa : ParseReady h e0' ia) (hLR : LocaleReady h loc')
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f')))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hp : h.get? p = some (.obj 12176 pfs)) (hm : h.get? m = some (.obj 3539 mfs))
    (hs : StrFields h s sva 0#32 D) (hbv : ByteVals D)
    (hcolon : ubyte D idx = 58) (hidx : 1 ≤ idx) (hidxn : idx + 1 < D.size)
    (hname : ∀ i < idx, ubyte D i ∈ tchars ∧ NoCap (ubyte D i))
    (hcut : Cut (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)
    (hL1 : 1 ≤ L) (hjL : L ≤ j) (hjE : j < E) (hgood : ∀ i, L ≤ i → i < j → vchar (ubyte D (idx + 1 + i)))
    (h32 : ubyte D (idx + 1 + j) ≠ 32) (h9 : ubyte D (idx + 1 + j) ≠ 9) (hN : VcharNot h (ubyte D (idx + 1 + j)))
    (hL : 32 * (16 + 29 + idx + (E - L)) + 64 ≤ softMax) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «addHeaderFromString».id) [.ref (.addr p), .ref (.addr s)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid header value \"" ++ lineFrom D 0 idx ++ utf16 ": " ++
        lineFrom D (idx + 1 + L) (E - L) ++ utf16 "\"" ∧
      (∀ x, x < h.size → x ≠ p → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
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
  have hRA : FieldReady hA e0 f loc MAX := hR.keep hp hm frA.statics frA.done (fun x hx _ _ => frA.below x hx)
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
  have hRB : FieldReady hB e0 f loc MAX := hRA.keep hpA hmA frB.statics frB.done (fun x hx _ _ => frB.below x hx)
  have hfAB : StrFields hB h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hfA.keep (frB.below _ (by rw [hszA]; omega)) (frB.below _ (by rw [hszA]; omega))
  obtain ⟨hC, htrim, hfC, frC, hszC, hunC⟩ := trim_cut env hRB.sb hfB hcut (Or.inl (by omega))
  have hpC : hC.get? p = some (.obj 12176 pfs) := by rw [frC.below p (by rw [hszB, hszA]; omega)]; exact hpB
  have hmC : hC.get? m = some (.obj 3539 mfs) := by rw [frC.below m (by rw [hszB, hszA]; omega)]; exact hmB
  have hRC : FieldReady hC e0 f loc MAX := hRB.keep hpB hmB frC.statics frC.done (fun x hx _ _ => frC.below x hx)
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
  -- (4) the value's check fails
  have hcle := hcut.le; rw [ranged_size] at hcle
  have hVbad : VcharNot hC (ubyte (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) (j - L)) := by
    rw [hVu (j - L) (by omega), show idx + 1 + (L + (j - L)) = idx + 1 + j by omega]
    obtain ⟨us, t, T, h1, h2, h3, h4⟩ := hN
    have hsC : ∀ c, hC.staticsOf? c = h.staticsOf? c := fun c => by
      simp [Heap.staticsOf?, frC.statics, frB.statics, frA.statics]
    have kt : hC.get? t = h.get? t := by
      rw [frC.below t (by have := get?_lt h3; rw [hszB, hszA]; omega), frB.below t (by have := get?_lt h3; rw [hszA]; omega),
        frA.below t (get?_lt h3)]
    exact ⟨us, t, T, by rw [hsC]; exact h1, h2, by rw [kt]; exact h3, h4⟩
  have hValidV := isValidValue_bad env hRC.sb.str hRC.vchar hVbad hfC (by rw [hVs]; omega)
    (fun i hi => by rw [hVu i (by omega)]; exact hgood (L + i) (by omega) (by omega))
    (by rw [hVu (j - L) (by omega), show idx + 1 + (L + (j - L)) = idx + 1 + j by omega]; exact h32)
    (by rw [hVu (j - L) (by omega), show idx + 1 + (L + (j - L)) = idx + 1 + j by omega]; exact h9)
  -- (5) the error: the format interned, `new Object[] {name, value}`
  have hszB' : hB.size = h.size + 4 := by rw [hszB, hszA]
  have hszC' : hC.size = h.size + 6 := by rw [hszC, hszB']
  have frAC : ∀ x, x < h.size → hC.get? x = h.get? x := fun x hx => by
    rw [frC.below x (by omega), frB.below x (by omega), frA.below x hx]
  have stC : hC.statics = h.statics := frC.statics.trans (frB.statics.trans frA.statics)
  have dnC : hC.done = h.done := frC.done.trans (frB.done.trans frA.done)
  have strC : hC.strings = h.strings := frC.strings.trans (frB.strings.trans frA.strings)
  have hlFC : LatinLitOK hC valueFmt := by
    unfold LatinLitOK; rw [strC]
    rcases hlF with hn | ⟨a, va, hs', hf'⟩
    · exact Or.inl hn
    · obtain ⟨fs, ho, f0, f1⟩ := hf'.obj
      exact Or.inr ⟨a, va, hs', ⟨⟨fs, by rw [frAC a (get?_lt ho)]; exact ho, f0, f1⟩,
        by rw [frAC va (get?_lt hf'.arr)]; exact hf'.arr, hf'.coder01, hf'.small, hf'.even⟩⟩
  obtain ⟨cF, hszF, hscan, hlat, hmidF, hlat2, hrest, hPf, hMf, hQf⟩ := valueFmt_facts
  obtain ⟨vF, hsfF, stF, dnF, belowF, grF, -⟩ := intern_latin cF (by rw [hszF]; decide) hlFC
  obtain ⟨F, eF⟩ : ∃ y, y = (hC.intern valueFmt).2 := ⟨_, rfl⟩
  obtain ⟨fr, efr⟩ : ∃ y, y = (hC.intern valueFmt).1 := ⟨_, rfl⟩
  rw [← eF, ← efr] at hsfF; rw [← eF] at stF dnF belowF grF
  obtain ⟨H8a, eH8a⟩ : ∃ y, y = F.alloc (.rarr (.cls 0) (Array.replicate (BitVec.toNat 2#32) Ref.null)) := ⟨_, rfl⟩
  obtain ⟨H8b, eH8b⟩ : ∃ y, y = H8a.put F.size (.rarr (.cls 0) ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds
      (BitVec.toNat 0#32) (.addr h.size))) := ⟨_, rfl⟩
  obtain ⟨H8, eH8⟩ : ∃ y, y = H8b.put F.size (.rarr (.cls 0) #[.addr h.size, .addr hB.size]) := ⟨_, rfl⟩
  have hsFa : F.size < H8a.size := by rw [eH8a, size_alloc]; omega
  have keepF : ∀ z, z < F.size → H8a.get? z = F.get? z := fun z hz => by rw [eH8a]; exact get?_alloc_lt hz
  have keep8b : ∀ z, z < F.size → H8b.get? z = F.get? z := fun z hz => by rw [eH8b, get?_put_ne (by omega)]; exact keepF z hz
  have keep8 : ∀ z, z < F.size → H8.get? z = F.get? z := fun z hz => by rw [eH8, get?_put_ne (by omega)]; exact keep8b z hz
  have kC8 : ∀ z, z < hC.size → H8.get? z = hC.get? z := fun z hz => by rw [keep8 z (by omega), belowF z hz]
  have kh8 : ∀ z, z < h.size → H8.get? z = h.get? z := fun z hz => by rw [kC8 z (by omega), frAC z hz]
  have st8 : H8.statics = h.statics := by rw [eH8, eH8b, eH8a]; exact stF.trans stC
  have dn8 : H8.done = h.done := by rw [eH8, eH8b, eH8a]; exact dnF.trans dnC
  have hs8 : ∀ c, H8.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st8]
  have hst8 : ∀ c, H8.started c = h.started c := fun c => by simp [Heap.started, hs8, dn8]
  have hfN8 : StrFields H8 h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    Specs.HttpFormat.StrFields.keep hfAC (kC8 _ (by omega)) (kC8 _ (by omega))
  have hfV8 : StrFields H8 hB.size (hB.size + 1) 0#32
      (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) :=
    Specs.HttpFormat.StrFields.keep hfC (kC8 _ (by omega)) (kC8 _ (by omega))
  have hsfF8 : StrFields H8 fr vF 0#32 (strBytes (utf16 valueFmt)) := Specs.HttpFormat.StrFields.keep hsfF
    (keep8 _ (get?_lt hsfF.obj.choose_spec.1)) (keep8 _ (get?_lt hsfF.arr))
  have har8 : H8.get? F.size = some (.rarr (.cls 0) #[.addr h.size, .addr hB.size]) := by
    rw [eH8]; exact get?_put_self (by rw [eH8b, size_put]; exact hsFa)
  obtain ⟨nfs, hno, -, -⟩ := hfN8.obj
  obtain ⟨vfs, hvo, -, -⟩ := hfV8.obj
  have hbvN := Specs.HttpTwo.byteVals_ranged hbv 0 idx (by omega) (by omega)
  have hbvV := Specs.HttpTwo.byteVals_ranged (Specs.HttpTwo.byteVals_ranged hbv (idx + 1) D.size (Nat.le_refl _) (by omega))
    L E (by rw [ranged_size]; omega) (by have := hcut.lt; omega)
  obtain ⟨Y, r, d', fs', hpe, hYa, hY1, hsfY, hfu, hszY, hkY, hstY, hdnY⟩ :=
    protocolExceptionTwoGen env (p := p) (n := 22) (n2 := 26) (hPR.of_statics st8 dn8) (hPa.keep st8 dn8 kh8)
    (hrG.of_statics st8 dn8) (hLR.of_statics st8 dn8) (by simp only [hs8]; exact hff) (by rw [hst8]; exact hits)
    (by rw [hst8]; exact hfl) (by simp only [hs8]; exact hpre5)
    hsfF8 (byteVals_strBytes cF) (by rw [hszF]; exact hscan) (by decide) hlat (by rw [hszF]; exact hmidF) (by decide) hlat2
    (by rw [hszF]; decide) (by rw [hszF]; exact hrest)
    hno (by kernel_rfl) (by decide) (strTS env hfN8 hbvN) hvo (by kernel_rfl) (by decide) (strTS env hfV8 hbvV)
    har8 rfl rfl (by simp)
    (by rw [hszF, lineFrom_length, lineFrom_length, ranged_size, ranged_size]; simp only [Nat.sub_zero]; exact hL)
  have g8 : hC.size < H8.size := by rw [eH8, size_put, eH8b, size_put, eH8a, size_alloc]; have := grF; omega
  refine ⟨Y, H8.size, r, d', fs', ?_, hYa, hY1, hsfY, ?_, fun x hx hxp => by rw [hkY x (by omega), kh8 x hx],
    by rw [hstY, st8], by rw [hdnY, dn8]⟩
  rotate_left
  · rw [hfu, hszF, hPf, show (22 + 2 : Nat) = 24 from rfl, show (26 - 24 : Nat) = 2 from rfl, hMf,
      show (26 + 2 : Nat) = 28 from rfl, show (29 - 28 : Nat) = 1 from rfl, hQf, ranged_size, ranged_size, Nat.sub_zero,
      lineFrom_ranged0 D idx (by omega), lineFrom_ranged2 D (idx + 1) L E (by have := hcut.lt; omega) (by omega) (by omega)]
  refine runs_special («addHeaderFromString».at_prog env) rfl ((«addHeaderFromString».correct _ _ _ h _).2 ?_)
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
  simp only [show decide ((0#32 &&& 1#32 : I32) = 0#32) = true by decide, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b50, show BitVec.slt (2#32 : I32) 0#32 = false by decide,
    Bool.cond_false]
  rw [show h.size + 4 = hB.size by omega, ← eF, ← efr, ← eH8a]
  simp only [Heap.withRArr]
  rw [show H8a.get? F.size = some (.rarr (.cls 0) (Array.replicate (BitVec.toNat 2#32) Ref.null)) by
    rw [eH8a]; exact get?_alloc_self _ _]
  have hno8a : H8a.get? h.size = some (.obj 1 nfs) := by
    rw [keepF _ (by omega), belowF _ (by omega)]; rw [← kC8 _ (by omega)]; exact hno
  have hsub : (GenHttp.Prog env).subTy (.cls 1) (.cls 0) = true := by kernel_rfl
  simp only [show inBounds 0#32 (Array.replicate (BitVec.toNat 2#32) Ref.null).size = true by decide, Bool.cond_true,
    Heap.withAssignable, Heap.tyOf?, hno8a, hsub]
  rw [← eH8b]
  rw [show H8b.get? F.size = some (.rarr (.cls 0) ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds
      (BitVec.toNat 0#32) (.addr h.size))) by rw [eH8b]; exact get?_put_self hsFa]
  have hvo8b : H8b.get? hB.size = some (.obj 1 vfs) := by
    rw [keep8b _ (by omega), belowF _ (by omega)]; rw [← kC8 _ (by omega)]; exact hvo
  have e2 : ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds (BitVec.toNat 0#32) (Ref.addr h.size)).setIfInBounds
      (BitVec.toNat 1#32) (Ref.addr hB.size) = #[.addr h.size, .addr hB.size] := rfl
  simp only [show inBounds 1#32 ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds (BitVec.toNat 0#32)
      (Ref.addr h.size)).size = true by simp only [Array.size_setIfInBounds]; decide, Bool.cond_true, Heap.withAssignable, Heap.tyOf?, hvo8b, hsub, e2]
  rw [← eH8]
  refine ARun.callRet hpe rfl ?_
  simp only [Heap.withObj, hYa]
  exact ARun.halt

end Specs.HttpBadValue
