/-
  Specs/HttpBadStatus.lean — `parse(input)` on a status line that does not start with `HTTP/1.`
  (issue #16).

  NOT trusted.  A new parser (state `INITIAL`, an empty builder) reads the status line up to its
  CR (`readResumeStatusLine`), then its LF (`readStatusLineFeed`), which finds that the line does
  not start with `HTTP/1.` and throws `protocolException("Invalid status line: \"%s\"", line)`:
  `parse` throws that `ProtocolException`.  From Specs/HttpHeadOne.lean (the loop's first
  iterations) and Specs/HttpProto.lean (the exception).
-/
import Specs.HttpProto

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpBadStatus

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto

/-- An iteration of the loop in a state of ordinal 2 whose step (`readStatusLineFeed`) throws:
    `parse` throws the same. -/
theorem iter_2_threw (env : Env) {H H' : Heap} {p a b hb e : Nat} {pf fs bfs : Array Value} {pos lim off : Nat}
    {data : Array I32}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 2))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68789) [.ref (.addr p), .ref (.addr b)] H) (.threw e H')) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H (.threw e H') := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 2 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 2 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 2 : I32) = 2#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b20]
  exact ARun.callThrew hcall ARun.halt

theorem latinLitOK_intern_null {h : Heap} (hl : LatinLitOK h badFmt) : LatinLitOK (h.intern "null input").2 badFmt := by
  obtain ⟨-, -, -, hgr, hob⟩ := intern_facts h "null input"
  have hlk : (h.intern "null input").2.strings.lookup (utf16 badFmt) = h.strings.lookup (utf16 badFmt) := by
    unfold Heap.intern Heap.internUnits
    split
    · rfl
    · show List.lookup (utf16 badFmt) ((utf16 "null input", _) :: _) = _
      rw [List.lookup, show (utf16 badFmt == utf16 "null input") = false by decide]; rfl
  unfold LatinLitOK; rw [hlk]
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · exact Or.inl hn
  · obtain ⟨fs, ho, f0, f1⟩ := hf.obj
    exact Or.inr ⟨a, va, hs, ⟨⟨fs, by rw [hob a (get?_lt ho)]; exact ho, f0, f1⟩, by rw [hob va (get?_lt hf.arr)]; exact hf.arr,
      hf.coder01, hf.small, hf.even⟩⟩

theorem latinLitOK_keep4 {h H : Heap} {p b sA vA : Nat} {pfs bfs sfs : Array Value} {V : Array I32}
    (hl : LatinLitOK h badFmt) (hstr : H.strings = h.strings)
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sA → a ≠ vA → H.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs))
    (hsA : h.get? sA = some (.obj 2314 sfs)) (hvA : h.get? vA = some (.iarr .byte V)) (hV : V.size = 16) :
    LatinLitOK H badFmt := by
  unfold LatinLitOK; rw [hstr]
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · exact Or.inl hn
  · obtain ⟨fs, ho, f0, f1⟩ := hf.obj
    have nvv : va ≠ vA := by
      intro e; have := hf.arr; rw [e, hvA] at this; simp at this; subst this
      have := badFmt_facts.2.1; omega
    exact Or.inr ⟨a, va, hs, ⟨⟨fs, by rw [hobj a (get?_lt ho) (ne_obj ho hp (by decide)) (ne_obj ho hb (by decide))
      (ne_obj ho hsA (by decide)) (by intro e; rw [e, hvA] at ho; cases ho)]; exact ho, f0, f1⟩,
      by rw [hobj va (get?_lt hf.arr) (ne_iarr hf.arr hp) (ne_iarr hf.arr hb) (ne_iarr hf.arr hsA) nvv]; exact hf.arr,
      hf.coder01, hf.small, hf.even⟩⟩

theorem parseReady_keep4 {h H : Heap} {p b sA vA e0 ia : Nat} {pfs bfs sfs : Array Value} {V : Array I32}
    (hR : ParseReady h e0 ia) (est : H.statics = h.statics) (edn : H.done = h.done)
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sA → a ≠ vA → H.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs))
    (hsA : h.get? sA = some (.obj 2314 sfs)) (hvA : h.get? vA = some (.iarr .byte V)) : ParseReady H e0 ia := by
  have hs : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, est]
  have hst : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hs, edn]
  have kk : ∀ {x : Nat} {o : HeapObj}, h.get? x = some o → (∀ fs, o ≠ .obj 12176 fs) → (∀ fs, o ≠ .obj 2935 fs) →
      (∀ fs, o ≠ .obj 2314 fs) → (∀ d, o ≠ .iarr .byte d) → H.get? x = some o := by
    intro x o hx h1 h2 h3 h4
    rw [hobj x (get?_lt hx) (fun e => by rw [e, hp] at hx; exact h1 pfs (Option.some.inj hx).symm)
      (fun e => by rw [e, hb] at hx; exact h2 bfs (Option.some.inj hx).symm)
      (fun e => by rw [e, hsA] at hx; exact h3 sfs (Option.some.inj hx).symm)
      (fun e => by rw [e, hvA] at hx; exact h4 V (Option.some.inj hx).symm)]; exact hx
  obtain ⟨⟨s1, s2, s3, s4⟩, m, f, l, fx, sp, cv, lr, lt, lw⟩ := hR
  obtain ⟨ws, hws, hw3, he0⟩ := lr
  obtain ⟨a1, a2, vs, fs, hv, hv2, hia⟩ := lt
  obtain ⟨vs', ia', fs', ba, B, hv', hv2', hia', hv4, hba, hB1, hB2, hB3⟩ := lw
  exact ⟨⟨by simp only [hs]; exact s1, by rw [hst]; exact s2, by simp only [hs]; exact s3, by simp only [hs]; exact s4⟩,
    by rw [hst]; exact m, by rw [hst]; exact f, by rw [hst]; exact l, by rw [hst]; exact fx, by rw [hst]; exact sp,
    by rw [hst]; exact cv, ⟨ws, by rw [hs]; exact hws, hw3, kk he0 (by simp) (by simp) (by simp) (by simp)⟩,
    ⟨by rw [hst]; exact a1, by rw [hst]; exact a2, vs, fs, by rw [hs]; exact hv, hv2,
      kk hia (by simp) (by simp) (by simp) (by simp)⟩,
    ⟨vs', ia', fs', ba, B, by rw [hs]; exact hv', hv2', kk hia' (by simp) (by simp) (by simp) (by simp), hv4,
      kk hba (by simp) (by simp) (by simp) (by simp), hB1, hB2, hB3⟩⟩

/-- **`parse(input)` on a status line that does not start with `HTTP/1.`**, on a new parser
    (state `INITIAL`, an empty builder): the buffer holds the line (7 to 15 characters, its first
    seven not `HTTP/1.`), CR LF. `parse` throws a new `ProtocolException` whose message is
    `Invalid status line: "`, the line, `"`. -/
theorem parse_badStatus (env : Env) {h : Heap} {p b hb sbA va e0 ia loc f : Nat}
    {pos lim off n0 : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64} {MAX : I32}
    (hl : LitOK h) (hlF : LatinLitOK h badFmt)
    (hr : SBGrowReady h) (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size)
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hB : BufAt h b hb fs pos lim off data)
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 7 ≤ n0) (hn016 : n0 < 16)
    (hbad : (lineFrom data (pos + off) n0).take 7 ≠ lit)
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10) (hroom : pos + n0 + 1 < lim) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid status line: \"" ++ lineFrom data (pos + off) n0 ++ utf16 "\"" := by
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
  have hlF1 : LatinLitOK H1 badFmt := by
    refine latinLitOK_keep4 (h := hI) (by rw [eI]; exact latinLitOK_intern_null hlF) (by rw [str1, eH0]; rfl)
      (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a hap hab has hav, k0 a hap]
  have hR1 : ParseReady H1 e0 ia := parseReady_keep4 hR stH1 dnH1 kh1 hP.obj hB.obj sbo sbv
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨s3, -, v3, -, -⟩ := hS 3 (by omega)
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  obtain ⟨Y, e, r, d', fs', hrun2, hYe, hY1, hsfY, hfu, -, -, -⟩ := readStatusLineFeed_badPrefix env
    (hr.of_statics stH1 dnH1) hl1 hlF1 (hPR.of_statics stH1 dnH1) hR1 (hLR.of_statics stH1 dnH1)
    (by simp only [soH1]; exact hff) (by rw [started_of stH1 dnH1]; exact hits) (by rw [started_of stH1 dnH1]; exact hfl)
    (by simp only [soH1]; exact hpre) h1p (by simp; omega)
    (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.size) (setIf_self (by simp; omega))
    (by rw [soH1]; exact hP.st) v3 (by simpa using n12) sb1 (by rw [hlenS]; exact hn0) hbad B1 (by omega)
    (by rw [show pos + n0 + 1 + off = pos + n0 + 1 + off from rfl]; exact hlf) (by rw [hlenS]; unfold softMax; omega)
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

/-- **`parse(input)` on a status line too short**, on a new parser (state `INITIAL`, an empty
    builder): the buffer holds the line (7 to 11 characters, starting with `HTTP/1.`), CR LF. `parse` throws a new `ProtocolException` whose message is
    `Invalid status line: "`, the line, `"`. -/
theorem parse_shortStatus (env : Env) {h : Heap} {p b hb sbA va e0 ia loc f : Nat}
    {pos lim off n0 : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64} {MAX : I32}
    (hl : LitOK h) (hlF : LatinLitOK h badFmt)
    (hr : SBGrowReady h) (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size)
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hB : BufAt h b hb fs pos lim off data)
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 7 ≤ n0) (hn016 : n0 < 12)
    (hlit : (lineFrom data (pos + off) n0).take 7 = lit)
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10) (hroom : pos + n0 + 1 < lim) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid status line: \"" ++ lineFrom data (pos + off) n0 ++ utf16 "\"" := by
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
  have hlF1 : LatinLitOK H1 badFmt := by
    refine latinLitOK_keep4 (h := hI) (by rw [eI]; exact latinLitOK_intern_null hlF) (by rw [str1, eH0]; rfl)
      (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a hap hab has hav, k0 a hap]
  have hR1 : ParseReady H1 e0 ia := parseReady_keep4 hR stH1 dnH1 kh1 hP.obj hB.obj sbo sbv
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨s3, -, v3, -, -⟩ := hS 3 (by omega)
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  obtain ⟨Y, e, r, d', fs', hrun2, hYe, hY1, hsfY, hfu, -, -, -⟩ := readStatusLineFeed_short env
    (hr.of_statics stH1 dnH1) hl1 hlF1 (hPR.of_statics stH1 dnH1) hR1 (hLR.of_statics stH1 dnH1)
    (by simp only [soH1]; exact hff) (by rw [started_of stH1 dnH1]; exact hits) (by rw [started_of stH1 dnH1]; exact hfl)
    (by simp only [soH1]; exact hpre) h1p (by simp; omega)
    (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.size) (setIf_self (by simp; omega))
    (by rw [soH1]; exact hP.st) v3 (by simpa using n12) sb1 (by rw [hlenS]; exact hn0) (by rw [hlenS]; exact hn016) hlit B1 (by omega)
    (by rw [show pos + n0 + 1 + off = pos + n0 + 1 + off from rfl]; exact hlf)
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

/-- **`parse(input)` on a status line whose code is below 100**, on a new parser (state
    `INITIAL`, an empty builder): the buffer holds the line `HTTP/1.x DDD...` (12 to 15
    characters, `DDD` digits worth less than 100), CR LF. `parse` throws a new `ProtocolException` whose message is
    `Invalid status line: "`, the line, `"`. -/
theorem parse_lowCode (env : Env) {h : Heap} {p b hb sbA va e0 ia loc f : Nat}
    {pos lim off n0 : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64} {MAX : I32}
    (hl : LitOK h) (hlF : LatinLitOK h badFmt)
    (hr : SBGrowReady h) (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size)
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hB : BufAt h b hb fs pos lim off data)
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hn016 : n0 < 16)
    (hlit : (lineFrom data (pos + off) n0).take 7 = lit) (hrD : DigitReady h)
    (hdig : ∀ c ∈ ((lineFrom data (pos + off) n0).drop 9).take 3, 48 ≤ c ∧ c < 58)
    (hlow : decVal (((lineFrom data (pos + off) n0).drop 9).take 3) < 100)
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10) (hroom : pos + n0 + 1 < lim) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid status line: \"" ++ lineFrom data (pos + off) n0 ++ utf16 "\"" := by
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
  have hlF1 : LatinLitOK H1 badFmt := by
    refine latinLitOK_keep4 (h := hI) (by rw [eI]; exact latinLitOK_intern_null hlF) (by rw [str1, eH0]; rfl)
      (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a hap hab has hav, k0 a hap]
  have hR1 : ParseReady H1 e0 ia := parseReady_keep4 hR stH1 dnH1 kh1 hP.obj hB.obj sbo sbv
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨s3, -, v3, -, -⟩ := hS 3 (by omega)
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  obtain ⟨Y, e, r, d', fs', hrun2, hYe, hY1, hsfY, hfu, -, -, -⟩ := readStatusLineFeed_lowCode env
    (hr.of_statics stH1 dnH1) hl1 hlF1 (hPR.of_statics stH1 dnH1) hR1 (hLR.of_statics stH1 dnH1)
    (by simp only [soH1]; exact hff) (by rw [started_of stH1 dnH1]; exact hits) (by rw [started_of stH1 dnH1]; exact hfl)
    (by simp only [soH1]; exact hpre) h1p (by simp; omega)
    (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.size) (setIf_self (by simp; omega))
    (by rw [soH1]; exact hP.st) v3 (by simpa using n12) sb1 (digitReady_keep4 hrD stH1 dnH1 kh1 hP.obj hB.obj sbo sbv sbsz) (by rw [hlenS]; exact hn0) hlit hdig hlow B1 (by omega)
    (by rw [show pos + n0 + 1 + off = pos + n0 + 1 + off from rfl]; exact hlf)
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

end Specs.HttpBadStatus
