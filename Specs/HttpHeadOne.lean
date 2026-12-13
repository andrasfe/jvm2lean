import Specs.HttpHeadersOf
import Specs.HttpHead
import Specs.HttpHeaderAdd

/-! # A head with one header field (issue #16, stage 3)

The parser's last two steps on a head with one field — `resumeOrSecondCR` on the CR after the
field's line, which files the field (`addHeaderFromString`), and `resumeOrEndHeaders` on the
final LF, which makes the headers (`HttpHeaders.of`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpHeadOne

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer

theorem ne_obj {h : Heap} {a b c d : Nat} {fs gs : Array Value} (ha : h.get? a = some (.obj c fs))
    (hb : h.get? b = some (.obj d gs)) (hcd : c ≠ d) : a ≠ b := by
  intro e; rw [e, hb] at ha; simp at ha; exact hcd ha.1.symm

theorem ne_rarr {h : Heap} {a b d : Nat} {t : Ty} {xs : Array Ref} {gs : Array Value} (ha : h.get? a = some (.rarr t xs))
    (hb : h.get? b = some (.obj d gs)) : a ≠ b := by
  intro e; rw [e, hb] at ha; cases ha

theorem ne_iarr {h : Heap} {a b d : Nat} {k : ElemKind} {xs : Array I32} {gs : Array Value} (ha : h.get? a = some (.iarr k xs))
    (hb : h.get? b = some (.obj d gs)) : a ≠ b := by
  intro e; rw [e, hb] at ha; cases ha

/-- `FieldReady` carried over a step that changed two objects, of any classes but the lambda's
    (12180) and `CharacterDataLatin1`'s (2194), and added others. -/
theorem _root_.Specs.HttpHeaderAdd.FieldReady.keepG {h H : Heap} {e0 f loc p m c1 c2 : Nat} {MAX : I32} {pfs mfs : Array Value}
    (hR : FieldReady h e0 f loc MAX) (hp : h.get? p = some (.obj c1 pfs)) (hm : h.get? m = some (.obj c2 mfs))
    (h1 : c1 ≠ 12180) (h2 : c2 ≠ 12180) (h1' : c1 ≠ 2194) (h2' : c2 ≠ 2194) (hs : H.statics = h.statics) (hd : H.done = h.done)
    (hkeep : ∀ x, x < h.size → x ≠ p → x ≠ m → H.get? x = h.get? x) : FieldReady H e0 f loc MAX := by
  have hso : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, hs]
  have hst : ∀ c, H.started c = h.started c := fun c => started_of hs hd c
  have kept : ∀ x o, h.get? x = some o → (∀ fs, o ≠ .obj c1 fs) → (∀ fs, o ≠ .obj c2 fs) → H.get? x = some o := by
    intro x o hx n1 n2
    rw [hkeep x (get?_lt hx) (by intro e; rw [e, hp] at hx; cases hx; exact n1 _ rfl)
      (by intro e; rw [e, hm] at hx; cases hx; exact n2 _ rfl)]; exact hx
  obtain ⟨sb, ha, hb, hhm, hn, ⟨us, t, T, hu, hu30, ht, hT, hTc⟩, ⟨us', t', T', hu', hu31, ht', hT', hTc'⟩,
    ⟨vs, ia, fs, ba, B, hv, hv2, hia, hv4, hB, hBs, hBs2, hBc⟩, ⟨ws, hw, hw3, he0⟩, ⟨ls, ffs, hl, hl0, hf⟩,
    ⟨cs, hc, hc15⟩, ⟨ps, hps, hps5, D, hD, hD0⟩⟩ := hR
  refine ⟨sb.of_statics hs hd, by rw [hst]; exact ha, by rw [hst]; exact hb, by rw [hst]; exact hhm, by rw [hst]; exact hn,
    ⟨us, t, T, by rw [hso]; exact hu, hu30, kept _ _ ht (fun _ => by simp) (fun _ => by simp), hT, hTc⟩,
    ⟨us', t', T', by rw [hso]; exact hu', hu31, kept _ _ ht' (fun _ => by simp) (fun _ => by simp), hT', hTc'⟩,
    ⟨vs, ia, fs, ba, B, by rw [hso]; exact hv, hv2, kept _ _ hia (fun _ => by simp [Ne.symm h1']) (fun _ => by simp [Ne.symm h2']), hv4,
      kept _ _ hB (fun _ => by simp) (fun _ => by simp), hBs, hBs2, hBc⟩,
    ⟨ws, by rw [hso]; exact hw, hw3, kept _ _ he0 (fun _ => by simp) (fun _ => by simp)⟩,
    ⟨ls, ffs, by rw [hso]; exact hl, hl0, kept _ _ hf (fun _ => by simp [Ne.symm h1]) (fun _ => by simp [Ne.symm h2])⟩,
    ⟨cs, by rw [hso]; exact hc, hc15⟩, ⟨ps, by rw [hso]; exact hps, hps5, D, hD, hD0⟩⟩

/-- What `of_one` needs of a heap: a `HashMap` `m` with one entry (a name `k`, a list of one
    value `vs`, neither changed by `trim`), the classes the code uses initialised, `ACCEPT_ALL`
    at `filt`, and the class objects of `Object[]`, `TreeMap` and `Collections$UnmodifiableMap`. -/
def OneReady (h : Heap) (m filt k vs : Nat) (x : Ref) : Prop :=
  ∃ (e0 cmp noh tb node ka VL va vva mo mt mu idx : Nat) (mfs ffs cfs : Array Value) (kd vd : Array I32)
    (varr : Array Ref) (mc hash vmc : I32),
    OfReady h e0 cmp noh ∧ h.started 12763 = true ∧ h.started 2251 = true ∧ h.started 11886 = true ∧
    h.started 3417 = true ∧ h.started 3582 = true ∧ h.started 3588 = true ∧ h.started 3424 = true ∧
    h.started 2322 = true ∧ h.started 3745 = true ∧ h.started 3440 = true ∧ h.started 3467 = true ∧
    StringReady h ∧ h.get? filt = some (.obj 12764 ffs) ∧ h.get? cmp = some (.obj 2312 cfs) ∧
    h.get? m = some (.obj 3539 (mapAfter mfs tb mc)) ∧ 7 ≤ mfs.size ∧
    h.get? tb = some (.rarr (.cls 3548) ((Array.replicate 16 Ref.null).setIfInBounds idx (.addr node))) ∧ idx < 16 ∧
    h.get? node = some (.obj 3548 (nodeFields hash (.addr k) (.addr VL) .null)) ∧
    StrFields h k ka 0#32 kd ∧ 0 < kd.size ∧ 32 < ubyte kd 0 ∧ 32 < ubyte kd (kd.size - 1) ∧
    h.get? VL = some (.obj 3417 (listOf vmc va 1)) ∧ h.get? va = some (.rarr (.cls 0) varr) ∧
    varr[0]? = some (.addr vs) ∧ 2 ≤ varr.size ∧ varr.size < 2 ^ 31 ∧
    StrFields h vs vva 0#32 vd ∧ 0 < vd.size ∧ 32 < ubyte vd 0 ∧ 32 < ubyte vd (vd.size - 1) ∧
    EmptyIs h x ∧ h.mirrors.lookup (.arr (.cls 0)) = some mo ∧ h.mirrors.lookup (.cls 3742) = some mt ∧
    h.mirrors.lookup (.cls 3467) = some mu ∧ mt ≠ mu

theorem OneReady.run (env : Env) {h : Heap} {m filt k vs : Nat} {x : Ref} (hO : OneReady h m filt k vs x) :
    ∃ h' hh, Calls (GenHttp.Prog env) 11884 GenHttp.java_net_http_HttpHeaders.«of».id [.ref (.addr m), .ref (.addr filt)] h
        (.returned (some (.ref (.addr hh))) h') ∧ Upd h h' [] ∧ OneHeader h' hh k vs x := by
  obtain ⟨e0, cmp, noh, tb, node, ka, VL, va, vva, mo, mt, mu, idx, mfs, ffs, cfs, kd, vd, varr, mc, hash, vmc,
    hR, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hr, hf, hc, hm, h7, htb, hidx, hn, hk, hk0, hk1, hk2, hVL, hva,
    hv0, hv2, hvs, hv, hvd0, hvd1, hvd2, hX, hmo, hmt, hmu, hne⟩ := hO
  exact of_one env hR a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hr hf hc hm h7 htb hidx hn hk hk0 hk1 hk2 hVL hva hv0 hv2 hvs
    hv hvd0 hvd1 hvd2 hX hmo hmt hmu hne

/-- **Carried over** a step that changed only the parser `p` and the buffer `b` (and added
    objects), keeping the statics, interned strings and class objects. -/
theorem OneReady.keep {h h' : Heap} {m filt k vs p b : Nat} {x : Ref} {pfs bfs : Array Value} (hO : OneReady h m filt k vs x)
    (hst : h'.statics = h.statics) (hd : h'.done = h.done) (hmi : h'.mirrors = h.mirrors)
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → h'.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs)) :
    OneReady h' m filt k vs x := by
  obtain ⟨e0, cmp, noh, tb, node, ka, VL, va, vva, mo, mt, mu, idx, mfs, ffs, cfs, kd, vd, varr, mc, hash, vmc,
    hR, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hr, hf, hc, hm, h7, htb, hidx, hn, hk, hk0, hk1, hk2, hVL, hva,
    hv0, hv2, hvs, hv, hvd0, hvd1, hvd2, hX, hmo, hmt, hmu, hne⟩ := hO
  have sted : ∀ c, h'.started c = h.started c := fun c => by simp only [Heap.started, Heap.staticsOf?, hst, hd]
  have sto : ∀ c, h'.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, hst]
  have go : ∀ {a c : Nat} {fs : Array Value}, h.get? a = some (.obj c fs) → c ≠ 12176 → c ≠ 2935 →
      h'.get? a = some (.obj c fs) := fun ha h1 h2 => by
    rw [hobj _ (get?_lt ha) (ne_obj ha hp h1) (ne_obj ha hb h2)]; exact ha
  have gr : ∀ {a : Nat} {t : Ty} {xs : Array Ref}, h.get? a = some (.rarr t xs) → h'.get? a = some (.rarr t xs) :=
    fun ha => by rw [hobj _ (get?_lt ha) (ne_rarr ha hp) (ne_rarr ha hb)]; exact ha
  have gi : ∀ {a : Nat} {kd : ElemKind} {xs : Array I32}, h.get? a = some (.iarr kd xs) → h'.get? a = some (.iarr kd xs) :=
    fun ha => by rw [hobj _ (get?_lt ha) (ne_iarr ha hp) (ne_iarr ha hb)]; exact ha
  have sf : ∀ {a va : Nat} {dd : Array I32}, StrFields h a va 0#32 dd → StrFields h' a va 0#32 dd := fun hf => by
    obtain ⟨fs, ho, f0, f1⟩ := hf.obj
    exact ⟨⟨fs, go ho (by decide) (by decide), f0, f1⟩, gi hf.arr, hf.coder01, hf.small, hf.even⟩
  obtain ⟨r1, r2, ⟨svs, s1, s2⟩, ⟨lws, l1, l2, l3⟩, r5, ⟨hvs', v1, v2⟩⟩ := hR
  obtain ⟨⟨q1, q2, q3⟩, q4, ⟨q5, q6, q7⟩, ⟨q8, q9, q10, q11⟩⟩ := hr
  obtain ⟨xw, x1, x2⟩ := hX
  refine ⟨e0, cmp, noh, tb, node, ka, VL, va, vva, mo, mt, mu, idx, mfs, ffs, cfs, kd, vd, varr, mc, hash, vmc,
    ⟨by rw [sted]; exact r1, by rw [sted]; exact r2, ⟨svs, by rw [sto]; exact s1, s2⟩, ⟨lws, by rw [sto]; exact l1, l2, gr l3⟩,
      by rw [sted]; exact r5, ⟨hvs', by rw [sto]; exact v1, v2⟩⟩,
    by rw [sted]; exact a1, by rw [sted]; exact a2, by rw [sted]; exact a3, by rw [sted]; exact a4,
    by rw [sted]; exact a5, by rw [sted]; exact a6, by rw [sted]; exact a7, by rw [sted]; exact a8,
    by rw [sted]; exact a9, by rw [sted]; exact a10, by rw [sted]; exact a11,
    ⟨⟨q1, by rw [sto]; exact q2, q3⟩, by rw [sted]; exact q4, ⟨q5, by rw [sto]; exact q6, q7⟩,
      ⟨q8, q9, by rw [sto]; exact q10, q11⟩⟩,
    go hf (by decide) (by decide), go hc (by decide) (by decide), go hm (by decide) (by decide), h7, gr htb, hidx,
    go hn (by decide) (by decide), sf hk, hk0, hk1, hk2, go hVL (by decide) (by decide), gr hva, hv0, hv2, hvs, sf hv, hvd0,
    hvd1, hvd2, ⟨xw, by rw [sto]; exact x1, x2⟩, by rw [hmi]; exact hmo, by rw [hmi]; exact hmt, by rw [hmi]; exact hmu, hne⟩

/-- **`resumeOrEndHeaders(input)`** (state `HEADER_FOUND_CR_LF_CR`) on an LF: the state becomes
    `FINISHED` (static 12), the headers `HttpHeaders.of(privateMap, ACCEPT_ALL)` — for a map with
    one entry, an `HttpHeaders` with that field — and the map null; the buffer moves past the LF. -/
theorem resumeOrEndHeaders_lf (env : Env) {h : Heap} {p sbA m b hb filt k vs : Nat} {pfs vs' fs us : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {x fin : Ref}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hfin : vs'[12]? = some (.ref fin))
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hO : OneReady h m filt k vs x) (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc : ubyte data (pos + off) = 10) (hpb : p ≠ b) :
    ∃ h' hh, Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      h'.get? p = some (.obj 12176 (((pfs.setIfInBounds 6 (.ref fin)).setIfInBounds 3 (.ref (.addr hh))).setIfInBounds 4
        (.ref .null))) ∧ OneHeader h' hh k vs x ∧ (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ (∀ a, a < h.size → a ≠ p → a ≠ b → h'.get? a = h.get? a) := by
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  have hps := get?_lt hP.obj
  have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
  -- (1) the LF
  obtain ⟨h1, e1⟩ : ∃ y, y = advanced h b fs pos := ⟨_, rfl⟩
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [e1, advanced, get?_put_ne hpb]; exact hP.obj
  -- (2) the state
  obtain ⟨h2, e2⟩ : ∃ y, y = h1.put p (.obj 12176 (pfs.setIfInBounds 6 (.ref fin))) := ⟨_, rfl⟩
  have s2 : h2.size = h.size := by rw [e2, e1, advanced, size_put, size_put]
  have h2p : h2.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref fin))) := by
    rw [e2, get?_put_self (by rw [e1, advanced, size_put]; exact hps)]
  have k2 : ∀ a, a < h.size → a ≠ p → a ≠ b → h2.get? a = h.get? a := fun a _ hap hab => by
    rw [e2, get?_put_ne hap, e1, advanced, get?_put_ne hab]
  have st2 : h2.statics = h.statics ∧ h2.done = h.done ∧ h2.mirrors = h.mirrors := by
    rw [e2, e1, advanced]; exact ⟨rfl, rfl, rfl⟩
  have hO2 := hO.keep st2.1 st2.2.1 st2.2.2 k2 hP.obj hB.obj
  -- (3) HttpHeaders.of(privateMap, ACCEPT_ALL)
  obtain ⟨h3, hh, rof, u3, oh3⟩ := hO2.run env
  have h3p : h3.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref fin))) := by
    rw [u3.objs p (by rw [s2]; exact hps) (by simp)]; exact h2p
  have hps3 : p < h3.size := get?_lt h3p
  refine ⟨(h3.put p (.obj 12176 ((pfs.setIfInBounds 6 (.ref fin)).setIfInBounds 3 (.ref (.addr hh))))).put p
      (.obj 12176 (((pfs.setIfInBounds 6 (.ref fin)).setIfInBounds 3 (.ref (.addr hh))).setIfInBounds 4 (.ref .null))), hh,
    ?_, get?_put_self (by rw [size_put]; exact hps3), ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».step_b10]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    rw [hc, ← e1]
    simp only [show decide (BitVec.ofNat 32 10 = 10#32) = true by decide, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    have hst1 : h1.staticsOf? 12181 = some vs' := by rw [e1]; exact hP.st
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».step_b17]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst1])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst1, hfin, RetTy.proj, Heap.withObj, h1p]
    rw [← e2]
    simp only [Heap.withField, Heap.withObj, h2p, setIf_other (show 6 ≠ 4 by decide), hp4, RetTy.proj]
    have hU2 : h2.staticsOf? 12763 = some us := by rw [e2, e1]; exact hU
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hU2])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hU2, hU10, RetTy.proj]
    refine ARun.callRet rof rfl ?_
    simp only [Heap.withObj, h3p, get?_put_self hps3]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».step_b41]
    exact ARun.halt
  · obtain ⟨um, t, en, l, tfs, ufs, o1, o2, o3, o4, o5, o6, o7, o8⟩ := oh3
    have np : ∀ a, h3.get? a ≠ some (.obj 12176 (pfs.setIfInBounds 6 (.ref fin))) → a ≠ p := fun a ha e => by
      rw [e] at ha; exact ha h3p
    refine ⟨um, t, en, l, tfs, ufs, ?_, ?_, o3, ?_, o5, o6, ?_, ?_⟩
    · rw [get?_put_ne (np hh (by rw [o1]; simp)), get?_put_ne (np hh (by rw [o1]; simp))]; exact o1
    · rw [get?_put_ne (np um (by rw [o2]; simp)), get?_put_ne (np um (by rw [o2]; simp))]; exact o2
    · rw [get?_put_ne (np t (by rw [o4]; simp)), get?_put_ne (np t (by rw [o4]; simp))]; exact o4
    · rw [get?_put_ne (np en (by rw [o7]; simp)), get?_put_ne (np en (by rw [o7]; simp))]; exact o7
    · rw [get?_put_ne (np l (by rw [o8]; simp)), get?_put_ne (np l (by rw [o8]; simp))]; exact o8
  · refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [get?_put_ne (Ne.symm hpb), get?_put_ne (Ne.symm hpb), u3.objs b (by rw [s2]; exact get?_lt hB.obj) (by simp),
        e2, get?_put_ne (Ne.symm hpb), e1]
    · rw [get?_put_ne (Ne.symm nphb), get?_put_ne (Ne.symm nphb), u3.objs hb (by rw [s2]; exact get?_lt hB.fdata) (by simp),
        e2, get?_put_ne (Ne.symm nphb), e1, advanced, get?_put_ne hB.ne.symm]
  · simp only [Heap.put]; rw [u3.statics, st2.1]
  · simp only [Heap.put]; rw [u3.done, st2.2.1]
  · intro a ha hap hab
    rw [get?_put_ne hap, get?_put_ne hap, u3.objs a (by rw [s2]; exact ha) (by simp), k2 a ha hap hab]

/-- `D` is the bytes of a builder holding `cs` (as `toString` makes them). -/
def Rep (D : Array I32) (cs : List Nat) : Prop :=
  fieldUnits 0#32 D = cs ∧ ∀ (i : Nat) (hi : i < cs.length),
    D[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i])))

/-- What `addHeaderFromString` needs of the line `D`: `name: value` (see `addHeaderFromString_runs`). -/
structure AddPre (D : Array I32) (idx L E : Nat) (MAX : I32) (S : I64) : Prop where
  bv : ByteVals D
  colon : ubyte D idx = 58
  one : 1 ≤ idx
  lt : idx + 1 < D.size
  name : ∀ i < idx, ubyte D i ∈ tchars ∧ NoCap (ubyte D i)
  cut : Cut (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E
  l1 : 1 ≤ L
  val : ∀ i, L ≤ i → i < E → vchar (ubyte D (idx + 1 + i))
  ok : BitVec.sle MAX 0#32 = true ∨ BitVec.sle (lcmpVal (grown S idx (E - L)) (BitVec.signExtend 64 MAX)) 0#32 = true

/-- **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on a CR, with the field's line `cs`
    in the builder and the parser's map new: the line is filed (`addHeaderFromString`), the
    builder is a new one, the state becomes `HEADER_FOUND_CR_LF_CR` (static 11); the buffer moves
    past the CR. -/
theorem resumeOrSecondCR_cr (env : Env) {h : Heap} {p sbA va b hb m e0 f loc : Nat} {cs : List Nat}
    {pfs vs' fs mfs : Array Value} {S : I64} {MAX mc : I32} {pos lim off : Nat} {data : Array I32} {xcr : Ref}
    {idx L E : Nat}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hpsz : 7 ≤ pfs.size)
    (hsb : SB h sbA va cs) (hne : cs ≠ [])
    (hR : FieldReady h e0 f loc MAX) (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null))
    (hm4 : mfs[4]? = some (.int 0#32)) (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32))
    (hmsz : 8 ≤ mfs.size)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 13)
    (hx11 : vs'[11]? = some (.ref xcr)) (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hpre : ∀ D, Rep D cs → AddPre D idx L E MAX S) :
    ∃ h' HA D, Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      Rep D cs ∧ Filed HA (h.size + 4) p m (pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))) mfs mc S D idx L E ∧
      h' = HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
        (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr))) ∧
      (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧ SB h' (h.size + 2) (h.size + 3) [] ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → h'.get? a = h.get? a) := by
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
  -- (4) addHeaderFromString(line)
  obtain ⟨HA, rA, filed, sA, dA, mA, gA, kA⟩ := addHeaderFromString_runs env hR4 h4p
    (by rw [setIf_other (by decide)]; exact hp4) (by rw [setIf_other (by decide)]; exact hP.size) h4m hm2 hm4 hm5 hm6 hmsz
    hs4 hA.bv hA.colon hA.one hA.lt hA.name hA.cut hA.l1 hA.val hA.ok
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
    have back : ∀ x, x < h.size → x ≠ p → x ≠ m →
        (HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
          (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr)))).get? x = h1.get? x := fun x hx hxp hxm => by
      rw [get?_put_ne hxp, kA x (by rw [sH4]; omega) hxp hxm, eH4, get?_put_ne hxp, fr3.below x (by omega),
        fr2.below x (by rw [s1]; exact hx)]
    refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [back b hbl (Ne.symm npb) nbm, e1]
    · rw [back hb hhbl (Ne.symm nphb) (Ne.symm nmhb), e1]
  · have hsbm := sbMade_sb H2
    rw [sH2] at hsbm
    refine hsbm.frame ?_ ?_
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
  · simp only [Heap.put]; rw [sA, st4.1]
  · simp only [Heap.put]; rw [dA, st4.2.1]
  · simp only [Heap.put]; rw [mA, st4.2.2]
  · rw [size_put]; have := gA; omega
  · intro a ha hap hab ham
    rw [get?_put_ne hap, kA a (by rw [sH4]; omega) hap ham, k4 a ha hap hab]

end Specs.HttpHeadOne
