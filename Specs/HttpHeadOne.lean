import Specs.HttpHeadersOf
import Specs.HttpHead
import Specs.HttpHeaderAdd
import GenHttp.Facts.java_lang_Enum

/-! # A head with one header field (issue #16, stage 3)

The parser's last two steps on a head with one field — `resumeOrSecondCR` on the CR after the
field's line, which files the field (`addHeaderFromString`), and `resumeOrEndHeaders` on the
final LF, which makes the headers (`HttpHeaders.of`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpHeadOne

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger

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

/-- `FieldReady` carried over a step that changed the parser, the buffer, and a builder (its
    object, class 2314, and its `byte[]`). -/
theorem _root_.Specs.HttpHeaderAdd.FieldReady.keep4 {h H : Heap} {e0 f loc p b sA vA : Nat} {MAX : I32}
    {pfs bfs sfs : Array Value} {V : Array I32}
    (hR : FieldReady h e0 f loc MAX) (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs))
    (hsA : h.get? sA = some (.obj 2314 sfs)) (hvA : h.get? vA = some (.iarr .byte V))
    (hs : H.statics = h.statics) (hd : H.done = h.done)
    (hkeep : ∀ x, x < h.size → x ≠ p → x ≠ b → x ≠ sA → x ≠ vA → H.get? x = h.get? x) : FieldReady H e0 f loc MAX := by
  have hso : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, hs]
  have hst : ∀ c, H.started c = h.started c := fun c => started_of hs hd c
  have kept : ∀ x o, h.get? x = some o → (∀ fs, o ≠ .obj 12176 fs) → (∀ fs, o ≠ .obj 2935 fs) →
      (∀ fs, o ≠ .obj 2314 fs) → (∀ d, o ≠ .iarr .byte d) → H.get? x = some o := by
    intro x o hx n1 n2 n3 n4
    rw [hkeep x (get?_lt hx) (by intro e; rw [e, hp] at hx; cases hx; exact n1 _ rfl)
      (by intro e; rw [e, hb] at hx; cases hx; exact n2 _ rfl) (by intro e; rw [e, hsA] at hx; cases hx; exact n3 _ rfl)
      (by intro e; rw [e, hvA] at hx; cases hx; exact n4 _ rfl)]; exact hx
  obtain ⟨sb, ha, hb', hhm, hn, ⟨us, t, T, hu, hu30, ht, hT, hTc⟩, ⟨us', t', T', hu', hu31, ht', hT', hTc'⟩,
    ⟨vs, ia, fs, ba, B, hv, hv2, hia, hv4, hB, hBs, hBs2, hBc⟩, ⟨ws, hw, hw3, he0⟩, ⟨ls, ffs, hl, hl0, hf⟩,
    ⟨cs, hc, hc15⟩, ⟨ps, hps, hps5, D, hD, hD0⟩⟩ := hR
  refine ⟨sb.of_statics hs hd, by rw [hst]; exact ha, by rw [hst]; exact hb', by rw [hst]; exact hhm, by rw [hst]; exact hn,
    ⟨us, t, T, by rw [hso]; exact hu, hu30, kept _ _ ht (by simp) (by simp) (by simp) (by simp), hT, hTc⟩,
    ⟨us', t', T', by rw [hso]; exact hu', hu31, kept _ _ ht' (by simp) (by simp) (by simp) (by simp), hT', hTc'⟩,
    ⟨vs, ia, fs, ba, B, by rw [hso]; exact hv, hv2, kept _ _ hia (by simp) (by simp) (by simp) (by simp), hv4,
      kept _ _ hB (by simp) (by simp) (by simp) (by simp), hBs, hBs2, hBc⟩,
    ⟨ws, by rw [hso]; exact hw, hw3, kept _ _ he0 (by simp) (by simp) (by simp) (by simp)⟩,
    ⟨ls, ffs, by rw [hso]; exact hl, hl0, kept _ _ hf (by simp) (by simp) (by simp) (by simp)⟩,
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
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → h'.get? a = h.get? a) ∧ h'.strings = h.strings := by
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
  obtain ⟨HA, rA, filed, sA, dA, mA, gA, kA, strA⟩ := addHeaderFromString_runs env hR4 h4p
    (by rw [setIf_other (by decide)]; exact hp4) (by rw [setIf_other (by decide)]; exact hP.size) h4m hm2 hm4 hm5 hm6 hmsz
    hs4 hA.bv hA.colon hA.one hA.lt hA.name hA.cut hA.l1 hA.val hA.ok
  rw [sH4, sH2] at filed
  have hAp : HA.get? p = some (.obj 12176 ((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L))))) := filed.parser
  have hpsA : p < HA.size := get?_lt hAp
  refine ⟨HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr))), HA, D, ?_, hRep, filed, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · simp only [Heap.put]; rw [strA, eH4]; show (sbMade H2).strings = h.strings; rw [fr3.strings, fr2.strings, e1]; rfl

/-! ### The head with one field -/

theorem tchar_gt {c : Nat} (hc : c ∈ tchars) : 32 < c := by
  have : ∀ x ∈ tchars, 32 < x := by decide
  exact this c hc

/-- What `of_one` needs, from the field `addHeaderFromString` filed (`Filed`) and the classes. -/
theorem oneReady_of_filed {H : Heap} {n p m filt e0 cmp noh mo mt mu : Nat} {pfsA mfs ffs cfs : Array Value}
    {mc MAX : I32} {S : I64} {D : Array I32} {idx L E : Nat} {xE : Ref}
    (hF : Filed H n p m pfsA mfs mc S D idx L E) (hA : AddPre D idx L E MAX S) (hmsz : 7 ≤ mfs.size)
    (hOf : OfReady H e0 cmp noh) (a1 : H.started 12763 = true) (a2 : H.started 2251 = true)
    (a3 : H.started 11886 = true) (a4 : H.started 3417 = true) (a5 : H.started 3582 = true)
    (a6 : H.started 3588 = true) (a7 : H.started 3424 = true) (a8 : H.started 2322 = true)
    (a9 : H.started 3745 = true) (a10 : H.started 3440 = true) (a11 : H.started 3467 = true)
    (hr : StringReady H) (hf : H.get? filt = some (.obj 12764 ffs)) (hc : H.get? cmp = some (.obj 2312 cfs))
    (hX : EmptyIs H xE) (hmo : H.mirrors.lookup (.arr (.cls 0)) = some mo)
    (hmt : H.mirrors.lookup (.cls 3742) = some mt) (hmu : H.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    OneReady H m filt n (n + 4) xE := by
  have hNs : (Specs.JDKSubstring.ranged D 0 idx).size = idx := by rw [ranged_size]; omega
  have hNu : ∀ i < idx, ubyte (Specs.JDKSubstring.ranged D 0 idx) i = ubyte D i := by
    intro i hi; rw [ubyte_ranged _ _ _ _ (by omega) (by have := hA.lt; omega)]; simp
  have hcut := hA.cut
  have hle := hcut.le; rw [ranged_size] at hle
  have hlt := hcut.lt
  have hVs : (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E).size = E - L := by
    rw [ranged_size]
  have hVu : ∀ i < E - L, ubyte (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) i =
      ubyte (Specs.JDKSubstring.ranged D (idx + 1) D.size) (L + i) := by
    intro i hi; rw [ubyte_ranged _ _ _ _ hi (by rw [ranged_size]; omega)]
  have hone := hA.one
  refine ⟨e0, cmp, noh, n + 6, n + 8, n + 1, n + 7, n + 9, n + 5, mo, mt, mu, _, mfs, ffs, cfs,
    Specs.JDKSubstring.ranged D 0 idx, Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E,
    (Array.replicate 10 Ref.null).setIfInBounds 0 (.addr (n + 4)), mc, _, 1#32,
    hOf, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hr, hf, hc, hF.map, hmsz, hF.table, and15_lt _, hF.node, hF.name,
    by rw [hNs]; omega, ?_, ?_, hF.list, hF.elems, by simp, by simp, by simp, hF.value, by rw [hVs]; omega, ?_, ?_,
    hX, hmo, hmt, hmu, hne⟩
  · rw [hNu 0 (by omega)]; exact tchar_gt (hA.name 0 (by omega)).1
  · rw [hNs, hNu (idx - 1) (by omega)]; exact tchar_gt (hA.name (idx - 1) (by omega)).1
  · rw [hVu 0 (by omega), Nat.add_zero]; exact hcut.first
  · rw [hVs, hVu (E - L - 1) (by omega), show L + (E - L - 1) = E - 1 by omega]; exact hcut.last

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **A head with one header field**, from the status line's LF to its end: with the status line
    `HTTP/1.x DDD...` in the parser's builder (as for `head_noFields`) and, in the buffer, LF, a
    field's line (its first character, then `n` more, no CR or LF among them), CR LF, CR LF, the
    parser's six steps (`readStatusLineFeed`, `maybeStartHeaders`, `readResumeHeader`,
    `resumeOrLF`, `resumeOrSecondCR`, `resumeOrEndHeaders`) leave it with the status line and
    code, `FINISHED`, no map, and as its headers an `HttpHeaders` with that one field: the name
    (the line up to its `:`) with a list of the value (what is after it, cut of spaces). The line
    is to be one `addHeaderFromString` files (`AddPre`: a `:`, a name of `tchar`s without
    capitals, a value of visible characters). -/
theorem head_oneField (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu : Nat} {cs : List Nat}
    {pos lim off n idx L E : Nat} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64} {MAX mc : I32}
    {x y z x7 x8 x9 x10 xcr fin xE : Ref}
    (hrD : DigitReady h) (hl : LitOK h) (hR : FieldReady h e0 f loc MAX)
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hp6 : pfs[6]? = some (.ref x)) (hy : vs[3]? = some (.ref y)) (hxy : x ≠ y) (hz : vs[4]? = some (.ref z))
    (hx7 : vs[7]? = some (.ref x7)) (hx8 : vs[8]? = some (.ref x8)) (hx9 : vs[9]? = some (.ref x9))
    (hx10 : vs[10]? = some (.ref x10)) (h89 : x8 ≠ x9) (hx11 : vs[11]? = some (.ref xcr)) (hfin : vs[12]? = some (.ref fin))
    (hsb : SB h sbA va cs) (hlen : 12 ≤ cs.length) (hpre : cs.take 7 = lit)
    (hdig : ∀ c ∈ (cs.drop 9).take 3, 48 ≤ c ∧ c < 58) (h100 : 100 ≤ decVal ((cs.drop 9).take 3))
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
    (hB : BufAt h b hb fs pos lim off data) (hroom : pos + n + 5 < lim)
    (hlf : ubyte data (pos + off) = 10)
    (hc0 : ubyte data (pos + 1 + off) ≠ 13 ∧ ubyte data (pos + 1 + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + 1 + off + 1 + i) ≠ 13 ∧ ubyte data (pos + 1 + off + 1 + i) ≠ 10)
    (hcr : ubyte data (pos + 1 + off + 1 + n) = 13) (hlf1 : ubyte data (pos + 1 + off + 2 + n) = 10)
    (hcr2 : ubyte data (pos + 1 + n + 3 + off) = 13) (hlf2 : ubyte data (pos + 1 + n + 3 + 1 + off) = 10)
    (hn16 : n + 1 < 16)
    (hok : MaxOK MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)) 1).toInt)
    (hfield : ∀ D, Rep D (ubyte data (pos + 1 + off) :: headerFrom data (pos + 1 + off + 1) n) →
      AddPre D idx L E MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length))) :
    ∃ h1 h2 h3 h4 h5 h6,
      Runs (GenHttp.Prog env) (.invoke (.special «readStatusLineFeed».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h1) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «maybeStartHeaders».id) [.ref (.addr p), .ref (.addr b)] h1) (.returned none h2) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] h2) (.returned none h3) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrLF».id) [.ref (.addr p), .ref (.addr b)] h3) (.returned none h4) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h4) (.returned none h5) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrEndHeaders».id) [.ref (.addr p), .ref (.addr b)] h5) (.returned none h6) ∧
      ∃ pf S1 va1 d1 hh k D, h6.get? p = some (.obj 12176 pf) ∧ pf[1]? = some (.ref (.addr S1)) ∧
        StrFields h6 S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = cs ∧
        pf[2]? = some (.int (BitVec.ofNat 32 (decVal ((cs.drop 9).take 3)))) ∧
        pf[3]? = some (.ref (.addr hh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = some (.ref fin) ∧
        Rep D (ubyte data (pos + 1 + off) :: headerFrom data (pos + 1 + off + 1) n) ∧ OneHeader h6 hh k (k + 4) xE ∧
        StrFields h6 k (k + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) ∧
        StrFields h6 (k + 4) (k + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) ∧
        (∃ fs', BufAt h6 b hb fs' (pos + n + 6) lim off data) := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  have npb : p ≠ b := ne_obj hP.obj hB.obj (by decide)
  have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
  have hbl := get?_lt hB.obj
  have hhbl := get?_lt hB.fdata
  -- (1) the status line's LF
  obtain ⟨h1, r1, ⟨pfs1, S1, va1, d1, h1p, f1_1, hsf1, hu1, f1_2, f1_6, sz1, f1_4, f1_5, ⟨nsb, nva, f1_0, hsb1, gn1, gn2⟩⟩,
    ⟨fs1, hB1⟩, k1, -⟩ := readStatusLineFeed_runs env hR.sb hrD hR.arrays hl hP.obj hpsz hP.sb hP.size hp6 hP.st hy hxy hz hsb
      hlen hpre hdig h100 hB (by omega) hlf
  have hso1 : ∀ c, h1.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, k1.statics]
  have hP1 : Parser h1 p nsb pfs1 _ MAX vs :=
    ⟨h1p, f1_0, f1_5, ⟨ws, by rw [hso1]; exact hsp, hmax, D0, hD, hD0⟩, by rw [hso1]; exact hP.st⟩
  have hr1 : SBReady h1 := hR.sb.of_statics k1.statics k1.done
  -- (2) the field's line, up to its LF
  have nbn : b ≠ nsb := by omega
  have nbv : b ≠ nva := by omega
  have nhn : hb ≠ nsb := by omega
  have nhv : hb ≠ nva := by omega
  obtain ⟨g1, g2, g3, r2, r3, r4, a4', sb4, ⟨fs4, hB4⟩, s4, d4, o4, m4, -⟩ := headerLine_runs (pos := pos + 1) (n := n) env hr1 hP1
    (by rw [sz1]; exact hpsz) hsb1 hB1 hx7 hx8 hx9 hx10 h89 ⟨npb, nphb, nbn, nbv, nhn, nhv⟩ hc0 hline hcr hlf1 (by omega)
    (by simp; omega) (by simpa using hok) (by simpa using hM)
  simp only [List.nil_append] at sb4
  have hP3 := hP1.after a4' s4
  have st3 : g3.statics = h.statics := s4.trans k1.statics
  have dn3 : g3.done = h.done := d4.trans k1.done
  have mi3 : g3.mirrors = h.mirrors := m4.trans k1.mirrors
  have kh3 : ∀ a, a < h.size → a ≠ p → a ≠ b → g3.get? a = h.get? a := fun a ha hap hab => by
    rw [o4 a hap hab (by omega) (by omega), k1.objs a ha hap hab]
  have hR3 : FieldReady g3 e0 f loc MAX :=
    hR.keepG hP.obj hB.obj (by decide) (by decide) (by decide) (by decide) st3 dn3 kh3
  have hml := get?_lt hm
  have nmp : m ≠ p := ne_obj hm hP.obj (by decide)
  have nmb : m ≠ b := ne_obj hm hB.obj (by decide)
  have hm3 : g3.get? m = some (.obj 3539 mfs) := by rw [kh3 m hml nmp nmb]; exact hm
  -- (3) the CR after it: the field is filed
  obtain ⟨g4, HA, D, r5, hRep, filed, eg4, ⟨fs5, hB5⟩, hsb5, s5, d5, mi5, gr5, k5, -⟩ :=
    resumeOrSecondCR_cr env hP3 (by rw [setIf_other (by decide), f1_4]; exact hp4) (by simp; omega) sb4 (by simp) hR3 hm3
      hm2 hm4 hm5 hm6 hmsz hB4 (by omega) hcr2 hx11 ⟨npb, nbn, nbv, nhn, nhv⟩ hfield
  have hAD := hfield D hRep
  -- (4) what the last step needs: the field, the classes
  have hApl : HA.get? p = some (.obj 12176 (((pfs1.setIfInBounds 6 (.ref x10)).setIfInBounds 0
      (.ref (.addr (g3.size + 2)))).setIfInBounds 5 (.long (grown ((S + 32#64) + BitVec.signExtend 64
      (BitVec.ofNat 32 cs.length)) idx (E - L))))) := filed.parser
  have hpA := get?_lt hApl
  have kA4 : ∀ a, a ≠ p → g4.get? a = HA.get? a := fun a hap => by rw [eg4, get?_put_ne hap]
  have stA : HA.statics = h.statics := by
    have := s5; rw [eg4] at this; exact this.trans st3
  have dnA : HA.done = h.done := by
    have := d5; rw [eg4] at this; exact this.trans dn3
  have miA : HA.mirrors = h.mirrors := by
    have := mi5; rw [eg4] at this; exact this.trans mi3
  have stdA : ∀ c, HA.started c = h.started c := fun c => started_of stA dnA c
  have soA : ∀ c, HA.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stA]
  have khA : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → HA.get? a = h.get? a := fun a ha hap hab ham => by
    have hg3 : h.size < g3.size := by obtain ⟨_, o, _⟩ := sb4.arr; have := get?_lt o; omega
    rw [← kA4 a hap, k5 a (by omega) hap hab ham, kh3 a ha hap hab]
  have hOfA : OfReady HA e0 cmp noh := by
    obtain ⟨r1', r2', ⟨svs, s1', s2'⟩, ⟨lws, l1, l2, l3⟩, r5', ⟨hvs', v1, v2⟩⟩ := hOf
    exact ⟨by rw [stdA]; exact r1', by rw [stdA]; exact r2', ⟨svs, by rw [soA]; exact s1', s2'⟩,
      ⟨lws, by rw [soA]; exact l1, l2, by rw [khA e0 (get?_lt l3) (ne_rarr l3 hP.obj) (ne_rarr l3 hB.obj) (ne_rarr l3 hm)]; exact l3⟩,
      by rw [stdA]; exact r5', ⟨hvs', by rw [soA]; exact v1, v2⟩⟩
  have hOA : OneReady HA m filt (g3.size + 4) (g3.size + 4 + 4) xE :=
    oneReady_of_filed filed hAD (by omega) hOfA (by rw [stdA]; exact a1) (by rw [stdA]; exact a2) (by rw [stdA]; exact a3)
      (by rw [stdA]; exact a4) (by rw [stdA]; exact a5) (by rw [stdA]; exact a6) (by rw [stdA]; exact a7)
      (by rw [stdA]; exact a8) (by rw [stdA]; exact a9) (by rw [stdA]; exact a10) (by rw [stdA]; exact a11)
      (hR.sb.of_statics stA dnA).str
      (by rw [khA filt (get?_lt hf) (ne_obj hf hP.obj (by decide)) (ne_obj hf hB.obj (by decide)) (ne_obj hf hm (by decide))]; exact hf)
      (by rw [khA cmp (get?_lt hc) (ne_obj hc hP.obj (by decide)) (ne_obj hc hB.obj (by decide)) (ne_obj hc hm (by decide))]; exact hc)
      (by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [soA]; exact x1, x2⟩)
      (by rw [miA]; exact hmo) (by rw [miA]; exact hmt) (by rw [miA]; exact hmu) hne
  have hbA : HA.get? b = some (.obj 2935 fs5) := by rw [← kA4 b (Ne.symm npb)]; exact hB5.obj
  have hO4 := hOA.keep (h' := g4) (by rw [eg4]; rfl) (by rw [eg4]; rfl) (by rw [eg4]; rfl)
    (fun a _ hap _ => kA4 a hap) hApl hbA
  -- (5) the final LF
  have hso4 : ∀ c, g4.staticsOf? c = h.staticsOf? c := fun c => by
    rw [eg4]; simp only [Heap.staticsOf?]; exact congrArg (fun st => st.lookup c) stA
  have hP4 : Parser g4 p (g3.size + 2) ((((pfs1.setIfInBounds 6 (.ref x10)).setIfInBounds 0
      (.ref (.addr (g3.size + 2)))).setIfInBounds 5 (.long (grown ((S + 32#64) + BitVec.signExtend 64
      (BitVec.ofNat 32 cs.length)) idx (E - L)))).setIfInBounds 6 (.ref xcr))
      (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)) idx (E - L)) MAX vs := by
    refine ⟨by rw [eg4]; exact get?_put_self hpA, ?_, ?_, ⟨ws, by rw [hso4]; exact hsp, hmax, D0, hD, hD0⟩,
      by rw [hso4]; exact hP.st⟩
    · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp; omega)
    · rw [setIf_other (by decide)]; exact setIf_self (by simp; omega)
  obtain ⟨g5, hh, r6, h6p, oh, ⟨fs6, hB6⟩, s6, d6, k6⟩ := resumeOrEndHeaders_lf env hP4
    (by rw [setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), f1_4];
        exact hp4)
    hfin (by rw [hso4]; exact hU) hU10 hO4 hB5 (by omega) hlf2 npb
  -- what is left of the objects
  have back : ∀ a o, h1.get? a = some o → a ≠ p → a ≠ b → a ≠ nsb → a ≠ nva → a ≠ m → g5.get? a = some o := by
    intro a o ha hap hab han hav ham
    have e3 : g3.get? a = some o := by rw [o4 a hap hab han hav]; exact ha
    have e4 : g4.get? a = some o := by rw [k5 a (get?_lt e3) hap hab ham]; exact e3
    rw [k6 a (get?_lt e4) hap hab]; exact e4
  obtain ⟨sfs, so, sf0, sf1⟩ := hsf1.obj
  have hm1 : h1.get? m = some (.obj 3539 mfs) := by rw [k1.objs m hml nmp nmb]; exact hm
  have nSn : S1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb1.obj; exact ne_obj so o (by decide)
  have nSv : S1 ≠ nva := by obtain ⟨_, o, _⟩ := hsb1.arr; intro e; rw [e, o] at so; cases so
  have nvn : va1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb1.obj; intro e; have := hsf1.arr; rw [e, o] at this; cases this
  have nvv : va1 ≠ nva := by
    obtain ⟨dd, o, hdd, _⟩ := hsb1.arr; intro e; have hx := hsf1.arr; rw [e, o] at hx; simp at hx
    have hl1 := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu1] at hl1; simp at hl1
    have := hsb.short; rw [← hx, hdd] at hl1; omega
  have hsfin : StrFields g5 S1 va1 0#32 d1 :=
    ⟨⟨sfs, back S1 _ so (ne_obj so h1p (by decide)) (ne_obj so hB1.obj (by decide)) nSn nSv (ne_obj so hm1 (by decide)),
      sf0, sf1⟩,
      back va1 _ hsf1.arr (ne_iarr hsf1.arr h1p) (ne_iarr hsf1.arr hB1.obj) nvn nvv (ne_iarr hsf1.arr hm1),
      hsf1.coder01, hsf1.small, hsf1.even⟩
  -- the field's name and value, from what was filed
  have fwd : ∀ a o, HA.get? a = some o → a ≠ p → a ≠ b → g5.get? a = some o := by
    intro a o ha hap hab
    have e4 : g4.get? a = some o := by rw [kA4 a hap]; exact ha
    rw [k6 a (get?_lt e4) hap hab]; exact e4
  have hbA' := hbA
  have sfw : ∀ {a va : Nat} {dd : Array I32}, StrFields HA a va 0#32 dd → StrFields g5 a va 0#32 dd := by
    intro a va dd hf'
    obtain ⟨ffs', fo, f0', f1'⟩ := hf'.obj
    exact ⟨⟨ffs', fwd a _ fo (ne_obj fo hApl (by decide)) (ne_obj fo hbA' (by decide)), f0', f1'⟩,
      fwd va _ hf'.arr (ne_iarr hf'.arr hApl) (ne_iarr hf'.arr hbA'), hf'.coder01, hf'.small, hf'.even⟩
  refine ⟨h1, g1, g2, g3, g4, g5, r1, r2, r3, r4, r5, r6, _, S1, va1, d1, hh, g3.size + 4, D, h6p, ?_, hsfin, hu1, ?_, ?_,
    ?_, ?_, hRep, oh, sfw filed.name, sfw filed.value, ⟨fs6, by rw [show pos + n + 6 = pos + 1 + n + 3 + 1 + 1 by omega]; exact hB6⟩⟩
  · repeat rw [setIf_other (by decide)]
    exact f1_1
  · repeat rw [setIf_other (by decide)]
    exact f1_2
  · rw [setIf_other (by decide)]; exact setIf_self (by simp; omega)
  · exact setIf_self (by simp; omega)
  · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp; omega)

/-! ### The parse loop: `canContinueParsing`, `state.ordinal()` -/

/-- **`state.ordinal()`** of a `State` constant. -/
theorem ordinal_runs (env : Env) {h : Heap} {a : Nat} {fs : Array Value} {k : I32}
    (ha : h.get? a = some (.obj 12181 fs)) (hk : fs[1]? = some (.int k)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 9011) [.ref (.addr a)] h) (.returned (some (.int k)) h) := by
  refine runs_virtual_of_select ha rfl (GenHttp.java_lang_Enum.«ordinal».at_prog env) rfl ((GenHttp.java_lang_Enum.«ordinal».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Enum.«ordinal».step, GenHttp.java_lang_Enum.«ordinal».step_b0, Heap.withField, Heap.withObj, ha, hk, RetTy.proj]
  exact ARun.halt

/-- **`canContinueParsing(input)`** in a state that needs input (not `STATUS_LINE_FOUND_LF`,
    `STATUS_LINE_END_LF`, `HEADER_FOUND_LF`, `FINISHED`), with input left: true. -/
theorem canContinue_more (env : Env) {h : Heap} {p a b hb : Nat} {pfs fs bfs : Array Value} {k : Nat}
    {pos lim off : Nat} {data : Array I32}
    (hp : h.get? p = some (.obj 12176 pfs)) (hp6 : pfs[6]? = some (.ref (.addr a)))
    (ha : h.get? a = some (.obj 12181 fs)) (hk : fs[1]? = some (.int (BitVec.ofNat 32 k))) (hk13 : k < 13)
    (hk3 : k ≠ 3) (hk6 : k ≠ 6) (hk9 : k ≠ 9) (hk12 : k ≠ 12)
    (hB : BufAt h b hb bfs pos lim off data) (hlt : pos < lim) :
    Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».id) [.ref (.addr p), .ref (.addr b)] h)
      (.returned (some (.int (1#32 &&& 1#32))) h) := by
  have hne : ∀ j, j < 13 → j ≠ k → (BitVec.ofNat 32 k : I32) ≠ BitVec.ofNat 32 j := by
    intro j hj hjk e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; omega
  refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step_b0, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show (3#32 : I32) = BitVec.ofNat 32 3 from rfl, show (6#32 : I32) = BitVec.ofNat 32 6 from rfl,
    show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, show (12#32 : I32) = BitVec.ofNat 32 12 from rfl,
    decide_eq_false (hne 3 (by omega) (Ne.symm hk3)), decide_eq_false (hne 6 (by omega) (Ne.symm hk6)),
    decide_eq_false (hne 9 (by omega) (Ne.symm hk9)), decide_eq_false (hne 12 (by omega) (Ne.symm hk12)), Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step_b8]
  refine ARun.callRet (hasRemaining_runs (bufProg_http env) hB) rfl ?_
  simp only [show decide (pos < lim) = true by simp; omega, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step_b10]
  exact ARun.halt

/-- **`canContinueParsing(input)`** in state `FINISHED` (ordinal 12): false. -/
theorem canContinue_fin (env : Env) {h : Heap} {p a b : Nat} {pfs fs : Array Value}
    (hp : h.get? p = some (.obj 12176 pfs)) (hp6 : pfs[6]? = some (.ref (.addr a)))
    (ha : h.get? a = some (.obj 12181 fs)) (hk : fs[1]? = some (.int 12#32)) :
    Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».id) [.ref (.addr p), .ref (.addr b)] h)
      (.returned (some (.int (0#32 &&& 1#32))) h) := by
  refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step_b0, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((12#32 : I32) = 3#32) = false by decide, show decide ((12#32 : I32) = 6#32) = false by decide,
    show decide ((12#32 : I32) = 9#32) = false by decide, decide_true, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step_b4]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«canContinueParsing».step_b10]
  exact ARun.halt

/-! ### `parse(input)`: the loop -/

theorem intern_facts (h : Heap) (s : String) :
    (h.intern s).2.statics = h.statics ∧ (h.intern s).2.done = h.done ∧ (h.intern s).2.mirrors = h.mirrors ∧
    h.size ≤ (h.intern s).2.size ∧ ∀ a, a < h.size → (h.intern s).2.get? a = h.get? a := by
  unfold Heap.intern Heap.internUnits
  split
  · exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩
  · simp only [Heap.newStringUnits]
    refine ⟨rfl, rfl, rfl, ?_, fun a ha => ?_⟩
    · show h.size ≤ ((h.alloc _).alloc _).size; rw [size_alloc, size_alloc]; omega
    · show ((h.alloc _).alloc _).get? a = _; rw [get?_alloc_lt (by rw [size_alloc]; omega), get?_alloc_lt ha]

/-- **`requireNonNull(x, message)`** of an object: `x`. -/
theorem requireNonNull2_runs (env : Env) (h : Heap) (x : Nat) (msg : Ref) :
    Calls (GenHttp.Prog env) 3646 19166 [.ref (.addr x), .ref msg] h (.returned (some (.ref (.addr x))) h) := by
  rw [GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_ObjectLjava_lang_String_Ljava_lang_Object».calls_iff env _ _ h]
  simp only [AReaches, GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_ObjectLjava_lang_String_Ljava_lang_Object».step, GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_ObjectLjava_lang_String_Ljava_lang_Object».step_b0, show decide (Ref.addr x = Ref.null) = false by simp, Bool.not_false,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_ObjectLjava_lang_String_Ljava_lang_Object».step, GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_ObjectLjava_lang_String_Ljava_lang_Object».step_b7]
  exact ARun.halt

/-- An iteration of the loop in state `INITIAL` (ordinal 0): the state becomes `STATUS_LINE`. -/
theorem iter_0 (env : Env) {H : Heap} {p a b hb : Nat} {pf fs bfs vs : Array Value} {pos lim off : Nat} {data : Array I32}
    {o : Outcome} {s1 : Ref}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 0))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hst : H.staticsOf? 12181 = some vs) (hs1 : vs[1]? = some (.ref s1))
    (hnext : AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b))
      (H.put p (.obj 12176 (pf.setIfInBounds 6 (.ref s1)))) o) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H o := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 0 : I32) = 0#32) = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b12]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hst, hs1, RetTy.proj, Heap.withObj, hp]
  exact ARun.jump hnext

/-- An iteration of the loop in a state of ordinal 1: its step (method 68788). -/
theorem iter_1 (env : Env) {H H' : Heap} {p a b hb : Nat} {pf fs bfs : Array Value} {pos lim off : Nat} {data : Array I32}
    {o : Outcome}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 1))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68788) [.ref (.addr p), .ref (.addr b)] H) (.returned none H'))
    (hnext : AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H' o) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H o := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 1 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 1 : I32) = 1#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b16]
  refine ARun.callRet hcall rfl ?_
  exact ARun.jump hnext

/-- An iteration of the loop in a state of ordinal 2: its step (method 68789). -/
theorem iter_2 (env : Env) {H H' : Heap} {p a b hb : Nat} {pf fs bfs : Array Value} {pos lim off : Nat} {data : Array I32}
    {o : Outcome}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 2))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68789) [.ref (.addr p), .ref (.addr b)] H) (.returned none H'))
    (hnext : AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H' o) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H o := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 2 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 2 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 2 : I32) = 2#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b20]
  refine ARun.callRet hcall rfl ?_
  exact ARun.jump hnext

/-- An iteration of the loop in a state of ordinal 4: its step (method 68783). -/
theorem iter_4 (env : Env) {H H' : Heap} {p a b hb : Nat} {pf fs bfs : Array Value} {pos lim off : Nat} {data : Array I32}
    {o : Outcome}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 4))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68783) [.ref (.addr p), .ref (.addr b)] H) (.returned none H'))
    (hnext : AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H' o) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H o := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 4 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 4 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 4 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 4 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 4 : I32) = 4#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b24]
  refine ARun.callRet hcall rfl ?_
  exact ARun.jump hnext

/-- An iteration of the loop in a state of ordinal 7: its step (method 68787). -/
theorem iter_7 (env : Env) {H H' : Heap} {p a b hb : Nat} {pf fs bfs : Array Value} {pos lim off : Nat} {data : Array I32}
    {o : Outcome}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 7))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68787) [.ref (.addr p), .ref (.addr b)] H) (.returned none H'))
    (hnext : AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H' o) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H o := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 7 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 4#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 5#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 6#32) = false by decide, show decide ((BitVec.ofNat 32 7 : I32) = 7#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b32]
  refine ARun.callRet hcall rfl ?_
  exact ARun.jump hnext

/-- An iteration of the loop in a state of ordinal 8: its step (method 68792). -/
theorem iter_8 (env : Env) {H H' : Heap} {p a b hb : Nat} {pf fs bfs : Array Value} {pos lim off : Nat} {data : Array I32}
    {o : Outcome}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 8))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68792) [.ref (.addr p), .ref (.addr b)] H) (.returned none H'))
    (hnext : AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H' o) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H o := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 8 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 4#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 5#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 6#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 7#32) = false by decide, show decide ((BitVec.ofNat 32 8 : I32) = 8#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b36]
  refine ARun.callRet hcall rfl ?_
  exact ARun.jump hnext

/-- An iteration of the loop in a state of ordinal 10: its step (method 68793). -/
theorem iter_10 (env : Env) {H H' : Heap} {p a b hb : Nat} {pf fs bfs : Array Value} {pos lim off : Nat} {data : Array I32}
    {o : Outcome}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 10))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68793) [.ref (.addr p), .ref (.addr b)] H) (.returned none H'))
    (hnext : AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H' o) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H o := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 10 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 4#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 5#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 6#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 7#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 8#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 9#32) = false by decide, show decide ((BitVec.ofNat 32 10 : I32) = 10#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b40]
  refine ARun.callRet hcall rfl ?_
  exact ARun.jump hnext

/-- An iteration of the loop in a state of ordinal 11: its step (method 68791). -/
theorem iter_11 (env : Env) {H H' : Heap} {p a b hb : Nat} {pf fs bfs : Array Value} {pos lim off : Nat} {data : Array I32}
    {o : Outcome}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 11))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68791) [.ref (.addr p), .ref (.addr b)] H) (.returned none H'))
    (hnext : AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H' o) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H o := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 11 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 4#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 5#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 6#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 7#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 8#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 9#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 10#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 11#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b44]
  refine ARun.callRet hcall rfl ?_
  exact ARun.jump hnext

/-- The loop's end: in state `FINISHED`, `parse` returns true. -/
theorem iter_fin (env : Env) {H : Heap} {p a b : Nat} {pf fs vs : Array Value}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int 12#32)) (hst : H.staticsOf? 12181 = some vs) (hfin : vs[12]? = some (.ref (.addr a))) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H
      (.returned (some (.int (1#32 &&& 1#32))) H) := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_fin env (b := b) hp hp6 ha hk) rfl ?_
  simp only [show decide ((0#32 &&& 1#32 : I32) = 0#32) = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b56, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hst, hfin, RetTy.proj, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b60]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b63]
  exact ARun.halt

/-- The constants of `Http1HeaderParser.State` (its statics `vs`): the `k`-th has ordinal `k`. -/
def StatesOK (h : Heap) (vs : Array Value) : Prop :=
  ∀ k < 13, ∃ a fs, vs[k]? = some (.ref (.addr a)) ∧ h.get? a = some (.obj 12181 fs) ∧
    fs[1]? = some (.int (BitVec.ofNat 32 k))

theorem StatesOK.keep {h H : Heap} {vs : Array Value} (hS : StatesOK h vs)
    (hk : ∀ a fs, h.get? a = some (.obj 12181 fs) → H.get? a = some (.obj 12181 fs)) : StatesOK H vs := by
  intro k hk13
  obtain ⟨a, fs, h1, h2, h3⟩ := hS k hk13
  exact ⟨a, fs, h1, hk a fs h2, h3⟩

/-- Two constants of different ordinals are different objects. -/
theorem StatesOK.ne {h : Heap} {vs : Array Value} (hS : StatesOK h vs) {i j : Nat} (hi : i < 13) (hj : j < 13)
    (hij : i ≠ j) {x y : Ref} (hx : vs[i]? = some (.ref x)) (hy : vs[j]? = some (.ref y)) : x ≠ y := by
  obtain ⟨a, fs, a1, a2, a3⟩ := hS i hi
  obtain ⟨b, gs, b1, b2, b3⟩ := hS j hj
  rw [a1] at hx; rw [b1] at hy; simp at hx hy; subst hx; subst hy
  intro e; simp at e; subst e; rw [a2] at b2; simp at b2; subst b2; rw [a3] at b3; simp at b3
  have := congrArg BitVec.toNat b3; simp [BitVec.toNat_ofNat] at this; omega

theorem litOK_intern {h : Heap} (hl : LitOK h) : LitOK (h.intern "null input").2 := by
  obtain ⟨-, -, -, hgr, hob⟩ := intern_facts h "null input"
  have hlk : (h.intern "null input").2.strings.lookup lit = h.strings.lookup lit := by
    unfold Heap.intern Heap.internUnits
    split
    · rfl
    · show List.lookup lit ((utf16 "null input", _) :: _) = _
      rw [List.lookup, show (lit == utf16 "null input") = false by decide]; rfl
  unfold LitOK; rw [hlk]
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · exact Or.inl hn
  · obtain ⟨fs, ho, f0, f1⟩ := hf.obj
    exact Or.inr ⟨a, va, hs, ⟨⟨fs, by rw [hob a (get?_lt ho)]; exact ho, f0, f1⟩, by rw [hob va (get?_lt hf.arr)]; exact hf.arr,
      hf.coder01, hf.small, hf.even⟩⟩

/-- `DigitReady` carried over a step that changed the parser, the buffer and the builder (its
    object and its `byte[16]`). -/
theorem digitReady_keep4 {h H : Heap} {p b sA vA : Nat} {pfs bfs sfs : Array Value} {V : Array I32}
    (hr : DigitReady h) (hs : H.statics = h.statics) (hd : H.done = h.done)
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sA → a ≠ vA → H.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs))
    (hsA : h.get? sA = some (.obj 2314 sfs)) (hvA : h.get? vA = some (.iarr .byte V)) (hV : V.size = 16) : DigitReady H := by
  have hso : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, hs]
  have hst : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hso, hd]
  obtain ⟨vs, da, ia, D, fs, h2194, hda, hia, hD, hsz, hsm, hvals, hnd, hio⟩ := hr.latin1
  have ndv : da ≠ vA := by intro e; rw [e, hvA] at hD; simp at hD; subst hD; omega
  refine ⟨by rw [hst]; exact hr.integer, by rw [hst]; exact hr.character,
    ⟨vs, da, ia, D, fs, by rw [hso]; exact h2194, hda, hia, ?_, hsz, hsm, hvals, hnd, ?_⟩⟩
  · rw [hobj da (get?_lt hD) (ne_iarr hD hp) (ne_iarr hD hb) (ne_iarr hD hsA) ndv]; exact hD
  · rw [hobj ia (get?_lt hio) (ne_obj hio hp (by decide)) (ne_obj hio hb (by decide)) (ne_obj hio hsA (by decide))
      (by intro e; rw [e, hvA] at hio; cases hio)]; exact hio

/-- `LitOK` carried over such a step (the strings unchanged). -/
theorem litOK_keep4 {h H : Heap} {p b sA vA : Nat} {pfs bfs sfs : Array Value} {V : Array I32}
    (hl : LitOK h) (hstr : H.strings = h.strings)
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sA → a ≠ vA → H.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs))
    (hsA : h.get? sA = some (.obj 2314 sfs)) (hvA : h.get? vA = some (.iarr .byte V)) (hV : V.size = 16) : LitOK H := by
  unfold LitOK; rw [hstr]
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · exact Or.inl hn
  · obtain ⟨fs, ho, f0, f1⟩ := hf.obj
    have nvv : va ≠ vA := by
      intro e; have := hf.arr; rw [e, hvA] at this; simp at this; subst this
      have := (lit_facts).2.2.1; omega
    exact Or.inr ⟨a, va, hs, ⟨⟨fs, by rw [hobj a (get?_lt ho) (ne_obj ho hp (by decide)) (ne_obj ho hb (by decide))
      (ne_obj ho hsA (by decide)) (by intro e; rw [e, hvA] at ho; cases ho)]; exact ho, f0, f1⟩,
      by rw [hobj va (get?_lt hf.arr) (ne_iarr hf.arr hp) (ne_iarr hf.arr hb) (ne_iarr hf.arr hsA) nvv]; exact hf.arr,
      hf.coder01, hf.small, hf.even⟩⟩

theorem StatesOK.at {H : Heap} {vs : Array Value} (hS : StatesOK H vs) {k a : Nat} (hk : k < 13)
    (hv : vs[k]? = some (.ref (.addr a))) :
    ∃ fs, H.get? a = some (.obj 12181 fs) ∧ fs[1]? = some (.int (BitVec.ofNat 32 k)) := by
  obtain ⟨a', fs, v', o, kk⟩ := hS k hk
  rw [hv] at v'; simp at v'; subst v'; exact ⟨fs, o, kk⟩

/-- **`parse(input)`** of a whole response head with one header field, on a new parser (state
    `INITIAL`, an empty builder, a new map): the buffer holds the status line `HTTP/1.x DDD...` (12
    to 15 characters), CR LF, a field's line `name: value`, CR LF, CR LF. `parse` returns true (the
    end of the head is reached), and the parser holds the status line, the response code, the state
    `FINISHED`, no map, and as headers an `HttpHeaders` with that one field; the buffer is past the
    head. Through the lifted `parse` (its loop and its `switch` on `state.ordinal()`) and the lifted
    steps it calls. -/
theorem parse_oneField (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu : Nat}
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
    (hfield : ∀ D, Rep D (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) →
      AddPre D idx L E MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0))) :
    ∃ h' pf S1 va1 d1 hh k D, Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.returned (some (.int (1#32 &&& 1#32))) h') ∧
      h'.get? p = some (.obj 12176 pf) ∧ pf[1]? = some (.ref (.addr S1)) ∧
      StrFields h' S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = lineFrom data (pos + off) n0 ∧
      pf[2]? = some (.int (BitVec.ofNat 32 (decVal (((lineFrom data (pos + off) n0).drop 9).take 3)))) ∧
      pf[3]? = some (.ref (.addr hh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = vs[12]? ∧
      Rep D (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) ∧ OneHeader h' hh k (k + 4) xE ∧
      StrFields h' k (k + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) ∧
      StrFields h' (k + 4) (k + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) ∧
      (∃ fs', BufAt h' b hb fs' (pos + n0 + n + 7) lim off data) := by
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
    ⟨fs2, B2⟩, k2, -⟩ := readStatusLineFeed_runs env hR1.sb hrD1 hR1.arrays hl1 h1p (by simp; omega)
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
  obtain ⟨H4, r4, af4, sb4, ⟨fs4, B4⟩, st4, dn4, o4, mi4, -⟩ := readResumeHeader_runs (n := n) env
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
  obtain ⟨H5, r5, af5, sb5, ⟨fs5, B5⟩, st5, dn5, o5, mi5, -⟩ := resumeOrLF_lf env hP4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v9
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
  obtain ⟨H6, HA, D, r6, hRep, filed, eH6, ⟨fs6, B6⟩, hsb6, s6, d6, mi6, gr6, k6, -⟩ :=
    resumeOrSecondCR_cr env hP5 (by rw [setIf_other (by decide), f2_4, setIf_other (by decide), setIf_other (by decide)]; exact hp4)
      (by simp only [Array.size_setIfInBounds, sz2]; omega) sb5 (by simp) hR5 hm5' hm2 hm4 hm5 hm6 hmsz B5 (by omega)
      (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + off = pos + n0 + 3 + n + 2 + off by omega]; exact hcr2) v11
      ⟨npb, nbn, nbv', nhn, nhv'⟩ hfield
  have hAD := hfield D hRep
  -- (8) what the last step needs
  have hApl := filed.parser
  have hpA := get?_lt hApl
  have kA6 : ∀ a, a ≠ p → H6.get? a = HA.get? a := fun a hap => by rw [eH6, get?_put_ne hap]
  have stA : HA.statics = h.statics := by have := s6; rw [eH6] at this; exact this.trans st5'
  have dnA : HA.done = h.done := by have := d6; rw [eH6] at this; exact this.trans dn5'
  have miA : HA.mirrors = h.mirrors := by have := mi6; rw [eH6] at this; exact this.trans mi5'
  have stdA : ∀ c, HA.started c = h.started c := fun c => started_of stA dnA c
  have soA : ∀ c, HA.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stA]
  have khA : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → a ≠ m → HA.get? a = h.get? a := by
    intro a ha hap hab has hav ham
    obtain ⟨o, ho⟩ := ex a ha
    have h5a : H5.get? a = some o := (kh5 a ha hap hab has hav).trans ho
    rw [← kA6 a hap, k6 a (get?_lt h5a) hap hab ham, kh5 a ha hap hab has hav]
  have gA : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 → c ≠ 2314 → c ≠ 3539 →
      HA.get? a = some (.obj c fs') := fun ha h1 h2 h3 h4 => by
    rw [khA _ (get?_lt ha) (ne_obj ha hP.obj h1) (ne_obj ha hB.obj h2) (ne_obj ha sbo h3)
      (by intro e; rw [e, sbv] at ha; cases ha) (ne_obj ha hm h4)]; exact ha
  have hOfA : OfReady HA e0 cmp noh := by
    obtain ⟨r1', r2', ⟨svs, s1', s2'⟩, ⟨lws, l1, l2, l3⟩, r5', ⟨hvs', v1', v2'⟩⟩ := hOf
    exact ⟨by rw [stdA]; exact r1', by rw [stdA]; exact r2', ⟨svs, by rw [soA]; exact s1', s2'⟩,
      ⟨lws, by rw [soA]; exact l1, l2, by
        rw [khA e0 (get?_lt l3) (ne_rarr l3 hP.obj) (ne_rarr l3 hB.obj) (ne_rarr l3 sbo)
          (by intro e; rw [e, sbv] at l3; cases l3) (ne_rarr l3 hm)]; exact l3⟩,
      by rw [stdA]; exact r5', ⟨hvs', by rw [soA]; exact v1', v2'⟩⟩
  have hOA : OneReady HA m filt (H5.size + 4) (H5.size + 4 + 4) xE :=
    oneReady_of_filed filed hAD (by omega) hOfA (by rw [stdA]; exact a1) (by rw [stdA]; exact a2) (by rw [stdA]; exact a3)
      (by rw [stdA]; exact a4) (by rw [stdA]; exact a5) (by rw [stdA]; exact a6) (by rw [stdA]; exact a7)
      (by rw [stdA]; exact a8) (by rw [stdA]; exact a9) (by rw [stdA]; exact a10) (by rw [stdA]; exact a11)
      (hR.sb.of_statics stA dnA).str (gA hf (by decide) (by decide) (by decide) (by decide))
      (gA hc (by decide) (by decide) (by decide) (by decide))
      (by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [soA]; exact x1, x2⟩)
      (by rw [miA]; exact hmo) (by rw [miA]; exact hmt) (by rw [miA]; exact hmu) hne
  have hbA : HA.get? b = some (.obj 2935 fs6) := by rw [← kA6 b (Ne.symm npb)]; exact B6.obj
  have hO6 := hOA.keep (h' := H6) (by rw [eH6]; rfl) (by rw [eH6]; rfl) (by rw [eH6]; rfl)
    (fun a _ hap _ => kA6 a hap) hApl hbA
  have so6 : ∀ c, H6.staticsOf? c = h.staticsOf? c := fun c => by
    rw [eH6]; simp only [Heap.staticsOf?]; exact congrArg (fun st => st.lookup c) stA
  have hP6 : Parser H6 p (H5.size + 2) ((((pfs2.setIfInBounds 6 (.ref (.addr s10))).setIfInBounds 0
      (.ref (.addr (H5.size + 2)))).setIfInBounds 5 (.long (grown ((S + 32#64) + BitVec.signExtend 64
      (BitVec.ofNat 32 n0)) idx (E - L)))).setIfInBounds 6 (.ref (.addr s11)))
      (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)) MAX vs := by
    refine ⟨by rw [eH6]; exact get?_put_self hpA, ?_, ?_, ⟨ws, by rw [so6]; exact hsp, hmax, D0, hD, hD0⟩,
      by rw [so6]; exact hP.st⟩
    · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
    · rw [setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  -- (9) HEADER_FOUND_CR_LF_CR: the last LF
  obtain ⟨H7, hh, r7, h7p, oh, ⟨fs7, B7⟩, st7, dn7, k7⟩ := resumeOrEndHeaders_lf env hP6
    (by rw [setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), f2_4,
        setIf_other (by decide), setIf_other (by decide)]; exact hp4)
    v12 (by rw [so6]; exact hU) hU10 hO6 B6 (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + off = pos + n0 + 3 + n + 3 + off by omega]; exact hlf2) npb
  -- the states at the last heaps
  have h6p : H6.get? p = some (.obj 12176 ((((pfs2.setIfInBounds 6 (.ref (.addr s10))).setIfInBounds 0
      (.ref (.addr (H5.size + 2)))).setIfInBounds 5 (.long (grown ((S + 32#64) + BitVec.signExtend 64
      (BitVec.ofNat 32 n0)) idx (E - L)))).setIfInBounds 6 (.ref (.addr s11)))) := by rw [eH6]; exact get?_put_self hpA
  have hS6 : StatesOK H6 vs := hS5.keep (fun a fs ha => by
    rw [k6 a (get?_lt ha) (ne_obj ha af5 (by decide)) (ne_obj ha B5.obj (by decide)) (ne_obj ha hm5' (by decide))]; exact ha)
  have hS7 : StatesOK H7 vs := hS6.keep (fun a fs ha => by
    rw [k7 a (get?_lt ha) (ne_obj ha h6p (by decide)) (ne_obj ha B6.obj (by decide))]; exact ha)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q7, o7', k7'⟩ := hS3.at (by omega) v7
  obtain ⟨q8, o8', k8'⟩ := hS4.at (by omega) v8
  obtain ⟨q10, o10', k10'⟩ := hS5.at (by omega) v10
  obtain ⟨q11, o11', k11'⟩ := hS6.at (by omega) v11
  obtain ⟨q12, o12', k12'⟩ := hS7.at (by omega) v12
  have so7 : H7.staticsOf? 12181 = some vs := by simp only [Heap.staticsOf?, st7]; rw [← Heap.staticsOf?, so6]; exact hP.st
  -- the status line's string, kept from H2
  obtain ⟨sfs, so, sf0, sf1⟩ := hsf2.obj
  have hm2' : H2.get? m = some (.obj 3539 mfs) := by
    obtain ⟨o, ho⟩ := ex m hml
    rw [k2.objs m (get?_lt ((kh1 m hml nmp nmb nms nmv).trans ho)) nmp nmb, kh1 m hml nmp nmb nms nmv]; exact hm
  have back : ∀ a o, H2.get? a = some o → a ≠ p → a ≠ b → a ≠ nsb → a ≠ nva → a ≠ m → H7.get? a = some o := by
    intro a o ha hap hab han hav ham
    have e3 : H3.get? a = some o := by rw [o3 a hap hab han hav]; exact ha
    have e4 : H4.get? a = some o := by rw [o4 a hap hab han hav]; exact e3
    have e5 : H5.get? a = some o := by rw [o5 a hap hab]; exact e4
    have e6 : H6.get? a = some o := by rw [k6 a (get?_lt e5) hap hab ham]; exact e5
    rw [k7 a (get?_lt e6) hap hab]; exact e6
  have nSn : S1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj so o (by decide)
  have nSv : S1 ≠ nva := by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at so; cases so
  have nvn : va1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; intro e; have := hsf2.arr; rw [e, o] at this; cases this
  have nvv : va1 ≠ nva := by
    obtain ⟨dd, o, hdd, _⟩ := hsb2.arr; intro e; have hx := hsf2.arr; rw [e, o] at hx; simp at hx
    have hl1 := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu2, hlenS] at hl1; simp at hl1
    rw [← hx, hdd] at hl1; omega
  have hsfin : StrFields H7 S1 va1 0#32 d1 :=
    ⟨⟨sfs, back S1 _ so (ne_obj so h2p (by decide)) (ne_obj so B2.obj (by decide)) nSn nSv (ne_obj so hm2' (by decide)),
      sf0, sf1⟩,
      back va1 _ hsf2.arr (ne_iarr hsf2.arr h2p) (ne_iarr hsf2.arr B2.obj) nvn nvv (ne_iarr hsf2.arr hm2'),
      hsf2.coder01, hsf2.small, hsf2.even⟩
  -- the field's name and value, from what was filed
  have fwd : ∀ a o, HA.get? a = some o → a ≠ p → a ≠ b → H7.get? a = some o := by
    intro a o ha hap hab
    have e6 : H6.get? a = some o := by rw [kA6 a hap]; exact ha
    rw [k7 a (get?_lt e6) hap hab]; exact e6
  have sfw : ∀ {a va' : Nat} {dd : Array I32}, StrFields HA a va' 0#32 dd → StrFields H7 a va' 0#32 dd := by
    intro a va' dd hf'
    obtain ⟨ffs', fo, f0', f1'⟩ := hf'.obj
    exact ⟨⟨ffs', fwd a _ fo (ne_obj fo hApl (by decide)) (ne_obj fo hbA (by decide)), f0', f1'⟩,
      fwd va' _ hf'.arr (ne_iarr hf'.arr hApl) (ne_iarr hf'.arr hbA), hf'.coder01, hf'.small, hf'.even⟩
  refine ⟨H7, _, S1, va1, d1, hh, H5.size + 4, D, ?_, h7p, ?_, hsfin, hu2, ?_, ?_, ?_, ?_, hRep, oh, sfw filed.name,
    sfw filed.value, ⟨fs7, by rw [show pos + n0 + n + 7 = pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + 1 by omega]; exact B7⟩⟩
  · refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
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
    refine iter_10 env af5 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o10' k10' B5 (by omega) r6 ?_
    refine iter_11 env h6p (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o11' k11' B6 (by omega) r7 ?_
    refine iter_fin env h7p ?_ o12' k12' so7 v12
    rw [setIf_other (by decide), setIf_other (by decide)]
    exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  · repeat rw [setIf_other (by decide)]
    exact f2_1
  · repeat rw [setIf_other (by decide)]
    exact f2_2
  · rw [setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  · exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  · rw [setIf_other (by decide), setIf_other (by decide), v12]
    exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)

end Specs.HttpHeadOne
