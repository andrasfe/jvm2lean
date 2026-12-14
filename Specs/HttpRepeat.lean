import Specs.HttpTwo

/-!
# The JDK's HTTP/1.1 parser: a header name given twice

Two field lines with the same name: the second value goes into the first's list (`computeIfAbsent`
finds the name, by `String.equals`), and `HttpHeaders.of` makes one entry with a list of both
values.
-/

set_option maxRecDepth 100000

namespace Specs.HttpRepeat

open Specs.JDKInteger (DigitReady decVal)

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.HttpHeadOne Specs.HttpTwo

/-! ### `String.equals` of two strings with the same bytes -/

theorem eqL_loop (env : Env) {h : Heap} {a1 a2 : Nat} {d : Array I32} (h1 : h.get? a1 = some (.iarr .byte d))
    (h2 : h.get? a2 = some (.iarr .byte d)) (hsz : d.size < 2 ^ 31) :
    ∀ m k, k + m = d.size →
      AReaches (GenHttp.Prog env) (GenHttp.java_lang_StringLatin1.«equals».step (GenHttp.Prog env))
        (.b7 (.addr a1) (.addr a2) (BitVec.ofNat 32 k)) h (.returned (some (.int (1#32 &&& 1#32))) h) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    simp only [Nat.add_zero] at hk; subst hk
    simp only [AReaches, GenHttp.java_lang_StringLatin1.«equals».step, GenHttp.java_lang_StringLatin1.«equals».step_b7,
      Heap.withArrLen, h1, Specs.JDKBuffer.sle_ofNat' _ _ hsz hsz, Nat.le_refl, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_StringLatin1.«equals».step, GenHttp.java_lang_StringLatin1.«equals».step_b22]
    exact ARun.halt
  | succ m ih =>
    intro k hk
    simp only [AReaches, GenHttp.java_lang_StringLatin1.«equals».step, GenHttp.java_lang_StringLatin1.«equals».step_b7,
      Heap.withArrLen, h1, Specs.JDKBuffer.sle_ofNat' d.size k hsz (by omega),
      show decide (d.size ≤ k) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_StringLatin1.«equals».step, GenHttp.java_lang_StringLatin1.«equals».step_b11,
      Heap.withIArr, h1, h2, isByteKind, Bool.cond_true, inBounds_ofNat k d.size (by omega) hsz, decide_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_StringLatin1.«equals».step, GenHttp.java_lang_StringLatin1.«equals».step_b20]
    rw [Specs.JDKBuffer.ofNat_add]
    refine ARun.jump ?_
    exact ih (k + 1) (by omega)

/-- **`StringLatin1.equals(v1, v2)`** of two byte arrays with the same contents: true. -/
theorem equalsL_same (env : Env) {h : Heap} {a1 a2 : Nat} {d : Array I32} (hL : h.started 2318 = true)
    (h1 : h.get? a1 = some (.iarr .byte d)) (h2 : h.get? a2 = some (.iarr .byte d)) (hsz : d.size < 2 ^ 31) :
    Calls (GenHttp.Prog env) 2318 9817 [.ref (.addr a1), .ref (.addr a2)] h (.returned (some (.int (1#32 &&& 1#32))) h) := by
  rw [GenHttp.java_lang_StringLatin1.«equals».calls_iff env _ _ h hL]
  simp only [AReaches, GenHttp.java_lang_StringLatin1.«equals».step, GenHttp.java_lang_StringLatin1.«equals».step_b0,
    Heap.withArrLen, h1, h2, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_StringLatin1.«equals».step, GenHttp.java_lang_StringLatin1.«equals».step_b5]
  refine ARun.jump ?_
  exact eqL_loop env h1 h2 hsz d.size 0 (by omega)

/-- **`s1.equals(s2)`** (virtual, `Object.equals`) of two `LATIN1` strings with the same bytes: true. -/
theorem equals_same (env : Env) {h : Heap} {s1 s2 va1 va2 : Nat} {d : Array I32} (hr : StringReady h)
    (hs1 : StrFields h s1 va1 0#32 d) (hs2 : StrFields h s2 va2 0#32 d) (hne : s1 ≠ s2) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 9332) [.ref (.addr s1), .ref (.addr s2)] h)
      (.returned (some (.int (1#32 &&& 1#32))) h) := by
  obtain ⟨f1, o1, f10, f11⟩ := hs1.obj
  obtain ⟨f2, o2, f20, f21⟩ := hs2.obj
  obtain ⟨svs, hsv, hsv1⟩ := hr.string
  refine runs_virtual_of_select o1 rfl (GenHttp.java_lang_String.«equals».at_prog env) rfl
    ((GenHttp.java_lang_String.«equals».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_String.«equals».step, GenHttp.java_lang_String.«equals».step_b0,
    show decide (Ref.addr s1 = Ref.addr s2) = false by simp [hne], Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«equals».step, GenHttp.java_lang_String.«equals».step_b5, Heap.withAssignable,
    Heap.tyOf?, o2, show (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true from rfl, Bool.cond_true,
    show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«equals».step, GenHttp.java_lang_String.«equals».step_b8, Heap.withAssignable,
    Heap.tyOf?, o2, show (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true from rfl, Bool.cond_true]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hr.started1) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsv, hsv1, RetTy.proj, show decide ((1#32 : I32) = 0#32) = false by decide,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«equals».step, GenHttp.java_lang_String.«equals».step_b13, Heap.withField,
    Heap.withObj, o1, o2, f11, f21, RetTy.proj, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«equals».step, GenHttp.java_lang_String.«equals».step_b18, Heap.withField,
    Heap.withObj, o1, o2, f10, f20, RetTy.proj]
  refine ARun.callRet (equalsL_same env hr.latin1 hs1.arr hs2.arr hs1.small) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«equals».step, GenHttp.java_lang_String.«equals».step_b24]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«equals».step, GenHttp.java_lang_String.«equals».step_b27]
  exact ARun.halt


/-! ### `computeIfAbsent` of a name the map has -/

open GenHttp.java_util_HashMap in
/-- **`map.computeIfAbsent(key, k -> new ArrayList<>())`** through `Map`, on a `HashMap` with a
    table of 16 whose bucket for the key holds, first, a node with another string of the same
    bytes: that node's value (`String.equals` finds it; the function is not called). The key keeps
    its hash code. -/
theorem computeIfAbsent_found (env : Env) {h : Heap} {m a va f tb n k0 va0 VL : Nat} {data : Array I32}
    {fs mfs : Array Value} {d : Array Ref} {sz thr : I32} {nx : Ref}
    (hr : StringReady h) (hA : h.started 5452 = true) (hB : h.started 2180 = true) (hM : h.started 3539 = true)
    (hf : StrFields h a va 0#32 data) (hobj : h.get? a = some (.obj 1 fs))
    (hf2 : fs[2]? = some (.int 0#32)) (hf3 : fs[3]? = some (.int 0#32))
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb))) (hm4 : mfs[4]? = some (.int sz))
    (hm6 : mfs[6]? = some (.int thr)) (hthr : BitVec.slt thr sz = false)
    (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16)
    (hbk : d[((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom data 0 data.size))).toNat]? = some (.addr n))
    (hn : h.get? n = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom data 0 data.size))) (.addr k0) (.addr VL) nx)))
    (hk0 : StrFields h k0 va0 0#32 data) (hne : a ≠ k0) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3636 19112) [.ref (.addr m), .ref (.addr a), .ref (.addr f)] h)
      (.returned (some (.ref (.addr VL))) (h.put a (.obj 1 (hashed fs (hashFrom 0#32 (lineFrom data 0 data.size)))))) := by
  obtain ⟨hk, ehk⟩ : ∃ y, y = hashFrom 0#32 (lineFrom data 0 data.size) := ⟨_, rfl⟩
  rw [← ehk] at hbk hn ⊢
  have has := get?_lt hobj
  have nma : m ≠ a := by intro e; rw [e, hobj] at hm; cases hm
  have nta : tb ≠ a := by intro e; rw [e, hobj] at htb; cases htb
  have nna : n ≠ a := by intro e; rw [e, hobj] at hn; cases hn
  obtain ⟨k0fs, k0o, -, -⟩ := hk0.obj
  have nka : k0 ≠ a := Ne.symm hne
  have nvk : va0 ≠ a := by intro e; have := hk0.arr; rw [e, hobj] at this; cases this
  have nva : va ≠ a := by intro e; have := hf.arr; rw [e, hobj] at this; cases this
  have hi := and15_lt (spread hk)
  -- (1) the key's hash is cached
  obtain ⟨h1, e1⟩ : ∃ x, x = h.put a (.obj 1 (hashed fs hk)) := ⟨_, rfl⟩
  have h1m : h1.get? m = some (.obj 3539 mfs) := by rw [e1, get?_put_ne nma]; exact hm
  have h1t : h1.get? tb = some (.rarr (.cls 3548) d) := by rw [e1, get?_put_ne nta]; exact htb
  have h1n : h1.get? n = some (.obj 3548 (nodeFields (spread hk) (.addr k0) (.addr VL) nx)) := by
    rw [e1, get?_put_ne nna]; exact hn
  have hr1 : StringReady h1 := by
    obtain ⟨⟨q1, q2, q3⟩, q4, ⟨q5, q6, q7⟩, ⟨q8, q9, q10, q11⟩⟩ := hr
    exact ⟨⟨q1, by rw [e1]; exact q2, q3⟩, by rw [e1]; exact q4, ⟨q5, by rw [e1]; exact q6, q7⟩, ⟨q8, q9, by rw [e1]; exact q10, q11⟩⟩
  obtain ⟨afs, ao, af0, af1⟩ := hf.obj
  rw [hobj] at ao; cases ao
  have hs1 : StrFields h1 a va 0#32 data :=
    ⟨⟨_, by rw [e1]; exact get?_put_self has, by rw [hashed_0]; exact af0, by rw [hashed_1]; exact af1⟩,
      by rw [e1, get?_put_ne nva]; exact hf.arr, hf.coder01, hf.small, hf.even⟩
  have hk01 : StrFields h1 k0 va0 0#32 data := hk0.keep (by rw [e1, get?_put_ne nka]) (by rw [e1, get?_put_ne nvk])
  have hani : Runs (GenHttp.Prog env) (.invoke (.virtual 18340) [.ref (.addr m), .ref (.addr n)] h1) (.returned none h1) := by
    refine runs_virtual_of_select h1m rfl («afterNodeAccess».at_prog env) rfl
      ((«afterNodeAccess».correct _ _ _ h1 _).2 ?_)
    simp only [AReaches, «afterNodeAccess».step, «afterNodeAccess».step_b0]
    exact ARun.halt
  refine runs_interface_of_select hm rfl rfl («computeIfAbsent».at_prog env) rfl
    ((«computeIfAbsent».correct _ _ _ _ h _).2 ?_)
  simp only [AReaches, «computeIfAbsent».step, «computeIfAbsent».step_b0,
    show decide (Ref.addr f = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b6]
  refine ARun.callRet (hash_runs env hr hA hB hM hf (by rw [← hobj]) hf2 hf3) rfl ?_
  rw [← ehk, ← e1]
  simp only [Heap.withField, Heap.withObj, h1m, hm4, hm6, RetTy.proj, hthr, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b20, Heap.withField, Heap.withObj, h1m, hm2, RetTy.proj,
    show decide (Ref.addr tb = Ref.null) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b25, Heap.withArrLen, h1t, hd,
    show decide ((BitVec.ofNat 32 16 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  have hfirst : d.getD ((BitVec.ofNat 32 16 - 1#32) &&& spread hk).toNat Ref.null = Ref.addr n := by
    simp only [Array.getD_eq_getD_getElem?]; rw [show (BitVec.ofNat 32 16 : I32) = 16#32 from rfl, hbk]; rfl
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b36, Heap.withRArr, h1t, hd, inBounds_and15, Bool.cond_true,
    hfirst, show decide (Ref.addr n = Ref.null) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b48, Heap.withAssignable, Heap.tyOf?, h1n,
    show (GenHttp.Prog env).subTy (.cls 3548) (.cls 3549) = false by kernel_rfl, Bool.cond_false, decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b60]
  refine ARun.jump ?_
  have nf0 : (nodeFields (spread hk) (.addr k0) (.addr VL) nx)[0]? = some (.int (spread hk)) := rfl
  have nf1 : (nodeFields (spread hk) (.addr k0) (.addr VL) nx)[1]? = some (.ref (.addr k0)) := rfl
  have nf2 : (nodeFields (spread hk) (.addr k0) (.addr VL) nx)[2]? = some (.ref (.addr VL)) := rfl
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b62, Heap.withField, Heap.withObj, h1n, nf0, RetTy.proj,
    decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b66, Heap.withField, Heap.withObj, h1n, nf1, RetTy.proj,
    show decide (Ref.addr k0 = Ref.addr a) = false by simp [nka], Bool.cond_false]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b72, show decide (Ref.addr a = Ref.null) = false by simp,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b74]
  refine ARun.callRet (equals_same env hr1 hs1 hk01 hne) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b78]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b87, show decide (Ref.addr n = Ref.null) = false by simp,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b89, Heap.withField, Heap.withObj, h1n, nf2, RetTy.proj,
    show decide (Ref.addr VL = Ref.null) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«computeIfAbsent».step, «computeIfAbsent».step_b94]
  exact ARun.callRet hani rfl ARun.halt


open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- What `addHeaderFromString` leaves when the map already had the name: the parser's size, the
    name's list `VL` with the new value (at `n + 4`) after the first, the new name string (at `n`). -/
structure FiledSame (h' : Heap) (n p VL A : Nat) (pfs : Array Value) (S : I64) (D : Array I32) (idx L E : Nat) (mcL : I32)
    (arr : Array Ref) : Prop where
  parser : h'.get? p = some (.obj 12176 (pfs.setIfInBounds 5 (.long (grown S idx (E - L)))))
  list : h'.get? VL = some (.obj 3417 (listOf (mcL + 1#32) A 2))
  elems : h'.get? A = some (.rarr (.cls 0) (arr.setIfInBounds 1 (.addr (n + 4))))
  name : StrFields h' n (n + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx)
  value : StrFields h' (n + 4) (n + 5) 0#32
    (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`addHeaderFromString(line)`** on a header line `name: value` whose name the parser's map
    already has (first in its bucket, with a list of one value): the value goes into that list,
    after the first; the map is as it was. -/
theorem addHeaderFromString_same (env : Env) {h : Heap} {p m s sva e0 f loc tb nd k0 va0 VL A : Nat} {MAX : I32} {S : I64}
    {sz thr mcL : I32} {pfs mfs : Array Value} {D : Array I32} {idx L E : Nat} {d arr : Array Ref} {nx : Ref}
    (hR : FieldReady h e0 f loc MAX)
    (hp : h.get? p = some (.obj 12176 pfs)) (hp4 : pfs[4]? = some (.ref (.addr m))) (hp5 : pfs[5]? = some (.long S))
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb))) (hm4 : mfs[4]? = some (.int sz))
    (hm6 : mfs[6]? = some (.int thr)) (hthr : BitVec.slt thr sz = false)
    (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16)
    (hbk : d[((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom D 0 idx))).toNat]? = some (.addr nd))
    (hnd : h.get? nd = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom D 0 idx))) (.addr k0) (.addr VL) nx)))
    (hk0 : StrFields h k0 va0 0#32 (Specs.JDKSubstring.ranged D 0 idx))
    (hVL : h.get? VL = some (.obj 3417 (listOf mcL A 1))) (hAr : h.get? A = some (.rarr (.cls 0) arr))
    (harr : 1 < arr.size) (harr' : arr.size < 2 ^ 31) (hAV : A ≠ VL)
    (hs : StrFields h s sva 0#32 D) (hbv : ByteVals D)
    (hcolon : ubyte D idx = 58) (hidx : 1 ≤ idx) (hidxn : idx + 1 < D.size)
    (hname : ∀ i < idx, ubyte D i ∈ tchars ∧ NoCap (ubyte D i))
    (hcut : Cut (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) (hL : 1 ≤ L)
    (hval : ∀ i, L ≤ i → i < E → vchar (ubyte D (idx + 1 + i)))
    (hok : BitVec.sle MAX 0#32 = true ∨ BitVec.sle (lcmpVal (grown S idx (E - L)) (BitVec.signExtend 64 MAX)) 0#32 = true) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «addHeaderFromString».id) [.ref (.addr p), .ref (.addr s)] h)
      (.returned none h') ∧ FiledSame h' h.size p VL A pfs S D idx L E mcL arr ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ x, x < h.size → x ≠ p → x ≠ VL → x ≠ A → h'.get? x = h.get? x) := by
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
  have hVv : ∀ c ∈ fieldUnits 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E),
      vchar c := by
    intro c hc; obtain ⟨i, hi, rfl⟩ := mem_units hc; rw [hVs] at hi; rw [hVu i hi]
    exact hval (L + i) (by omega) (by omega)
  have hValidV := isValidValue_runs env hRC.sb.str hRC.vchar hfC hVv
  -- (4) the size; the parser keeps it
  have hszB' : hB.size = h.size + 4 := by rw [hszB, hszA]
  have hszC' : hC.size = h.size + 6 := by rw [hszC, hszB']
  obtain ⟨hD, eD⟩ : ∃ x, x = hC.put p (.obj 12176 (pfs.setIfInBounds 5 (.long (grown S idx (E - L))))) := ⟨_, rfl⟩
  have hpD : hD.get? p = some (.obj 12176 (pfs.setIfInBounds 5 (.long (grown S idx (E - L))))) := by
    rw [eD]; exact get?_put_self (by rw [hszC']; omega)
  have hpD4 : (pfs.setIfInBounds 5 (.long (grown S idx (E - L))))[4]? = some (.ref (.addr m)) := by
    rw [setIf_other (by decide)]; exact hp4
  have hmD : hD.get? m = some (.obj 3539 mfs) := by rw [eD, get?_put_ne (Ne.symm npm)]; exact hmC
  have hsD : hD.statics = h.statics := by rw [eD]; exact frC.statics.trans (frB.statics.trans frA.statics)
  have hdD : hD.done = h.done := by rw [eD]; exact frC.done.trans (frB.done.trans frA.done)
  have hszD : hD.size = h.size + 6 := by rw [eD, size_put, hszC']
  have hRD : FieldReady hD e0 f loc MAX := hRC.keep hpC hmC (by rw [eD]; rfl) (by rw [eD]; rfl)
    (fun x _ hxp _ => by rw [eD, get?_put_ne hxp])
  have hfAD : StrFields hD h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hfAC.keep (by rw [eD, get?_put_ne (by omega)]) (by rw [eD, get?_put_ne (by omega)])
  have hfCD : StrFields hD hB.size (hB.size + 1) 0#32
      (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) :=
    hfC.keep (by rw [eD, get?_put_ne (by rw [hszB']; omega)]) (by rw [eD, get?_put_ne (by rw [hszB']; omega)])
  obtain ⟨nfs, hnobj, hn2, hn3⟩ : Specs.JDKSubstring.Unhashed hD h.size := by
    obtain ⟨fs, o, r⟩ := hunAC; exact ⟨fs, by rw [eD, get?_put_ne (by omega)]; exact o, r⟩
  -- (5) the name in lower case is the name; the lambda's object
  have hNoCap : ∀ i < (Specs.JDKSubstring.ranged D 0 idx).size, NoCap (ubyte (Specs.JDKSubstring.ranged D 0 idx) i) := by
    intro i hi; rw [hNs] at hi; rw [hNu i hi]; exact (hname i hi).2
  have hlow := toLowerCase_same (loc := loc) env hRD.sb.str hRD.lower hfAD hNoCap
  obtain ⟨lvs, ffs, hl, hl0, hfo⟩ := hRD.lam
  have hmake := make_cached env hl hl0
  -- (6) the map: the name is there
  have htbs := get?_lt htb
  have ntp : tb ≠ p := by intro e; rw [e, hp] at htb; cases htb
  have hNl0 : lineFrom (Specs.JDKSubstring.ranged D 0 idx) 0 (Specs.JDKSubstring.ranged D 0 idx).size = lineFrom D 0 idx := by
    rw [hNs]; simp only [lineFrom]; apply List.map_congr_left; intro i hi
    simp only [List.mem_range] at hi; simp only [Nat.zero_add]; exact hNu i hi
  have back : ∀ x, x < h.size → x ≠ p → hD.get? x = h.get? x := fun x hx hxp => by
    rw [eD, get?_put_ne hxp, frC.below x (by rw [hszB, hszA]; omega), frB.below x (by rw [hszA]; omega), frA.below x hx]
  have htbD : hD.get? tb = some (.rarr (.cls 3548) d) := by rw [back tb htbs ntp]; exact htb
  have hndl := get?_lt hnd
  have hndD : hD.get? nd = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom D 0 idx))) (.addr k0) (.addr VL) nx)) := by
    rw [back nd hndl (ne_obj hnd hp (by decide))]; exact hnd
  obtain ⟨k0fs, k0o, -, -⟩ := hk0.obj
  have hk0l := get?_lt k0o
  have hk0D : StrFields hD k0 va0 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hk0.keep (back k0 hk0l (ne_obj k0o hp (by decide))) (back va0 (get?_lt hk0.arr) (ne_iarr hk0.arr hp))
  have hcf := computeIfAbsent_found (f := f) env hRD.sb.str hRD.arrays hRD.byte hRD.hashMap hfAD hnobj hn2 hn3
    hmD hm2 hm4 hm6 hthr htbD hd (by rw [hNl0]; exact hbk) (by rw [hNl0]; exact hndD) hk0D (by omega)
  obtain ⟨hE, eE⟩ : ∃ x, x = hD.put h.size (.obj 1 (hashed nfs (hashFrom 0#32 (lineFrom (Specs.JDKSubstring.ranged D 0 idx) 0
      (Specs.JDKSubstring.ranged D 0 idx).size)))) := ⟨_, rfl⟩
  rw [← eE] at hcf
  have kE : ∀ x, x ≠ h.size → hE.get? x = hD.get? x := fun x hx => by rw [eE, get?_put_ne hx]
  -- (7) the value into the name's list
  have hVLl := get?_lt hVL
  have hAl := get?_lt hAr
  have nVLp : VL ≠ p := ne_obj hVL hp (by decide)
  have nAp : A ≠ p := ne_rarr hAr hp
  have hVLE : hE.get? VL = some (.obj 3417 (listOf mcL A 1)) := by rw [kE VL (by omega), back VL hVLl nVLp]; exact hVL
  have hAE : hE.get? A = some (.rarr (.cls 0) arr) := by rw [kE A (by omega), back A hAl nAp]; exact hAr
  obtain ⟨vfs, hvobj, _⟩ := hfCD.obj
  have hvE : hE.get? hB.size = some (.obj 1 vfs) := by rw [kE _ (by rw [hszB']; omega)]; exact hvobj
  have hadd := add_room env hVLE hAE harr harr' hvE hAV
  have hsE : hE.size = h.size + 6 := by rw [eE, size_put, hszD]
  obtain ⟨fl, fa, fsz, fu⟩ := addedRoom_facts hE VL A hB.size 1 mcL arr (by omega) (by omega) hAV (by omega)
  have eAR : addedRoom hE VL A hB.size 1 mcL arr = ((hE.put VL (.obj 3417 (listOf (mcL + 1#32) A 1))).put A
      (.rarr (.cls 0) (arr.setIfInBounds 1 (.addr hB.size)))).put VL
      (.obj 3417 ((listOf (mcL + 1#32) A 1).setIfInBounds 2 (.int (BitVec.ofNat 32 1 + 1#32)))) := rfl
  rw [← eAR] at hadd
  have kF : ∀ x, x ≠ VL → x ≠ A → (addedRoom hE VL A hB.size 1 mcL arr).get? x = hE.get? x := fun x h1 h2 => by
    simp only [addedRoom]; rw [get?_put_ne h1, get?_put_ne h2, get?_put_ne h1]
  have hFiled : FiledSame (addedRoom hE VL A hB.size 1 mcL arr) h.size p VL A pfs S D idx L E mcL arr := by
    refine ⟨?_, fl, by rw [show h.size + 4 = hB.size by rw [hszB']]; exact fa, ?_, ?_⟩
    · rw [kF p (Ne.symm nVLp) (Ne.symm nAp), kE p (by omega)]; exact hpD
    · obtain ⟨fs, hfo, hf0, hf1⟩ := hfAD.obj
      rw [hnobj] at hfo; cases hfo
      refine ⟨⟨hashed nfs (hashFrom 0#32 (lineFrom (Specs.JDKSubstring.ranged D 0 idx) 0
        (Specs.JDKSubstring.ranged D 0 idx).size)), ?_, by rw [hashed_0]; exact hf0, by rw [hashed_1]; exact hf1⟩, ?_,
        hfAD.coder01, hfAD.small, hfAD.even⟩
      · rw [kF h.size (by omega) (by omega), eE]; exact get?_put_self (by rw [hszD]; omega)
      · rw [kF (h.size + 1) (by omega) (by omega), kE (h.size + 1) (by omega)]; exact hfAD.arr
    · rw [show h.size + 4 = hB.size by rw [hszB'], show h.size + 5 = hB.size + 1 by rw [hszB']]
      refine hfCD.keep ?_ ?_
      · rw [kF _ (by rw [hszB']; omega) (by rw [hszB']; omega), kE _ (by rw [hszB']; omega)]
      · rw [kF _ (by rw [hszB']; omega) (by rw [hszB']; omega), kE _ (by rw [hszB']; omega)]
  refine ⟨addedRoom hE VL A hB.size 1 mcL arr,
    runs_special («addHeaderFromString».at_prog env) rfl ((«addHeaderFromString».correct _ _ _ h _).2 ?_), hFiled,
    ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simp only [addedRoom]; show hE.statics = h.statics; rw [eE]; exact hsD
  · simp only [addedRoom]; show hE.done = h.done; rw [eE]; exact hdD
  · simp only [addedRoom]; show hE.mirrors = h.mirrors
    rw [eE, eD]; show hC.mirrors = h.mirrors; rw [frC.mirrors, frB.mirrors, frA.mirrors]
  · rw [fsz, hsE]; omega
  · intro x hx hxp hxv hxa
    rw [kF x hxv hxa, kE x (by omega), back x hx hxp]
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
  simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  have hlenN := length_runs (strProg_http env) hRC.sb.str hfAC
  rw [show (fieldUnits 0#32 (Specs.JDKSubstring.ranged D 0 idx)).length = idx by
    rw [fieldUnits_length (Or.inl rfl)]; simpa using hNs] at hlenN
  have hfC' := hfC; rw [hszB'] at hfC'
  have hlenV := length_runs (strProg_http env) hRC.sb.str hfC'
  rw [show (fieldUnits 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)).length = E - L by
    rw [fieldUnits_length (Or.inl rfl)]; simpa using hVs] at hlenV
  have hwsC : hC.staticsOf? 12176 = some ws := by
    simp only [Heap.staticsOf?, frC.statics, frB.statics, frA.statics]; exact hws
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b64, Heap.withField, Heap.withObj, hpC, hp5, RetTy.proj]
  refine ARun.callRet hlenN rfl ?_
  refine ARun.callRet hlenV rfl ?_
  refine ARun.callRet (newSize_runs env hwsC hw5 hok) rfl ?_
  simp only [hpC]
  rw [← eD]
  simp only [hpD, hpD4]
  obtain ⟨cs, hcs, hcs15⟩ := hRD.locale
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hcs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs, hcs15, RetTy.proj]
  refine ARun.callRet hlow rfl ?_
  refine ARun.callRet hmake rfl ?_
  refine ARun.callRet hcf rfl ?_
  simp only [Heap.withAssignable, Heap.tyOf?, hVLE, show (GenHttp.Prog env).subTy (.cls 3417) (.cls 3622) = true from rfl,
    Bool.cond_true]
  rw [hszB'] at hadd
  exact ARun.callRet hadd rfl ARun.halt

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on a CR, with the line of a field
    whose name the parser's map already has in the builder: the value goes into that name's list
    (`addHeaderFromString_same`), the builder is a new one, the state becomes
    `HEADER_FOUND_CR_LF_CR`; the buffer moves past the CR. -/
theorem resumeOrSecondCR_crSame (env : Env) {h : Heap} {p sbA va b hb m e0 f loc tb nd k0 va0 VL A : Nat} {cs : List Nat}
    {pfs vs' fs mfs : Array Value} {S : I64} {MAX sz thr mcL : I32} {pos lim off : Nat} {data : Array I32} {xcr nx : Ref}
    {idx L E : Nat} {d arr : Array Ref}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hpsz : 7 ≤ pfs.size)
    (hsb : SB h sbA va cs) (hne : cs ≠ [])
    (hR : FieldReady h e0 f loc MAX) (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb)))
    (hm4 : mfs[4]? = some (.int sz)) (hm6 : mfs[6]? = some (.int thr))
    (hthr : BitVec.slt thr sz = false) (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16)
    (hVL : h.get? VL = some (.obj 3417 (listOf mcL A 1))) (hAr : h.get? A = some (.rarr (.cls 0) arr))
    (harr : 1 < arr.size) (harr' : arr.size < 2 ^ 31) (hAV : A ≠ VL)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 13)
    (hx11 : vs'[11]? = some (.ref xcr)) (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hpre : ∀ D, Rep D cs → AddPre D idx L E MAX S ∧ d[((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom D 0 idx))).toNat]? = some (.addr nd) ∧
      h.get? nd = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom D 0 idx))) (.addr k0) (.addr VL) nx)) ∧
      StrFields h k0 va0 0#32 (Specs.JDKSubstring.ranged D 0 idx)) :
    ∃ h' HA D, Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      Rep D cs ∧ FiledSame HA (h.size + 4) p VL A (pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))) S D idx L E mcL arr ∧
      h' = HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
        (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr))) ∧
      (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧ SB h' (h.size + 2) (h.size + 3) [] ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ VL → a ≠ A → h'.get? a = h.get? a) := by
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
  obtain ⟨hA, hbk, hnd, hk0⟩ := hpre D hRep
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
  have hVLl := get?_lt hVL
  have hAl := get?_lt hAr
  have g4 : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 →
      H4.get? a = some (.obj c fs') := fun ha h1 h2 => by
    rw [k4 _ (get?_lt ha) (ne_obj ha hP.obj h1) (ne_obj ha hB.obj h2)]; exact ha
  have hA4 : H4.get? A = some (.rarr (.cls 0) arr) := by rw [k4 A hAl (ne_rarr hAr hP.obj) (ne_rarr hAr hB.obj)]; exact hAr
  obtain ⟨k0fs, k0o, -, -⟩ := hk0.obj
  have hk04 : StrFields H4 k0 va0 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hk0.keep (by rw [k4 k0 (get?_lt k0o) (ne_obj k0o hP.obj (by decide)) (ne_obj k0o hB.obj (by decide))])
      (by rw [k4 va0 (get?_lt hk0.arr) (ne_iarr hk0.arr hP.obj) (ne_iarr hk0.arr hB.obj)])
  obtain ⟨HA, rA, filed, sA, dA, mA, gA, kA⟩ := addHeaderFromString_same env hR4 h4p
    (by rw [setIf_other (by decide)]; exact hp4) (by rw [setIf_other (by decide)]; exact hP.size) h4m hm2 hm4 hm6 hthr
    h4t hd hbk (g4 hnd (by decide) (by decide)) hk04 (g4 hVL (by decide) (by decide)) hA4 harr harr' hAV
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
    have back : ∀ x, x < h.size → x ≠ p → x ≠ VL → x ≠ A →
        (HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
          (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr)))).get? x = h1.get? x := fun x hx hxp hxv hxa => by
      rw [get?_put_ne hxp, kA x (by rw [sH4]; omega) hxp hxv hxa, eH4, get?_put_ne hxp, fr3.below x (by omega),
        fr2.below x (by rw [s1]; exact hx)]
    refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [back b hbl (Ne.symm npb) (ne_obj hB.obj hVL (by decide)) (Ne.symm (ne_rarr hAr hB.obj)), e1]
    · rw [back hb hhbl (Ne.symm nphb) (by intro e; have := hB.fdata; rw [e, hVL] at this; cases this)
        (by intro e; have := hB.fdata; rw [e, hAr] at this; cases this), e1]
  · have hsbm := sbMade_sb H2
    rw [sH2] at hsbm
    refine hsbm.frame ?_ ?_
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
  · simp only [Heap.put]; rw [sA, st4.1]
  · simp only [Heap.put]; rw [dA, st4.2.1]
  · simp only [Heap.put]; rw [mA, st4.2.2]
  · rw [size_put]; have := gA; omega
  · intro a ha hap hab hav haa
    rw [get?_put_ne hap, kA a (by rw [sH4]; omega) hap hav haa, k4 a ha hap hab]


/-! ### Lists of two -/

/-- **`ArrayList.elementAt(es, i)`** in bounds. -/
theorem elementAt_runs (env : Env) {h : Heap} {a : Nat} {arr : Array Ref} (hA : h.started 3417 = true)
    (ha : h.get? a = some (.rarr (.cls 0) arr)) {i : I32} (hin : inBounds i arr.size = true) :
    Calls (GenHttp.Prog env) 3417 17116 [.ref (.addr a), .int i] h (.returned (some (.ref (arr.getD i.toNat .null))) h) := by
  rw [GenHttp.java_util_ArrayList.«elementAt».calls_iff env _ _ h hA]
  simp only [AReaches, GenHttp.java_util_ArrayList.«elementAt».step, GenHttp.java_util_ArrayList.«elementAt».step_b0,
    Heap.withRArr, ha, hin, Bool.cond_true]
  exact ARun.halt

/-- **`list.forEach(action)`** (through `List`) on an `ArrayList` with two elements, for runs of
    the action that leave the list (and, after the first, its array) as they were. -/
theorem forEach_twoL (env : Env) {h h1 h2 : Heap} {L a v0 v1 act : Nat} {mc : I32} {arr : Array Ref}
    (hA : h.started 3417 = true) (hL : h.get? L = some (.obj 3417 (listOf mc a 2)))
    (ha : h.get? a = some (.rarr (.cls 0) arr)) (g0 : arr[0]? = some (.addr v0)) (g1 : arr[1]? = some (.addr v1))
    (hsz : arr.size < 2 ^ 31)
    (r0 : Runs (GenHttp.Prog env) (.invoke (.interface 3942 21492) [.ref (.addr act), .ref (.addr v0)] h) (.returned none h1))
    (r1 : Runs (GenHttp.Prog env) (.invoke (.interface 3942 21492) [.ref (.addr act), .ref (.addr v1)] h1) (.returned none h2))
    (hL1 : h1.get? L = h.get? L) (ha1 : h1.get? a = h.get? a) (hL2 : h2.get? L = h.get? L) (hA1 : h1.started 3417 = true) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3622 9131) [.ref (.addr L), .ref (.addr act)] h) (.returned none h2) := by
  have hn : 1 < arr.size := by
    rcases Nat.lt_or_ge 1 arr.size with x | x
    · exact x
    · rw [Array.getElem?_eq_none x] at g1; cases g1
  have hg0 : arr.getD 0 .null = .addr v0 := by
    simp [Array.getD, show 0 < arr.size by omega]; simpa [show 0 < arr.size by omega] using g0
  have hg1 : arr.getD 1 .null = .addr v1 := by simp [Array.getD, hn]; simpa [hn] using g1
  refine runs_interface_of_select hL rfl rfl (GenHttp.java_util_ArrayList.«forEach».at_prog env) rfl ((GenHttp.java_util_ArrayList.«forEach».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b0]
  refine ARun.callRet (requireNonNull_runs env h act) rfl ?_
  simp only [Heap.withField, Heap.withObj, hL, listOf_0, listOf_1, listOf_2, RetTy.proj]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b14, Heap.withField, Heap.withObj, hL, listOf_0, RetTy.proj, decide_true,
    Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b18, show BitVec.sle (BitVec.ofNat 32 2 : I32) 0#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b21]
  refine ARun.callRet (elementAt0_runs env hA ha (by omega) hsz) rfl ?_
  rw [hg0]
  refine ARun.callRet r0 rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b14, Heap.withField, Heap.withObj, hL1, hL, listOf_0, RetTy.proj, decide_true,
    Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b18, show BitVec.sle (BitVec.ofNat 32 2 : I32) (0#32 + 1#32) = false by decide,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b21]
  have he1 := elementAt_runs env hA1 (by rw [ha1]; exact ha) (i := 0#32 + 1#32)
    (by rw [show (0#32 + 1#32 : I32) = BitVec.ofNat 32 1 by decide]; exact inBounds_ofNat 1 arr.size hn hsz)
  rw [show (0#32 + 1#32 : I32).toNat = 1 by decide, hg1] at he1
  refine ARun.callRet he1 rfl ?_
  refine ARun.callRet r1 rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b14, Heap.withField, Heap.withObj, hL2, hL, listOf_0, RetTy.proj, decide_true,
    Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b18, show BitVec.sle (BitVec.ofNat 32 2 : I32) (0#32 + 1#32 + 1#32) = true by decide,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b28, Heap.withField, Heap.withObj, hL2, hL, listOf_0, RetTy.proj, decide_true,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b36]
  exact ARun.halt

/-- **`isEmpty()`** of an `ArrayList` of size 2: false. -/
theorem listIsEmpty_two (env : Env) {h : Heap} {L a : Nat} {mc : I32} (hL : h.get? L = some (.obj 3417 (listOf mc a 2))) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 17133) [.ref (.addr L)] h) (.returned (some (.int (0#32 &&& 1#32))) h) := by
  refine runs_virtual_of_select hL rfl (GenHttp.java_util_ArrayList.«isEmpty».at_prog env) rfl ((GenHttp.java_util_ArrayList.«isEmpty».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b0, Heap.withField, Heap.withObj, hL, listOf_2, RetTy.proj,
    show decide ((BitVec.ofNat 32 2 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b5]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b6]
  exact ARun.halt

/-- **`isEmpty()`** (through `Collection`) of an `ArrayList` of size 2: false. -/
theorem listIsEmptyI_two (env : Env) {h : Heap} {L a : Nat} {mc : I32} (hL : h.get? L = some (.obj 3417 (listOf mc a 2))) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3439 17398) [.ref (.addr L)] h) (.returned (some (.int (0#32 &&& 1#32))) h) := by
  refine runs_interface_of_select hL rfl rfl (GenHttp.java_util_ArrayList.«isEmpty».at_prog env) rfl ((GenHttp.java_util_ArrayList.«isEmpty».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b0, Heap.withField, Heap.withObj, hL, listOf_2, RetTy.proj,
    show decide ((BitVec.ofNat 32 2 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b5]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b6]
  exact ARun.halt

/-- **`System.arraycopy(src, 0, dst, 0, 2)`** between two `Object[]`. -/
theorem arraycopy2_runs (env : Env) {h : Heap} (hsys : h.started 2322 = true) {s d : Nat} {a1 a2 : Array Ref}
    (hs : h.get? s = some (.rarr (.cls 0) a1)) (hd : h.get? d = some (.rarr (.cls 0) a2)) (h1 : 2 ≤ a1.size) (h2 : 2 ≤ a2.size)
    (hsmall : a1.size < 2 ^ 31) (hsmall2 : a2.size < 2 ^ 31) :
    Runs (GenHttp.Prog env) (.invoke (.static 2322 9952) [.ref (.addr s), .int 0#32, .ref (.addr d), .int 0#32, .int 2#32] h)
      (.returned none (h.put d (.rarr (.cls 0) (copyWithin a1 0 a2 0 2)))) := by
  obtain ⟨k, hk⟩ := init_of (Q := GenHttp.Prog env) ⟨_, rfl⟩ hsys
  refine ⟨k + 1 + 1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve]
  rw [run_mono_le _ hk (by omega)]
  simp only [thenOk]
  rw [show (GenHttp.Prog env).methods 9952 = some GenHttp.java_lang_System.«arraycopy».method by kernel_rfl]
  simp only [GenHttp.java_lang_System.«arraycopy».method, Bool.cond_true]
  rw [show (GenHttp.Prog env).native = nativeCall env GenHttp.refl from rfl, nativeCall_arraycopy]
  have hr : copyInRange 0#32 0#32 2#32 a1.size a2.size = true := by
    simp only [copyInRange]
    simp [show (2#32 : I32).toNat = 2 from rfl, show (0#32 : I32).toNat = 0 from rfl]; omega
  have hsub : (GenHttp.Prog env).classes.subTy (.cls 0) (.cls 0) = true := by kernel_rfl
  simp [hs, hd, hr, hsub, NativeResult.keepDone]
  rfl

theorem copy_two {arr : Array Ref} {v0 v1 : Nat} (g0 : arr[0]? = some (.addr v0)) (g1 : arr[1]? = some (.addr v1)) :
    copyWithin arr 0 (Array.replicate 2 Ref.null) 0 2 = #[.addr v0, .addr v1] := by
  simp [copyWithin, List.range_succ, g0, g1]; rfl

/-- The new `Object[2]` that `Arrays.copyOf(original, 2)` makes. -/
def copied2 (h : Heap) (v0 v1 : Nat) : Heap :=
  (h.alloc (.rarr (.cls 0) (Array.replicate 2 Ref.null))).put h.size (.rarr (.cls 0) #[.addr v0, .addr v1])

/-- **`Arrays.copyOf(original, 2, Object[].class)`**. -/
theorem copyOf3_two (env : Env) {h : Heap} {o mo v0 v1 : Nat} {arr : Array Ref} (hAr : h.started 3424 = true)
    (hM : h.started 2251 = true) (hS : h.started 2322 = true)
    (ho : h.get? o = some (.rarr (.cls 0) arr)) (g0 : arr[0]? = some (.addr v0)) (g1 : arr[1]? = some (.addr v1))
    (h3 : 3 ≤ arr.size) (hsz : arr.size < 2 ^ 31)
    (hm : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    Calls (GenHttp.Prog env) 3424 17201 [.ref (.addr o), .int 2#32, .ref (.addr mo)] h
      (.returned (some (.ref (.addr h.size))) (copied2 h v0 v1)) := by
  rw [GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».calls_iff env _ _ _ h hAr]
  simp only [AReaches, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step_b0, Heap.mirror, hm, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step_b3, show BitVec.slt (2#32 : I32) 0#32 = false by decide, Bool.cond_false,
    show (2#32 : I32).toNat = 2 from rfl]
  refine ARun.jump ?_
  have hol : o < h.size := get?_lt ho
  have hoA : (h.alloc (.rarr (.cls 0) (Array.replicate 2 Ref.null))).get? o = some (.rarr (.cls 0) arr) := by
    rw [get?_alloc_lt hol]; exact ho
  simp only [GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step_b11, Heap.withArrLen, hoA]
  have hlt : BitVec.slt (2#32 : I32) (BitVec.ofNat 32 arr.size) = true := by
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq]
    rw [toInt_ofNat_small (n := arr.size) hsz]; simp; omega
  refine ARun.callRet (min_le_runs env (by rw [started_alloc'']; exact hM) hlt) rfl ?_
  have hcp := arraycopy2_runs env (h := h.alloc (.rarr (.cls 0) (Array.replicate 2 Ref.null))) (by rw [started_alloc'']; exact hS)
    hoA (get?_alloc_self _ _) (by omega) (by simp) hsz (by simp)
  rw [copy_two g0 g1] at hcp
  exact ARun.callRet hcp rfl ARun.halt

/-- **`Arrays.copyOf(original, 2)`**, when `Object[]`'s class object exists. -/
theorem copyOf2_two (env : Env) {h : Heap} {o mo v0 v1 : Nat} {arr : Array Ref} (hAr : h.started 3424 = true)
    (hM : h.started 2251 = true) (hS : h.started 2322 = true)
    (ho : h.get? o = some (.rarr (.cls 0) arr)) (g0 : arr[0]? = some (.addr v0)) (g1 : arr[1]? = some (.addr v1))
    (h3 : 3 ≤ arr.size) (hsz : arr.size < 2 ^ 31)
    (hm : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    Calls (GenHttp.Prog env) 3424 17200 [.ref (.addr o), .int 2#32] h
      (.returned (some (.ref (.addr h.size))) (copied2 h v0 v1)) := by
  rw [GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectI_ALjava_lang_Object».calls_iff env _ _ h hAr]
  simp only [AReaches, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectI_ALjava_lang_Object».step, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectI_ALjava_lang_Object».step_b0]
  refine ARun.callRet (getClass_arr env ho hm) rfl ?_
  exact ARun.callRet (copyOf3_two env hAr hM hS ho g0 g1 h3 hsz hm) rfl ARun.halt

/-- **`list.toArray()`** (through `Collection`) on an `ArrayList` with two elements. -/
theorem toArray_two (env : Env) {h : Heap} {L a mo v0 v1 : Nat} {mc : I32} {arr : Array Ref} (hAr : h.started 3424 = true)
    (hM : h.started 2251 = true) (hS : h.started 2322 = true) (hL : h.get? L = some (.obj 3417 (listOf mc a 2)))
    (ha : h.get? a = some (.rarr (.cls 0) arr)) (g0 : arr[0]? = some (.addr v0)) (g1 : arr[1]? = some (.addr v1))
    (h3 : 3 ≤ arr.size) (hsz : arr.size < 2 ^ 31)
    (hm : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3439 17405) [.ref (.addr L)] h)
      (.returned (some (.ref (.addr h.size))) (copied2 h v0 v1)) := by
  refine runs_interface_of_select hL rfl rfl (GenHttp.java_util_ArrayList.«toArray__ALjava_lang_Object».at_prog env) rfl ((GenHttp.java_util_ArrayList.«toArray__ALjava_lang_Object».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«toArray__ALjava_lang_Object».step, GenHttp.java_util_ArrayList.«toArray__ALjava_lang_Object».step_b0, Heap.withField, Heap.withObj, hL, listOf_1, listOf_2, RetTy.proj]
  exact ARun.callRet (copyOf2_two env hAr hM hS ha g0 g1 h3 hsz hm) rfl ARun.halt

/-- **`new List12(e0, e1)`**'s constructor. -/
theorem list12Init2_runs (env : Env) {h : Heap} {b e0 e1 : Nat} {fs : Array Value} (hb : h.get? b = some (.obj 3588 fs)) :
    Runs (GenHttp.Prog env) (.invoke (.special 18652) [.ref (.addr b), .ref (.addr e0), .ref (.addr e1)] h)
      (.returned none ((h.put b (.obj 3588 (fs.setIfInBounds 0 (.ref (.addr e0))))).put b
        (.obj 3588 ((fs.setIfInBounds 0 (.ref (.addr e0))).setIfInBounds 1 (.ref (.addr e1)))))) := by
  have hbl := get?_lt hb
  refine runs_special (GenHttp.java_util_ImmutableCollections_S_List12.«new_Ljava_lang_ObjectLjava_lang_Object_V».at_prog env) rfl ((GenHttp.java_util_ImmutableCollections_S_List12.«new_Ljava_lang_ObjectLjava_lang_Object_V».correct _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ImmutableCollections_S_List12.«new_Ljava_lang_ObjectLjava_lang_Object_V».step, GenHttp.java_util_ImmutableCollections_S_List12.«new_Ljava_lang_ObjectLjava_lang_Object_V».step_b0]
  refine ARun.callRet (ailInit_runs env h b) rfl ?_
  refine ARun.callRet (requireNonNull_runs env h e0) rfl ?_
  simp only [Heap.withObj, hb]
  refine ARun.callRet (requireNonNull_runs env _ e1) rfl ?_
  simp only [Heap.withObj, get?_put_self hbl]
  exact ARun.halt

/-- The heap after `List.of(elements)` on an `Object[2]`: a `List12` of both at the end. -/
def listed2 (h : Heap) (v0 v1 : Nat) : Heap :=
  ((h.alloc (.obj 3588 #[.ref .null, .ref .null])).put h.size (.obj 3588 (#[.ref .null, .ref .null].setIfInBounds 0
    (.ref (.addr v0))))).put h.size (.obj 3588 ((#[.ref .null, .ref .null].setIfInBounds 0 (.ref (.addr v0))).setIfInBounds 1
    (.ref (.addr v1))))

/-- **`List.of(elements)`** for an `Object[]` of two elements: a `List12` of them. -/
theorem listOf2_runs (env : Env) {h : Heap} {c v0 v1 : Nat} (hT : h.started 3588 = true)
    (hc : h.get? c = some (.rarr (.cls 0) #[.addr v0, .addr v1])) :
    Calls (GenHttp.Prog env) 3622 18994 [.ref (.addr c)] h (.returned (some (.ref (.addr h.size))) (listed2 h v0 v1)) := by
  have hfl : (GenHttp.Prog env).fieldsOf 3588 = #[.ref .null, .ref .null] := by kernel_rfl
  have hcl := get?_lt hc
  rw [GenHttp.java_util_List.«of_ALjava_lang_Object_Ljava_util_List».calls_iff env _ h]
  simp only [AReaches, GenHttp.java_util_List.«of_ALjava_lang_Object_Ljava_util_List».step, GenHttp.java_util_List.«of_ALjava_lang_Object_Ljava_util_List».step_b0, Heap.withArrLen, hc, List.size_toArray, List.length_cons,
    List.length_nil, show decide ((BitVec.ofNat 32 (0 + 1 + 1) : I32) = 0#32) = false by decide, Bool.cond_false,
    show decide ((BitVec.ofNat 32 (0 + 1 + 1) : I32) = 1#32) = false by decide,
    show decide ((BitVec.ofNat 32 (0 + 1 + 1) : I32) = 2#32) = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_List.«of_ALjava_lang_Object_Ljava_util_List».step, GenHttp.java_util_List.«of_ALjava_lang_Object_Ljava_util_List».step_b14, hfl]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hT) ?_
  simp only [Heap.withRArr, get?_alloc_lt hcl, hc, show inBounds 0#32 (#[Ref.addr v0, Ref.addr v1] : Array Ref).size = true from rfl,
    show inBounds 1#32 (#[Ref.addr v0, Ref.addr v1] : Array Ref).size = true from rfl,
    Bool.cond_true, show (0#32 : I32).toNat = 0 from rfl, show (1#32 : I32).toNat = 1 from rfl]
  have := list12Init2_runs env (h := h.alloc (.obj 3588 #[.ref .null, .ref .null])) (b := h.size) (e0 := v0) (e1 := v1)
    (get?_alloc_self _ _)
  exact ARun.callRet this rfl ARun.halt

theorem copied2_facts (h : Heap) (v0 v1 : Nat) :
    (copied2 h v0 v1).get? h.size = some (.rarr (.cls 0) #[.addr v0, .addr v1]) ∧ (copied2 h v0 v1).size = h.size + 1 ∧
    (∀ a, a < h.size → (copied2 h v0 v1).get? a = h.get? a) ∧ (copied2 h v0 v1).statics = h.statics ∧
    (copied2 h v0 v1).done = h.done ∧ (copied2 h v0 v1).strings = h.strings ∧ (copied2 h v0 v1).mirrors = h.mirrors := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp only [copied2]; rw [get?_put_self (by rw [size_alloc]; omega)]
  · simp only [copied2, size_put, size_alloc]
  · intro a ha; simp only [copied2]; rw [get?_put_ne (by omega), get?_alloc_lt ha]

/-- **`ImmutableCollections.listCopy(list)`** of an `ArrayList` with two elements: a new `List12`. -/
theorem listCopy_two (env : Env) {h : Heap} {L a mo v0 v1 : Nat} {mc : I32} {arr : Array Ref}
    (hIC : h.started 3582 = true) (h12 : h.started 3588 = true) (hAr : h.started 3424 = true)
    (hM : h.started 2251 = true) (hS : h.started 2322 = true)
    (hL : h.get? L = some (.obj 3417 (listOf mc a 2)))
    (ha : h.get? a = some (.rarr (.cls 0) arr)) (g0 : arr[0]? = some (.addr v0)) (g1 : arr[1]? = some (.addr v1))
    (h3 : 3 ≤ arr.size) (hsz : arr.size < 2 ^ 31)
    (hm : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    Calls (GenHttp.Prog env) 3582 18746 [.ref (.addr L)] h
      (.returned (some (.ref (.addr (h.size + 1)))) (listed2 (copied2 h v0 v1) v0 v1)) := by
  obtain ⟨c0, c1, -, c3, c4, -, -⟩ := copied2_facts h v0 v1
  rw [GenHttp.java_util_ImmutableCollections.«listCopy».calls_iff env _ h hIC]
  simp only [AReaches, GenHttp.java_util_ImmutableCollections.«listCopy».step, GenHttp.java_util_ImmutableCollections.«listCopy».step_b0, Heap.withAssignable, Heap.tyOf?, hL,
    show (GenHttp.Prog env).subTy (.cls 3417) (.cls 3588) = false by kernel_rfl, Bool.cond_false, decide_true,
    Bool.not_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ImmutableCollections.«listCopy».step, GenHttp.java_util_ImmutableCollections.«listCopy».step_b3, Heap.withAssignable, Heap.tyOf?, hL,
    show (GenHttp.Prog env).subTy (.cls 3417) (.cls 3590) = false by kernel_rfl, Bool.cond_false, decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ImmutableCollections.«listCopy».step, GenHttp.java_util_ImmutableCollections.«listCopy».step_b15]
  refine ARun.callRet (listIsEmptyI_two env hL) rfl ?_
  simp only [show decide ((0#32 &&& 1#32 : I32) = 0#32) = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ImmutableCollections.«listCopy».step, GenHttp.java_util_ImmutableCollections.«listCopy».step_b20]
  refine ARun.callRet (toArray_two env hAr hM hS hL ha g0 g1 h3 hsz hm) rfl ?_
  have := listOf2_runs env (h := copied2 h v0 v1) (c := h.size) (v0 := v0) (v1 := v1)
    (by simp only [Heap.started, Heap.staticsOf?, c3, c4] at h12 ⊢; exact h12) c0
  rw [c1] at this
  exact ARun.callRet this rfl ARun.halt

/-- **`List.copyOf(list)`** of an `ArrayList` with two elements. -/
theorem copyOf_two (env : Env) {h : Heap} {L a mo v0 v1 : Nat} {mc : I32} {arr : Array Ref}
    (hIC : h.started 3582 = true) (h12 : h.started 3588 = true) (hAr : h.started 3424 = true)
    (hM : h.started 2251 = true) (hS : h.started 2322 = true)
    (hL : h.get? L = some (.obj 3417 (listOf mc a 2)))
    (ha : h.get? a = some (.rarr (.cls 0) arr)) (g0 : arr[0]? = some (.addr v0)) (g1 : arr[1]? = some (.addr v1))
    (h3 : 3 ≤ arr.size) (hsz : arr.size < 2 ^ 31)
    (hm : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    Calls (GenHttp.Prog env) 3622 18975 [.ref (.addr L)] h
      (.returned (some (.ref (.addr (h.size + 1)))) (listed2 (copied2 h v0 v1) v0 v1)) := by
  rw [GenHttp.java_util_List.«copyOf».calls_iff env _ h]
  simp only [AReaches, GenHttp.java_util_List.«copyOf».step, GenHttp.java_util_List.«copyOf».step_b0]
  exact ARun.callRet (listCopy_two env hIC h12 hAr hM hS hL ha g0 g1 h3 hsz hm) rfl ARun.halt

/-- **`list.clear()`** of an `ArrayList` with two elements. -/
theorem clear_two (env : Env) {h : Heap} {L a : Nat} {mc : I32} {arr : Array Ref}
    (hL : h.get? L = some (.obj 3417 (listOf mc a 2))) (ha : h.get? a = some (.rarr (.cls 0) arr)) (hn : 1 < arr.size)
    (hsz : arr.size < 2 ^ 31) (haL : a ≠ L) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 17113) [.ref (.addr L)] h)
      (.returned none ((h.put L (.obj 3417 (((listOf mc a 2).setIfInBounds 0 (.int (mc + 1#32))).setIfInBounds 2 (.int 0#32)))).put a
        (.rarr (.cls 0) ((arr.setIfInBounds 0 .null).setIfInBounds 1 .null)))) := by
  have hLl := get?_lt hL
  have hal := get?_lt ha
  refine runs_virtual_of_select hL rfl (GenHttp.java_util_ArrayList.«clear».at_prog env) rfl ((GenHttp.java_util_ArrayList.«clear».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b0, Heap.withField, Heap.withObj, hL, listOf_0, RetTy.proj,
    get?_put_self hLl, setIf_other (show 0 ≠ 1 by decide), setIf_other (show 0 ≠ 2 by decide), listOf_1, listOf_2, put_put]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b17, show BitVec.sle (BitVec.ofNat 32 2 : I32) 0#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b20, Heap.withRArr, get?_put_ne haL, ha, show inBounds 0#32 arr.size = true from
    inBounds_ofNat 0 arr.size (by omega) hsz, Bool.cond_true, Heap.withAssignable, show (0#32 : I32).toNat = 0 from rfl]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b17, show BitVec.sle (BitVec.ofNat 32 2 : I32) (0#32 + 1#32) = false by decide,
    Bool.cond_false]
  refine ARun.jump ?_
  have hin1 : inBounds (0#32 + 1#32) (arr.setIfInBounds 0 Ref.null).size = true := by
    rw [show (0#32 + 1#32 : I32) = BitVec.ofNat 32 1 by decide]; exact inBounds_ofNat 1 _ (by simp; omega) (by simp; omega)
  have hget : ((h.put L (.obj 3417 (((listOf mc a 2).setIfInBounds 0 (.int (mc + 1#32))).setIfInBounds 2 (.int 0#32)))).put a
      (.rarr (.cls 0) (arr.setIfInBounds 0 .null))).get? a = some (.rarr (.cls 0) (arr.setIfInBounds 0 .null)) :=
    get?_put_self (by rw [size_put]; exact hal)
  simp only [GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b20, Heap.withRArr, hget,
    hin1, Bool.cond_true, Heap.withAssignable, show (0#32 + 1#32 : I32).toNat = 1 by decide]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b17, show BitVec.sle (BitVec.ofNat 32 2 : I32) (0#32 + 1#32 + 1#32) = true by decide,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b26, put_put]
  exact ARun.halt


/-! ### `headersOf`'s outer lambda on a name with two values -/

set_option maxHeartbeats 1000000 in
/-- **`lambda$headersOf$0(...)`** for a name `k` with a list of two values `vs0`, `vs1` (none
    changed by `trim`), `ACCEPT_ALL`, an empty `tempList` and an empty `other`: `other` gets the
    name with a `List12` of both values; `tempList` is cleared. -/
theorem lambda0_two (env : Env) {h : Heap} {f T O k ka VL va vs0 vva0 vs1 vva1 e0 cmp mo : Nat} {NA : Ref}
    {kd vd0 vd1 : Array I32} {varr : Array Ref} {ffs tfs cfs : Array Value} {tmc vmc tm : I32}
    (hH : h.started 11884 = true) (hU : h.started 12763 = true) (hM : h.started 2251 = true)
    (hI2 : h.started 11886 = true) (hA : h.started 3417 = true) (hIC : h.started 3582 = true)
    (h12 : h.started 3588 = true) (hAr : h.started 3424 = true) (hS : h.started 2322 = true) (hE : h.started 3745 = true)
    (hr : StringReady h) (hf : h.get? f = some (.obj 12764 ffs))
    (hk : StrFields h k ka 0#32 kd) (hk0 : 0 < kd.size) (hk1 : 32 < ubyte kd 0) (hk2 : 32 < ubyte kd (kd.size - 1))
    (hVL : h.get? VL = some (.obj 3417 (listOf vmc va 2))) (hva : h.get? va = some (.rarr (.cls 0) varr))
    (hv0 : varr[0]? = some (.addr vs0)) (hv1 : varr[1]? = some (.addr vs1)) (hvs : varr.size < 2 ^ 31)
    (hw0 : StrFields h vs0 vva0 0#32 vd0) (hd00 : 0 < vd0.size) (hd01 : 32 < ubyte vd0 0)
    (hd02 : 32 < ubyte vd0 (vd0.size - 1))
    (hw1 : StrFields h vs1 vva1 0#32 vd1) (hd10 : 0 < vd1.size) (hd11 : 32 < ubyte vd1 0)
    (hd12 : 32 < ubyte vd1 (vd1.size - 1))
    (hT : h.get? T = some (.obj 3417 (emptyList tmc e0))) (hL : ListReady h e0) (hTV : T ≠ VL)
    (hO : h.get? O = some (.obj 3742 tfs)) (hO2 : tfs[2]? = some (.ref (.addr cmp))) (hO3 : tfs[3]? = some (.ref .null))
    (hO5 : tfs[5]? = some (.int tm)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    ∃ h', Calls (GenHttp.Prog env) 11884 66851 [.ref (.addr f), .ref (.addr T), .ref (.addr O), .ref NA, .ref (.addr k),
        .ref (.addr VL)] h (.returned none h') ∧
      Upd h h' [T, O] ∧ h'.size = h.size + 5 ∧
      h'.get? O = some (.obj 3742 (treeOne tfs (h.size + 4) tm)) ∧
      h'.get? (h.size + 4) = some (.obj 3745 (entryOf k (h.size + 3))) ∧
      h'.get? (h.size + 3) = some (.obj 3588 #[.ref (.addr vs0), .ref (.addr vs1)]) := by
  obtain ⟨kfs, hko, -, -⟩ := hk.obj
  obtain ⟨w0fs, hw0o, -, -⟩ := hw0.obj
  obtain ⟨w1fs, hw1o, -, -⟩ := hw1.obj
  have hTl := get?_lt hT
  have hkl := get?_lt hko
  have hkal := get?_lt hk.arr
  have hOl := get?_lt hO
  have hVLl := get?_lt hVL
  have hval := get?_lt hva
  have nVL1 : VL ≠ h.size + 1 := by omega
  have hVLlt : VL < h.size + 2 := by omega
  have nTO : T ≠ O := ne_obj hT hO (by decide)
  have nkT : k ≠ T := ne_obj hko hT (by decide)
  have nkaT : ka ≠ T := ne_iarr hk.arr hT
  have nw0T : vs0 ≠ T := ne_obj hw0o hT (by decide)
  have nw1T : vs1 ≠ T := ne_obj hw1o hT (by decide)
  have nv0T : vva0 ≠ T := ne_iarr hw0.arr hT
  have nv1T : vva1 ≠ T := ne_iarr hw1.arr hT
  have nfT : f ≠ T := ne_obj hf hT (by decide)
  have nvaT : va ≠ T := ne_rarr hva hT
  have ncT : cmp ≠ T := ne_obj hc hT (by decide)
  have ne0T : e0 ≠ T := by obtain ⟨_, _, _, he⟩ := hL; exact ne_rarr he hT
  -- (1) the inner lambda's object, at h.size
  obtain ⟨H1, rm, u1, s1, g1⟩ := indy2Make_runs env hI2 (.addr f) (.addr k) (.addr T)
  have k1 : ∀ a, a < h.size → H1.get? a = h.get? a := fun a ha => u1.objs a ha (by simp)
  -- (2) the first value goes into tempList
  have hr1 := hr.upd u1
  have hL1 : ListReady H1 e0 := by
    obtain ⟨ws, a1, a2, a3⟩ := hL; exact ⟨ws, by rw [u1.staticsOf]; exact a1, a2, by rw [k1 e0 (get?_lt a3)]; exact a3⟩
  have hl1 := lambda1_runs env (h := H1) (f := f) (n := k) (t := T) (v := vs0) (by rw [u1.started]; exact hH)
    (by rw [u1.started]; exact hU) (by rw [u1.started]; exact hM) hr1 (by rw [k1 f (get?_lt hf)]; exact hf)
    (by rw [k1 k (get?_lt hko)]; exact hko) (hw0.upd u1 (by simp) (by simp)) hd00 hd01 hd02 hL1
    (by rw [k1 T hTl]; exact hT)
  obtain ⟨X1, eX1⟩ : ∃ y, y = H1.put T (.obj 3417 (emptyList (tmc + 1#32) e0)) := ⟨_, rfl⟩
  rw [← eX1] at hl1
  have sX1 : X1.size = h.size + 1 := by rw [eX1, size_put, s1]
  obtain ⟨a2b, a2a, s2, u2⟩ := addedHeap_facts X1 T vs0 e0 (tmc + 1#32) (by omega)
  rw [sX1] at a2b a2a
  obtain ⟨H2, eH2⟩ : ∃ y, y = addedHeap X1 T vs0 e0 (tmc + 1#32) := ⟨_, rfl⟩
  rw [← eH2] at hl1 a2b a2a s2 u2
  have hacc0 := indy2Accept_runs env (act := h.size) (v := vs0) (f := .addr f) (n := .addr k) (t := .addr T)
    g1 (by rw [k1 vs0 (get?_lt hw0o)]; exact hw0o) hl1 ⟨_, rfl⟩
  have uX1 : Upd H1 X1 [T] := by rw [eX1]; exact Upd.put _ _ _
  have u02 : Upd h H2 ([] ++ [T] ++ [T]) := (u1.trans uX1).trans u2
  have u12 : Upd H1 H2 ([T] ++ [T]) := uX1.trans u2
  have k2 : ∀ a, a < h.size → a ≠ T → H2.get? a = h.get? a := fun a ha hne => u02.objs a ha (by simpa using hne)
  have sH2 : H2.size = h.size + 2 := by rw [s2, sX1]
  -- (3) the second value goes in after it
  have hl2 := lambda1_more env (h := H2) (f := f) (nn := k) (t := T) (v := vs1) (a := h.size + 1) (n := 1)
    (by rw [u02.started]; exact hH) (by rw [u02.started]; exact hU) (hr.upd u02)
    (by rw [k2 f (get?_lt hf) nfT]; exact hf) (by rw [k2 k (get?_lt hko) nkT]; exact hko)
    (hw1.upd u02 (by simpa using nw1T) (by simpa using nv1T)) hd10 hd11 hd12 a2b a2a (by simp) (by simp) (by omega)
  obtain ⟨a3b, a3a, s3, u3⟩ := addedRoom_facts H2 T (h.size + 1) vs1 1 (tmc + 1#32)
    ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr vs0)) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨H3, eH3⟩ : ∃ y, y = addedRoom H2 T (h.size + 1) vs1 1 (tmc + 1#32)
      ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr vs0)) := ⟨_, rfl⟩
  rw [← eH3] at hl2 a3b a3a s3 u3
  have hg2 : H2.get? h.size = some (.obj 11886 #[.ref (.addr f), .ref (.addr k), .ref (.addr T)]) := by
    rw [u12.objs _ (by rw [s1]; omega) (by simp; omega)]; exact g1
  have hacc1 := indy2Accept_runs env (act := h.size) (v := vs1) (f := .addr f) (n := .addr k) (t := .addr T)
    hg2 (by rw [k2 vs1 (get?_lt hw1o) nw1T]; exact hw1o) hl2 ⟨_, rfl⟩
  have q1 : H2.get? VL = H1.get? VL := u12.objs VL (by rw [s1]; omega) (by simp; omega)
  have q2 : H2.get? va = H1.get? va := u12.objs va (by rw [s1]; omega) (by simp; omega)
  have hVL2 : VL < H2.size := by rw [sH2]; exact hVLlt
  have hVL3 : VL ∉ [T, h.size + 1] := by
    intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e
    · exact hTV e.symm
    · exact nVL1 e
  have q3 : H3.get? VL = H2.get? VL := u3.objs VL hVL2 hVL3
  have q4 : H2.started 3417 = true := by rw [u12.started, u1.started]; exact hA
  have hfe := forEach_twoL env (h := H1) (h1 := H2) (h2 := H3) (L := VL) (a := va) (act := h.size)
    (by rw [u1.started]; exact hA) (by rw [k1 VL hVLl]; exact hVL) (by rw [k1 va hval]; exact hva) hv0 hv1 hvs hacc0 hacc1
    q1 q2 (q3.trans q1) q4
  have u03 : Upd h H3 ([] ++ [T] ++ [T] ++ [T, h.size + 1]) := u02.trans u3
  have k3 : ∀ a, a < h.size → a ≠ T → H3.get? a = h.get? a := fun a ha hne => u03.objs a ha (by simp; omega)
  have sH3 : H3.size = h.size + 2 := by rw [s3, sH2]
  -- (4) List.copyOf(tempList)
  have g30 : ((((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr vs0))).setIfInBounds 1 (.addr vs1))[0]? = some (.addr vs0) := by
    simp [Array.getElem?_setIfInBounds]
  have g31 : ((((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr vs0))).setIfInBounds 1 (.addr vs1))[1]? = some (.addr vs1) := by
    simp [Array.getElem?_setIfInBounds]
  have hcp := copyOf_two env (h := H3) (by rw [u03.started]; exact hIC) (by rw [u03.started]; exact h12)
    (by rw [u03.started]; exact hAr) (by rw [u03.started]; exact hM) (by rw [u03.started]; exact hS) a3b a3a g30 g31
    (by simp) (by simp) (by rw [u03.mirrors]; exact hmo)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := copied2_facts H3 vs0 vs1
  obtain ⟨H4, eH4⟩ : ∃ y, y = listed2 (copied2 H3 vs0 vs1) vs0 vs1 := ⟨_, rfl⟩
  rw [← eH4] at hcp
  have l4 : H4.get? (copied2 H3 vs0 vs1).size = some (.obj 3588 #[.ref (.addr vs0), .ref (.addr vs1)]) := by
    rw [eH4]; simp only [listed2]; rw [get?_put_self (by simp only [size_put, size_alloc]; omega)]; rfl
  have s4 : H4.size = (copied2 H3 vs0 vs1).size + 1 := by rw [eH4]; simp only [listed2, size_put, size_alloc]
  have u34' : Upd (copied2 H3 vs0 vs1) H4 [] := by
    rw [eH4]; simp only [listed2]
    exact ((Upd.alloc _ _).trans (Upd.put _ _ _)).trans (Upd.put _ _ _) |>.restrict (fun y hy hl => by simp at hy ⊢; omega)
  have u34 : Upd H3 H4 [] := (⟨c3, c4, c5, c6, by omega, fun a ha _ => c2 a ha⟩ : Upd H3 (copied2 H3 vs0 vs1) []).trans u34'
    |>.restrict (fun y hy hl => by simp at hy)
  rw [c1, sH3] at l4 s4
  rw [sH3] at hcp
  have u04 : Upd h H4 ([] ++ [T] ++ [T] ++ [T, h.size + 1] ++ []) := u03.trans u34
  have k4 : ∀ a, a < h.size → a ≠ T → H4.get? a = h.get? a := fun a ha hne => u04.objs a ha (by simp; omega)
  -- (5) other.put(name, copy)
  have hpt := treePut_empty env (h := H4) (v := h.size + 3) (hr.upd u04) (by rw [u04.started]; exact hM)
    (by rw [u04.started]; exact hE) (by rw [k4 O hOl (Ne.symm nTO)]; exact hO) hO2 hO3 hO5
    (by rw [k4 cmp (get?_lt hc) ncT]; exact hc) (hk.upd u04 (by simp; omega) (by simp; omega))
  obtain ⟨t5o, t5e, s5, u5⟩ := treePut_facts H4 O tfs tm k (h.size + 3) (by omega)
  rw [s4] at t5o t5e s5
  obtain ⟨H5, eH5⟩ : ∃ y, y = treePut H4 O tfs tm k (h.size + 3) := ⟨_, rfl⟩
  rw [← eH5] at hpt t5o t5e s5 u5
  -- (6) tempList.clear()
  have hT5 : H5.get? T = some (.obj 3417 (listOf (tmc + 1#32 + 1#32) (h.size + 1) (1 + 1))) := by
    rw [u5.objs T (by omega) (by simpa using nTO), u34.objs T (by omega) (by simp)]; exact a3b
  have hA5 : H5.get? (h.size + 1) = some (.rarr (.cls 0) ((((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr vs0))).setIfInBounds 1
      (.addr vs1))) := by
    rw [u5.objs _ (by omega) (by simp; omega), u34.objs _ (by omega) (by simp)]; exact a3a
  have hcl := clear_two env hT5 hA5 (by simp) (by simp) (by omega)
  obtain ⟨H6, eH6⟩ : ∃ y, y = (H5.put T (.obj 3417 (((listOf (tmc + 1#32 + 1#32) (h.size + 1) 2).setIfInBounds 0
      (.int (tmc + 1#32 + 1#32 + 1#32))).setIfInBounds 2 (.int 0#32)))).put (h.size + 1)
      (.rarr (.cls 0) ((((((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr vs0))).setIfInBounds 1 (.addr vs1)).setIfInBounds 0
        .null).setIfInBounds 1 .null)) := ⟨_, rfl⟩
  rw [← eH6] at hcl
  have u56 : Upd H5 H6 ([T] ++ [h.size + 1]) := by rw [eH6]; exact (Upd.put _ _ _).trans (Upd.put _ _ _)
  refine ⟨H6, ?_, ?_⟩
  · rw [GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_0».calls_iff env _ _ _ _ _ _ h hH]
    simp only [AReaches, GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_0».step, GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_0».step_b0]
    refine ARun.callRet (requireNonNull_runs env h k) rfl ?_
    simp only [Heap.withAssignable, Heap.tyOf?, hko, show (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true from rfl,
      Bool.cond_true]
    refine ARun.callRet (trim_same env hr hk hk0 hk1 hk2) rfl ?_
    refine ARun.callRet (isEmpty_runs env hk hk0) rfl ?_
    simp only [decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_0».step, GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_0».step_b13]
    refine ARun.callRet (requireNonNull_runs env h VL) rfl ?_
    simp only [Heap.withAssignable, Heap.tyOf?, hVL, show (GenHttp.Prog env).subTy (.cls 3417) (.cls 3622) = true by kernel_rfl,
      Bool.cond_true]
    refine ARun.callRet rm rfl ?_
    refine ARun.callRet hfe rfl ?_
    refine ARun.callRet (listIsEmpty_two env a3b) rfl ?_
    simp only [show decide ((0#32 &&& 1#32 : I32) = 0#32) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_0».step, GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_0».step_b49]
    refine ARun.callRet hcp rfl ?_
    refine ARun.callRet hpt rfl ?_
    simp only [decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_0».step, GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_0».step_b61]
    refine ARun.callRet hcl rfl ?_
    exact ARun.halt
  · have u06 := u04.trans (u5.trans u56)
    have s6 : H6.size = h.size + 5 := by rw [eH6, size_put, size_put, s5]
    refine ⟨u06.restrict (fun y hy hl => by simp at hy ⊢; omega), s6, ?_, ?_, ?_⟩
    · rw [u56.objs O (by omega) (by simp; omega), t5o]
    · rw [u56.objs _ (by omega) (by simp; omega), t5e]
    · rw [u56.objs _ (by omega) (by simp; omega), u5.objs _ (by omega) (by simp; omega), l4]


/-- What `headersOf` makes of a map with one entry whose list has two values: an `HttpHeaders` at
    `hh` over a `TreeMap` with one entry, the name `k` with a `List12` of `v0` and `v1`. -/
def OneHeader2 (h : Heap) (hh k v0 v1 : Nat) : Prop :=
  ∃ um t en l : Nat, ∃ tfs ufs : Array Value,
    h.get? hh = some (.obj 11884 #[.ref (.addr um)]) ∧ h.get? um = some (.obj 3467 ufs) ∧
    ufs[0]? = some (.ref (.addr t)) ∧ h.get? t = some (.obj 3742 tfs) ∧ tfs[3]? = some (.ref (.addr en)) ∧
    tfs[4]? = some (.int 1#32) ∧ h.get? en = some (.obj 3745 (entryOf k l)) ∧
    h.get? l = some (.obj 3588 #[.ref (.addr v0), .ref (.addr v1)])

set_option maxHeartbeats 1000000 in
/-- **`headersOf(map, ACCEPT_ALL)`** of a `HashMap` with one entry: a name `k` and a list of two
    values, none changed by `trim`. -/
theorem headersOf_oneTwo (env : Env) {h : Heap} {m e0 cmp noh filt tb node k ka VL va vs0 vva0 vs1 vva1 mo mt mu idx : Nat}
    {mfs ffs cfs : Array Value} {kd vd0 vd1 : Array I32} {varr : Array Ref} {mc hash vmc : I32}
    (hR : OfReady h e0 cmp noh) (hU : h.started 12763 = true) (hM : h.started 2251 = true)
    (hI2 : h.started 11886 = true) (hA : h.started 3417 = true) (hIC : h.started 3582 = true)
    (h12 : h.started 3588 = true) (hAr : h.started 3424 = true) (hS : h.started 2322 = true) (hE : h.started 3745 = true)
    (hCo : h.started 3440 = true) (hUM : h.started 3467 = true)
    (hr : StringReady h) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hm : h.get? m = some (.obj 3539 (mapAfter mfs tb mc))) (h7 : 7 ≤ mfs.size)
    (htb : h.get? tb = some (.rarr (.cls 3548) ((Array.replicate 16 Ref.null).setIfInBounds idx (.addr node))))
    (hidx : idx < 16) (hn : h.get? node = some (.obj 3548 (nodeFields hash (.addr k) (.addr VL) .null)))
    (hk : StrFields h k ka 0#32 kd) (hk0 : 0 < kd.size) (hk1 : 32 < ubyte kd 0) (hk2 : 32 < ubyte kd (kd.size - 1))
    (hVL : h.get? VL = some (.obj 3417 (listOf vmc va 2))) (hva : h.get? va = some (.rarr (.cls 0) varr))
    (hv0 : varr[0]? = some (.addr vs0)) (hv1 : varr[1]? = some (.addr vs1)) (hvs : varr.size < 2 ^ 31)
    (hw0 : StrFields h vs0 vva0 0#32 vd0) (hd00 : 0 < vd0.size) (hd01 : 32 < ubyte vd0 0)
    (hd02 : 32 < ubyte vd0 (vd0.size - 1))
    (hw1 : StrFields h vs1 vva1 0#32 vd1) (hd10 : 0 < vd1.size) (hd11 : 32 < ubyte vd1 0)
    (hd12 : 32 < ubyte vd1 (vd1.size - 1)) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo) (hmt : h.mirrors.lookup (.cls 3742) = some mt)
    (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    ∃ h' hh, Calls (GenHttp.Prog env) 11884 GenHttp.java_net_http_HttpHeaders.«headersOf».id [.ref (.addr m), .ref (.addr filt)] h
        (.returned (some (.ref (.addr hh))) h') ∧ Upd h h' [] ∧ OneHeader2 h' hh k vs0 vs1 := by
  obtain ⟨hTM, hTS, ⟨svs, hsvs, hcmp⟩, hL, hLam, ⟨hvs', hhvs, hnoh⟩⟩ := hR
  have hms := get?_lt hm
  -- the TreeMap, at h.size
  obtain ⟨h8, r8, f8, s8, t8⟩ := treeMapInit_runs env (h := h.alloc (.obj 3742 ((GenHttp.Prog env).fieldsOf 3742)))
    (n := h.size) (.addr cmp) (get?_alloc_self _ _) (Nat.le_refl _)
  have f8' : Frame h h8 h.size := (Frame.alloc h _ (Nat.le_refl _)).trans f8
  have s8' : h8.size = h.size + 1 := by rw [s8, size_alloc]
  -- the TreeSet
  obtain ⟨h18, r18, f18, s18⟩ := treeSetInitCmp_runs env (h := h8.alloc (.obj 3759 ((GenHttp.Prog env).fieldsOf 3759)))
    (n := h8.size) (.addr cmp) (get?_alloc_self _ _) (Nat.le_refl _)
    (by rw [started_frame (Frame.alloc h8 _ (Nat.le_refl h8.size)), started_frame f8']; exact hTM)
  have f18' : Frame h8 h18 h8.size := (Frame.alloc h8 _ (Nat.le_refl _)).trans f18
  have s18' : h18.size = h.size + 3 := by rw [s18, size_alloc, s8']
  -- the ArrayList (tempList)
  have he0s : e0 < h.size := by obtain ⟨_, _, _, he0⟩ := hL; exact get?_lt he0
  have hL18 : ListReady h18 e0 := (hL.frame f8' he0s).frame f18' (by rw [s8']; omega)
  have hfl17 : (GenHttp.Prog env).fieldsOf 3417 = #[.int 0#32, .ref .null, .int 0#32] := by kernel_rfl
  have r24 := arrayListInit_runs env (h := h18.alloc (.obj 3417 ((GenHttp.Prog env).fieldsOf 3417))) (b := h18.size)
    (hL18.frame (Frame.alloc h18 _ (Nat.le_refl _)) (by rw [s18']; omega)) (get?_alloc_self _ _)
  obtain ⟨h24, e24⟩ : ∃ y, y = ((h18.alloc (.obj 3417 ((GenHttp.Prog env).fieldsOf 3417))).put h18.size
      (.obj 3417 (((GenHttp.Prog env).fieldsOf 3417).setIfInBounds 0 (.int 0#32)))).put h18.size
      (.obj 3417 ((((GenHttp.Prog env).fieldsOf 3417).setIfInBounds 0 (.int 0#32)).setIfInBounds 1 (.ref (.addr e0)))) :=
    ⟨_, rfl⟩
  rw [← e24] at r24
  have f24 : Frame h18 h24 h18.size := by
    rw [e24]; exact ((Frame.alloc h18 _ (Nat.le_refl _)).trans (Frame.put _ _ _ (Nat.le_refl _))).trans
      (Frame.put _ _ _ (Nat.le_refl _))
  have s24 : h24.size = h.size + 4 := by rw [e24, size_put, size_put, size_alloc, s18']
  have hT24 : h24.get? h18.size = some (.obj 3417 (emptyList 0#32 e0)) := by
    rw [e24, get?_put_self (by simp only [size_put, size_alloc]; omega), hfl17]; rfl
  -- the lambda's object, at h24.size
  have hLam24 : h24.started 11885 = true := by
    rw [started_frame f24, started_frame f18', started_frame f8']; exact hLam
  obtain ⟨h28, r28, u28, s28, g28⟩ := indy1Made_runs env hLam24 (.addr filt) (.addr h18.size) (.addr h.size) (.addr h8.size)
  have f0_24 : Frame h h24 h.size := (f8'.trans (f18'.mono (by rw [s8']; omega))).trans (f24.mono (by rw [s18']; omega))
  have u0_28 : Upd h h28 ([] ++ []) := (Frame.toUpd f0_24).trans (u28.restrict (fun y hy _ => by simp at hy))
  have k28 : ∀ a, a < h.size → h28.get? a = h.get? a := fun a ha => u0_28.objs a ha (by simp)
  -- what the TreeMap at h.size holds
  have hfl42 : (GenHttp.Prog env).fieldsOf 3742 =
      #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .int 0#32, .ref .null, .ref .null, .ref .null] := by kernel_rfl
  rw [hfl42] at t8
  obtain ⟨TF, eTF⟩ : ∃ y : Array Value, y = ((#[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .int 0#32, .ref .null,
      .ref .null, .ref .null].setIfInBounds 4 (.int 0#32)).setIfInBounds 5 (.int 0#32)).setIfInBounds 2 (.ref (.addr cmp)) :=
    ⟨_, rfl⟩
  rw [← eTF] at t8
  have ht28 : h28.get? h.size = some (.obj 3742 TF) := by
    rw [u28.objs _ (by rw [s24]; omega) (by simp), f24.below _ (by rw [s18']; omega), f18'.below _ (by rw [s8']; omega)]
    exact t8
  have hT28 : h28.get? h18.size = some (.obj 3417 (emptyList 0#32 e0)) := by
    rw [u28.objs _ (by rw [s24]; omega) (by simp)]; exact hT24
  -- the lambda's run on the entry
  have hr28 := hr.upd u0_28
  have hL28 : ListReady h28 e0 := by
    obtain ⟨ws, a1, a2, a3⟩ := hL; exact ⟨ws, by rw [u0_28.staticsOf]; exact a1, a2, by rw [k28 e0 (get?_lt a3)]; exact a3⟩
  obtain ⟨kfs, hko, -, -⟩ := hk.obj
  obtain ⟨H29, rl0, u29, s29, o29, e29, l29⟩ := lambda0_two env (h := h28) (f := filt) (T := h18.size) (O := h.size)
    (NA := .addr h8.size) (k := k) (VL := VL) (tmc := 0#32) (tm := 0#32) (tfs := TF) (cmp := cmp)
    (by rw [u0_28.started]; simp [Heap.started, hhvs]) (by rw [u0_28.started]; exact hU) (by rw [u0_28.started]; exact hM)
    (by rw [u0_28.started]; exact hI2) (by rw [u0_28.started]; exact hA) (by rw [u0_28.started]; exact hIC)
    (by rw [u0_28.started]; exact h12) (by rw [u0_28.started]; exact hAr) (by rw [u0_28.started]; exact hS)
    (by rw [u0_28.started]; exact hE) hr28 (by rw [k28 filt (get?_lt hf)]; exact hf)
    (hk.upd u0_28 (by simp) (by simp)) hk0 hk1 hk2 (by rw [k28 VL (get?_lt hVL)]; exact hVL)
    (by rw [k28 va (get?_lt hva)]; exact hva) hv0 hv1 hvs (hw0.upd u0_28 (by simp) (by simp)) hd00 hd01 hd02
    (hw1.upd u0_28 (by simp) (by simp)) hd10 hd11 hd12
    hT28 hL28 (by have := get?_lt hVL; omega) ht28 (by rw [eTF]; rfl) (by rw [eTF]; rfl) (by rw [eTF]; rfl)
    (by rw [k28 cmp (get?_lt hc)]; exact hc) (by rw [u0_28.mirrors]; exact hmo)
  have hacc := indy1Accept_runs env (act := h24.size) g28 (by rw [k28 k (get?_lt hko)]; exact hko)
    (by rw [k28 VL (get?_lt hVL)]; exact hVL) rl0 ⟨_, rfl⟩
  have k29 : ∀ a, a < h.size → H29.get? a = h.get? a := fun a ha => by
    rw [u29.objs a (by rw [s28, s24]; omega) (by simp; omega), k28 a ha]
  have hfe := forEach_map env (h := h28) (h1 := H29) (act := h24.size) (by rw [k28 m hms]; exact hm) h7
    (by rw [k28 tb (get?_lt htb)]; exact htb) hidx (by rw [k28 node (get?_lt hn)]; exact hn) hacc
    (by rw [k29 m hms, k28 m hms]) (by rw [k29 tb (get?_lt htb), k28 tb (get?_lt htb)])
    (by rw [k29 node (get?_lt hn), k28 node (get?_lt hn)])
  -- other.isEmpty(): false
  have h4one : (treeOne TF (h28.size + 4) 0#32)[4]? = some (.int 1#32) := by
    simp only [treeOne]; rw [setIf_other (by decide)]; exact setIf_self (by rw [eTF]; simp)
  have hie := treeIsEmpty_one env o29 h4one
  -- new HttpHeaders(Collections.unmodifiableMap(other)), at H29.size
  have hfl84 : (GenHttp.Prog env).fieldsOf 11884 = #[.ref .null] := by kernel_rfl
  have u0_29 : Upd h H29 ([] ++ [] ++ [h18.size, h.size]) := u0_28.trans u29
  obtain ⟨HA, eHA⟩ : ∃ y, y = H29.alloc (.obj 11884 #[.ref .null]) := ⟨_, rfl⟩
  have uA : Upd H29 HA [] := by rw [eHA]; exact Upd.alloc _ _
  have u0_A := u0_29.trans uA
  have htA : HA.get? h.size = some (.obj 3742 (treeOne TF (h28.size + 4) 0#32)) := by
    rw [uA.objs _ (by rw [s29, s28, s24]; omega) (by simp)]; exact o29
  have hum := unmodifiable_runs env (h := HA) (t := h.size) (by rw [u0_A.started]; exact hCo)
    (by rw [u0_A.started]; exact hUM) htA (by rw [u0_A.mirrors]; exact hmt) (by rw [u0_A.mirrors]; exact hmu) hne
  have sA : HA.size = H29.size + 1 := by rw [eHA, size_alloc]
  have hHH : (wrapped HA h.size).get? H29.size = some (.obj 11884 #[.ref .null]) := by
    simp only [wrapped]; rw [get?_put_ne (by omega), get?_alloc_lt (by omega), eHA, get?_alloc_self]
  have hhi := httpHeadersInit_runs env (m := HA.size) hHH
  refine ⟨((wrapped HA h.size).put H29.size (.obj 11884 (#[Value.ref .null].setIfInBounds 0 (.ref (.addr HA.size))))),
    H29.size, ?_, ?_, ?_⟩
  · rw [GenHttp.java_net_http_HttpHeaders.«headersOf».calls_iff env _ _ h (by simp [Heap.started, hhvs])]
    simp only [AReaches, GenHttp.java_net_http_HttpHeaders.«headersOf».step, GenHttp.java_net_http_HttpHeaders.«headersOf».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hTM) ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [started_frame (Frame.alloc h _ (Nat.le_refl _))]; simp [Heap.started, hsvs])) ?_
    simp only [Heap.withStatic, Heap.withStatics, show (h.alloc (.obj 3742 ((GenHttp.Prog env).fieldsOf 3742))).staticsOf? 1
      = some svs from hsvs, hcmp, RetTy.proj]
    rw [hfl42] at r8 ⊢
    refine ARun.callRet r8 rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [started_frame f8']; exact hTS)) ?_
    have hs8a : (h8.alloc (.obj 3759 ((GenHttp.Prog env).fieldsOf 3759))).staticsOf? 1 = some svs := by
      rw [staticsOf_frame (Frame.alloc h8 _ (Nat.le_refl _)), staticsOf_frame f8']; exact hsvs
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hs8a])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hs8a, hcmp, RetTy.proj]
    refine ARun.callRet r18 rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by
      rw [started_frame f18', started_frame f8']; obtain ⟨ws, hw, _, _⟩ := hL; simp [Heap.started, hw])) ?_
    refine ARun.callRet r24 rfl ?_
    rw [s8']
    refine ARun.callRet (show Calls _ _ _ [.ref (.addr filt), .ref (.addr h18.size), .ref (.addr h.size), .ref (.addr (h.size + 1))] h24 _
      by rw [← s8']; exact r28) rfl ?_
    refine ARun.callRet hfe rfl ?_
    refine ARun.callRet hie rfl ?_
    simp only [show decide ((0#32 &&& 1#32 : I32) = 0#32) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_net_http_HttpHeaders.«headersOf».step, GenHttp.java_net_http_HttpHeaders.«headersOf».step_b26, hfl84]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [u0_29.started]; simp [Heap.started, hhvs])) ?_
    rw [← eHA]
    refine ARun.callRet hum rfl ?_
    refine ARun.callRet hhi rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_net_http_HttpHeaders.«headersOf».step, GenHttp.java_net_http_HttpHeaders.«headersOf».step_b31]
    exact ARun.halt
  · have uW : Upd HA (wrapped HA h.size) ([] ++ [HA.size]) := by
      simp only [wrapped]; exact (Upd.alloc _ _).trans (Upd.put _ _ _)
    have uF := (u0_A.trans uW).trans (Upd.put (wrapped HA h.size) H29.size
      (.obj 11884 (#[Value.ref .null].setIfInBounds 0 (.ref (.addr HA.size)))))
    exact uF.restrict (fun y hy hl => by
      simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> omega)
  · have sW : (wrapped HA h.size).size = HA.size + 1 := by simp only [wrapped, size_put, size_alloc]
    have kF : ∀ a, a < HA.size → a ≠ H29.size →
        ((wrapped HA h.size).put H29.size (.obj 11884 (#[Value.ref .null].setIfInBounds 0 (.ref (.addr HA.size))))).get? a =
        HA.get? a := fun a ha hne => by
      rw [get?_put_ne hne]; simp only [wrapped]; rw [get?_put_ne (by omega), get?_alloc_lt ha]
    have kA : ∀ a, a < H29.size → HA.get? a = H29.get? a := fun a ha => uA.objs a ha (by simp)
    have hT3 : (treeOne TF (h28.size + 4) 0#32)[3]? = some (.ref (.addr (h28.size + 4))) := by
      simp only [treeOne]; rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by rw [eTF]; simp)
    refine ⟨HA.size, h.size, h28.size + 4, h28.size + 3, treeOne TF (h28.size + 4) 0#32,
      #[Value.ref .null, .ref .null, .ref .null, .ref .null].setIfInBounds 0 (.ref (.addr h.size)), ?_, ?_, rfl, ?_, hT3, h4one,
      ?_, ?_⟩
    · rw [get?_put_self (by rw [sW]; omega)]; rfl
    · rw [get?_put_ne (by omega)]; simp only [wrapped]; rw [get?_put_self (by rw [size_alloc]; omega)]
    · rw [kF _ (by omega) (by omega), htA]
    · rw [kF _ (by rw [sA]; omega) (by omega), kA _ (by omega), e29]
    · rw [kF _ (by rw [sA]; omega) (by omega), kA _ (by omega), l29]

/-- **`HttpHeaders.of(map, ACCEPT_ALL)`** of a `HashMap` with one entry, a name with two values:
    an `HttpHeaders` with that field, the name with a `List12` of both values. -/
theorem of_oneTwo (env : Env) {h : Heap} {m e0 cmp noh filt tb node k ka VL va vs0 vva0 vs1 vva1 mo mt mu idx : Nat}
    {mfs ffs cfs : Array Value} {kd vd0 vd1 : Array I32} {varr : Array Ref} {mc hash vmc : I32}
    (hR : OfReady h e0 cmp noh) (hU : h.started 12763 = true) (hM : h.started 2251 = true)
    (hI2 : h.started 11886 = true) (hA : h.started 3417 = true) (hIC : h.started 3582 = true)
    (h12 : h.started 3588 = true) (hAr : h.started 3424 = true) (hS : h.started 2322 = true) (hE : h.started 3745 = true)
    (hCo : h.started 3440 = true) (hUM : h.started 3467 = true)
    (hr : StringReady h) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hm : h.get? m = some (.obj 3539 (mapAfter mfs tb mc))) (h7 : 7 ≤ mfs.size)
    (htb : h.get? tb = some (.rarr (.cls 3548) ((Array.replicate 16 Ref.null).setIfInBounds idx (.addr node))))
    (hidx : idx < 16) (hn : h.get? node = some (.obj 3548 (nodeFields hash (.addr k) (.addr VL) .null)))
    (hk : StrFields h k ka 0#32 kd) (hk0 : 0 < kd.size) (hk1 : 32 < ubyte kd 0) (hk2 : 32 < ubyte kd (kd.size - 1))
    (hVL : h.get? VL = some (.obj 3417 (listOf vmc va 2))) (hva : h.get? va = some (.rarr (.cls 0) varr))
    (hv0 : varr[0]? = some (.addr vs0)) (hv1 : varr[1]? = some (.addr vs1)) (hvs : varr.size < 2 ^ 31)
    (hw0 : StrFields h vs0 vva0 0#32 vd0) (hd00 : 0 < vd0.size) (hd01 : 32 < ubyte vd0 0)
    (hd02 : 32 < ubyte vd0 (vd0.size - 1))
    (hw1 : StrFields h vs1 vva1 0#32 vd1) (hd10 : 0 < vd1.size) (hd11 : 32 < ubyte vd1 0)
    (hd12 : 32 < ubyte vd1 (vd1.size - 1)) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo) (hmt : h.mirrors.lookup (.cls 3742) = some mt)
    (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    ∃ h' hh, Calls (GenHttp.Prog env) 11884 GenHttp.java_net_http_HttpHeaders.«of».id [.ref (.addr m), .ref (.addr filt)] h
        (.returned (some (.ref (.addr hh))) h') ∧ Upd h h' [] ∧ OneHeader2 h' hh k vs0 vs1 := by
  obtain ⟨h', hh, hrun, hu, ho⟩ := headersOf_oneTwo env hR hU hM hI2 hA hIC h12 hAr hS hE hCo hUM hr hf hc hm h7 htb hidx hn
    hk hk0 hk1 hk2 hVL hva hv0 hv1 hvs hw0 hd00 hd01 hd02 hw1 hd10 hd11 hd12 hmo hmt hmu hne
  refine ⟨h', hh, ?_, hu, ho⟩
  obtain ⟨hvs', hhvs, _⟩ := hR.headers
  rw [GenHttp.java_net_http_HttpHeaders.«of».calls_iff env _ _ h (by simp [Heap.started, hhvs])]
  simp only [AReaches, GenHttp.java_net_http_HttpHeaders.«of».step, GenHttp.java_net_http_HttpHeaders.«of».step_b0]
  refine ARun.callRet (requireNonNull_runs env h m) rfl ?_
  refine ARun.callRet (requireNonNull_runs env h filt) rfl ?_
  exact ARun.callRet hrun rfl ARun.halt


/-! ### The head with a name given twice -/

/-- What `of_oneTwo` needs: a map with one entry, the name `k` with a list of `vs0` and `vs1`. -/
def OneReady2 (h : Heap) (m filt k vs0 vs1 : Nat) : Prop :=
  ∃ (e0 cmp noh tb node ka VL va vva0 vva1 mo mt mu idx : Nat) (mfs ffs cfs : Array Value) (kd vd0 vd1 : Array I32) (varr : Array Ref) (mc hash vmc : I32),
    OfReady h e0 cmp noh ∧
    h.started 12763 = true ∧
    h.started 2251 = true ∧
    h.started 11886 = true ∧
    h.started 3417 = true ∧
    h.started 3582 = true ∧
    h.started 3588 = true ∧
    h.started 3424 = true ∧
    h.started 2322 = true ∧
    h.started 3745 = true ∧
    h.started 3440 = true ∧
    h.started 3467 = true ∧
    StringReady h ∧
    h.get? filt = some (.obj 12764 ffs) ∧
    h.get? cmp = some (.obj 2312 cfs) ∧
    h.get? m = some (.obj 3539 (mapAfter mfs tb mc)) ∧
    7 ≤ mfs.size ∧
    h.get? tb = some (.rarr (.cls 3548) ((Array.replicate 16 Ref.null).setIfInBounds idx (.addr node))) ∧
    idx < 16 ∧
    h.get? node = some (.obj 3548 (nodeFields hash (.addr k) (.addr VL) .null)) ∧
    StrFields h k ka 0#32 kd ∧
    0 < kd.size ∧
    32 < ubyte kd 0 ∧
    32 < ubyte kd (kd.size - 1) ∧
    h.get? VL = some (.obj 3417 (listOf vmc va 2)) ∧
    h.get? va = some (.rarr (.cls 0) varr) ∧
    varr[0]? = some (.addr vs0) ∧
    varr[1]? = some (.addr vs1) ∧
    varr.size < 2 ^ 31 ∧
    StrFields h vs0 vva0 0#32 vd0 ∧
    0 < vd0.size ∧
    32 < ubyte vd0 0 ∧
    32 < ubyte vd0 (vd0.size - 1) ∧
    StrFields h vs1 vva1 0#32 vd1 ∧
    0 < vd1.size ∧
    32 < ubyte vd1 0 ∧
    32 < ubyte vd1 (vd1.size - 1) ∧
    h.mirrors.lookup (.arr (.cls 0)) = some mo ∧
    h.mirrors.lookup (.cls 3742) = some mt ∧
    h.mirrors.lookup (.cls 3467) = some mu ∧
    mt ≠ mu

theorem OneReady2.run (env : Env) {h : Heap} {m filt k vs0 vs1 : Nat} (hT : OneReady2 h m filt k vs0 vs1) :
    ∃ h' hh, Calls (GenHttp.Prog env) 11884 GenHttp.java_net_http_HttpHeaders.«of».id [.ref (.addr m), .ref (.addr filt)] h
        (.returned (some (.ref (.addr hh))) h') ∧ Upd h h' [] ∧ OneHeader2 h' hh k vs0 vs1 := by
  obtain ⟨e0, cmp, noh, tb, node, ka, VL, va, vva0, vva1, mo, mt, mu, idx, mfs, ffs, cfs, kd, vd0, vd1, varr, mc, hash, vmc,
    hR, hU, hM, hI2, hA, hIC, h12, hAr, hS, hE, hCo, hUM, hr, hf, hc, hm, h7, htb, hidx, hn, hk, hk0, hk1, hk2, hVL, hva, hv0, hv1, hvs, hw0, hd00, hd01, hd02, hw1, hd10, hd11, hd12, hmo, hmt, hmu, hne⟩ := hT
  exact of_oneTwo env hR hU hM hI2 hA hIC h12 hAr hS hE hCo hUM hr hf hc hm h7 htb hidx hn hk hk0 hk1 hk2 hVL hva hv0 hv1 hvs hw0 hd00 hd01 hd02 hw1 hd10 hd11 hd12 hmo hmt hmu hne

/-- **Carried over** a step that changed only the parser `p` and the buffer `b` (and added objects). -/
theorem OneReady2.keep {h h' : Heap} {m filt k vs0 vs1 p b : Nat} {pfs bfs : Array Value}
    (hT : OneReady2 h m filt k vs0 vs1)
    (hst : h'.statics = h.statics) (hd' : h'.done = h.done) (hmi : h'.mirrors = h.mirrors)
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → h'.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs)) :
    OneReady2 h' m filt k vs0 vs1 := by
  obtain ⟨e0, cmp, noh, tb, node, ka, VL, va, vva0, vva1, mo, mt, mu, idx, mfs, ffs, cfs, kd, vd0, vd1, varr, mc, hash, vmc,
    hR, hU, hM, hI2, hA, hIC, h12, hAr, hS, hE, hCo, hUM, hr, hf, hc, hm, h7, htb, hidx, hn, hk, hk0, hk1, hk2, hVL, hva, hv0, hv1, hvs, hw0, hd00, hd01, hd02, hw1, hd10, hd11, hd12, hmo, hmt, hmu, hne⟩ := hT
  have sted : ∀ c, h'.started c = h.started c := fun c => by simp only [Heap.started, Heap.staticsOf?, hst, hd']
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
  have oR : OfReady h' e0 cmp noh := by
    obtain ⟨r1, r2, ⟨svs, s1, s2⟩, ⟨lws, l1, l2, l3⟩, r5, ⟨hvs', v1, v2⟩⟩ := hR
    exact ⟨by rw [sted]; exact r1, by rw [sted]; exact r2, ⟨svs, by rw [sto]; exact s1, s2⟩, ⟨lws, by rw [sto]; exact l1, l2, gr l3⟩,
      by rw [sted]; exact r5, ⟨hvs', by rw [sto]; exact v1, v2⟩⟩
  have oStr : StringReady h' := by
    obtain ⟨⟨q1, q2, q3⟩, q4, ⟨q5, q6, q7⟩, ⟨q8, q9, q10, q11⟩⟩ := hr
    exact ⟨⟨q1, by rw [sto]; exact q2, q3⟩, by rw [sted]; exact q4, ⟨q5, by rw [sto]; exact q6, q7⟩, ⟨q8, q9, by rw [sto]; exact q10, q11⟩⟩
  exact ⟨e0, cmp, noh, tb, node, ka, VL, va, vva0, vva1, mo, mt, mu, idx, mfs, ffs, cfs, kd, vd0, vd1, varr, mc, hash, vmc,
    oR, by rw [sted]; exact hU, by rw [sted]; exact hM, by rw [sted]; exact hI2, by rw [sted]; exact hA, by rw [sted]; exact hIC, by rw [sted]; exact h12, by rw [sted]; exact hAr, by rw [sted]; exact hS, by rw [sted]; exact hE, by rw [sted]; exact hCo, by rw [sted]; exact hUM, oStr, go hf (by decide) (by decide), go hc (by decide) (by decide), go hm (by decide) (by decide), h7, gr htb, hidx, go hn (by decide) (by decide), sf hk, hk0, hk1, hk2, go hVL (by decide) (by decide), gr hva, hv0, hv1, hvs, sf hw0, hd00, hd01, hd02, sf hw1, hd10, hd11, hd12, by rw [hmi]; exact hmo, by rw [hmi]; exact hmt, by rw [hmi]; exact hmu, hne⟩

theorem OneHeader2.frame {h h' : Heap} {hh k v0 v1 : Nat} (hT : OneHeader2 h hh k v0 v1)
    (hobj : ∀ a o, h.get? a = some o → (∀ fs, o ≠ .obj 12176 fs) → h'.get? a = some o) : OneHeader2 h' hh k v0 v1 := by
  obtain ⟨um, t, en, l, tfs, ufs, o1, o2, o3, o4, o5, o6, o7, o8⟩ := hT
  exact ⟨um, t, en, l, tfs, ufs, hobj _ _ o1 (by simp), hobj _ _ o2 (by simp), o3, hobj _ _ o4 (by simp), o5, o6,
    hobj _ _ o7 (by simp), hobj _ _ o8 (by simp)⟩


theorem nameFacts {D : Array I32} {idx L E : Nat} {MAX : I32} {S : I64} (hA : AddPre D idx L E MAX S) :
    0 < (Specs.JDKSubstring.ranged D 0 idx).size ∧ 32 < ubyte (Specs.JDKSubstring.ranged D 0 idx) 0 ∧
    32 < ubyte (Specs.JDKSubstring.ranged D 0 idx) ((Specs.JDKSubstring.ranged D 0 idx).size - 1) := by
  have hNs : (Specs.JDKSubstring.ranged D 0 idx).size = idx := by rw [ranged_size]; omega
  have hNu : ∀ i < idx, ubyte (Specs.JDKSubstring.ranged D 0 idx) i = ubyte D i := by
    intro i hi; rw [ubyte_ranged _ _ _ _ (by omega) (by have := hA.lt; omega)]; simp
  have hone := hA.one
  refine ⟨by rw [hNs]; omega, ?_, ?_⟩
  · rw [hNu 0 (by omega)]; exact tchar_gt (hA.name 0 (by omega)).1
  · rw [hNs, hNu (idx - 1) (by omega)]; exact tchar_gt (hA.name (idx - 1) (by omega)).1

theorem valFacts {D : Array I32} {idx L E : Nat} {MAX : I32} {S : I64} (hA : AddPre D idx L E MAX S) :
    0 < (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E).size ∧
    32 < ubyte (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) 0 ∧
    32 < ubyte (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)
      ((Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E).size - 1) := by
  have hcut := hA.cut
  have hle := hcut.le; rw [ranged_size] at hle
  have hlt := hcut.lt
  have hVs : (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E).size = E - L := by
    rw [ranged_size]
  have hVu : ∀ i < E - L, ubyte (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) i =
      ubyte (Specs.JDKSubstring.ranged D (idx + 1) D.size) (L + i) := by
    intro i hi; rw [ubyte_ranged _ _ _ _ hi (by rw [ranged_size]; omega)]
  refine ⟨by rw [hVs]; omega, ?_, ?_⟩
  · rw [hVu 0 (by omega), Nat.add_zero]; exact hcut.first
  · rw [hVs, hVu (E - L - 1) (by omega), show L + (E - L - 1) = E - 1 by omega]; exact hcut.last

/-- What `of_oneTwo` needs, from the first field as `Filed` made it (carried to `H`) and the second,
    of the same name, as `FiledSame` made it. -/
theorem oneReady2_of_filedSame {H : Heap} {n1 n2 p m filt e0 cmp noh mo mt mu : Nat} {pfsB mfs ffs cfs : Array Value}
    {mc MAX : I32} {S1 S2 : I64} {D1 D2 : Array I32} {idx1 L1 E1 idx2 L2 E2 : Nat}
    (g1m : H.get? m = some (.obj 3539 (mapAfter mfs (n1 + 6) mc)))
    (g1t : H.get? (n1 + 6) = some (.rarr (.cls 3548) ((Array.replicate 16 .null).setIfInBounds (bucketOf D1 idx1)
      (.addr (n1 + 8)))))
    (g1n : H.get? (n1 + 8) = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom D1 0 idx1))) (.addr n1)
      (.addr (n1 + 7)) .null)))
    (g1name : StrFields H n1 (n1 + 1) 0#32 (Specs.JDKSubstring.ranged D1 0 idx1))
    (g1value : StrFields H (n1 + 4) (n1 + 5) 0#32
      (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D1 (idx1 + 1) D1.size) L1 E1))
    (hF2 : FiledSame H n2 p (n1 + 7) (n1 + 9) pfsB S2 D2 idx2 L2 E2 1#32
      ((Array.replicate 10 .null).setIfInBounds 0 (.addr (n1 + 4))))
    (hmsz : 7 ≤ mfs.size) (hA1 : AddPre D1 idx1 L1 E1 MAX S1) (hA2 : AddPre D2 idx2 L2 E2 MAX S2)
    (hOf : OfReady H e0 cmp noh) (a1 : H.started 12763 = true) (a2 : H.started 2251 = true)
    (a3 : H.started 11886 = true) (a4 : H.started 3417 = true) (a5 : H.started 3582 = true)
    (a6 : H.started 3588 = true) (a7 : H.started 3424 = true) (a8 : H.started 2322 = true)
    (a9 : H.started 3745 = true) (a10 : H.started 3440 = true) (a11 : H.started 3467 = true)
    (hr : StringReady H) (hf : H.get? filt = some (.obj 12764 ffs)) (hc : H.get? cmp = some (.obj 2312 cfs))
    (hmo : H.mirrors.lookup (.arr (.cls 0)) = some mo)
    (hmt : H.mirrors.lookup (.cls 3742) = some mt) (hmu : H.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    OneReady2 H m filt n1 (n1 + 4) (n2 + 4) := by
  obtain ⟨k0, k1, k2⟩ := nameFacts hA1
  obtain ⟨v0, v1, v2⟩ := valFacts hA1
  obtain ⟨w0, w1, w2⟩ := valFacts hA2
  exact ⟨e0, cmp, noh, n1 + 6, n1 + 8, n1 + 1, n1 + 7, n1 + 9, n1 + 5, n2 + 5, mo, mt, mu, _, mfs, ffs, cfs, _, _, _, _, mc, _,
    1#32 + 1#32, hOf, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hr, hf, hc, g1m, hmsz, g1t, and15_lt _, g1n, g1name, k0, k1, k2,
    hF2.list, hF2.elems, by simp [Array.getElem?_setIfInBounds], by simp [Array.getElem?_setIfInBounds], by simp,
    g1value, v0, v1, v2, hF2.value, w0, w1, w2, hmo, hmt, hmu, hne⟩

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`resumeOrEndHeaders(input)`** (state `HEADER_FOUND_CR_LF_CR`) on an LF: the state becomes
    `FINISHED` (static 12), the headers `HttpHeaders.of(privateMap, ACCEPT_ALL)` — for a map with
    one entry of two values, an `HttpHeaders` with that field — and the map null; the buffer moves past the LF. -/
theorem resumeOrEndHeaders_lfSame (env : Env) {h : Heap} {p sbA m b hb filt k vs0 vs1 : Nat} {pfs vs' fs us : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {fin : Ref}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hfin : vs'[12]? = some (.ref fin))
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hO : OneReady2 h m filt k vs0 vs1) (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc : ubyte data (pos + off) = 10) (hpb : p ≠ b) :
    ∃ h' hh, Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      h'.get? p = some (.obj 12176 (((pfs.setIfInBounds 6 (.ref fin)).setIfInBounds 3 (.ref (.addr hh))).setIfInBounds 4
        (.ref .null))) ∧ OneHeader2 h' hh k vs0 vs1 ∧ (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧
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
  · refine oh3.frame (fun a o ha hno => ?_)
    have hap : a ≠ p := fun e => by rw [e, h3p] at ha; cases ha; exact hno _ rfl
    rw [get?_put_ne hap, get?_put_ne hap]; exact ha
  · refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [get?_put_ne (Ne.symm hpb), get?_put_ne (Ne.symm hpb), u3.objs b (by rw [s2]; exact get?_lt hB.obj) (by simp),
        e2, get?_put_ne (Ne.symm hpb), e1]
    · rw [get?_put_ne (Ne.symm nphb), get?_put_ne (Ne.symm nphb), u3.objs hb (by rw [s2]; exact get?_lt hB.fdata) (by simp),
        e2, get?_put_ne (Ne.symm nphb), e1, advanced, get?_put_ne hB.ne.symm]
  · simp only [Heap.put]; rw [u3.statics, st2.1]
  · simp only [Heap.put]; rw [u3.done, st2.2.1]
  · intro a ha hap hab
    rw [get?_put_ne hap, get?_put_ne hap, u3.objs a (by rw [s2]; exact ha) (by simp), k2 a ha hap hab]


open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **The second line, of the same name, and the end of the head**: as `fieldsTwo_runs`, but the
    second field's name is the first's (`hsame`): its value goes into the first's list, and the
    headers are an `HttpHeaders` with the one name and both values. -/
theorem fieldsSame_runs (env : Env) {h : Heap} {p sbA va b hb m e0 f loc cmp noh filt mo mt mu : Nat} {cs1 : List Nat}
    {pos lim off n2 idx1 L1 E1 idx2 L2 E2 : Nat} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64}
    {MAX mc : I32} {x7 x8 x9 x10 xcr fin : Ref}
    (hR : FieldReady h e0 f loc MAX) (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size)
    (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hx7 : vs[7]? = some (.ref x7)) (hx8 : vs[8]? = some (.ref x8)) (hx9 : vs[9]? = some (.ref x9))
    (hx10 : vs[10]? = some (.ref x10)) (h89 : x8 ≠ x9) (hx11 : vs[11]? = some (.ref xcr)) (hfin : vs[12]? = some (.ref fin))
    (hsb : SB h sbA va cs1) (hcs1 : cs1 ≠ [])
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hOf : OfReady h e0 cmp noh) (a1 : h.started 12763 = true) (a2 : h.started 2251 = true)
    (a3 : h.started 11886 = true) (a4 : h.started 3417 = true) (a5 : h.started 3582 = true)
    (a6 : h.started 3588 = true) (a7 : h.started 3424 = true) (a8 : h.started 2322 = true)
    (a9 : h.started 3745 = true) (a10 : h.started 3440 = true) (a11 : h.started 3467 = true)
    (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo)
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
    (hok2 : MaxOK MAX (grown S idx1 (E1 - L1)) (BitVec.ofNat 32 1)) (hlen2 : 1 + n2 < 16)
    (hM2 : (n2 : Int) ≤ (readMax MAX (grown S idx1 (E1 - L1)) 1).toInt)
    (hpre2 : ∀ D, Rep D (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) →
      AddPre D idx2 L2 E2 MAX (grown S idx1 (E1 - L1)))
    (hsame : ∀ D1 D2, Rep D1 cs1 → Rep D2 (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) →
      Specs.JDKSubstring.ranged D1 0 idx1 = Specs.JDKSubstring.ranged D2 0 idx2) :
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
        OneHeader2 g8 hh k1 (k1 + 4) (k2 + 4) ∧
        StrFields g8 k1 (k1 + 1) 0#32 (Specs.JDKSubstring.ranged D1 0 idx1) ∧
        StrFields g8 (k1 + 4) (k1 + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D1 (idx1 + 1) D1.size) L1 E1) ∧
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
    resumeOrSecondCR_char env hP hp4 hpsz hsb hcs1 hR hm hm2 hm4 hm5 hm6 hmsz hB (by omega) hc1 hx7
      ⟨npb, nbs, nbv, nhs, nhv⟩ hpre1 hok2
  have hA1 := hpre1 D1 hRep1
  have hso4 : ∀ c, g4.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st4]
  have P4 : Parser g4 p (h.size + 2) (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx1 (E1 - L1)))).setIfInBounds 6 (.ref x7)) (grown S idx1 (E1 - L1)) MAX vs := by
    refine ⟨g4p, ?_, ?_, ⟨ws, by rw [hso4]; exact hsp, hmax, D0, hD, hD0⟩, by rw [hso4]; exact hP.st⟩
    · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by omega)
    · rw [setIf_other (by decide)]; exact setIf_self (by simp; omega)
  have hr4 : SBReady g4 := hR.sb.of_statics st4 dn4
  -- (2) the rest of the second line, to its CR
  obtain ⟨g5, r5, af5, sb5, ⟨fs5, hB5⟩, s5, d5, o5, m5, -⟩ := readResumeHeader_runs (n := n2) env hr4 P4 hx8 sb4 hB4
    ⟨npb, nphb, by omega, by omega, by omega, by omega⟩ hline hcr (by omega) (by simp; omega) (by simpa using hM2)
  have P5 := P4.after af5 s5
  -- (3) its LF
  obtain ⟨g6, r6, af6, sb6, ⟨fs6, hB6⟩, s6, d6, o6, m6, -⟩ := resumeOrLF_lf env P5 (setIf_self (by simp; omega)) hx9 h89 hx10
    sb5 hB5 (by omega) (by rw [show pos + 1 + n2 + 1 + off = pos + n2 + 2 + off by omega]; exact hlf)
    ⟨npb, nphb, by omega, by omega⟩
  have P6 := P5.after af6 s6
  simp only [After] at af6
  simp only [setIf_twice] at P6 af6
  -- (4) the CR after it: the second field is filed, into the first's table
  have kHA6 : ∀ a, a ≠ p → a ≠ b → a ≠ h.size + 2 → a ≠ h.size + 3 → g6.get? a = HA.get? a := fun a hap hab h2 h3 => by
    rw [o6 a hap hab, o5 a hap hab h2 h3, g4k a hap h2 h3]
  have kh6 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → g6.get? a = h.get? a := fun a ha hap hab ham => by
    rw [o6 a hap hab, o5 a hap hab (by omega) (by omega), k4 a ha hap hab ham]
  have hR6 : FieldReady g6 e0 f loc MAX := hR.keep3 hP.obj hB.obj hm (s6.trans (s5.trans st4)) (d6.trans (d5.trans dn4)) kh6
  have hm6' : g6.get? m = some (.obj 3539 (mapAfter mfs (h.size + 4 + 6) mc)) := by
    rw [kHA6 m (Ne.symm npm) (Ne.symm nbm) (by omega) (by omega)]; exact filed1.map
  have htb6 : g6.get? (h.size + 4 + 6) = some (.rarr (.cls 3548) ((Array.replicate 16 .null).setIfInBounds
      (bucketOf D1 idx1) (.addr (h.size + 4 + 8)))) := by
    rw [kHA6 _ (by omega) (by omega) (by omega) (by omega)]; exact filed1.table
  have M2 : (mapAfter mfs (h.size + 4 + 6) mc)[2]? = some (.ref (.addr (h.size + 4 + 6))) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have M4 : (mapAfter mfs (h.size + 4 + 6) mc)[4]? = some (.int (0#32 + 1#32)) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have M5 : (mapAfter mfs (h.size + 4 + 6) mc)[5]? = some (.int (mc + 1#32)) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have M6 : (mapAfter mfs (h.size + 4 + 6) mc)[6]? = some (.int 12#32) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have hlnr : ∀ (D : Array I32) (idx : Nat), idx ≤ D.size →
      lineFrom (Specs.JDKSubstring.ranged D 0 idx) 0 (Specs.JDKSubstring.ranged D 0 idx).size = lineFrom D 0 idx := by
    intro D idx hle
    have hNs : (Specs.JDKSubstring.ranged D 0 idx).size = idx := by rw [ranged_size]; omega
    rw [hNs]; simp only [lineFrom]; apply List.map_congr_left; intro i hi
    simp only [List.mem_range] at hi; simp only [Nat.zero_add]
    rw [ubyte_ranged _ _ _ _ (by omega) hle]; simp
  have hA1l := hA1.lt
  have hVL6 : g6.get? (h.size + 4 + 7) = some (.obj 3417 (listOf 1#32 (h.size + 4 + 9) 1)) := by
    rw [kHA6 _ (by omega) (by omega) (by omega) (by omega)]; exact filed1.list
  have hA6 : g6.get? (h.size + 4 + 9) = some (.rarr (.cls 0) ((Array.replicate 10 .null).setIfInBounds 0 (.addr (h.size + 4 + 4)))) := by
    rw [kHA6 _ (by omega) (by omega) (by omega) (by omega)]; exact filed1.elems
  have hpre2' : ∀ D, Rep D ([ubyte data (pos + off)] ++ headerFrom data (pos + 1 + off) n2) →
      AddPre D idx2 L2 E2 MAX (grown S idx1 (E1 - L1)) ∧
      ((Array.replicate 16 Ref.null).setIfInBounds (bucketOf D1 idx1) (.addr (h.size + 4 + 8)))[
        ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom D 0 idx2))).toNat]? = some (.addr (h.size + 4 + 8)) ∧
      g6.get? (h.size + 4 + 8) = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom D 0 idx2)))
        (.addr (h.size + 4)) (.addr (h.size + 4 + 7)) .null)) ∧
      StrFields g6 (h.size + 4) (h.size + 4 + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx2) := by
    intro D hD
    have hD' : Rep D (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) := by simpa using hD
    have hAD := hpre2 D hD'
    have heqN := hsame D1 D hRep1 hD'
    have hline : lineFrom D1 0 idx1 = lineFrom D 0 idx2 := by
      rw [← hlnr D1 idx1 (by omega), ← hlnr D idx2 (by have := hAD.lt; omega), heqN]
    refine ⟨hAD, ?_, ?_, ?_⟩
    · rw [← hline]; exact Array.getElem?_setIfInBounds_self_of_lt (by rw [Array.size_replicate]; exact and15_lt _)
    · rw [kHA6 _ (by omega) (by omega) (by omega) (by omega), ← hline]; exact filed1.node
    · rw [← heqN]
      exact filed1.name.keep (by rw [kHA6 _ (by omega) (by omega) (by omega) (by omega)])
        (by rw [kHA6 _ (by omega) (by omega) (by omega) (by omega)])
  obtain ⟨g7, HA2, D2, r7, hRep2, filed2, eg7, ⟨fs7, hB7⟩, sb7, s7, d7, mi7, gr7, k7⟩ :=
    resumeOrSecondCR_crSame env P6 (by (repeat rw [setIf_other (by decide)]); exact hp4)
      (by simp; omega) sb6 (by simp) hR6 hm6' M2 M4 M6 (by decide) htb6 (by simp) hVL6 hA6 (by simp) (by simp) (by omega)
      hB6 (by omega) (by rw [show pos + 1 + n2 + 1 + 1 + off = pos + n2 + 3 + off by omega]; exact hcr2) hx11
      ⟨npb, by omega, by omega, by omega, by omega⟩ hpre2'
  have hRep2' : Rep D2 (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) := by simpa using hRep2
  have hA2 := hpre2 D2 hRep2'
  -- (5) what the last step needs: the field, its two values, the classes
  have kA2 : ∀ a, a ≠ p → g7.get? a = HA2.get? a := fun a hap => by rw [eg7, get?_put_ne hap]
  have fwd0 : ∀ a o, HA.get? a = some o → a ≠ p → a ≠ b → a ≠ h.size + 2 → a ≠ h.size + 3 → a ≠ h.size + 4 + 7 →
      a ≠ h.size + 4 + 9 → HA2.get? a = some o := by
    intro a o ha hap hab h2 h3 h7 h9
    have e6 : g6.get? a = some o := by rw [kHA6 a hap hab h2 h3]; exact ha
    rw [← kA2 a hap, k7 a (get?_lt e6) hap hab h7 h9]; exact e6
  have fwd1 : ∀ a o, HA.get? a = some o → h.size + 4 ≤ a → a ≠ h.size + 4 + 7 → a ≠ h.size + 4 + 9 → HA2.get? a = some o :=
    fun a o ha h4 h7 h9 => fwd0 a o ha (by omega) (by omega) (by omega) (by omega) h7 h9
  have sfw1 : ∀ {a va' : Nat} {dd : Array I32}, StrFields HA a va' 0#32 dd → h.size + 4 ≤ a → h.size + 4 ≤ va' →
      a ≠ h.size + 4 + 9 → va' ≠ h.size + 4 + 9 → StrFields HA2 a va' 0#32 dd := by
    intro a va' dd hf' h1 h2 h3 h4
    obtain ⟨ffs', fo, f0', f1'⟩ := hf'.obj
    exact ⟨⟨ffs', fwd1 a _ fo h1 (ne_obj fo filed1.list (by decide)) h3, f0', f1'⟩,
      fwd1 va' _ hf'.arr h2 (ne_iarr hf'.arr filed1.list) h4, hf'.coder01, hf'.small, hf'.even⟩
  have back : ∀ a o, h.get? a = some o → a ≠ p → a ≠ b → a ≠ m → HA2.get? a = some o := by
    intro a o ha hap hab ham
    have e6 : g6.get? a = some o := by rw [kh6 a (get?_lt ha) hap hab ham]; exact ha
    rw [← kA2 a hap, k7 a (get?_lt e6) hap hab (by have := get?_lt ha; omega) (by have := get?_lt ha; omega)]; exact e6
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
  have hO2 := oneReady2_of_filedSame (n1 := h.size + 4) (H := HA2)
    (fwd0 _ _ filed1.map (Ne.symm npm) (Ne.symm nbm) (by omega) (by omega) (by omega) (by omega))
    (fwd1 _ _ filed1.table (by omega) (by omega) (by omega))
    (fwd1 _ _ filed1.node (by omega) (by omega) (by omega)) (sfw1 filed1.name (by omega) (by omega) (by omega) (by omega))
    (sfw1 filed1.value (by omega) (by omega) (by omega) (by omega)) filed2 (by omega) hA1 hA2
    hOfA (by rw [stdA]; exact a1) (by rw [stdA]; exact a2) (by rw [stdA]; exact a3)
    (by rw [stdA]; exact a4) (by rw [stdA]; exact a5) (by rw [stdA]; exact a6) (by rw [stdA]; exact a7)
    (by rw [stdA]; exact a8) (by rw [stdA]; exact a9) (by rw [stdA]; exact a10) (by rw [stdA]; exact a11)
    (hR.sb.of_statics stA2 dnA2).str
    (back filt _ hf (ne_obj hf hP.obj (by decide)) (ne_obj hf hB.obj (by decide)) (ne_obj hf hm (by decide)))
    (back cmp _ hc (ne_obj hc hP.obj (by decide)) (ne_obj hc hB.obj (by decide)) (ne_obj hc hm (by decide)))
    (by rw [miA2]; exact hmo) (by rw [miA2]; exact hmt) (by rw [miA2]; exact hmu) hne
  have hbA2 : HA2.get? b = some (.obj 2935 fs7) := by rw [← kA2 b (Ne.symm npb)]; exact hB7.obj
  have hO7 := hO2.keep (h' := g7) (by rw [eg7]; rfl) (by rw [eg7]; rfl) (by rw [eg7]; rfl)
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
  obtain ⟨g8, hh, r8, g8p, oh, ⟨fs8, hB8⟩, s8, d8, k8⟩ := resumeOrEndHeaders_lfSame env P7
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
    have e5 : g5.get? a = some (.obj 12181 sfs) := by rw [o5 a hap hab (by omega) (by omega)]; exact e4
    have e6 : g6.get? a = some (.obj 12181 sfs) := by rw [o6 a hap hab]; exact e5
    have e7 : g7.get? a = some (.obj 12181 sfs) := by rw [kA2 a hap]; exact back a _ ha hap hab ham
    exact ⟨e4, e5, e6, e7, by rw [k8 a (get?_lt e7) hap hab]; exact e7⟩
  refine ⟨g4, g5, g6, g7, g8, r4, r5, r6, r7, r8, ⟨_, _, g4p, setIf_self (by simp; omega), hB4⟩,
    ⟨_, _, af5, setIf_self (by simp; omega), by rw [show pos + n2 + 2 = pos + 1 + n2 + 1 by omega]; exact hB5⟩,
    ⟨_, _, af6, setIf_self (by simp; omega), by rw [show pos + n2 + 3 = pos + 1 + n2 + 1 + 1 by omega]; exact hB6⟩,
    ⟨_, _, P7.obj, setIf_self (by simp; omega), by rw [show pos + n2 + 4 = pos + 1 + n2 + 1 + 1 + 1 by omega]; exact hB7⟩,
    st12181, _, hh, h.size + 4, g6.size + 4, D1, D2, g8p, ?_, ?_, ?_, ?_, ?_,
    hRep1, hRep2', oh, sfw8 (sfw1 filed1.name (by omega) (by omega) (by omega) (by omega)),
    sfw8 (sfw1 filed1.value (by omega) (by omega) (by omega) (by omega)), sfw8 filed2.value,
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
/-- **`parse(input)`** (virtual) on a whole head with **one name given twice**, from `INITIAL`: as
    `parse_twoFields`, but the second line's name is the first's (`hsame`). It returns true; the
    parser is `FINISHED` with the status line and code, no map, and as its headers an
    `HttpHeaders` with the one name and a `List12` of both values, in order (`OneHeader2`). -/
theorem parse_sameName (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu : Nat}
    {pos lim off n0 n n2 idx L E idx2 L2 E2 : Nat} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64} {MAX mc : I32}
    (hrD : DigitReady h) (hl : LitOK h) (hR : FieldReady h e0 f loc MAX)
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hOf : OfReady h e0 cmp noh) (a1 : h.started 12763 = true) (a2 : h.started 2251 = true)
    (a3 : h.started 11886 = true) (a4 : h.started 3417 = true) (a5 : h.started 3582 = true)
    (a6 : h.started 3588 = true) (a7 : h.started 3424 = true) (a8 : h.started 2322 = true)
    (a9 : h.started 3745 = true) (a10 : h.started 3440 = true) (a11 : h.started 3467 = true)
    (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo)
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
    -- the second field's line: its first character, n2 more, CR LF; then CR LF
    (hc1 : ubyte data (pos + n0 + n + 5 + off) ≠ 13 ∧ ubyte data (pos + n0 + n + 5 + off) ≠ 10 ∧ ubyte data (pos + n0 + n + 5 + off) ≠ 32 ∧
      ubyte data (pos + n0 + n + 5 + off) ≠ 9)
    (hline2 : ∀ i < n2, ubyte data (pos + n0 + n + 5 + 1 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + n + 5 + 1 + off + i) ≠ 10)
    (hcr2 : ubyte data (pos + n0 + n + 5 + 1 + off + n2) = 13) (hlf2 : ubyte data (pos + n0 + n + 5 + n2 + 2 + off) = 10)
    (hcr3 : ubyte data (pos + n0 + n + 5 + n2 + 3 + off) = 13) (hlf3 : ubyte data (pos + n0 + n + 5 + n2 + 4 + off) = 10)
    (hroom : pos + n0 + n + n2 + 9 < lim) (hn16 : n + 1 < 16)
    (hok : MaxOK MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1).toInt)
    (hfield : ∀ D, Rep D (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) → AddPre D idx L E MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)))
    (hok2 : MaxOK MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)) (BitVec.ofNat 32 1)) (hlen2 : 1 + n2 < 16)
    (hM2 : (n2 : Int) ≤ (readMax MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)) 1).toInt)
    (hfield2 : ∀ D, Rep D (ubyte data (pos + n0 + n + 5 + off) :: headerFrom data (pos + n0 + n + 5 + 1 + off) n2) → AddPre D idx2 L2 E2 MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)))
    (hsame : ∀ D1 D2, Rep D1 (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) → Rep D2 (ubyte data (pos + n0 + n + 5 + off) :: headerFrom data (pos + n0 + n + 5 + 1 + off) n2) →
      Specs.JDKSubstring.ranged D1 0 idx = Specs.JDKSubstring.ranged D2 0 idx2) :
    ∃ h' pf S1 va1 d1 hh k1 k2 D1 D2, Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.returned (some (.int (1#32 &&& 1#32))) h') ∧
      h'.get? p = some (.obj 12176 pf) ∧ pf[1]? = some (.ref (.addr S1)) ∧
      StrFields h' S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = lineFrom data (pos + off) n0 ∧
      pf[2]? = some (.int (BitVec.ofNat 32 (decVal (((lineFrom data (pos + off) n0).drop 9).take 3)))) ∧
      pf[3]? = some (.ref (.addr hh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = vs[12]? ∧
      Rep D1 (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) ∧ Rep D2 (ubyte data (pos + n0 + n + 5 + off) :: headerFrom data (pos + n0 + n + 5 + 1 + off) n2) ∧
      OneHeader2 h' hh k1 (k1 + 4) (k2 + 4) ∧
      StrFields h' k1 (k1 + 1) 0#32 (Specs.JDKSubstring.ranged D1 0 idx) ∧
      StrFields h' (k1 + 4) (k1 + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D1 (idx + 1) D1.size) L E) ∧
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
  have g5f : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 → c ≠ 2314 →
      H5.get? a = some (.obj c fs') := fun ha h1 h2 h3 =>
    kept5 _ _ ha (ne_obj ha hP.obj h1) (ne_obj ha hB.obj h2) (ne_obj ha sbo h3) (by intro e; rw [e, sbv] at ha; cases ha)
  rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 = pos + n0 + n + 5 by omega] at B5
  -- (8) the second field, and the end of the head
  obtain ⟨g4, g5, g6, g7, g8, r6, r7, r8, r9, r10, ⟨pf4, _, g4p, g4p6, B6⟩, ⟨pf5, _, g5p, g5p6, B7⟩, ⟨pf6, _, g6p, g6p6, B8⟩,
    ⟨pf7, _, g7p, g7p6, B9⟩, st12181, pf, hh, kn1, kn2, D1, D2, g8p, pf1, pf2, pf3, pf4', pf6', hRep1, hRep2, hTH, n1s, v1s,
    v2s, ⟨fs10, B10⟩, back8, st8⟩ := fieldsSame_runs (pos := pos + n0 + n + 5) (n2 := n2) env hR5 hP5
      (by simp only [Array.size_setIfInBounds, sz2]; omega)
      (by rw [setIf_other (by decide), f2_4, setIf_other (by decide), setIf_other (by decide)]; exact hp4)
      v7 v8 v9 v10 (by simpa using n89) v11 v12 sb5 (by simp) (by rw [sog]; exact hU) hU10 hOf5
      (by rw [stdg]; exact a1) (by rw [stdg]; exact a2) (by rw [stdg]; exact a3)
      (by rw [stdg]; exact a4) (by rw [stdg]; exact a5) (by rw [stdg]; exact a6) (by rw [stdg]; exact a7)
      (by rw [stdg]; exact a8) (by rw [stdg]; exact a9) (by rw [stdg]; exact a10) (by rw [stdg]; exact a11)
      (g5f hf (by decide) (by decide) (by decide)) (g5f hc (by decide) (by decide) (by decide))
      (by rw [mi5']; exact hmo) (by rw [mi5']; exact hmt) (by rw [mi5']; exact hmu) hne hm5' hm2 hm4 hm5 hm6 hmsz B5
      (by omega) hc1 hline2 hcr2 hlf2 hcr3 hlf3 ⟨npb, nbn, nbv', nhn, nhv'⟩ hfield hok2 hlen2 hM2 hfield2 hsame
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
    have e4' : H4.get? a = some o := by rw [o4 a hap hab han hav]; exact e3'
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
    hRep1, hRep2, hTH, n1s, v1s, v2s,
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


end Specs.HttpRepeat
