import Specs.HttpHeadOne
import GenHttp.Facts.java_lang_CharacterDataLatin1
import GenHttp.Facts.java_lang_Character
import GenHttp.Facts.java_lang_CharacterData
import GenHttp.Facts.java_lang_StringLatin1

/-! # A head with two header fields (issue #16, stage 3): the pieces

The second field's line goes into a map that already holds one entry: `HashMap.computeIfAbsent`
on a map with a table. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpTwo

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.HttpHeadOne

open Specs.JDKInteger (DigitReady decVal)

theorem mirrors_put (h : Heap) (a : Nat) (o : HeapObj) : (h.put a o).mirrors = h.mirrors := rfl

open GenHttp.java_util_HashMap in
/-- **`map.computeIfAbsent(key, k -> new ArrayList<>())`** through `Map`, on a `HashMap` that has a
    table of 16 (`size` below the threshold), for a `LATIN1` string key whose bucket is empty: a new
    list, in a new node at the head of that bucket; `modCount` and `size` one more. -/
theorem computeIfAbsent_more (env : Env) {h : Heap} {m a va f e0 tb : Nat} {data : Array I32}
    {fs mfs ffs : Array Value} {d : Array Ref} {mc sz thr : I32}
    (hr : StringReady h) (hA : h.started 5452 = true) (hB : h.started 2180 = true) (hM : h.started 3539 = true)
    (hN : h.started 3548 = true) (hP : h.started 12176 = true) (hL : ListReady h e0)
    (hf : StrFields h a va 0#32 data) (hobj : h.get? a = some (.obj 1 fs))
    (hf2 : fs[2]? = some (.int 0#32)) (hf3 : fs[3]? = some (.int 0#32))
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb))) (hm4 : mfs[4]? = some (.int sz))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int thr)) (hthr : BitVec.slt thr sz = false)
    (hmsz : 7 ≤ mfs.size)
    (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16)
    (hfl : h.get? f = some (.obj 12180 ffs))
    (hempty : d[((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom data 0 data.size))).toNat]? = some .null) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.interface 3636 19112) [.ref (.addr m), .ref (.addr a), .ref (.addr f)] h)
        (.returned (some (.ref (.addr h.size))) h') ∧
      h'.get? m = some (.obj 3539 ((mfs.setIfInBounds 5 (.int (mc + 1#32))).setIfInBounds 4 (.int (sz + 1#32)))) ∧
      h'.get? tb = some (.rarr (.cls 3548)
        (d.setIfInBounds ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom data 0 data.size))).toNat (.addr (h.size + 1)))) ∧
      h'.get? h.size = some (.obj 3417 #[.int 0#32, .ref (.addr e0), .int 0#32]) ∧
      h'.get? (h.size + 1) = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom data 0 data.size))) (.addr a)
        (.addr h.size) .null)) ∧
      h'.get? a = some (.obj 1 (hashed fs (hashFrom 0#32 (lineFrom data 0 data.size)))) ∧
      (∀ x < h.size, x ≠ m → x ≠ a → x ≠ tb → h'.get? x = h.get? x) ∧
      h'.size = h.size + 2 ∧ h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧
      h'.strings = h.strings := by
  obtain ⟨hk, ehk⟩ : ∃ y, y = hashFrom 0#32 (lineFrom data 0 data.size) := ⟨_, rfl⟩
  rw [← ehk] at hempty ⊢
  have hms := get?_lt hm
  have has := get?_lt hobj
  have hfs := get?_lt hfl
  have htbs := get?_lt htb
  have nma : m ≠ a := by intro e; rw [e, hobj] at hm; cases hm
  have nfa : f ≠ a := by intro e; rw [e, hobj] at hfl; cases hfl
  have nta : tb ≠ a := by intro e; rw [e, hobj] at htb; cases htb
  have ntm : tb ≠ m := by intro e; rw [e, hm] at htb; cases htb
  have hi := and15_lt (spread hk)
  -- (1) the key's hash is cached
  obtain ⟨h1, e1⟩ : ∃ x, x = h.put a (.obj 1 (hashed fs hk)) := ⟨_, rfl⟩
  have h1m : h1.get? m = some (.obj 3539 mfs) := by rw [e1, get?_put_ne nma]; exact hm
  have h1f : h1.get? f = some (.obj 12180 ffs) := by rw [e1, get?_put_ne nfa]; exact hfl
  have h1a : h1.get? a = some (.obj 1 (hashed fs hk)) := by rw [e1]; exact get?_put_self has
  have h1t : h1.get? tb = some (.rarr (.cls 3548) d) := by rw [e1, get?_put_ne nta]; exact htb
  have h1s : h1.size = h.size := by rw [e1, size_put]
  have hL1 : ListReady h1 e0 := by
    obtain ⟨ws, hsw, hw3, he0⟩ := hL
    have ne0a : e0 ≠ a := by intro e; rw [e, hobj] at he0; cases he0
    exact ⟨ws, by rw [e1]; exact hsw, hw3, by rw [e1, get?_put_ne ne0a]; exact he0⟩
  -- (2) the new list, at h.size
  obtain ⟨h2, e2⟩ : ∃ x, x = withNewList h1 e0 := ⟨_, rfl⟩
  have fr2 := (withNewList_frame h1 e0)
  have h2m : h2.get? m = some (.obj 3539 mfs) := by rw [e2, fr2.1.below m (by rw [h1s]; exact hms)]; exact h1m
  have h2t : h2.get? tb = some (.rarr (.cls 3548) d) := by rw [e2, fr2.1.below tb (by rw [h1s]; exact htbs)]; exact h1t
  have h2s : h2.size = h.size + 1 := by rw [e2, fr2.2, h1s]
  have h2L : h2.get? h.size = some (.obj 3417 #[.int 0#32, .ref (.addr e0), .int 0#32]) := by
    rw [e2, ← h1s]; exact withNewList_get h1 e0
  -- (3) the node, at h.size + 1
  obtain ⟨h3, e3⟩ : ∃ x, x = withNode h2 (spread hk) (.addr a) (.addr h.size) .null := ⟨_, rfl⟩
  have fr3 := withNode_frame h2 (spread hk) (.addr a) (.addr h.size) .null
  have h3m : h3.get? m = some (.obj 3539 mfs) := by rw [e3, fr3.1.below m (by rw [h2s]; omega)]; exact h2m
  have h3t : h3.get? tb = some (.rarr (.cls 3548) d) := by rw [e3, fr3.1.below tb (by rw [h2s]; omega)]; exact h2t
  have h3s : h3.size = h.size + 2 := by rw [e3, fr3.2, h2s]
  have h3N : h3.get? (h.size + 1) = some (.obj 3548 (nodeFields (spread hk) (.addr a) (.addr h.size) .null)) := by
    rw [e3, ← h2s]; exact withNode_get h2 _ _ _ _
  -- (4) into the table, (5) modCount, (6) size
  obtain ⟨h5, e5⟩ : ∃ x, x = h3.put tb (.rarr (.cls 3548) (d.setIfInBounds ((16#32 - 1#32) &&& spread hk).toNat
      (.addr (h.size + 1)))) := ⟨_, rfl⟩
  obtain ⟨h6, e6⟩ : ∃ x, x = h5.put m (.obj 3539 (mfs.setIfInBounds 5 (.int (mc + 1#32)))) := ⟨_, rfl⟩
  obtain ⟨h7, e7⟩ : ∃ x, x = h6.put m (.obj 3539 ((mfs.setIfInBounds 5 (.int (mc + 1#32))).setIfInBounds 4
      (.int (sz + 1#32)))) := ⟨_, rfl⟩
  have h5m : h5.get? m = some (.obj 3539 mfs) := by rw [e5, get?_put_ne (Ne.symm ntm)]; exact h3m
  have h6m : h6.get? m = some (.obj 3539 (mfs.setIfInBounds 5 (.int (mc + 1#32)))) := by
    rw [e6]; exact get?_put_self (by rw [e5, size_put, h3s]; omega)
  have h7m : h7.get? m = some (.obj 3539 ((mfs.setIfInBounds 5 (.int (mc + 1#32))).setIfInBounds 4 (.int (sz + 1#32)))) := by
    rw [e7]; exact get?_put_self (by rw [e6, e5, size_put, size_put, h3s]; omega)
  refine ⟨h7, ?_, h7m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_interface_of_select hm rfl rfl («computeIfAbsent».at_prog env) rfl
      ((«computeIfAbsent».correct _ _ _ _ h _).2 ?_)
    simp only [AReaches, «computeIfAbsent».step, «computeIfAbsent».step_b0,
      show decide (Ref.addr f = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b6]
    refine ARun.callRet (hash_runs env hr hA hB hM hf hobj hf2 hf3) rfl ?_
    rw [← ehk, ← e1]
    simp only [Heap.withField, Heap.withObj, h1m, hm4, hm6, RetTy.proj, hthr, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b20, Heap.withField, Heap.withObj, h1m, hm2, RetTy.proj,
      show decide (Ref.addr tb = Ref.null) = false by simp, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b25, Heap.withArrLen, h1t, hd,
      show decide ((BitVec.ofNat 32 16 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    have hnull : d.getD ((BitVec.ofNat 32 16 - 1#32) &&& spread hk).toNat Ref.null = Ref.null := by
      simp only [Array.getD_eq_getD_getElem?]; rw [show (BitVec.ofNat 32 16 : I32) = 16#32 from rfl, hempty]; rfl
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b36, Heap.withRArr, h1t, hd, inBounds_and15, Bool.cond_true,
      hnull, decide_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b99, Heap.withField, Heap.withObj, h1m, hm5, RetTy.proj]
    have hP1 : h1.started 12176 = true := by rw [e1]; exact hP
    refine ARun.callRet (apply_runs env h1f h1a hP1 hL1) rfl ?_
    rw [← e2, h1s]
    simp only [Heap.withField, Heap.withObj, h2m, hm5, RetTy.proj, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b114,
      show decide (Ref.addr h.size = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b118, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b128, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b139]
    have hN2 : h2.started 3548 = true := by rw [e2]; simp only [withNewList]; rw [e1]; exact hN
    refine ARun.callRet (newNode_runs env h2m hN2 (spread hk) (.addr a) (.addr h.size) .null) rfl ?_
    rw [← e3, h2s]
    simp only [Heap.withRArr, h3t, hd, inBounds_and15, Bool.cond_true, Heap.withAssignable, Heap.tyOf?,
      h3N, show (GenHttp.Prog env).subTy (.cls 3548) (.cls 3548) = true from rfl,
      show BitVec.slt (0#32 : I32) 7#32 = true by decide]
    rw [show (BitVec.ofNat 32 16 : I32) = 16#32 from rfl, ← e5]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b155, Heap.withObj, h5m]
    rw [← e6]
    simp only [Heap.withField, Heap.withObj, h6m, setIf_other (show 5 ≠ 4 by decide), hm4, RetTy.proj]
    rw [← e7]
    have hani : Runs (GenHttp.Prog env) (.invoke (.virtual 18341) [.ref (.addr m), .int 1#32] h7) (.returned none h7) := by
      refine runs_virtual_of_select h7m rfl («afterNodeInsertion».at_prog env) rfl
        ((«afterNodeInsertion».correct _ _ _ h7 _).2 ?_)
      simp only [AReaches, «afterNodeInsertion».step, «afterNodeInsertion».step_b0]
      exact ARun.halt
    exact ARun.callRet hani rfl ARun.halt
  · rw [e7, e6, get?_put_ne ntm, get?_put_ne ntm, e5, get?_put_self (by rw [h3s]; omega)]
  · rw [e7, e6, e5, get?_put_ne (by omega), get?_put_ne (by omega), get?_put_ne (by omega), e3,
      fr3.1.below _ (by rw [h2s]; omega), h2L]
  · rw [e7, e6, e5, get?_put_ne (by omega), get?_put_ne (by omega), get?_put_ne (by omega), h3N]
  · rw [e7, e6, e5, get?_put_ne (Ne.symm nma), get?_put_ne (Ne.symm nma), get?_put_ne (Ne.symm nta), e3,
      fr3.1.below _ (by rw [h2s]; omega), e2, fr2.1.below _ (by rw [h1s]; exact has), h1a]
  · intro x hx hxm hxa hxt
    rw [e7, e6, e5, get?_put_ne hxm, get?_put_ne hxm, get?_put_ne hxt, e3, fr3.1.below _ (by rw [h2s]; omega), e2,
      fr2.1.below _ (by rw [h1s]; exact hx), e1, get?_put_ne hxa]
  · rw [e7, e6, e5, size_put, size_put, size_put, h3s]
  · rw [e7, PipeIO.statics_put, e6, PipeIO.statics_put, e5, PipeIO.statics_put, e3, fr3.1.statics, e2, fr2.1.statics, e1, PipeIO.statics_put]
  · rw [e7, done_put', e6, done_put', e5, done_put', e3, fr3.1.done, e2, fr2.1.done, e1, done_put']
  · rw [e7, mirrors_put, e6, mirrors_put, e5, mirrors_put, e3, fr3.1.mirrors, e2, fr2.1.mirrors, e1, mirrors_put]
  · rw [e7, e6, e5]
    show h3.strings = h.strings
    rw [e3, fr3.1.strings, e2, fr2.1.strings, e1]; rfl

/-- What `addHeaderFromString` leaves when the map already had an entry: the parser's size, the
    map's counts, the table with a new node in the new field's bucket, the name (at `n`), the new
    list (at `n + 6`) with the value (at `n + 4`) in its new array (at `n + 8`). -/
structure Filed2 (h' : Heap) (n p m tb : Nat) (pfs mfs : Array Value) (mc sz : I32) (S : I64) (D : Array I32)
    (idx L E : Nat) (d : Array Ref) : Prop where
  parser : h'.get? p = some (.obj 12176 (pfs.setIfInBounds 5 (.long (grown S idx (E - L)))))
  map : h'.get? m = some (.obj 3539 ((mfs.setIfInBounds 5 (.int (mc + 1#32))).setIfInBounds 4 (.int (sz + 1#32))))
  table : h'.get? tb = some (.rarr (.cls 3548) (d.setIfInBounds
    ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom D 0 idx))).toNat (.addr (n + 7))))
  node : h'.get? (n + 7) = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom D 0 idx))) (.addr n) (.addr (n + 6)) .null))
  name : StrFields h' n (n + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx)
  list : h'.get? (n + 6) = some (.obj 3417 #[.int 1#32, .ref (.addr (n + 8)), .int 1#32])
  elems : h'.get? (n + 8) = some (.rarr (.cls 0) ((Array.replicate 10 .null).setIfInBounds 0 (.addr (n + 4))))
  value : StrFields h' (n + 4) (n + 5) 0#32
    (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`addHeaderFromString(line)`** on a header line `name: value` and a parser whose map already
    has a table (with room, and the name's bucket empty): as `addHeaderFromString_runs`, but the
    field goes into the existing table. -/
theorem addHeaderFromString_more (env : Env) {h : Heap} {p m s sva e0 f loc tb : Nat} {MAX : I32} {S : I64} {mc sz thr : I32}
    {pfs mfs : Array Value} {D : Array I32} {idx L E : Nat} {d : Array Ref}
    (hR : FieldReady h e0 f loc MAX)
    (hp : h.get? p = some (.obj 12176 pfs)) (hp4 : pfs[4]? = some (.ref (.addr m))) (hp5 : pfs[5]? = some (.long S))
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb))) (hm4 : mfs[4]? = some (.int sz))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int thr)) (hthr : BitVec.slt thr sz = false)
    (hmsz : 7 ≤ mfs.size) (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16)
    (hempty : d[((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom D 0 idx))).toNat]? = some .null)
    (hs : StrFields h s sva 0#32 D) (hbv : ByteVals D)
    (hcolon : ubyte D idx = 58) (hidx : 1 ≤ idx) (hidxn : idx + 1 < D.size)
    (hname : ∀ i < idx, ubyte D i ∈ tchars ∧ NoCap (ubyte D i))
    (hcut : Cut (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) (hL : 1 ≤ L)
    (hval : ∀ i, L ≤ i → i < E → vchar (ubyte D (idx + 1 + i)))
    (hok : BitVec.sle MAX 0#32 = true ∨ BitVec.sle (lcmpVal (grown S idx (E - L)) (BitVec.signExtend 64 MAX)) 0#32 = true) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «addHeaderFromString».id) [.ref (.addr p), .ref (.addr s)] h)
      (.returned none h') ∧ Filed2 h' h.size p m tb pfs mfs mc sz S D idx L E d ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ x, x < h.size → x ≠ p → x ≠ m → x ≠ tb → h'.get? x = h.get? x) := by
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
  -- (6) the map
  have htbs := get?_lt htb
  have ntp : tb ≠ p := by intro e; rw [e, hp] at htb; cases htb
  have htbD : hD.get? tb = some (.rarr (.cls 3548) d) := by
    rw [eD, get?_put_ne ntp, frC.below tb (by rw [hszB, hszA]; omega), frB.below tb (by rw [hszA]; omega),
      frA.below tb htbs]; exact htb
  have hNl0 : lineFrom (Specs.JDKSubstring.ranged D 0 idx) 0 (Specs.JDKSubstring.ranged D 0 idx).size = lineFrom D 0 idx := by
    rw [hNs]; simp only [lineFrom]; apply List.map_congr_left; intro i hi
    simp only [List.mem_range] at hi; simp only [Nat.zero_add]; exact hNu i hi
  have hP12 : hD.started 12176 = true := by
    rw [started_of hsD hdD]; simp [Heap.started, hws]
  obtain ⟨hE, hcia, hEm, hEtab, hEL, hEN, hEname, hEkeep, hEs, hEst, hEd, hEmi, hEstr⟩ :=
    computeIfAbsent_more env hRD.sb.str hRD.arrays hRD.byte hRD.hashMap hRD.node hP12 hRD.list hfAD hnobj hn2 hn3
      hmD hm2 hm4 hm5 hm6 hthr hmsz htbD hd hfo (by rw [hNl0]; exact hempty)
  -- (7) the value into the new list
  obtain ⟨vfs, hvobj, _⟩ := hfCD.obj
  have hvE : hE.get? hB.size = some (.obj 1 vfs) := by
    rw [hEkeep _ (by rw [hszD, hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega)]
    exact hvobj
  have hLE : ListReady hE e0 := by
    obtain ⟨lws, hlw, hlw3, he0⟩ := hRD.list
    have he0s := get?_lt he0
    refine ⟨lws, by simp only [Heap.staticsOf?, hEst] at hlw ⊢; exact hlw, hlw3, ?_⟩
    rw [hEkeep _ he0s (by intro e; rw [e, hmD] at he0; cases he0) (by intro e; rw [e, hnobj] at he0; cases he0)
      (by intro e; rw [e, htbD] at he0; simp at he0)]
    exact he0
  have hMathE : hE.started 2251 = true := by rw [started_of hEst hEd]; exact hRD.sb.math
  have hadd := add_empty env hLE hMathE (b := hD.size) (mc := 0#32) (by rw [hEL]; rfl) hvE
  -- the run
  have hFiled : Filed2 (addedHeap (hE.put hD.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) hD.size hB.size e0
      (0#32 + 1#32)) h.size p m tb pfs mfs mc sz S D idx L E d := by
    have hEs' : hE.size = h.size + 8 := by rw [hEs, hszD]
    have hE's : (hE.put hD.size (.obj 3417 (emptyList (0#32 + 1#32) e0))).size = h.size + 8 := by rw [size_put, hEs']
    have hLs : hD.size < (hE.put hD.size (.obj 3417 (emptyList (0#32 + 1#32) e0))).size := by rw [hE's, hszD]; omega
    have keepF : ∀ x, x < hE.size → x ≠ hD.size →
        (addedHeap (hE.put hD.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) hD.size hB.size e0
          (0#32 + 1#32)).get? x = hE.get? x := by
      intro x hx hxL
      rw [addedHeap_get_ne hxL (by rw [size_put]; exact hx), get?_put_ne hxL]
    have keepD : ∀ x, x < hD.size → x ≠ m → x ≠ h.size → x ≠ tb →
        (addedHeap (hE.put hD.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) hD.size hB.size e0
          (0#32 + 1#32)).get? x = hD.get? x := by
      intro x hx hxm hxn hxt
      rw [keepF x (by rw [hEs]; omega) (by omega), hEkeep x hx hxm hxn hxt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [keepD p (by rw [hszD]; omega) npm (by omega) (Ne.symm ntp)]; exact hpD
    · rw [keepF m (by rw [hEs']; omega) (by rw [hszD]; omega), hEm]
    · rw [keepF tb (by rw [hEs']; omega) (by rw [hszD]; omega), hEtab, hNl0, hszD]
    · rw [show h.size + 7 = hD.size + 1 by rw [hszD], keepF _ (by rw [hEs']; omega) (by omega), hEN, hNl0, hszD]
    · obtain ⟨fs, hfo, hf0, hf1⟩ := hfAD.obj
      rw [hnobj] at hfo; cases hfo
      refine ⟨⟨hashed nfs (hashFrom 0#32 (lineFrom (Specs.JDKSubstring.ranged D 0 idx) 0
        (Specs.JDKSubstring.ranged D 0 idx).size)), ?_, by rw [hashed_0]; exact hf0, by rw [hashed_1]; exact hf1⟩,
        ?_, hfAD.coder01, hfAD.small, hfAD.even⟩
      · rw [keepF _ (by rw [hEs']; omega) (by rw [hszD]; omega)]; exact hEname
      · rw [keepD _ (by rw [hszD]; omega) (by omega) (by omega) (by omega)]; exact hfAD.arr
    · rw [show h.size + 6 = hD.size by rw [hszD], addedHeap_get_b hLs, hE's]; rfl
    · rw [show h.size + 8 = (hE.put hD.size (.obj 3417 (emptyList (0#32 + 1#32) e0))).size by rw [hE's],
        addedHeap_get_arr hLs, hszB']
    · rw [show h.size + 4 = hB.size by rw [hszB'], show h.size + 5 = hB.size + 1 by rw [hszB']]
      refine hfCD.keep ?_ ?_
      · rw [keepD _ (by rw [hszD, hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega)]
      · rw [keepD _ (by rw [hszD, hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega)]
  have hEs'' : hE.size = h.size + 8 := by rw [hEs, hszD]
  refine ⟨addedHeap (hE.put hD.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) hD.size hB.size e0 (0#32 + 1#32),
    runs_special («addHeaderFromString».at_prog env) rfl ((«addHeaderFromString».correct _ _ _ h _).2 ?_), hFiled,
    ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simp only [addedHeap]; show hE.statics = h.statics; rw [hEst, hsD]
  · simp only [addedHeap]; show hE.done = h.done; rw [hEd, hdD]
  · simp only [addedHeap]; show hE.mirrors = h.mirrors
    rw [hEmi, eD]; show hC.mirrors = h.mirrors; rw [frC.mirrors, frB.mirrors, frA.mirrors]
  · simp only [addedHeap, size_put, size_alloc]; omega
  · intro x hx hxp hxm hxt
    rw [addedHeap_get_ne (by rw [hszD]; omega) (by rw [size_put]; omega), get?_put_ne (by rw [hszD]; omega),
      hEkeep x (by rw [hszD]; omega) hxm (by omega) hxt, eD, get?_put_ne hxp, frC.below x (by rw [hszB']; omega),
      frB.below x (by rw [hszA]; omega), frA.below x hx]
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
  simp only [Heap.withObj, hpC]
  rw [← eD]
  simp only [Heap.withField, Heap.withObj, hpD, hpD4, RetTy.proj]
  obtain ⟨cs, hcs, hcs15⟩ := hRD.locale
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hcs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs, hcs15, RetTy.proj]
  refine ARun.callRet hlow rfl ?_
  refine ARun.callRet hmake rfl ?_
  refine ARun.callRet hcia rfl ?_
  simp only [Heap.withAssignable, Heap.tyOf?, hEL, show (GenHttp.Prog env).subTy (.cls 3417) (.cls 3622) = true from rfl,
    Bool.cond_true]
  rw [hszB'] at hadd
  exact ARun.callRet hadd rfl ARun.halt


/-- **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on the first character of the next
    field's line (not CR, LF, space or tab), with the previous field's line `cs` in the builder
    and the parser's map new: the previous line is filed (`addHeaderFromString`), a new builder
    gets the character, the state becomes `HEADER` (static 7); the buffer moves past it. -/
theorem resumeOrSecondCR_char (env : Env) {h : Heap} {p sbA va b hb m e0 f loc : Nat} {cs : List Nat}
    {pfs vs' fs mfs : Array Value} {S : I64} {MAX mc : I32} {pos lim off : Nat} {data : Array I32} {xh : Ref}
    {idx L E : Nat}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hpsz : 7 ≤ pfs.size)
    (hsb : SB h sbA va cs) (hne : cs ≠ [])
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
  have hsb1 : SB h1 sbA va cs := hsb.frame (k1 sbA (Ne.symm nbs)) (k1 va (Ne.symm nbv))
  have hr1 : SBReady h1 := hR.sb.of_statics (by rw [e1]; rfl) (by rw [e1]; rfl)
  -- (2) the previous line: sb.toString()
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
    refine ARun.callRet (sb_length (sbProg_http env) hsb1 9767 (sbProg_http env).sbLengthSel) rfl ?_
    have hl0 : 0 < cs.length := by cases cs with | nil => exact absurd rfl hne | cons _ _ => simp
    simp only [show BitVec.sle (BitVec.ofNat 32 cs.length) 0#32 = false by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, Specs.JDKBuffer.sle_ofNat' _ _ (by have := hsb.short; omega) (by omega)];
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

/-- **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on a CR, with the field's line `cs`
    in the builder and the parser's map new: the line is filed (`addHeaderFromString`), the
    builder is a new one, the state becomes `HEADER_FOUND_CR_LF_CR` (static 11); the buffer moves
    past the CR. -/
theorem resumeOrSecondCR_cr2 (env : Env) {h : Heap} {p sbA va b hb m e0 f loc tb : Nat} {cs : List Nat}
    {pfs vs' fs mfs : Array Value} {S : I64} {MAX mc sz thr : I32} {pos lim off : Nat} {data : Array I32} {xcr : Ref}
    {idx L E : Nat} {d : Array Ref}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hpsz : 7 ≤ pfs.size)
    (hsb : SB h sbA va cs) (hne : cs ≠ [])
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
  have hsb1 : SB h1 sbA va cs := hsb.frame (k1 sbA (Ne.symm nbs)) (k1 va (Ne.symm nbv))
  have hr1 : SBReady h1 := hR.sb.of_statics (by rw [e1]; rfl) (by rw [e1]; rfl)
  -- (2) sb.toString()
  obtain ⟨H2, D, hts, hsf2, hu, fr2, hsz2, hbytes⟩ := sb_toString (sbProg_http env) hr1 hsb1 hne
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

/-- `Character.toUpperCase` of a character of a name without capitals: `a`–`z` up, the rest as is. -/
def upc (c : Nat) : Nat := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c

theorem tchar_cases : ∀ c ∈ tchars, NoCap c → c < 97 ∨ (97 ≤ c ∧ c ≤ 122) ∨ c = 124 ∨ c = 126 := by
  intro c hc hn; have : ∀ x ∈ tchars, x < 97 ∨ (97 ≤ x ∧ x ≤ 122) ∨ x = 124 ∨ x = 126 := by decide
  exact this c hc

/-- **`CharacterDataLatin1.toUpperCase(c)`** for a character of a name without capitals. -/
theorem upper_runs (env : Env) {h : Heap} {ia : Nat} {fs : Array Value} {c : Nat} (hia : h.get? ia = some (.obj 2194 fs))
    (hc : c ∈ tchars) (hn : NoCap c) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 8648) [.ref (.addr ia), .int (BitVec.ofNat 32 c)] h)
      (.returned (some (.int (BitVec.ofNat 32 (upc c)))) h) := by
  have h128 : c < 128 := hn.1
  refine runs_virtual_of_select hia rfl (GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».at_prog env) rfl ((GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b0]
  rcases tchar_cases c hc hn with hlt | ⟨h1, h2⟩ | rfl | rfl
  · have : BitVec.sle (97#32 : I32) (BitVec.ofNat 32 c) = false := by
      have key : ∀ x : Fin 97, BitVec.sle (97#32 : I32) (BitVec.ofNat 32 x.val) = false := by decide
      exact key ⟨c, hlt⟩
    simp only [this, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b3, upc, show ¬(97 ≤ c ∧ c ≤ 122) by omega, if_false]
    exact ARun.halt
  · have key : ∀ x : Fin 128, 97 ≤ x.val → x.val ≤ 122 → BitVec.sle (97#32 : I32) (BitVec.ofNat 32 x.val) = true ∧
        BitVec.sle ((BitVec.ofNat 32 x.val : I32) &&& 223#32) 90#32 = true ∧
        ((BitVec.ofNat 32 x.val : I32) &&& 223#32) = BitVec.ofNat 32 (x.val - 32) := by decide
    obtain ⟨k1, k2, k3⟩ := key ⟨c, h128⟩ h1 h2
    simp only [k1, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b5, k2, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b21, k3, upc, show 97 ≤ c ∧ c ≤ 122 from ⟨h1, h2⟩, and_self, if_true]
    exact ARun.halt
  · simp only [show BitVec.sle (97#32 : I32) (BitVec.ofNat 32 124) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b5, show BitVec.sle ((BitVec.ofNat 32 124 : I32) &&& 223#32) 90#32 = false by decide,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b12, show BitVec.slt ((BitVec.ofNat 32 124 : I32) &&& 223#32) 192#32 = true by decide,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b23, show decide ((BitVec.ofNat 32 124 : I32) = 255#32) = false by decide, Bool.not_false,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b28, show decide ((BitVec.ofNat 32 124 : I32) = 181#32) = false by decide, Bool.not_false,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b33, upc]
    exact ARun.halt
  · simp only [show BitVec.sle (97#32 : I32) (BitVec.ofNat 32 126) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b5, show BitVec.sle ((BitVec.ofNat 32 126 : I32) &&& 223#32) 90#32 = false by decide,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b12, show BitVec.slt ((BitVec.ofNat 32 126 : I32) &&& 223#32) 192#32 = true by decide,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b23, show decide ((BitVec.ofNat 32 126 : I32) = 255#32) = false by decide, Bool.not_false,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b28, show decide ((BitVec.ofNat 32 126 : I32) = 181#32) = false by decide, Bool.not_false,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«toUpperCase».step_b33, upc]
    exact ARun.halt

/-- `CharacterDataLatin1.toLowerCase` below 128: capitals down, the rest as is. -/
def lowc (u : Nat) : Nat := if u < 65 then u else if u ||| 32 ≤ 122 then u ||| 32 else u

theorem lower_runs (env : Env) {h : Heap} {ia : Nat} {fs : Array Value} {u : Nat} (hia : h.get? ia = some (.obj 2194 fs))
    (hu : u < 128) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 8479) [.ref (.addr ia), .int (BitVec.ofNat 32 u)] h)
      (.returned (some (.int (BitVec.ofNat 32 (lowc u)))) h) := by
  have key : ∀ x : Fin 128,
      BitVec.sle (65#32 : I32) (BitVec.ofNat 32 x.val) = decide (65 ≤ x.val) ∧
      BitVec.sle ((BitVec.ofNat 32 x.val : I32) ||| 32#32) 122#32 = decide (x.val ||| 32 ≤ 122) ∧
      ((BitVec.ofNat 32 x.val : I32) ||| 32#32) = BitVec.ofNat 32 (x.val ||| 32) ∧
      BitVec.slt ((BitVec.ofNat 32 x.val : I32) ||| 32#32) 224#32 = true := by decide
  obtain ⟨k1, k2, k3, k4⟩ := key ⟨u, hu⟩
  refine runs_virtual_of_select hia rfl (GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».at_prog env) rfl ((GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b0, k1]
  by_cases h65 : 65 ≤ u
  · simp only [h65, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b5, k2]
    by_cases h122 : u ||| 32 ≤ 122
    · simp only [h122, decide_true, Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b21, k3, lowc, show ¬ u < 65 by omega, h122, if_true, if_false]
      exact ARun.halt
    · simp only [h122, decide_false, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b12, k4, Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b23, lowc, show ¬ u < 65 by omega, h122, if_false]
      exact ARun.halt
  · simp only [h65, decide_false, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b3, lowc, show u < 65 by omega, if_true]
    exact ARun.halt

/-- The instance `CharacterDataLatin1.instance` (static 2 of class 2194). -/
def LatinReady (h : Heap) (ia : Nat) : Prop :=
  h.started 2183 = true ∧ h.started 2194 = true ∧
  ∃ vs fs, h.staticsOf? 2194 = some vs ∧ vs[2]? = some (.ref (.addr ia)) ∧ h.get? ia = some (.obj 2194 fs)

/-- **`Character.toLowerCase(char)`** below 128. -/
theorem charLower_runs (env : Env) {h : Heap} {ia : Nat} (hL : LatinReady h ia) {u : Nat} (hu : u < 128) :
    Calls (GenHttp.Prog env) 2183 8446 [.int (BitVec.ofNat 32 u)] h (.returned (some (.int (BitVec.ofNat 32 (lowc u)))) h) := by
  obtain ⟨hC, hD, vs, fs, hvs, hv2, hia⟩ := hL
  have hlow : lowc u < 128 := by
    have key : ∀ x : Fin 128, lowc x.val < 128 := by decide
    exact key ⟨u, hu⟩
  have hof : Calls (GenHttp.Prog env) 2188 8478 [.int (BitVec.ofNat 32 u)] h (.returned (some (.ref (.addr ia))) h) := by
    rw [GenHttp.java_lang_CharacterData.«of».calls_iff env _ h]
    have hsh : ((BitVec.ofNat 32 u : I32) >>> (8#32 &&& 31#32)) = 0#32 := by
      have key : ∀ x : Fin 128, ((BitVec.ofNat 32 x.val : I32) >>> (8#32 &&& 31#32)) = 0#32 := by decide
      exact key ⟨u, hu⟩
    simp only [AReaches, GenHttp.java_lang_CharacterData.«of».step, GenHttp.java_lang_CharacterData.«of».step_b0, hsh, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterData.«of».step, GenHttp.java_lang_CharacterData.«of».step_b4]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hD) ?_
    simp only [Heap.withStatic, Heap.withStatics, hvs, hv2, RetTy.proj]
    exact ARun.halt
  have hI : Calls (GenHttp.Prog env) 2183 8447 [.int (BitVec.ofNat 32 u)] h (.returned (some (.int (BitVec.ofNat 32 (lowc u)))) h) := by
    rw [GenHttp.java_lang_Character.«toLowerCase_I_I».calls_iff env _ h hC]
    simp only [AReaches, GenHttp.java_lang_Character.«toLowerCase_I_I».step, GenHttp.java_lang_Character.«toLowerCase_I_I».step_b0]
    refine ARun.callRet hof rfl ?_
    exact ARun.callRet (lower_runs env hia hu) rfl ARun.halt
  rw [GenHttp.java_lang_Character.«toLowerCase_C_C».calls_iff env _ h hC]
  simp only [AReaches, GenHttp.java_lang_Character.«toLowerCase_C_C».step, GenHttp.java_lang_Character.«toLowerCase_C_C».step_b0]
  refine ARun.callRet hI rfl ?_
  have key : ∀ x : Fin 128, BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16
      (BitVec.ofNat 32 x.val : I32)))) = BitVec.ofNat 32 x.val := by decide
  rw [key ⟨lowc u, hlow⟩]
  exact ARun.halt

theorem char_of_and255 (x : I32) :
    BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16 (x &&& 255#32)))) =
      BitVec.ofNat 32 (x.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (255 % 2 ^ 32 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **`StringLatin1.getChar(value, k)`**: the `k`-th byte, unsigned. -/
theorem getChar_runs (env : Env) {h : Heap} {a : Nat} {d : Array I32} (hL : h.started 2318 = true)
    (ha : h.get? a = some (.iarr .byte d)) {k : Nat} (hk : k < d.size) (hsz : d.size < 2 ^ 31) :
    Calls (GenHttp.Prog env) 2318 9819 [.ref (.addr a), .int (BitVec.ofNat 32 k)] h
      (.returned (some (.int (BitVec.ofNat 32 (ubyte d k)))) h) := by
  rw [GenHttp.java_lang_StringLatin1.«getChar».calls_iff env _ _ h hL]
  simp only [AReaches, GenHttp.java_lang_StringLatin1.«getChar».step, GenHttp.java_lang_StringLatin1.«getChar».step_b0, Heap.withIArr, ha, isByteKind, Bool.cond_true,
    inBounds_ofNat k d.size hk hsz, show (BitVec.ofNat 32 k : I32).toNat = k by simp [BitVec.toNat_ofNat]; omega,
    char_of_and255]
  exact ARun.halt

/-- **`Math.min(a, b)`**. -/
theorem min_runs (env : Env) {h : Heap} (hM : h.started 2251 = true) (a b : I32) :
    Calls (GenHttp.Prog env) 2251 9209 [.int a, .int b] h (.returned (some (.int (bif BitVec.slt b a then b else a))) h) := by
  rw [GenHttp.java_lang_Math.«min_II_I».calls_iff env _ _ h hM]
  simp only [AReaches, GenHttp.java_lang_Math.«min_II_I».step, GenHttp.java_lang_Math.«min_II_I».step_b0]
  cases hb : BitVec.slt b a
  · simp only [Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_Math.«min_II_I».step, GenHttp.java_lang_Math.«min_II_I».step_b3]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_Math.«min_II_I».step, GenHttp.java_lang_Math.«min_II_I».step_b6]
    exact ARun.halt
  · simp only [Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_Math.«min_II_I».step, GenHttp.java_lang_Math.«min_II_I».step_b5]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_Math.«min_II_I».step, GenHttp.java_lang_Math.«min_II_I».step_b6]
    exact ARun.halt

theorem lowc_upc : ∀ c ∈ tchars, NoCap c → lowc (upc c) = c := by
  have : ∀ c ∈ tchars, ¬(65 ≤ c ∧ c ≤ 90) → lowc (upc c) = c := by decide
  exact fun c hc hn => this c hc hn.2

theorem upc_lt : ∀ c ∈ tchars, upc c < 128 := by decide

theorem upc_inj {c1 c2 : Nat} (h1 : c1 ∈ tchars) (h2 : c2 ∈ tchars) (n1 : NoCap c1) (n2 : NoCap c2)
    (he : upc c1 = upc c2) : c1 = c2 := by
  rw [← lowc_upc c1 h1 n1, ← lowc_upc c2 h2 n2, he]

theorem raw_of_ubyte {d1 d2 : Array I32} (b1 : ByteVals d1) (b2 : ByteVals d2) {i : Nat} (h1 : i < d1.size) (h2 : i < d2.size)
    (hu : ubyte d1 i = ubyte d2 i) : d1.getD i 0#32 = d2.getD i 0#32 := by
  have x1 := b1 (d1.getD i 0#32) (by simp [Array.getD, h1])
  have x2 := b2 (d2.getD i 0#32) (by simp [Array.getD, h2])
  rw [← x1, ← x2]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  exact hu

theorem min_ofNat {n1 n2 : Nat} (h1 : n1 < 2 ^ 31) (h2 : n2 < 2 ^ 31) :
    (bif BitVec.slt (BitVec.ofNat 32 n2 : I32) (BitVec.ofNat 32 n1) then BitVec.ofNat 32 n2 else BitVec.ofNat 32 n1) =
      BitVec.ofNat 32 (min n1 n2) := by
  have : BitVec.slt (BitVec.ofNat 32 n2 : I32) (BitVec.ofNat 32 n1) = decide (n2 < n1) := by
    rw [BitVec.slt_eq_decide, toInt_ofNat_small h2, toInt_ofNat_small h1]; simp
  rw [this]; by_cases h : n2 < n1
  · simp [h]; congr 1; omega
  · simp [h]; congr 1; omega

/-- **`StringLatin1.compareToCI(v1, v2)`** of two names without capitals (bytes of `tchar`s), equal
    up to `k0` and different there: the difference of their characters at `k0`. -/
theorem compareToCI_diff (env : Env) {h : Heap} {a1 a2 ia k0 : Nat} {d1 d2 : Array I32}
    (hL : h.started 2318 = true) (hM : h.started 2251 = true) (hLR : LatinReady h ia)
    (h1 : h.get? a1 = some (.iarr .byte d1)) (h2 : h.get? a2 = some (.iarr .byte d2)) (b1 : ByteVals d1) (b2 : ByteVals d2)
    (s1 : d1.size < 2 ^ 31) (s2 : d2.size < 2 ^ 31) (k1 : k0 < d1.size) (k2 : k0 < d2.size)
    (heq : ∀ i < k0, ubyte d1 i = ubyte d2 i) (hdiff : ubyte d1 k0 ≠ ubyte d2 k0)
    (t1 : ubyte d1 k0 ∈ tchars) (t2 : ubyte d2 k0 ∈ tchars) (n1 : NoCap (ubyte d1 k0)) (n2 : NoCap (ubyte d2 k0)) :
    Calls (GenHttp.Prog env) 2318 9812 [.ref (.addr a1), .ref (.addr a2)] h
      (.returned (some (.int (BitVec.ofNat 32 (ubyte d1 k0) - BitVec.ofNat 32 (ubyte d2 k0)))) h) := by
  obtain ⟨hC, hD, vs, fs, hvs, hv2, hia⟩ := hLR
  have lim : k0 < min d1.size d2.size := by omega
  -- the loop, from k up to k0
  have loop : ∀ m k (l6 l7 : Value), k + m = k0 →
      AReaches (GenHttp.Prog env) (GenHttp.java_lang_StringLatin1.«compareToCI».step (GenHttp.Prog env))
        (.b12 (.addr a1) (.addr a2) (BitVec.ofNat 32 d1.size) (BitVec.ofNat 32 d2.size)
          (BitVec.ofNat 32 (min d1.size d2.size)) (BitVec.ofNat 32 k) l6 l7) h
        (.returned (some (.int (BitVec.ofNat 32 (ubyte d1 k0) - BitVec.ofNat 32 (ubyte d2 k0)))) h) := by
    intro m
    induction m with
    | zero =>
      intro k l6 l7 hk; simp only [Nat.add_zero] at hk; subst hk
      simp only [AReaches, GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b12, Specs.JDKBuffer.sle_ofNat' (min d1.size d2.size) k (by omega) (by omega),
        show decide (min d1.size d2.size ≤ k) = false by simp; omega, Bool.cond_false]
      refine ARun.jump ?_
      have hne : d1.getD k 0#32 ≠ d2.getD k 0#32 := by
        intro e; apply hdiff; simp only [ubyte]; rw [e]
      simp only [GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b15, Heap.withIArr, h1, h2, isByteKind, Bool.cond_true,
        inBounds_ofNat k d1.size k1 s1, inBounds_ofNat k d2.size k2 s2,
        show (BitVec.ofNat 32 k : I32).toNat = k by simp [BitVec.toNat_ofNat]; omega, decide_eq_false hne, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b22]
      refine ARun.initOk (init_of ⟨_, rfl⟩ hD) ?_
      simp only [Heap.withStatic, Heap.withStatics, hvs, hv2, RetTy.proj]
      refine ARun.callRet (getChar_runs env hL h1 k1 s1) rfl ?_
      refine ARun.callRet (upper_runs env hia t1 n1) rfl ?_
      refine ARun.initOk (init_of ⟨_, rfl⟩ hD) ?_
      simp only [Heap.withStatic, Heap.withStatics, hvs, hv2, RetTy.proj]
      refine ARun.callRet (getChar_runs env hL h2 k2 s2) rfl ?_
      refine ARun.callRet (upper_runs env hia t2 n2) rfl ?_
      have u1 := upc_lt _ t1
      have u2 := upc_lt _ t2
      have sw : ∀ x : Fin 128, BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.ofNat 32 x.val : I32)) = BitVec.ofNat 32 x.val := by
        decide
      have hun : (BitVec.ofNat 32 (upc (ubyte d1 k)) : I32) ≠ BitVec.ofNat 32 (upc (ubyte d2 k)) := by
        intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this
        exact hdiff (upc_inj t1 t2 n1 n2 (by omega))
      simp only [sw ⟨_, u1⟩, sw ⟨_, u2⟩, decide_eq_false hun, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b39]
      refine ARun.callRet (charLower_runs env ⟨hC, hD, vs, fs, hvs, hv2, hia⟩ u1) rfl ?_
      refine ARun.callRet (charLower_runs env ⟨hC, hD, vs, fs, hvs, hv2, hia⟩ u2) rfl ?_
      rw [lowc_upc _ t1 n1, lowc_upc _ t2 n2]
      have hc : (BitVec.ofNat 32 (ubyte d1 k) : I32) ≠ BitVec.ofNat 32 (ubyte d2 k) := by
        intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this
        have := ubyte_lt d1 k; have := ubyte_lt d2 k; exact hdiff (by omega)
      simp only [decide_eq_false hc, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b48]
      exact ARun.halt
    | succ m ih =>
      intro k l6 l7 hk
      have hk0 : k < k0 := by omega
      simp only [AReaches, GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b12, Specs.JDKBuffer.sle_ofNat' (min d1.size d2.size) k (by omega) (by omega),
        show decide (min d1.size d2.size ≤ k) = false by simp; omega, Bool.cond_false]
      refine ARun.jump ?_
      have he := raw_of_ubyte b1 b2 (by omega) (by omega) (heq k hk0)
      simp only [GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b15, Heap.withIArr, h1, h2, isByteKind, Bool.cond_true,
        inBounds_ofNat k d1.size (by omega) s1, inBounds_ofNat k d2.size (by omega) s2,
        show (BitVec.ofNat 32 k : I32).toNat = k by simp [BitVec.toNat_ofNat]; omega, he, decide_true]
      refine ARun.jump ?_
      simp only [GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b52]
      rw [Specs.JDKBuffer.ofNat_add]
      refine ARun.jump ?_
      exact ih (k + 1) l6 l7 (by omega)
  rw [GenHttp.java_lang_StringLatin1.«compareToCI».calls_iff env _ _ h hL]
  simp only [AReaches, GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b0, Heap.withArrLen, h1, h2]
  refine ARun.callRet (min_runs env hM _ _) rfl ?_
  rw [min_ofNat s1 s2]
  refine ARun.jump ?_
  exact loop k0 0 .top .top (by omega)

/-! ### `TreeMap.put` into a map with one entry -/

/-- **`CASE_INSENSITIVE_ORDER.compare(s1, s2)`** of two names as in `compareToCI_diff`. -/
theorem ciCompare_diff (env : Env) {h : Heap} {cmp s1 s2 va1 va2 ia k0 : Nat} {cfs : Array Value} {d1 d2 : Array I32}
    (hr : StringReady h) (hM : h.started 2251 = true) (hLR : LatinReady h ia) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hf1 : StrFields h s1 va1 0#32 d1) (hf2 : StrFields h s2 va2 0#32 d2) (b1 : ByteVals d1) (b2 : ByteVals d2)
    (k1 : k0 < d1.size) (k2 : k0 < d2.size) (heq : ∀ i < k0, ubyte d1 i = ubyte d2 i) (hdiff : ubyte d1 k0 ≠ ubyte d2 k0)
    (t1 : ubyte d1 k0 ∈ tchars) (t2 : ubyte d2 k0 ∈ tchars) (n1 : NoCap (ubyte d1 k0)) (n2 : NoCap (ubyte d2 k0)) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3477 17832) [.ref (.addr cmp), .ref (.addr s1), .ref (.addr s2)] h)
      (.returned (some (.int (BitVec.ofNat 32 (ubyte d1 k0) - BitVec.ofNat 32 (ubyte d2 k0)))) h) := by
  obtain ⟨sfs1, so1, s10, -⟩ := hf1.obj
  obtain ⟨sfs2, so2, s20, -⟩ := hf2.obj
  have hci := compareToCI_diff env hr.latin1 hM hLR hf1.arr hf2.arr b1 b2 hf1.small hf2.small k1 k2 heq hdiff t1 t2 n1 n2
  have hstr : Runs (GenHttp.Prog env) (.invoke (.virtual 9559) [.ref (.addr cmp), .ref (.addr s1), .ref (.addr s2)] h)
      (.returned (some (.int (BitVec.ofNat 32 (ubyte d1 k0) - BitVec.ofNat 32 (ubyte d2 k0)))) h) := by
    refine runs_virtual_of_select hc rfl (GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».at_prog env) rfl ((GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».correct _ _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».step, GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».step_b0, Heap.withField, Heap.withObj, so1, s10, so2, s20, RetTy.proj]
    refine ARun.callRet (coder_runs (strProg_http env) hr hf1) rfl ?_
    refine ARun.callRet (coder_runs (strProg_http env) hr hf2) rfl ?_
    simp only [decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».step, GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».step_b13, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».step, GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».step_b15]
    refine ARun.callRet hci rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».step, GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».step_b22]
    exact ARun.halt
  refine runs_interface_of_select hc rfl rfl (GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_ObjectLjava_lang_Object_I».at_prog env) rfl ((GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_ObjectLjava_lang_Object_I».correct _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_ObjectLjava_lang_Object_I».step, GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_ObjectLjava_lang_Object_I».step_b0, Heap.withAssignable, Heap.tyOf?, so1, so2,
    show (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true from rfl, Bool.cond_true]
  exact ARun.callRet hstr rfl ARun.halt

/-- An entry as `new Entry<>(key, value, parent)` makes it. -/
def entryOfP (k v : Nat) (par : Ref) : Array Value :=
  (((#[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32].setIfInBounds 5 (.int (1#32 &&& 1#32))).setIfInBounds 0
    (.ref (.addr k))).setIfInBounds 1 (.ref (.addr v))).setIfInBounds 4 (.ref par)

theorem entryInitP_runs (env : Env) {h : Heap} {e k v : Nat} (par : Ref)
    (he : h.get? e = some (.obj 3745 #[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32])) :
    Runs (GenHttp.Prog env) (.invoke (.special 19913) [.ref (.addr e), .ref (.addr k), .ref (.addr v), .ref par] h)
      (.returned none (h.put e (.obj 3745 (entryOfP k v par)))) := by
  have hel := get?_lt he
  refine runs_special (GenHttp.java_util_TreeMap_S_Entry.«new».at_prog env) rfl ((GenHttp.java_util_TreeMap_S_Entry.«new».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_TreeMap_S_Entry.«new».step, GenHttp.java_util_TreeMap_S_Entry.«new».step_b0]
  refine ARun.callRet (objectInit_runs env h e) rfl ?_
  simp only [Heap.withObj, he, get?_put_self, size_put, hel, put_put]
  exact ARun.halt

/-- **`fixAfterInsertion(x)`** for an entry `x` (not the root) whose parent is black: `x` red, the
    root black. -/
theorem fixBlack_runs (env : Env) {h : Heap} {t x par r : Nat} {tfs xfs pfs rfs : Array Value}
    (ht : h.get? t = some (.obj 3742 tfs)) (hr : tfs[3]? = some (.ref (.addr r))) (hxr : x ≠ r)
    (hx : h.get? x = some (.obj 3745 xfs)) (hx4 : xfs[4]? = some (.ref (.addr par))) (hpar : h.get? par = some (.obj 3745 pfs))
    (hp5 : pfs[5]? = some (.int (1#32 &&& 1#32))) (hxp : x ≠ par) (hrr : h.get? r = some (.obj 3745 rfs)) :
    Runs (GenHttp.Prog env) (.invoke (.special 20010) [.ref (.addr t), .ref (.addr x)] h)
      (.returned none ((h.put x (.obj 3745 (xfs.setIfInBounds 5 (.int (0#32 &&& 1#32))))).put r
          (.obj 3745 (rfs.setIfInBounds 5 (.int (1#32 &&& 1#32)))))) := by
  have hxl := get?_lt hx
  have ntx : t ≠ x := by intro e; rw [e, hx] at ht; cases ht
  have nrx : r ≠ x := Ne.symm hxr
  refine runs_special (GenHttp.java_util_TreeMap.«fixAfterInsertion».at_prog env) rfl ((GenHttp.java_util_TreeMap.«fixAfterInsertion».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_TreeMap.«fixAfterInsertion».step, GenHttp.java_util_TreeMap.«fixAfterInsertion».step_b0, Heap.withObj, hx]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_TreeMap.«fixAfterInsertion».step, GenHttp.java_util_TreeMap.«fixAfterInsertion».step_b3, show decide (Ref.addr x = Ref.null) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_TreeMap.«fixAfterInsertion».step, GenHttp.java_util_TreeMap.«fixAfterInsertion».step_b5, Heap.withField, Heap.withObj, get?_put_ne ntx, ht, hr, RetTy.proj,
    show decide (Ref.addr x = Ref.addr r) = false by simp [hxr], Bool.cond_false]
  refine ARun.jump ?_
  have hpar' : (h.put x (.obj 3745 (xfs.setIfInBounds 5 (.int (0#32 &&& 1#32))))).get? par = some (.obj 3745 pfs) := by
    rw [get?_put_ne (Ne.symm hxp)]; exact hpar
  simp only [GenHttp.java_util_TreeMap.«fixAfterInsertion».step, GenHttp.java_util_TreeMap.«fixAfterInsertion».step_b9, Heap.withField, Heap.withObj, get?_put_self hxl, setIf_other (show 5 ≠ 4 by decide),
    hx4, RetTy.proj, hpar', hp5, show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_TreeMap.«fixAfterInsertion».step, GenHttp.java_util_TreeMap.«fixAfterInsertion».step_b122, Heap.withField, Heap.withObj, get?_put_ne ntx, ht, hr, RetTy.proj,
    get?_put_ne nrx, hrr]
  exact ARun.halt

/-- The root's fields once the new entry `n` is its left (`left` true) or right child. -/
def childSet (rfs : Array Value) (left : Bool) (n : Nat) : Array Value :=
  rfs.setIfInBounds (bif left then 2 else 3) (.ref (.addr n))

/-- **`addEntry(key, value, parent, addToLeft)`** with `parent` the black root of a map: a new red
    entry under it; the map's size and `modCount` one more. -/
theorem addEntry_runs (env : Env) {h : Heap} {t r k v : Nat} {tfs rfs : Array Value} {sz tm : I32} (left : Bool)
    (hE : h.started 3745 = true) (ht : h.get? t = some (.obj 3742 tfs)) (ht3 : tfs[3]? = some (.ref (.addr r)))
    (ht4 : tfs[4]? = some (.int sz)) (ht5 : tfs[5]? = some (.int tm))
    (hr : h.get? r = some (.obj 3745 rfs)) (hr5 : rfs[5]? = some (.int (1#32 &&& 1#32))) (hrsz : 6 ≤ rfs.size) :
    Runs (GenHttp.Prog env) (.invoke (.special 19989) [.ref (.addr t), .ref (.addr k), .ref (.addr v), .ref (.addr r),
        .int (bif left then 1#32 else 0#32)] h)
      (.returned none (((((((h.alloc (.obj 3745 #[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32])).put h.size
        (.obj 3745 (entryOfP k v (.addr r)))).put r (.obj 3745 (childSet rfs left h.size))).put h.size
        (.obj 3745 ((entryOfP k v (.addr r)).setIfInBounds 5 (.int (0#32 &&& 1#32))))).put r
        (.obj 3745 ((childSet rfs left h.size).setIfInBounds 5 (.int (1#32 &&& 1#32))))).put t
        (.obj 3742 (tfs.setIfInBounds 4 (.int (sz + 1#32))))).put t
        (.obj 3742 ((tfs.setIfInBounds 4 (.int (sz + 1#32))).setIfInBounds 5 (.int (tm + 1#32)))))) := by
  have hfl : (GenHttp.Prog env).fieldsOf 3745 = #[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32] := by
    kernel_rfl
  have htl := get?_lt ht
  have hrl := get?_lt hr
  have ntr : t ≠ r := by intro e; rw [e, hr] at ht; cases ht
  obtain ⟨H0, eH0⟩ : ∃ y, y = h.alloc (.obj 3745 #[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32]) :=
    ⟨_, rfl⟩
  have hent := entryInitP_runs env (h := H0) (e := h.size) (k := k) (v := v) (.addr r) (by rw [eH0]; exact get?_alloc_self _ _)
  obtain ⟨H1, eH1⟩ : ∃ y, y = H0.put h.size (.obj 3745 (entryOfP k v (.addr r))) := ⟨_, rfl⟩
  rw [← eH1] at hent
  have s1 : H1.size = h.size + 1 := by rw [eH1, size_put, eH0, size_alloc]
  have k1 : ∀ x, x < h.size → H1.get? x = h.get? x := fun x hx => by rw [eH1, get?_put_ne (by omega), eH0, get?_alloc_lt hx]
  have hr1 : H1.get? r = some (.obj 3745 rfs) := by rw [k1 r hrl]; exact hr
  have ht1 : H1.get? t = some (.obj 3742 tfs) := by rw [k1 t htl]; exact ht
  have hn1 : H1.get? h.size = some (.obj 3745 (entryOfP k v (.addr r))) := by rw [eH1]; exact get?_put_self (by rw [eH0, size_alloc]; omega)
  obtain ⟨H2, eH2⟩ : ∃ y, y = H1.put r (.obj 3745 (childSet rfs left h.size)) := ⟨_, rfl⟩
  have hcs5 : (childSet rfs left h.size)[5]? = some (.int (1#32 &&& 1#32)) := by
    cases left <;> simp only [childSet, Bool.cond_true, Bool.cond_false] <;> rw [setIf_other (by decide)] <;> exact hr5
  have hfix := fixBlack_runs env (h := H2) (t := t) (x := h.size) (par := r) (r := r)
    (by rw [eH2, get?_put_ne ntr]; exact ht1) ht3 (by omega) (by rw [eH2, get?_put_ne (by omega)]; exact hn1)
    (by simp only [entryOfP]; rw [setIf_self (by simp)]) (by rw [eH2]; exact get?_put_self (by rw [s1]; omega)) hcs5 (by omega)
    (by rw [eH2]; exact get?_put_self (by rw [s1]; omega))
  refine runs_special (GenHttp.java_util_TreeMap.«addEntry».at_prog env) rfl ((GenHttp.java_util_TreeMap.«addEntry».correct _ _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_TreeMap.«addEntry».step, GenHttp.java_util_TreeMap.«addEntry».step_b0, hfl]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hE) ?_
  rw [← eH0]
  refine ARun.callRet hent rfl ?_
  have ht3' : ((H2.put h.size (.obj 3745 ((entryOfP k v (.addr r)).setIfInBounds 5 (.int (0#32 &&& 1#32))))).put r
      (.obj 3745 ((childSet rfs left h.size).setIfInBounds 5 (.int (1#32 &&& 1#32))))).get? t = some (.obj 3742 tfs) := by
    rw [get?_put_ne ntr, get?_put_ne (by omega), eH2, get?_put_ne ntr]; exact ht1
  have htl3 := get?_lt ht3'
  cases left
  · simp only [Bool.cond_false, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_TreeMap.«addEntry».step, GenHttp.java_util_TreeMap.«addEntry».step_b13, Heap.withObj, hr1]
    rw [show H1.put r (.obj 3745 (rfs.setIfInBounds 3 (.ref (.addr h.size)))) = H2 by rw [eH2]; rfl]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_TreeMap.«addEntry».step, GenHttp.java_util_TreeMap.«addEntry».step_b16]
    refine ARun.callRet hfix rfl ?_
    simp only [Heap.withField, Heap.withObj, ht3', ht4, RetTy.proj, get?_put_self htl3, setIf_other (show 4 ≠ 5 by decide), ht5]
    rw [eH2, eH1, eH0]
    exact ARun.halt
  · simp only [Bool.cond_true, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_TreeMap.«addEntry».step, GenHttp.java_util_TreeMap.«addEntry».step_b9, Heap.withObj, hr1]
    rw [show H1.put r (.obj 3745 (rfs.setIfInBounds 2 (.ref (.addr h.size)))) = H2 by rw [eH2]; rfl]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_TreeMap.«addEntry».step, GenHttp.java_util_TreeMap.«addEntry».step_b16]
    refine ARun.callRet hfix rfl ?_
    simp only [Heap.withField, Heap.withObj, ht3', ht4, RetTy.proj, get?_put_self htl3, setIf_other (show 4 ≠ 5 by decide), ht5]
    rw [eH2, eH1, eH0]
    exact ARun.halt

theorem toInt_sub_small (a b : Nat) (ha : a < 128) (hb : b < 128) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b : I32).toInt = (a : Int) - b := by
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_sub]
  simp [BitVec.toNat_ofNat]
  rw [Int.bmod_def]
  split <;> omega

/-- The heap after `put(k, v)` into a map `t` whose root `r` is its only entry. -/
def treePut2 (h : Heap) (t r k v : Nat) (tfs rfs : Array Value) (sz tm : I32) (left : Bool) : Heap :=
  ((((((h.alloc (.obj 3745 #[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32])).put h.size
    (.obj 3745 (entryOfP k v (.addr r)))).put r (.obj 3745 (childSet rfs left h.size))).put h.size
    (.obj 3745 ((entryOfP k v (.addr r)).setIfInBounds 5 (.int (0#32 &&& 1#32))))).put r
    (.obj 3745 ((childSet rfs left h.size).setIfInBounds 5 (.int (1#32 &&& 1#32))))).put t
    (.obj 3742 (tfs.setIfInBounds 4 (.int (sz + 1#32))))).put t
    (.obj 3742 ((tfs.setIfInBounds 4 (.int (sz + 1#32))).setIfInBounds 5 (.int (tm + 1#32))))

/-- **`map.put(k, v)`** on a `TreeMap` ordered by `CASE_INSENSITIVE_ORDER` whose only entry `r` has
    the key `k0`, for a name `k` that differs from `k0` first at `kk`: null; a new entry, the root's
    left child if `k` comes first, its right child otherwise. -/
theorem treePut_more (env : Env) {h : Heap} {t cmp r k0 k v ia va va0 kk : Nat} {tfs cfs rfs : Array Value} {sz tm : I32}
    {d d0 : Array I32}
    (hr : StringReady h) (hM : h.started 2251 = true) (hLR : LatinReady h ia) (hE : h.started 3745 = true)
    (ht : h.get? t = some (.obj 3742 tfs)) (ht2 : tfs[2]? = some (.ref (.addr cmp))) (ht3 : tfs[3]? = some (.ref (.addr r)))
    (ht4 : tfs[4]? = some (.int sz)) (ht5 : tfs[5]? = some (.int tm)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hroot : h.get? r = some (.obj 3745 rfs)) (hr0 : rfs[0]? = some (.ref (.addr k0))) (hr2 : rfs[2]? = some (.ref .null))
    (hr3 : rfs[3]? = some (.ref .null)) (hr5 : rfs[5]? = some (.int (1#32 &&& 1#32))) (hrsz : 6 ≤ rfs.size)
    (hk : StrFields h k va 0#32 d) (hk0 : StrFields h k0 va0 0#32 d0) (b1 : ByteVals d) (b2 : ByteVals d0)
    (k1 : kk < d.size) (k2 : kk < d0.size) (heq : ∀ i < kk, ubyte d i = ubyte d0 i) (hdiff : ubyte d kk ≠ ubyte d0 kk)
    (t1 : ubyte d kk ∈ tchars) (t2 : ubyte d0 kk ∈ tchars) (n1 : NoCap (ubyte d kk)) (n2 : NoCap (ubyte d0 kk)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 20032) [.ref (.addr t), .ref (.addr k), .ref (.addr v)] h)
      (.returned (some (.ref .null)) (treePut2 h t r k v tfs rfs sz tm (decide (ubyte d kk < ubyte d0 kk)))) := by
  have hcmp := ciCompare_diff env hr hM hLR hc hk hk0 b1 b2 k1 k2 heq hdiff t1 t2 n1 n2
  have a128 := n1.1
  have b128 := n2.1
  have hti := toInt_sub_small _ _ a128 b128
  have hroot' := hroot
  have hp3 : Runs (GenHttp.Prog env) (.invoke (.special 20033) [.ref (.addr t), .ref (.addr k), .ref (.addr v), .int 1#32] h)
      (.returned (some (.ref .null)) (treePut2 h t r k v tfs rfs sz tm (decide (ubyte d kk < ubyte d0 kk)))) := by
    refine runs_special (GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».at_prog env) rfl ((GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».correct _ _ _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b0, Heap.withField, Heap.withObj, ht, ht3, RetTy.proj,
      show decide (Ref.addr r = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b11, Heap.withField, Heap.withObj, ht, ht2, RetTy.proj,
      show decide (Ref.addr cmp = Ref.null) = false by simp, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b16, Heap.withField, Heap.withObj, hroot, hr0, RetTy.proj]
    refine ARun.callRet hcmp rfl ?_
    by_cases hlt : ubyte d kk < ubyte d0 kk
    · have s1 : BitVec.sle 0#32 (BitVec.ofNat 32 (ubyte d kk) - BitVec.ofNat 32 (ubyte d0 kk) : I32) = false := by
        rw [BitVec.sle_eq_decide, hti]; simp; omega
      simp only [s1, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b26, Heap.withField, Heap.withObj, hroot, hr2, RetTy.proj]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b48, decide_true, Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b50]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b90, s1, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b96]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b99]
      have ha := addEntry_runs env (k := k) (v := v) true hE ht ht3 ht4 ht5 hroot hr5 hrsz
      simp only [Bool.cond_true] at ha
      simp only [hlt, decide_true]
      exact ARun.callRet ha rfl ARun.halt
    · have hgt : ubyte d0 kk < ubyte d kk := by omega
      have s1 : BitVec.sle 0#32 (BitVec.ofNat 32 (ubyte d kk) - BitVec.ofNat 32 (ubyte d0 kk) : I32) = true := by
        rw [BitVec.sle_eq_decide, hti]; simp; omega
      have s2 : BitVec.sle (BitVec.ofNat 32 (ubyte d kk) - BitVec.ofNat 32 (ubyte d0 kk) : I32) 0#32 = false := by
        rw [BitVec.sle_eq_decide, hti]; simp; omega
      simp only [s1, Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b30, s2, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b32, Heap.withField, Heap.withObj, hroot, hr3, RetTy.proj]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b48, decide_true, Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b50]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b90, s1, Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b98]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b99]
      have ha := addEntry_runs env (k := k) (v := v) false hE ht ht3 ht4 ht5 hroot hr5 hrsz
      simp only [Bool.cond_false] at ha
      simp only [hlt, decide_false]
      exact ARun.callRet ha rfl ARun.halt
  refine runs_virtual_of_select ht rfl (GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_Object_Ljava_lang_Object».at_prog env) rfl ((GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_Object_Ljava_lang_Object».correct _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_Object_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_Object_Ljava_lang_Object».step_b0]
  exact ARun.callRet hp3 rfl ARun.halt

/-! ### The second value into `tempList`, a list emptied by `clear()` -/

/-- The heap after `add(e)` (virtual) on a list `b` of `n` elements whose array `a` has room. -/
def addedRoom (h : Heap) (b a e n : Nat) (mc : I32) (arr : Array Ref) : Heap :=
  ((h.put b (.obj 3417 (listOf (mc + 1#32) a n))).put a (.rarr (.cls 0) (arr.setIfInBounds n (.addr e)))).put b
    (.obj 3417 ((listOf (mc + 1#32) a n).setIfInBounds 2 (.int (BitVec.ofNat 32 n + 1#32))))

/-- **`list.add(e)`** (virtual) on an `ArrayList` whose array has room. -/
theorem addV_room (env : Env) {h : Heap} {b a e c n : Nat} {mc : I32} {arr : Array Ref} {efs : Array Value}
    (hb : h.get? b = some (.obj 3417 (listOf mc a n))) (ha : h.get? a = some (.rarr (.cls 0) arr)) (hn : n < arr.size)
    (hsz : arr.size < 2 ^ 31) (he : h.get? e = some (.obj c efs)) (hab : a ≠ b)
    (hsub : (GenHttp.Prog env).subTy (.cls c) (.cls 0) = true := by rfl) (hc : c ≠ 3417 := by decide) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 17106) [.ref (.addr b), .ref (.addr e)] h)
      (.returned (some (.int (1#32 &&& 1#32))) (addedRoom h b a e n mc arr)) := by
  have hb0 : (h.put b (.obj 3417 (listOf (mc + 1#32) a n))).get? b = some (.obj 3417 (listOf (mc + 1#32) a n)) :=
    get?_put_self (get?_lt hb)
  have ha0 : (h.put b (.obj 3417 (listOf (mc + 1#32) a n))).get? a = some (.rarr (.cls 0) arr) := by
    rw [get?_put_ne hab]; exact ha
  have heb : e ≠ b := by intro x; rw [x, hb] at he; simp at he; exact absurd he.1.symm hc
  have he0 : (h.put b (.obj 3417 (listOf (mc + 1#32) a n))).get? e = some (.obj c efs) := by
    rw [get?_put_ne heb]; exact he
  refine runs_virtual_of_select hb rfl (GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».at_prog env) rfl ((GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step, GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step_b0, Heap.withField, Heap.withObj, hb, RetTy.proj, listOf_0]
  rw [show (listOf mc a n).setIfInBounds 0 (.int (mc + 1#32)) = listOf (mc + 1#32) a n from rfl]
  simp only [hb0, listOf_1, listOf_2, RetTy.proj]
  exact ARun.callRet (add3_room env hb0 ha0 hn hsz he0 hab hsub) rfl ARun.halt

/-- **`lambda$headersOf$1(filter, name, tempList, value)`** with `ACCEPT_ALL`, on a value that
    `trim` leaves as it is, and a `tempList` of `n` elements whose array has room. -/
theorem lambda1_more (env : Env) {h : Heap} {f nn t v va a n : Nat} {ffs nfs : Array Value} {mc : I32} {data : Array I32}
    {arr : Array Ref}
    (hH : h.started 11884 = true) (hU : h.started 12763 = true)
    (hr : StringReady h) (hf : h.get? f = some (.obj 12764 ffs)) (hn : h.get? nn = some (.obj 1 nfs))
    (hv : StrFields h v va 0#32 data) (hne : 0 < data.size) (hfirst : 32 < ubyte data 0)
    (hlast : 32 < ubyte data (data.size - 1)) (ht : h.get? t = some (.obj 3417 (listOf mc a n)))
    (ha : h.get? a = some (.rarr (.cls 0) arr)) (hroom : n < arr.size) (hsz : arr.size < 2 ^ 31) (hat : a ≠ t) :
    Calls (GenHttp.Prog env) 11884 66852 [.ref (.addr f), .ref (.addr nn), .ref (.addr t), .ref (.addr v)] h
      (.returned none (addedRoom h t a v n mc arr)) := by
  obtain ⟨vfs, hvo, -, -⟩ := hv.obj
  rw [GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_1».calls_iff env _ _ _ _ h hH]
  simp only [AReaches, GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_1».step, GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_1».step_b0]
  refine ARun.callRet (requireNonNull_runs env h v) rfl ?_
  simp only [Heap.withAssignable, Heap.tyOf?, hvo, show (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true from rfl, Bool.cond_true]
  refine ARun.callRet (trim_same env hr hv hne hfirst hlast) rfl ?_
  refine ARun.callRet (acceptAll_runs env hf hn hvo hU) rfl ?_
  simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_1».step, GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_1».step_b10]
  refine ARun.callRet (addV_room env ht ha hroom hsz hvo hat) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_1».step, GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_1».step_b14]
  exact ARun.halt

theorem treePut2_facts (X : Heap) (t r k v : Nat) (tfs rfs : Array Value) (sz tm : I32) (left : Bool)
    (ht : t < X.size) (hr : r < X.size) (htr : t ≠ r) :
    (treePut2 X t r k v tfs rfs sz tm left).get? t =
      some (.obj 3742 ((tfs.setIfInBounds 4 (.int (sz + 1#32))).setIfInBounds 5 (.int (tm + 1#32)))) ∧
    (treePut2 X t r k v tfs rfs sz tm left).get? r =
      some (.obj 3745 ((childSet rfs left X.size).setIfInBounds 5 (.int (1#32 &&& 1#32)))) ∧
    (treePut2 X t r k v tfs rfs sz tm left).get? X.size =
      some (.obj 3745 ((entryOfP k v (.addr r)).setIfInBounds 5 (.int (0#32 &&& 1#32)))) ∧
    (treePut2 X t r k v tfs rfs sz tm left).size = X.size + 1 ∧ Upd X (treePut2 X t r k v tfs rfs sz tm left) [t, r] := by
  have hne1 : t ≠ X.size := by omega
  have hne2 : r ≠ X.size := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [treePut2]; rw [get?_put_self (by simp only [size_put, size_alloc]; omega)]
  · simp only [treePut2]; rw [get?_put_ne (Ne.symm htr), get?_put_ne (Ne.symm htr),
      get?_put_self (by simp only [size_put, size_alloc]; omega)]
  · simp only [treePut2]; rw [get?_put_ne (Ne.symm hne1), get?_put_ne (Ne.symm hne1), get?_put_ne (Ne.symm hne2),
      get?_put_self (by simp only [size_put, size_alloc]; omega)]
  · simp only [treePut2, size_put, size_alloc]
  · refine ⟨rfl, rfl, rfl, rfl, by simp only [treePut2, size_put, size_alloc]; omega, fun y hy hn => ?_⟩
    simp at hn
    simp only [treePut2]
    rw [get?_put_ne hn.1, get?_put_ne hn.1, get?_put_ne hn.2, get?_put_ne (by omega), get?_put_ne hn.2,
      get?_put_ne (by omega), get?_alloc_lt hy]

theorem addedRoom_facts (X : Heap) (b a e n : Nat) (mc : I32) (arr : Array Ref) (hb : b < X.size) (ha : a < X.size) (hab : a ≠ b)
    (hn : n < 2 ^ 31) :
    (addedRoom X b a e n mc arr).get? b = some (.obj 3417 (listOf (mc + 1#32) a (n + 1))) ∧
    (addedRoom X b a e n mc arr).get? a = some (.rarr (.cls 0) (arr.setIfInBounds n (.addr e))) ∧
    (addedRoom X b a e n mc arr).size = X.size ∧ Upd X (addedRoom X b a e n mc arr) [b, a] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [addedRoom]; rw [get?_put_self (by simp only [size_put]; omega), Specs.JDKBuffer.ofNat_add]; rfl
  · simp only [addedRoom]; rw [get?_put_ne hab, get?_put_self (by simp only [size_put]; omega)]
  · simp only [addedRoom, size_put]
  · refine ⟨rfl, rfl, rfl, rfl, by simp only [addedRoom, size_put]; omega, fun y _ hn' => ?_⟩
    simp at hn'
    simp only [addedRoom]; rw [get?_put_ne hn'.1, get?_put_ne hn'.2, get?_put_ne hn'.1]

/-- **`lambda$headersOf$0(...)`** for a second name `k` with a list of one value: `tempList` was
    emptied (`clear()`, size 0 on its array) and `other` holds one entry (its black root `r`,
    with the key `k0`); `k` differs from `k0` first at `kk`. `other` gets a second entry, the
    root's left or right child; `tempList` is cleared again. -/
theorem lambda0_more (env : Env) {h : Heap} {f T O k ka VL va vs vva A cmp mo r k0 ka0 ia kk : Nat} {NA : Ref}
    {kd vd kd0 : Array I32} {varr arrT : Array Ref} {ffs tfs cfs rfs : Array Value} {tmc vmc tm sz : I32} {x : Ref}
    (hH : h.started 11884 = true) (hU : h.started 12763 = true) (hM : h.started 2251 = true)
    (hI2 : h.started 11886 = true) (hA : h.started 3417 = true) (hIC : h.started 3582 = true)
    (h12 : h.started 3588 = true) (hAr : h.started 3424 = true) (hS : h.started 2322 = true) (hE : h.started 3745 = true)
    (hr : StringReady h) (hLR : LatinReady h ia) (hf : h.get? f = some (.obj 12764 ffs))
    (hk : StrFields h k ka 0#32 kd) (hk0 : 0 < kd.size) (hk1 : 32 < ubyte kd 0) (hk2 : 32 < ubyte kd (kd.size - 1))
    (hVL : h.get? VL = some (.obj 3417 (listOf vmc va 1))) (hva : h.get? va = some (.rarr (.cls 0) varr))
    (hv0 : varr[0]? = some (.addr vs)) (hv2 : 2 ≤ varr.size) (hvs : varr.size < 2 ^ 31)
    (hv : StrFields h vs vva 0#32 vd) (hvd0 : 0 < vd.size) (hvd1 : 32 < ubyte vd 0) (hvd2 : 32 < ubyte vd (vd.size - 1))
    (hT : h.get? T = some (.obj 3417 (listOf tmc A 0))) (hAT : h.get? A = some (.rarr (.cls 0) arrT))
    (hAs : 2 ≤ arrT.size) (hAs' : arrT.size < 2 ^ 31) (hTV : T ≠ VL) (hAva : A ≠ va)
    (hO : h.get? O = some (.obj 3742 tfs)) (hO2 : tfs[2]? = some (.ref (.addr cmp))) (hO3 : tfs[3]? = some (.ref (.addr r)))
    (hO4 : tfs[4]? = some (.int sz)) (hO5 : tfs[5]? = some (.int tm)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hroot : h.get? r = some (.obj 3745 rfs)) (hr0 : rfs[0]? = some (.ref (.addr k0))) (hr2 : rfs[2]? = some (.ref .null))
    (hr3 : rfs[3]? = some (.ref .null)) (hr5 : rfs[5]? = some (.int (1#32 &&& 1#32))) (hrsz : 6 ≤ rfs.size)
    (hkk0 : StrFields h k0 ka0 0#32 kd0) (b1 : ByteVals kd) (b2 : ByteVals kd0)
    (q1 : kk < kd.size) (q2 : kk < kd0.size) (heq : ∀ i < kk, ubyte kd i = ubyte kd0 i) (hdiff : ubyte kd kk ≠ ubyte kd0 kk)
    (t1 : ubyte kd kk ∈ tchars) (t2 : ubyte kd0 kk ∈ tchars) (n1 : NoCap (ubyte kd kk)) (n2 : NoCap (ubyte kd0 kk))
    (hX : EmptyIs h x) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    ∃ h', Calls (GenHttp.Prog env) 11884 66851 [.ref (.addr f), .ref (.addr T), .ref (.addr O), .ref NA, .ref (.addr k),
        .ref (.addr VL)] h (.returned none h') ∧
      Upd h h' [T, O, A, r] ∧ h'.size = h.size + 4 ∧
      h'.get? O = some (.obj 3742 ((tfs.setIfInBounds 4 (.int (sz + 1#32))).setIfInBounds 5 (.int (tm + 1#32)))) ∧
      h'.get? r = some (.obj 3745 ((childSet rfs (decide (ubyte kd kk < ubyte kd0 kk)) (h.size + 3)).setIfInBounds 5
        (.int (1#32 &&& 1#32)))) ∧
      h'.get? (h.size + 3) = some (.obj 3745 ((entryOfP k (h.size + 2) (.addr r)).setIfInBounds 5 (.int (0#32 &&& 1#32)))) ∧
      h'.get? (h.size + 2) = some (.obj 3588 #[.ref (.addr vs), .ref x]) := by
  obtain ⟨kfs, hko, -, -⟩ := hk.obj
  obtain ⟨vfs, hvo, -, -⟩ := hv.obj
  obtain ⟨k0fs, hk0o, -, -⟩ := hkk0.obj
  have hTl := get?_lt hT
  have hOl := get?_lt hO
  have hVLl := get?_lt hVL
  have hval := get?_lt hva
  have hAl := get?_lt hAT
  have hrl := get?_lt hroot
  -- distinct objects (by their kinds)
  have nTO : T ≠ O := ne_obj hT hO (by decide)
  have nAT : A ≠ T := ne_rarr hAT hT
  have nAO : A ≠ O := ne_rarr hAT hO
  have nrT : r ≠ T := ne_obj hroot hT (by decide)
  have nrO : r ≠ O := ne_obj hroot hO (by decide)
  have nrA : r ≠ A := by intro e; rw [e, hAT] at hroot; cases hroot
  have nO_ : O ≠ r := Ne.symm nrO
  have nkT : k ≠ T := ne_obj hko hT (by decide)
  have nkO : k ≠ O := ne_obj hko hO (by decide)
  have nkA : k ≠ A := by intro e; rw [e, hAT] at hko; cases hko
  have nkr : k ≠ r := ne_obj hko hroot (by decide)
  have nk0T : k0 ≠ T := ne_obj hk0o hT (by decide)
  have nk0O : k0 ≠ O := ne_obj hk0o hO (by decide)
  have nk0A : k0 ≠ A := by intro e; rw [e, hAT] at hk0o; cases hk0o
  have nk0r : k0 ≠ r := ne_obj hk0o hroot (by decide)
  have nvsT : vs ≠ T := ne_obj hvo hT (by decide)
  have nvsA : vs ≠ A := by intro e; rw [e, hAT] at hvo; cases hvo
  have iarrNe : ∀ (a : Nat) (dd : Array I32), h.get? a = some (.iarr .byte dd) → a ≠ T ∧ a ≠ O ∧ a ≠ A ∧ a ≠ r := by
    intro a dd ha
    have nA : a ≠ A := by intro e; rw [e, hAT] at ha; cases ha
    exact ⟨ne_iarr ha hT, ne_iarr ha hO, nA, ne_iarr ha hroot⟩
  have ka_ := iarrNe _ _ hk.arr
  have ka0_ := iarrNe _ _ hkk0.arr
  have vva_ := iarrNe _ _ hv.arr
  have nfT : f ≠ T := ne_obj hf hT (by decide)
  have nVO : VL ≠ O := ne_obj hVL hO (by decide)
  have nVA : VL ≠ A := by intro e; rw [e, hAT] at hVL; cases hVL
  have nvaT : va ≠ T := ne_rarr hva hT
  have ncT : cmp ≠ T := ne_obj hc hT (by decide)
  have ncO : cmp ≠ O := ne_obj hc hO (by decide)
  -- (1) the inner lambda's object, at h.size
  obtain ⟨H1, rm, u1, s1, g1⟩ := indy2Make_runs env hI2 (.addr f) (.addr k) (.addr T)
  have k1 : ∀ a, a < h.size → H1.get? a = h.get? a := fun a ha => u1.objs a ha (by simp)
  -- (2) the value goes into tempList
  have hr1 := hr.upd u1
  have hl1 := lambda1_more env (h := H1) (f := f) (nn := k) (t := T) (v := vs) (a := A) (n := 0)
    (by rw [u1.started]; exact hH) (by rw [u1.started]; exact hU) hr1 (by rw [k1 f (get?_lt hf)]; exact hf)
    (by rw [k1 k (get?_lt hko)]; exact hko) (hv.upd u1 (by simp) (by simp)) hvd0 hvd1 hvd2
    (by rw [k1 T hTl]; exact hT) (by rw [k1 A hAl]; exact hAT) (by omega) hAs' nAT
  obtain ⟨a2b, a2a, s2, u2⟩ := addedRoom_facts H1 T A vs 0 tmc arrT (by omega) (by omega) nAT (by omega)
  obtain ⟨H2, eH2⟩ : ∃ y, y = addedRoom H1 T A vs 0 tmc arrT := ⟨_, rfl⟩
  rw [← eH2] at hl1 a2b a2a s2 u2
  have hacc := indy2Accept_runs env (act := h.size) (v := vs) (f := .addr f) (n := .addr k) (t := .addr T)
    g1 (by rw [k1 vs (get?_lt hvo)]; exact hvo) hl1 ⟨_, rfl⟩
  have hfe := forEach_one env (h := H1) (L := VL) (a := va) (v := vs) (act := h.size) (by rw [u1.started]; exact hA)
    (by rw [k1 VL hVLl]; exact hVL) (by rw [k1 va hval]; exact hva) hv0 hvs hacc
    (by rw [u2.objs VL (by omega) (by simp; exact ⟨Ne.symm hTV, nVA⟩)])
  have u02 : Upd h H2 ([] ++ [T, A]) := u1.trans u2
  have k2 : ∀ a, a < h.size → a ≠ T → a ≠ A → H2.get? a = h.get? a := fun a ha h1 h2 => u02.objs a ha (by simp; exact ⟨h1, h2⟩)
  have sH2 : H2.size = h.size + 1 := by rw [s2, s1]
  -- (3) List.copyOf(tempList)
  have harr0 : (arrT.setIfInBounds 0 (Ref.addr vs))[0]? = some (.addr vs) := by
    rw [Array.getElem?_setIfInBounds_self_of_lt (by omega)]
  have hX2 : EmptyIs H2 x := by obtain ⟨ws, a1, a2⟩ := hX; exact ⟨ws, by rw [u02.staticsOf]; exact a1, a2⟩
  have hcp := copyOf_one env (h := H2) (by rw [u02.started]; exact hIC) (by rw [u02.started]; exact h12)
    (by rw [u02.started]; exact hAr) (by rw [u02.started]; exact hM) (by rw [u02.started]; exact hS) hX2 a2b a2a harr0
    (by simp; omega) (by simp; omega) (by rw [u02.mirrors]; exact hmo)
  obtain ⟨H3, eH3⟩ : ∃ y, y = listed (copied H2 vs) vs x := ⟨_, rfl⟩
  rw [← eH3] at hcp
  obtain ⟨l3, s3, u3⟩ := listed_facts (copied H2 vs) vs x
  rw [← eH3] at l3 s3 u3
  have u23 : Upd H2 H3 ([] ++ []) := (copied_upd H2 vs).trans u3
  have sc : (copied H2 vs).size = h.size + 2 := by rw [(copied_facts H2 vs).2.1, sH2]
  rw [sc] at l3 s3
  rw [sH2] at hcp
  have u03 : Upd h H3 ([] ++ [T, A] ++ ([] ++ [])) := u02.trans u23
  have k3 : ∀ a, a < h.size → a ≠ T → a ≠ A → H3.get? a = h.get? a := fun a ha h1 h2 => u03.objs a ha (by simp; exact ⟨h1, h2⟩)
  -- (4) other.put(name, copy)
  have hLR3 : LatinReady H3 ia := by
    obtain ⟨c1, c2, lvs, lfs, l1, l2, l3'⟩ := hLR
    exact ⟨by rw [u03.started]; exact c1, by rw [u03.started]; exact c2, lvs, lfs, by rw [u03.staticsOf]; exact l1, l2,
      by rw [k3 ia (get?_lt l3') (ne_obj l3' hT (by decide)) (by intro e; rw [e, hAT] at l3'; cases l3')]; exact l3'⟩
  have hpt := treePut_more env (h := H3) (v := h.size + 2) (hr.upd u03) (by rw [u03.started]; exact hM) hLR3
    (by rw [u03.started]; exact hE) (by rw [k3 O hOl (Ne.symm nTO) (Ne.symm nAO)]; exact hO) hO2 hO3 hO4 hO5
    (by rw [k3 cmp (get?_lt hc) ncT (by intro e; rw [e, hAT] at hc; cases hc)]; exact hc)
    (by rw [k3 r hrl nrT nrA]; exact hroot) hr0 hr2 hr3 hr5 hrsz
    (hk.upd u03 (by simp; exact ⟨nkT, nkA⟩) (by simp; exact ⟨ka_.1, ka_.2.2.1⟩))
    (hkk0.upd u03 (by simp; exact ⟨nk0T, nk0A⟩) (by simp; exact ⟨ka0_.1, ka0_.2.2.1⟩)) b1 b2 q1 q2 heq hdiff t1 t2 n1 n2
  obtain ⟨t4o, t4r, t4e, s4, u4⟩ := treePut2_facts H3 O r k (h.size + 2) tfs rfs sz tm (decide (ubyte kd kk < ubyte kd0 kk))
    (by omega) (by omega) (Ne.symm nrO)
  rw [s3] at t4r t4e s4
  obtain ⟨H4, eH4⟩ : ∃ y, y = treePut2 H3 O r k (h.size + 2) tfs rfs sz tm (decide (ubyte kd kk < ubyte kd0 kk)) := ⟨_, rfl⟩
  rw [← eH4] at hpt t4o t4r t4e s4 u4
  -- (5) tempList.clear()
  have hT4 : H4.get? T = some (.obj 3417 (listOf (tmc + 1#32) A 1)) := by
    rw [u4.objs T (by omega) (by simp; exact ⟨nTO, Ne.symm nrT⟩), u23.objs T (by omega) (by simp), a2b]
  have hA4 : H4.get? A = some (.rarr (.cls 0) (arrT.setIfInBounds 0 (.addr vs))) := by
    rw [u4.objs A (by omega) (by simp; exact ⟨nAO, Ne.symm nrA⟩), u23.objs A (by omega) (by simp), a2a]
  have hcl := clear_one env hT4 hA4 (by simp; omega) (by simp; omega) nAT
  obtain ⟨H5, eH5⟩ : ∃ y, y = (H4.put T (.obj 3417 (((listOf (tmc + 1#32) A 1).setIfInBounds 0
      (.int (tmc + 1#32 + 1#32))).setIfInBounds 2 (.int 0#32)))).put A
      (.rarr (.cls 0) ((arrT.setIfInBounds 0 (.addr vs)).setIfInBounds 0 .null)) := ⟨_, rfl⟩
  rw [← eH5] at hcl
  have u45 : Upd H4 H5 ([T] ++ [A]) := by rw [eH5]; exact (Upd.put _ _ _).trans (Upd.put _ _ _)
  refine ⟨H5, ?_, ?_⟩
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
    refine ARun.callRet (listIsEmpty_one env a2b) rfl ?_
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
  · have u05 := u03.trans (u4.trans u45)
    have s5 : H5.size = h.size + 4 := by rw [eH5, size_put, size_put, s4]
    refine ⟨u05.restrict (fun y hy hl => by simp at hy ⊢; omega), s5, ?_, ?_, ?_, ?_⟩
    · rw [u45.objs O (by omega) (by simp; exact ⟨Ne.symm nTO, Ne.symm nAO⟩), t4o]
    · rw [u45.objs r (by omega) (by simp; exact ⟨nrT, nrA⟩), t4r]
    · rw [u45.objs _ (by omega) (by simp; omega), t4e]
    · rw [u45.objs _ (by omega) (by simp; omega), u4.objs _ (by omega) (by simp; omega), l3]

/-! ### `HashMap.forEach` over two entries -/

/-- `HashMap.forEach` at a bucket holding one node: the action's run on its key and value, then on. -/
theorem fe_bucket (env : Env) {X X' : Heap} {m act tb node k VL i : Nat} {d : Array Ref} {t : Ty} {mc hash : I32}
    {o : Outcome} (htab : X.get? tb = some (.rarr t d)) (hd : d.size = 16) (hi : i < 16)
    (hdi : d[i]? = some (.addr node)) (hn : X.get? node = some (.obj 3548 (nodeFields hash (.addr k) (.addr VL) .null)))
    (hrun : Runs (GenHttp.Prog env) (.invoke (.interface 3935 21478) [.ref (.addr act), .ref (.addr k), .ref (.addr VL)] X)
      (.returned none X'))
    (hn1 : X'.get? node = X.get? node)
    (hnext : ∀ l7, AReaches (GenHttp.Prog env) (GenHttp.java_util_HashMap.«forEach».step (GenHttp.Prog env))
      (.b24 (.addr m) (.addr act) (.addr tb) mc (.addr tb) (BitVec.ofNat 32 16) (BitVec.ofNat 32 (i + 1)) l7) X' o) :
    ∀ l7, AReaches (GenHttp.Prog env) (GenHttp.java_util_HashMap.«forEach».step (GenHttp.Prog env))
      (.b24 (.addr m) (.addr act) (.addr tb) mc (.addr tb) (BitVec.ofNat 32 16) (BitVec.ofNat 32 i) l7) X o := by
  intro l7
  have hat : d.getD i .null = .addr node := by simp [Array.getD, show i < d.size by omega]; simpa [show i < d.size by omega] using hdi
  simp only [AReaches, GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b24, Specs.JDKBuffer.sle_ofNat' 16 i (by omega) (by omega),
    show decide (16 ≤ i) = false by simp; omega, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b27, Heap.withRArr, htab, hd, inBounds_ofNat i 16 hi (by omega), Bool.cond_true,
    show (BitVec.ofNat 32 i : I32).toNat = i by simp [BitVec.toNat_ofNat]; omega, hat]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b31, show decide (Ref.addr node = Ref.null) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  have nf1 : (nodeFields hash (.addr k) (.addr VL) .null)[1]? = some (.ref (.addr k)) := rfl
  have nf2 : (nodeFields hash (.addr k) (.addr VL) .null)[2]? = some (.ref (.addr VL)) := rfl
  have nf3 : (nodeFields hash (.addr k) (.addr VL) .null)[3]? = some (.ref .null) := rfl
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b33, Heap.withField, Heap.withObj, hn, nf1, nf2, RetTy.proj]
  refine ARun.callRet hrun rfl ?_
  simp only [Heap.withField, Heap.withObj, hn1, hn, nf3, RetTy.proj]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b31, decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b43]
  refine ARun.jump ?_
  rw [Specs.JDKBuffer.ofNat_add]
  exact hnext _

/-- **`map.forEach(action)`** (through `Map`) on a `HashMap` with two entries, in buckets `i1 < i2`
    of a table of 16: the action on the first, then on the second; for runs that leave the map,
    its table and the two nodes as they were. -/
theorem forEach_two (env : Env) {h h1 h2 : Heap} {m tb n1 n2 act k1 V1 k2 V2 i1 i2 : Nat} {mfs : Array Value} {d : Array Ref}
    {mc sz hs1 hs2 : I32}
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb))) (hm4 : mfs[4]? = some (.int sz))
    (hsz : BitVec.sle sz 0#32 = false) (hm5 : mfs[5]? = some (.int mc))
    (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16) (h12 : i1 < i2) (hi2 : i2 < 16)
    (hd1 : d[i1]? = some (.addr n1)) (hd2 : d[i2]? = some (.addr n2))
    (hnull : ∀ j, j < 16 → j ≠ i1 → j ≠ i2 → d[j]? = some .null)
    (hn1 : h.get? n1 = some (.obj 3548 (nodeFields hs1 (.addr k1) (.addr V1) .null)))
    (hn2 : h.get? n2 = some (.obj 3548 (nodeFields hs2 (.addr k2) (.addr V2) .null)))
    (r1 : Runs (GenHttp.Prog env) (.invoke (.interface 3935 21478) [.ref (.addr act), .ref (.addr k1), .ref (.addr V1)] h)
      (.returned none h1))
    (r2 : Runs (GenHttp.Prog env) (.invoke (.interface 3935 21478) [.ref (.addr act), .ref (.addr k2), .ref (.addr V2)] h1)
      (.returned none h2))
    (km1 : h1.get? m = h.get? m) (kt1 : h1.get? tb = h.get? tb) (kn11 : h1.get? n1 = h.get? n1) (kn21 : h1.get? n2 = h.get? n2)
    (km2 : h2.get? m = h.get? m) (kt2 : h2.get? tb = h.get? tb) (kn22 : h2.get? n2 = h.get? n2) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3636 19120) [.ref (.addr m), .ref (.addr act)] h) (.returned none h2) := by
  have hend : ∀ l7, AReaches (GenHttp.Prog env) (GenHttp.java_util_HashMap.«forEach».step (GenHttp.Prog env))
      (.b24 (.addr m) (.addr act) (.addr tb) mc (.addr tb) (BitVec.ofNat 32 16) (BitVec.ofNat 32 (i2 + 1 + (15 - i2))) l7)
      h2 (.returned none h2) := by
    intro l7
    rw [show i2 + 1 + (15 - i2) = 16 by omega]
    simp only [AReaches, GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b24, show BitVec.sle (BitVec.ofNat 32 16 : I32) (BitVec.ofNat 32 16) = true by decide,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b45, Heap.withField, Heap.withObj, km2, hm, hm5, RetTy.proj, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b53]
    exact ARun.halt
  have s3 := fe_skip env (X := h2) (mref := .addr m) (act := .addr act) (mc := mc) (by rw [kt2]; exact htb) hd
    (.returned none h2) (15 - i2) (i2 + 1) (by omega) (fun j hj1 hj2 => hnull j (by omega) (by omega) (by omega)) hend
  have b2 := fe_bucket env (X := h1) (m := m) (act := act) (tb := tb) (mc := mc) (by rw [kt1]; exact htb) hd hi2 hd2
    (by rw [kn21]; exact hn2) r2 (by rw [kn22, kn21]) (by rw [show i2 + 1 = i2 + 1 + 0 from rfl]; simpa using s3)
  have s2 := fe_skip env (X := h1) (mref := .addr m) (act := .addr act) (mc := mc) (by rw [kt1]; exact htb) hd
    (.returned none h2) (i2 - (i1 + 1)) (i1 + 1) (by omega) (fun j hj1 hj2 => hnull j (by omega) (by omega) (by omega))
    (by rw [show i1 + 1 + (i2 - (i1 + 1)) = i2 by omega]; exact b2)
  have b1 := fe_bucket env (X := h) (m := m) (act := act) (tb := tb) (mc := mc) htb hd (by omega) hd1 hn1 r1 kn11 s2
  have s1 := fe_skip env (X := h) (mref := .addr m) (act := .addr act) (mc := mc) htb hd (.returned none h2) i1 0 (by omega)
    (fun j hj1 hj2 => hnull j (by omega) (by omega) (by omega)) (by rw [Nat.zero_add]; exact b1)
  refine runs_interface_of_select hm rfl rfl (GenHttp.java_util_HashMap.«forEach».at_prog env) rfl ((GenHttp.java_util_HashMap.«forEach».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b0, show decide (Ref.addr act = Ref.null) = false by simp, Bool.not_false,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b6, Heap.withField, Heap.withObj, hm, hm4, RetTy.proj, hsz, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b9, Heap.withField, Heap.withObj, hm, hm2, RetTy.proj,
    show decide (Ref.addr tb = Ref.null) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b14, Heap.withField, Heap.withObj, hm, hm5, RetTy.proj, Heap.withArrLen, htb, hd]
  refine ARun.jump ?_
  exact s1 _

/-! ### `HttpHeaders.of(map, ACCEPT_ALL)` of a map with two entries -/

/-- **`m.isEmpty()`** (`AbstractMap`) on a `TreeMap` of size `n ≠ 0`: false. -/
theorem treeIsEmpty_ne (env : Env) {h : Heap} {t : Nat} {tfs : Array Value} {n : I32}
    (ht : h.get? t = some (.obj 3742 tfs)) (ht4 : tfs[4]? = some (.int n)) (hn : decide (n = 0#32) = false) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 16941) [.ref (.addr t)] h) (.returned (some (.int (0#32 &&& 1#32))) h) := by
  refine runs_virtual_of_select ht rfl (GenHttp.java_util_AbstractMap.«isEmpty».at_prog env) rfl ((GenHttp.java_util_AbstractMap.«isEmpty».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_AbstractMap.«isEmpty».step, GenHttp.java_util_AbstractMap.«isEmpty».step_b0]
  have hsize : Runs (GenHttp.Prog env) (.invoke (.virtual 16946) [.ref (.addr t)] h) (.returned (some (.int n)) h) := by
    refine runs_virtual_of_select ht rfl (GenHttp.java_util_TreeMap.«size».at_prog env) rfl ((GenHttp.java_util_TreeMap.«size».correct _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_TreeMap.«size».step, GenHttp.java_util_TreeMap.«size».step_b0, Heap.withField, Heap.withObj, ht, ht4, RetTy.proj]
    exact ARun.halt
  refine ARun.callRet hsize rfl ?_
  simp only [hn, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_AbstractMap.«isEmpty».step, GenHttp.java_util_AbstractMap.«isEmpty».step_b5]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_AbstractMap.«isEmpty».step, GenHttp.java_util_AbstractMap.«isEmpty».step_b6]
  exact ARun.halt

/-- What `headersOf` makes of a map with two entries: an `HttpHeaders` at `hh` whose `headers` is an
    `UnmodifiableMap` of a `TreeMap` of size 2: its root, the name `k1` with a `List12` of `v1`, has
    one child (left if `left`, else right), the name `k2` with a `List12` of `v2`, and no other. -/
def TwoHeader (h : Heap) (hh k1 v1 k2 v2 : Nat) (left : Bool) (x : Ref) : Prop :=
  ∃ um t e1 e2 l1 l2 : Nat, ∃ tfs ufs e1fs e2fs : Array Value,
    h.get? hh = some (.obj 11884 #[.ref (.addr um)]) ∧ h.get? um = some (.obj 3467 ufs) ∧
    ufs[0]? = some (.ref (.addr t)) ∧ h.get? t = some (.obj 3742 tfs) ∧ tfs[3]? = some (.ref (.addr e1)) ∧
    tfs[4]? = some (.int 2#32) ∧
    h.get? e1 = some (.obj 3745 e1fs) ∧ e1fs[0]? = some (.ref (.addr k1)) ∧ e1fs[1]? = some (.ref (.addr l1)) ∧
    e1fs[bif left then 2 else 3]? = some (.ref (.addr e2)) ∧ e1fs[bif left then 3 else 2]? = some (.ref .null) ∧
    h.get? e2 = some (.obj 3745 e2fs) ∧ e2fs[0]? = some (.ref (.addr k2)) ∧ e2fs[1]? = some (.ref (.addr l2)) ∧
    e2fs[2]? = some (.ref .null) ∧ e2fs[3]? = some (.ref .null) ∧ e2fs[4]? = some (.ref (.addr e1)) ∧
    h.get? l1 = some (.obj 3588 #[.ref (.addr v1), .ref x]) ∧ h.get? l2 = some (.obj 3588 #[.ref (.addr v2), .ref x])

/-- **`headersOf(map, ACCEPT_ALL)`** of a `HashMap` with two entries in buckets `i1 < i2` of its
    table of 16: names `k1`, `k2` (tchars without capitals, differing first at `kk`), each with a
    list of one value, none changed by `trim`. -/
theorem headersOf_two (env : Env) {h : Heap} {m e0 cmp noh filt tb n1 n2 i1 i2 ia kk mo mt mu : Nat}
    {k1 ka1 VL1 va1 vs1 vva1 k2 ka2 VL2 va2 vs2 vva2 : Nat}
    {mfs ffs cfs : Array Value} {d varr1 varr2 : Array Ref} {kd1 vd1 kd2 vd2 : Array I32} {mc sz hs1 hs2 vmc1 vmc2 : I32} {x : Ref}
    (hR : OfReady h e0 cmp noh) (hU : h.started 12763 = true) (hM : h.started 2251 = true)
    (hI2 : h.started 11886 = true) (hA : h.started 3417 = true) (hIC : h.started 3582 = true)
    (h12 : h.started 3588 = true) (hAr : h.started 3424 = true) (hS : h.started 2322 = true) (hE : h.started 3745 = true)
    (hCo : h.started 3440 = true) (hUM : h.started 3467 = true)
    (hr : StringReady h) (hLR : LatinReady h ia) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb))) (hm4 : mfs[4]? = some (.int sz))
    (hsz : BitVec.sle sz 0#32 = false) (hm5 : mfs[5]? = some (.int mc))
    (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16) (hi12 : i1 < i2) (hi2 : i2 < 16)
    (hd1 : d[i1]? = some (.addr n1)) (hd2 : d[i2]? = some (.addr n2))
    (hnull : ∀ j, j < 16 → j ≠ i1 → j ≠ i2 → d[j]? = some .null)
    (hn1 : h.get? n1 = some (.obj 3548 (nodeFields hs1 (.addr k1) (.addr VL1) .null)))
    (hn2 : h.get? n2 = some (.obj 3548 (nodeFields hs2 (.addr k2) (.addr VL2) .null)))
    (hk1 : StrFields h k1 ka1 0#32 kd1) (hk10 : 0 < kd1.size) (hk11 : 32 < ubyte kd1 0) (hk12 : 32 < ubyte kd1 (kd1.size - 1))
    (hVL1 : h.get? VL1 = some (.obj 3417 (listOf vmc1 va1 1))) (hva1 : h.get? va1 = some (.rarr (.cls 0) varr1))
    (hv10 : varr1[0]? = some (.addr vs1)) (hv12 : 2 ≤ varr1.size) (hv1s : varr1.size < 2 ^ 31)
    (hv1 : StrFields h vs1 vva1 0#32 vd1) (hvd10 : 0 < vd1.size) (hvd11 : 32 < ubyte vd1 0) (hvd12 : 32 < ubyte vd1 (vd1.size - 1))
    (hk2 : StrFields h k2 ka2 0#32 kd2) (hk20 : 0 < kd2.size) (hk21 : 32 < ubyte kd2 0) (hk22 : 32 < ubyte kd2 (kd2.size - 1))
    (hVL2 : h.get? VL2 = some (.obj 3417 (listOf vmc2 va2 1))) (hva2 : h.get? va2 = some (.rarr (.cls 0) varr2))
    (hv20 : varr2[0]? = some (.addr vs2)) (hv22 : 2 ≤ varr2.size) (hv2s : varr2.size < 2 ^ 31)
    (hv2 : StrFields h vs2 vva2 0#32 vd2) (hvd20 : 0 < vd2.size) (hvd21 : 32 < ubyte vd2 0) (hvd22 : 32 < ubyte vd2 (vd2.size - 1))
    (b1 : ByteVals kd2) (b2 : ByteVals kd1) (q1 : kk < kd2.size) (q2 : kk < kd1.size)
    (heq : ∀ i < kk, ubyte kd2 i = ubyte kd1 i) (hdiff : ubyte kd2 kk ≠ ubyte kd1 kk)
    (t1 : ubyte kd2 kk ∈ tchars) (t2 : ubyte kd1 kk ∈ tchars) (c1 : NoCap (ubyte kd2 kk)) (c2 : NoCap (ubyte kd1 kk))
    (hX : EmptyIs h x) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo) (hmt : h.mirrors.lookup (.cls 3742) = some mt)
    (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    ∃ h' hh, Calls (GenHttp.Prog env) 11884 GenHttp.java_net_http_HttpHeaders.«headersOf».id [.ref (.addr m), .ref (.addr filt)] h
        (.returned (some (.ref (.addr hh))) h') ∧ Upd h h' [] ∧
      TwoHeader h' hh k1 vs1 k2 vs2 (decide (ubyte kd2 kk < ubyte kd1 kk)) x := by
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
  -- the lambda's run on the first entry
  have hr28 := hr.upd u0_28
  have hL28 : ListReady h28 e0 := by
    obtain ⟨ws, a1, a2, a3⟩ := hL; exact ⟨ws, by rw [u0_28.staticsOf]; exact a1, a2, by rw [k28 e0 (get?_lt a3)]; exact a3⟩
  obtain ⟨kfs1, hko1, -, -⟩ := hk1.obj
  obtain ⟨kfs2, hko2, -, -⟩ := hk2.obj
  have st28 : ∀ c, h.started c = true → h28.started c = true := fun c hc => by rw [u0_28.started]; exact hc
  obtain ⟨H29, rl0, u29, s29, o29, e29, l29, tl29, ta29⟩ := lambda0_runs env (h := h28) (f := filt) (T := h18.size) (O := h.size)
    (NA := .addr h8.size) (k := k1) (VL := VL1) (tmc := 0#32) (tm := 0#32) (tfs := TF) (cmp := cmp)
    (by rw [u0_28.started]; simp [Heap.started, hhvs]) (st28 _ hU) (st28 _ hM) (st28 _ hI2) (st28 _ hA) (st28 _ hIC)
    (st28 _ h12) (st28 _ hAr) (st28 _ hS) (st28 _ hE) hr28 (by rw [k28 filt (get?_lt hf)]; exact hf)
    (hk1.upd u0_28 (by simp) (by simp)) hk10 hk11 hk12 (by rw [k28 VL1 (get?_lt hVL1)]; exact hVL1)
    (by rw [k28 va1 (get?_lt hva1)]; exact hva1) hv10 hv12 hv1s (hv1.upd u0_28 (by simp) (by simp)) hvd10 hvd11 hvd12
    hT28 hL28 (by have := get?_lt hVL1; omega) ht28 (by rw [eTF]; rfl) (by rw [eTF]; rfl) (by rw [eTF]; rfl)
    (by rw [k28 cmp (get?_lt hc)]; exact hc)
    (by obtain ⟨ws, a1, a2⟩ := hX; exact ⟨ws, by rw [u0_28.staticsOf]; exact a1, a2⟩) (by rw [u0_28.mirrors]; exact hmo)
  have hacc1 := indy1Accept_runs env (act := h24.size) g28 (by rw [k28 k1 (get?_lt hko1)]; exact hko1)
    (by rw [k28 VL1 (get?_lt hVL1)]; exact hVL1) rl0 ⟨_, rfl⟩
  have u0_29 : Upd h H29 ([] ++ [] ++ [h18.size, h.size]) := u0_28.trans u29
  have k29 : ∀ a, a < h.size → H29.get? a = h.get? a := fun a ha => u0_29.objs a ha (by simp; omega)
  have st29 : ∀ c, h.started c = true → H29.started c = true := fun c hc => by rw [u0_29.started]; exact hc
  -- the lambda's run on the second entry
  have hLR29 : LatinReady H29 ia := by
    obtain ⟨l1, l2, lvs, lfs, l3, l4, l5⟩ := hLR
    exact ⟨st29 _ l1, st29 _ l2, lvs, lfs, by rw [u0_29.staticsOf]; exact l3, l4, by rw [k29 ia (get?_lt l5)]; exact l5⟩
  obtain ⟨H30, rl1, u30, s30, o30, r30, e30, l30⟩ := lambda0_more env (h := H29) (f := filt) (T := h18.size) (O := h.size)
    (NA := .addr h8.size) (k := k2) (VL := VL2) (A := h28.size + 1) (r := h28.size + 4) (k0 := k1) (cmp := cmp)
    (tmc := 0#32 + 1#32 + 1#32) (tm := 0#32 + 1#32) (sz := 1#32)
    (tfs := treeOne TF (h28.size + 4) 0#32) (rfs := HttpHeadersOf.entryOf k1 (h28.size + 3))
    (by rw [u0_29.started]; simp [Heap.started, hhvs]) (st29 _ hU) (st29 _ hM) (st29 _ hI2) (st29 _ hA) (st29 _ hIC)
    (st29 _ h12) (st29 _ hAr) (st29 _ hS) (st29 _ hE) (hr.upd u0_29) hLR29 (by rw [k29 filt (get?_lt hf)]; exact hf)
    (hk2.upd u0_29 (by simp; have := get?_lt hko2; omega) (by simp; have := get?_lt hk2.arr; omega)) hk20 hk21 hk22
    (by rw [k29 VL2 (get?_lt hVL2)]; exact hVL2) (by rw [k29 va2 (get?_lt hva2)]; exact hva2) hv20 hv22 hv2s
    (hv2.upd u0_29 (by simp; have := get?_lt hv2.obj.choose_spec.1; omega) (by simp; have := get?_lt hv2.arr; omega))
    hvd20 hvd21 hvd22 tl29 ta29 (by simp) (by simp) (by have := get?_lt hVL2; omega) (by have := get?_lt hva2; omega)
    o29 (by simp only [treeOne]; rw [eTF]; rfl) (by simp only [treeOne]; rw [eTF]; rfl) (by simp only [treeOne]; rw [eTF]; rfl)
    (by simp only [treeOne]; rw [eTF]; rfl) (by rw [k29 cmp (get?_lt hc)]; exact hc) e29 rfl rfl rfl rfl (by simp [HttpHeadersOf.entryOf])
    (hk1.upd u0_29 (by simp; have := get?_lt hko1; omega) (by simp; have := get?_lt hk1.arr; omega)) b1 b2 q1 q2 heq hdiff t1 t2 c1 c2
    (by obtain ⟨ws, a1, a2⟩ := hX; exact ⟨ws, by rw [u0_29.staticsOf]; exact a1, a2⟩) (by rw [u0_29.mirrors]; exact hmo)
  have hg29 : H29.get? h24.size = some (.obj 11885 #[.ref (.addr filt), .ref (.addr h18.size), .ref (.addr h.size), .ref (.addr h8.size)]) := by
    rw [u29.objs _ (by rw [s28]; omega) (by simp; omega)]; exact g28
  have hacc2 := indy1Accept_runs env (act := h24.size) hg29 (by rw [k29 k2 (get?_lt hko2)]; exact hko2)
    (by rw [k29 VL2 (get?_lt hVL2)]; exact hVL2) rl1 ⟨_, rfl⟩
  have k30 : ∀ a, a < h.size → H30.get? a = h.get? a := fun a ha => by
    rw [u30.objs a (by rw [s29, s28, s24]; omega) (by simp; omega), k29 a ha]
  have hfe := forEach_two env (h := h28) (h1 := H29) (h2 := H30) (act := h24.size) (by rw [k28 m (get?_lt hm)]; exact hm) hm2 hm4 hsz hm5
    (by rw [k28 tb (get?_lt htb)]; exact htb) hd hi12 hi2 hd1 hd2 hnull (by rw [k28 n1 (get?_lt hn1)]; exact hn1)
    (by rw [k28 n2 (get?_lt hn2)]; exact hn2) hacc1 hacc2
    (by rw [k29 m (get?_lt hm), k28 m (get?_lt hm)]) (by rw [k29 tb (get?_lt htb), k28 tb (get?_lt htb)])
    (by rw [k29 n1 (get?_lt hn1), k28 n1 (get?_lt hn1)]) (by rw [k29 n2 (get?_lt hn2), k28 n2 (get?_lt hn2)])
    (by rw [k30 m (get?_lt hm), k28 m (get?_lt hm)]) (by rw [k30 tb (get?_lt htb), k28 tb (get?_lt htb)])
    (by rw [k30 n2 (get?_lt hn2), k28 n2 (get?_lt hn2)])
  -- other.isEmpty(): false
  obtain ⟨TF2, eTF2⟩ : ∃ y : Array Value, y = ((treeOne TF (h28.size + 4) 0#32).setIfInBounds 4 (.int (1#32 + 1#32))).setIfInBounds 5
      (.int (0#32 + 1#32 + 1#32)) := ⟨_, rfl⟩
  rw [← eTF2] at o30
  have h4two : TF2[4]? = some (.int 2#32) := by rw [eTF2, treeOne, eTF]; rfl
  have hie := treeIsEmpty_ne env o30 h4two (by decide)
  -- new HttpHeaders(Collections.unmodifiableMap(other)), at H30.size
  have hfl84 : (GenHttp.Prog env).fieldsOf 11884 = #[.ref .null] := by kernel_rfl
  have u0_30 : Upd h H30 ([] ++ [] ++ [h18.size, h.size] ++ [h18.size, h.size, h28.size + 1, h28.size + 4]) := u0_29.trans u30
  obtain ⟨HA, eHA⟩ : ∃ y, y = H30.alloc (.obj 11884 #[.ref .null]) := ⟨_, rfl⟩
  have uA : Upd H30 HA [] := by rw [eHA]; exact Upd.alloc _ _
  have u0_A := u0_30.trans uA
  have htA : HA.get? h.size = some (.obj 3742 TF2) := by
    rw [uA.objs _ (by rw [s30, s29, s28, s24]; omega) (by simp)]; exact o30
  have hum := unmodifiable_runs env (h := HA) (t := h.size) (by rw [u0_A.started]; exact hCo)
    (by rw [u0_A.started]; exact hUM) htA (by rw [u0_A.mirrors]; exact hmt) (by rw [u0_A.mirrors]; exact hmu) hne
  have sA : HA.size = H30.size + 1 := by rw [eHA, size_alloc]
  have hHH : (wrapped HA h.size).get? H30.size = some (.obj 11884 #[.ref .null]) := by
    simp only [wrapped]; rw [get?_put_ne (by omega), get?_alloc_lt (by omega), eHA, get?_alloc_self]
  have hhi := httpHeadersInit_runs env (m := HA.size) hHH
  refine ⟨((wrapped HA h.size).put H30.size (.obj 11884 (#[Value.ref .null].setIfInBounds 0 (.ref (.addr HA.size))))),
    H30.size, ?_, ?_, ?_⟩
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
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [u0_30.started]; simp [Heap.started, hhvs])) ?_
    rw [← eHA]
    refine ARun.callRet hum rfl ?_
    refine ARun.callRet hhi rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_net_http_HttpHeaders.«headersOf».step, GenHttp.java_net_http_HttpHeaders.«headersOf».step_b31]
    exact ARun.halt
  · have uW : Upd HA (wrapped HA h.size) ([] ++ [HA.size]) := by
      simp only [wrapped]; exact (Upd.alloc _ _).trans (Upd.put _ _ _)
    have uF := (u0_A.trans uW).trans (Upd.put (wrapped HA h.size) H30.size
      (.obj 11884 (#[Value.ref .null].setIfInBounds 0 (.ref (.addr HA.size)))))
    exact uF.restrict (fun y hy hl => by simp at hy; omega)
  · have sW : (wrapped HA h.size).size = HA.size + 1 := by simp only [wrapped, size_put, size_alloc]
    have kF : ∀ a, a < HA.size → a ≠ H30.size →
        ((wrapped HA h.size).put H30.size (.obj 11884 (#[Value.ref .null].setIfInBounds 0 (.ref (.addr HA.size))))).get? a =
        HA.get? a := fun a ha hne => by
      rw [get?_put_ne hne]; simp only [wrapped]; rw [get?_put_ne (by omega), get?_alloc_lt ha]
    have kA : ∀ a, a < H30.size → HA.get? a = H30.get? a := fun a ha => uA.objs a ha (by simp)
    have l30' : H30.get? (h28.size + 3) = some (.obj 3588 #[.ref (.addr vs1), .ref x]) := by
      rw [u30.objs _ (by rw [s28] at *; omega) (by simp; omega), l29]
    refine ⟨HA.size, h.size, h28.size + 4, H29.size + 3, h28.size + 3, H29.size + 2, TF2,
      #[Value.ref .null, .ref .null, .ref .null, .ref .null].setIfInBounds 0 (.ref (.addr h.size)),
      (childSet (HttpHeadersOf.entryOf k1 (h28.size + 3)) (decide (ubyte kd2 kk < ubyte kd1 kk)) (H29.size + 3)).setIfInBounds 5
        (.int (1#32 &&& 1#32)),
      (entryOfP k2 (H29.size + 2) (.addr (h28.size + 4))).setIfInBounds 5 (.int (0#32 &&& 1#32)),
      ?_, ?_, rfl, ?_, ?_, h4two, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [get?_put_self (by rw [sW]; omega)]; rfl
    · rw [get?_put_ne (by omega)]; simp only [wrapped]; rw [get?_put_self (by rw [size_alloc]; omega)]
    · rw [kF _ (by omega) (by omega), htA]
    · rw [eTF2, treeOne, eTF]; rfl
    · rw [kF _ (by rw [sA]; omega) (by omega), kA _ (by omega), r30]
    · cases decide (ubyte kd2 kk < ubyte kd1 kk) <;> rfl
    · cases decide (ubyte kd2 kk < ubyte kd1 kk) <;> rfl
    · cases decide (ubyte kd2 kk < ubyte kd1 kk) <;> rfl
    · cases decide (ubyte kd2 kk < ubyte kd1 kk) <;> rfl
    · rw [kF _ (by rw [sA]; omega) (by omega), kA _ (by omega), e30]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [kF _ (by rw [sA]; omega) (by omega), kA _ (by omega), l30']
    · rw [kF _ (by rw [sA]; omega) (by omega), kA _ (by omega), l30]

/-- **`HttpHeaders.of(map, ACCEPT_ALL)`** of a `HashMap` with two entries: an `HttpHeaders` with
    those two fields, in a `TreeMap` ordered by `CASE_INSENSITIVE_ORDER`. -/
theorem of_two (env : Env) {h : Heap} {m e0 cmp noh filt tb n1 n2 i1 i2 ia kk mo mt mu : Nat}
    {k1 ka1 VL1 va1 vs1 vva1 k2 ka2 VL2 va2 vs2 vva2 : Nat}
    {mfs ffs cfs : Array Value} {d varr1 varr2 : Array Ref} {kd1 vd1 kd2 vd2 : Array I32} {mc sz hs1 hs2 vmc1 vmc2 : I32} {x : Ref}
    (hR : OfReady h e0 cmp noh) (hU : h.started 12763 = true) (hM : h.started 2251 = true)
    (hI2 : h.started 11886 = true) (hA : h.started 3417 = true) (hIC : h.started 3582 = true)
    (h12 : h.started 3588 = true) (hAr : h.started 3424 = true) (hS : h.started 2322 = true) (hE : h.started 3745 = true)
    (hCo : h.started 3440 = true) (hUM : h.started 3467 = true)
    (hr : StringReady h) (hLR : LatinReady h ia) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb))) (hm4 : mfs[4]? = some (.int sz))
    (hsz : BitVec.sle sz 0#32 = false) (hm5 : mfs[5]? = some (.int mc))
    (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16) (hi12 : i1 < i2) (hi2 : i2 < 16)
    (hd1 : d[i1]? = some (.addr n1)) (hd2 : d[i2]? = some (.addr n2))
    (hnull : ∀ j, j < 16 → j ≠ i1 → j ≠ i2 → d[j]? = some .null)
    (hn1 : h.get? n1 = some (.obj 3548 (nodeFields hs1 (.addr k1) (.addr VL1) .null)))
    (hn2 : h.get? n2 = some (.obj 3548 (nodeFields hs2 (.addr k2) (.addr VL2) .null)))
    (hk1 : StrFields h k1 ka1 0#32 kd1) (hk10 : 0 < kd1.size) (hk11 : 32 < ubyte kd1 0) (hk12 : 32 < ubyte kd1 (kd1.size - 1))
    (hVL1 : h.get? VL1 = some (.obj 3417 (listOf vmc1 va1 1))) (hva1 : h.get? va1 = some (.rarr (.cls 0) varr1))
    (hv10 : varr1[0]? = some (.addr vs1)) (hv12 : 2 ≤ varr1.size) (hv1s : varr1.size < 2 ^ 31)
    (hv1 : StrFields h vs1 vva1 0#32 vd1) (hvd10 : 0 < vd1.size) (hvd11 : 32 < ubyte vd1 0) (hvd12 : 32 < ubyte vd1 (vd1.size - 1))
    (hk2 : StrFields h k2 ka2 0#32 kd2) (hk20 : 0 < kd2.size) (hk21 : 32 < ubyte kd2 0) (hk22 : 32 < ubyte kd2 (kd2.size - 1))
    (hVL2 : h.get? VL2 = some (.obj 3417 (listOf vmc2 va2 1))) (hva2 : h.get? va2 = some (.rarr (.cls 0) varr2))
    (hv20 : varr2[0]? = some (.addr vs2)) (hv22 : 2 ≤ varr2.size) (hv2s : varr2.size < 2 ^ 31)
    (hv2 : StrFields h vs2 vva2 0#32 vd2) (hvd20 : 0 < vd2.size) (hvd21 : 32 < ubyte vd2 0) (hvd22 : 32 < ubyte vd2 (vd2.size - 1))
    (b1 : ByteVals kd2) (b2 : ByteVals kd1) (q1 : kk < kd2.size) (q2 : kk < kd1.size)
    (heq : ∀ i < kk, ubyte kd2 i = ubyte kd1 i) (hdiff : ubyte kd2 kk ≠ ubyte kd1 kk)
    (t1 : ubyte kd2 kk ∈ tchars) (t2 : ubyte kd1 kk ∈ tchars) (c1 : NoCap (ubyte kd2 kk)) (c2 : NoCap (ubyte kd1 kk))
    (hX : EmptyIs h x) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo) (hmt : h.mirrors.lookup (.cls 3742) = some mt)
    (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    ∃ h' hh, Calls (GenHttp.Prog env) 11884 GenHttp.java_net_http_HttpHeaders.«of».id [.ref (.addr m), .ref (.addr filt)] h
        (.returned (some (.ref (.addr hh))) h') ∧ Upd h h' [] ∧
      TwoHeader h' hh k1 vs1 k2 vs2 (decide (ubyte kd2 kk < ubyte kd1 kk)) x := by
  obtain ⟨h', hh, hrun, hu, ho⟩ := headersOf_two env hR hU hM hI2 hA hIC h12 hAr hS hE hCo hUM hr hLR hf hc hm hm2 hm4 hsz hm5 htb hd hi12 hi2 hd1 hd2 hnull hn1 hn2 hk1 hk10 hk11 hk12 hVL1 hva1 hv10 hv12 hv1s hv1 hvd10 hvd11 hvd12 hk2 hk20 hk21 hk22 hVL2 hva2 hv20 hv22 hv2s hv2 hvd20 hvd21 hvd22 b1 b2 q1 q2 heq hdiff t1 t2 c1 c2 hX hmo hmt hmu hne
  refine ⟨h', hh, ?_, hu, ho⟩
  obtain ⟨hvs', hhvs, _⟩ := hR.headers
  rw [GenHttp.java_net_http_HttpHeaders.«of».calls_iff env _ _ h (by simp [Heap.started, hhvs])]
  simp only [AReaches, GenHttp.java_net_http_HttpHeaders.«of».step, GenHttp.java_net_http_HttpHeaders.«of».step_b0]
  refine ARun.callRet (requireNonNull_runs env h m) rfl ?_
  refine ARun.callRet (requireNonNull_runs env h filt) rfl ?_
  exact ARun.callRet hrun rfl ARun.halt

/-! ### The head with two fields -/

/-- What `of_two` needs: a map with two entries, `k1` (with `vs1`) in the lower bucket. -/
def TwoReady (h : Heap) (m filt k1 vs1 k2 vs2 : Nat) (left : Bool) (x : Ref) : Prop :=
  ∃ (e0 cmp noh tb n1 n2 i1 i2 ia kk mo mt mu : Nat) (ka1 VL1 va1 vva1 ka2 VL2 va2 vva2 : Nat) (mfs ffs cfs : Array Value) (d varr1 varr2 : Array Ref) (kd1 vd1 kd2 vd2 : Array I32) (mc sz hs1 hs2 vmc1 vmc2 : I32),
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
    LatinReady h ia ∧
    h.get? filt = some (.obj 12764 ffs) ∧
    h.get? cmp = some (.obj 2312 cfs) ∧
    h.get? m = some (.obj 3539 mfs) ∧
    mfs[2]? = some (.ref (.addr tb)) ∧
    mfs[4]? = some (.int sz) ∧
    BitVec.sle sz 0#32 = false ∧
    mfs[5]? = some (.int mc) ∧
    h.get? tb = some (.rarr (.cls 3548) d) ∧
    d.size = 16 ∧
    i1 < i2 ∧
    i2 < 16 ∧
    d[i1]? = some (.addr n1) ∧
    d[i2]? = some (.addr n2) ∧
    (∀ j, j < 16 → j ≠ i1 → j ≠ i2 → d[j]? = some .null) ∧
    h.get? n1 = some (.obj 3548 (nodeFields hs1 (.addr k1) (.addr VL1) .null)) ∧
    h.get? n2 = some (.obj 3548 (nodeFields hs2 (.addr k2) (.addr VL2) .null)) ∧
    StrFields h k1 ka1 0#32 kd1 ∧
    0 < kd1.size ∧
    32 < ubyte kd1 0 ∧
    32 < ubyte kd1 (kd1.size - 1) ∧
    h.get? VL1 = some (.obj 3417 (listOf vmc1 va1 1)) ∧
    h.get? va1 = some (.rarr (.cls 0) varr1) ∧
    varr1[0]? = some (.addr vs1) ∧
    2 ≤ varr1.size ∧
    varr1.size < 2 ^ 31 ∧
    StrFields h vs1 vva1 0#32 vd1 ∧
    0 < vd1.size ∧
    32 < ubyte vd1 0 ∧
    32 < ubyte vd1 (vd1.size - 1) ∧
    StrFields h k2 ka2 0#32 kd2 ∧
    0 < kd2.size ∧
    32 < ubyte kd2 0 ∧
    32 < ubyte kd2 (kd2.size - 1) ∧
    h.get? VL2 = some (.obj 3417 (listOf vmc2 va2 1)) ∧
    h.get? va2 = some (.rarr (.cls 0) varr2) ∧
    varr2[0]? = some (.addr vs2) ∧
    2 ≤ varr2.size ∧
    varr2.size < 2 ^ 31 ∧
    StrFields h vs2 vva2 0#32 vd2 ∧
    0 < vd2.size ∧
    32 < ubyte vd2 0 ∧
    32 < ubyte vd2 (vd2.size - 1) ∧
    ByteVals kd2 ∧
    ByteVals kd1 ∧
    kk < kd2.size ∧
    kk < kd1.size ∧
    (∀ i < kk, ubyte kd2 i = ubyte kd1 i) ∧
    ubyte kd2 kk ≠ ubyte kd1 kk ∧
    ubyte kd2 kk ∈ tchars ∧
    ubyte kd1 kk ∈ tchars ∧
    NoCap (ubyte kd2 kk) ∧
    NoCap (ubyte kd1 kk) ∧
    EmptyIs h x ∧
    h.mirrors.lookup (.arr (.cls 0)) = some mo ∧
    h.mirrors.lookup (.cls 3742) = some mt ∧
    h.mirrors.lookup (.cls 3467) = some mu ∧
    mt ≠ mu ∧
    left = decide (ubyte kd2 kk < ubyte kd1 kk)

theorem TwoReady.run (env : Env) {h : Heap} {m filt k1 vs1 k2 vs2 : Nat} {left : Bool} {x : Ref}
    (hT : TwoReady h m filt k1 vs1 k2 vs2 left x) :
    ∃ h' hh, Calls (GenHttp.Prog env) 11884 GenHttp.java_net_http_HttpHeaders.«of».id [.ref (.addr m), .ref (.addr filt)] h
        (.returned (some (.ref (.addr hh))) h') ∧ Upd h h' [] ∧ TwoHeader h' hh k1 vs1 k2 vs2 left x := by
  obtain ⟨e0, cmp, noh, tb, n1, n2, i1, i2, ia, kk, mo, mt, mu, ka1, VL1, va1, vva1, ka2, VL2, va2, vva2, mfs, ffs, cfs, d, varr1, varr2, kd1, vd1, kd2, vd2, mc, sz, hs1, hs2, vmc1, vmc2,
    hR, hU, hM, hI2, hA, hIC, h12, hAr, hS, hE, hCo, hUM, hr, hLR, hf, hc, hm, hm2, hm4, hsz, hm5, htb, hd, hi12, hi2, hd1, hd2, hnull, hn1, hn2, hk1, hk10, hk11, hk12, hVL1, hva1, hv10, hv12, hv1s, hv1, hvd10, hvd11, hvd12, hk2, hk20, hk21, hk22, hVL2, hva2, hv20, hv22, hv2s, hv2, hvd20, hvd21, hvd22, b1, b2, q1, q2, heq, hdiff, t1, t2, c1, c2, hX, hmo, hmt, hmu, hne, hleft⟩ := hT
  subst hleft
  exact of_two env hR hU hM hI2 hA hIC h12 hAr hS hE hCo hUM hr hLR hf hc hm hm2 hm4 hsz hm5 htb hd hi12 hi2 hd1 hd2 hnull hn1 hn2 hk1 hk10 hk11 hk12 hVL1 hva1 hv10 hv12 hv1s hv1 hvd10 hvd11 hvd12 hk2 hk20 hk21 hk22 hVL2 hva2 hv20 hv22 hv2s hv2 hvd20 hvd21 hvd22 b1 b2 q1 q2 heq hdiff t1 t2 c1 c2 hX hmo hmt hmu hne

/-- **Carried over** a step that changed only the parser `p` and the buffer `b` (and added
    objects), keeping the statics, interned strings and class objects. -/
theorem TwoReady.keep {h h' : Heap} {m filt k1 vs1 k2 vs2 p b : Nat} {left : Bool} {x : Ref} {pfs bfs : Array Value}
    (hT : TwoReady h m filt k1 vs1 k2 vs2 left x)
    (hst : h'.statics = h.statics) (hd' : h'.done = h.done) (hmi : h'.mirrors = h.mirrors)
    (hobj : ∀ a, a < h.size → a ≠ p → a ≠ b → h'.get? a = h.get? a)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs)) :
    TwoReady h' m filt k1 vs1 k2 vs2 left x := by
  obtain ⟨e0, cmp, noh, tb, n1, n2, i1, i2, ia, kk, mo, mt, mu, ka1, VL1, va1, vva1, ka2, VL2, va2, vva2, mfs, ffs, cfs, d, varr1, varr2, kd1, vd1, kd2, vd2, mc, sz, hs1, hs2, vmc1, vmc2,
    hR, hU, hM, hI2, hA, hIC, h12, hAr, hS, hE, hCo, hUM, hr, hLR, hf, hc, hm, hm2, hm4, hsz, hm5, htb, hd, hi12, hi2, hd1, hd2, hnull, hn1, hn2, hk1, hk10, hk11, hk12, hVL1, hva1, hv10, hv12, hv1s, hv1, hvd10, hvd11, hvd12, hk2, hk20, hk21, hk22, hVL2, hva2, hv20, hv22, hv2s, hv2, hvd20, hvd21, hvd22, b1, b2, q1, q2, heq, hdiff, t1, t2, c1, c2, hX, hmo, hmt, hmu, hne, hleft⟩ := hT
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
  have oLR : LatinReady h' ia := by
    obtain ⟨l1, l2, lvs, lfs, l3, l4, l5⟩ := hLR
    exact ⟨by rw [sted]; exact l1, by rw [sted]; exact l2, lvs, lfs, by rw [sto]; exact l3, l4, go l5 (by decide) (by decide)⟩
  have oX : EmptyIs h' x := by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [sto]; exact x1, x2⟩
  exact ⟨e0, cmp, noh, tb, n1, n2, i1, i2, ia, kk, mo, mt, mu, ka1, VL1, va1, vva1, ka2, VL2, va2, vva2, mfs, ffs, cfs, d, varr1, varr2, kd1, vd1, kd2, vd2, mc, sz, hs1, hs2, vmc1, vmc2,
    oR, by rw [sted]; exact hU, by rw [sted]; exact hM, by rw [sted]; exact hI2, by rw [sted]; exact hA, by rw [sted]; exact hIC, by rw [sted]; exact h12, by rw [sted]; exact hAr, by rw [sted]; exact hS, by rw [sted]; exact hE, by rw [sted]; exact hCo, by rw [sted]; exact hUM, oStr, oLR, go hf (by decide) (by decide), go hc (by decide) (by decide), go hm (by decide) (by decide), hm2, hm4, hsz, hm5, gr htb, hd, hi12, hi2, hd1, hd2, hnull, go hn1 (by decide) (by decide), go hn2 (by decide) (by decide), sf hk1, hk10, hk11, hk12, go hVL1 (by decide) (by decide), gr hva1, hv10, hv12, hv1s, sf hv1, hvd10, hvd11, hvd12, sf hk2, hk20, hk21, hk22, go hVL2 (by decide) (by decide), gr hva2, hv20, hv22, hv2s, sf hv2, hvd20, hvd21, hvd22, b1, b2, q1, q2, heq, hdiff, t1, t2, c1, c2, oX, by rw [hmi]; exact hmo, by rw [hmi]; exact hmt, by rw [hmi]; exact hmu, hne, hleft⟩

theorem byteVals_ranged {D : Array I32} (hb : ByteVals D) (b e : Nat) (he : e ≤ D.size) (hbe : b ≤ e) :
    ByteVals (Specs.JDKSubstring.ranged D b e) := by
  intro x hx
  rw [Array.mem_toList_iff, Array.mem_iff_getElem?] at hx
  obtain ⟨i, hi⟩ := hx
  simp only [Specs.JDKSubstring.ranged] at hi
  rw [copyWithin_from_getElem? _ _ _ _ _ (by omega) (by simp)] at hi
  split at hi
  · exact hb x (by rw [Array.mem_toList_iff, Array.mem_iff_getElem?]; exact ⟨_, hi⟩)
  · rw [Array.getElem?_replicate] at hi
    split at hi
    · simp at hi; subst hi; decide
    · simp at hi

/-- What `of_two` needs of one field: its name `k`, a list `VL` of its one value `vs`. -/
def FieldFacts (h : Heap) (k ka VL va vs vva : Nat) (kd vd : Array I32) (varr : Array Ref) (vmc : I32) : Prop :=
  StrFields h k ka 0#32 kd ∧ 0 < kd.size ∧ 32 < ubyte kd 0 ∧ 32 < ubyte kd (kd.size - 1) ∧
  h.get? VL = some (.obj 3417 (listOf vmc va 1)) ∧ h.get? va = some (.rarr (.cls 0) varr) ∧
  varr[0]? = some (.addr vs) ∧ 2 ≤ varr.size ∧ varr.size < 2 ^ 31 ∧
  StrFields h vs vva 0#32 vd ∧ 0 < vd.size ∧ 32 < ubyte vd 0 ∧ 32 < ubyte vd (vd.size - 1) ∧ ByteVals kd

/-- The facts of a field `addHeaderFromString` filed. -/
theorem fieldFacts_of {h : Heap} {k ka VL va vs vva : Nat} {D : Array I32} {idx L E : Nat} {MAX : I32} {S : I64}
    (hA : AddPre D idx L E MAX S) (name : StrFields h k ka 0#32 (Specs.JDKSubstring.ranged D 0 idx))
    (list : h.get? VL = some (.obj 3417 #[.int 1#32, .ref (.addr va), .int 1#32]))
    (elems : h.get? va = some (.rarr (.cls 0) ((Array.replicate 10 .null).setIfInBounds 0 (.addr vs))))
    (value : StrFields h vs vva 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)) :
    FieldFacts h k ka VL va vs vva (Specs.JDKSubstring.ranged D 0 idx)
      (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)
      ((Array.replicate 10 .null).setIfInBounds 0 (.addr vs)) 1#32 := by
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
  refine ⟨name, by rw [hNs]; omega, ?_, ?_, list, elems, by simp, by simp, by simp, value, by rw [hVs]; omega, ?_, ?_,
    byteVals_ranged hA.bv 0 idx (by have := hA.lt; omega) (by omega)⟩
  · rw [hNu 0 (by omega)]; exact tchar_gt (hA.name 0 (by omega)).1
  · rw [hNs, hNu (idx - 1) (by omega)]; exact tchar_gt (hA.name (idx - 1) (by omega)).1
  · rw [hVu 0 (by omega), Nat.add_zero]; exact hcut.first
  · rw [hVs, hVu (E - L - 1) (by omega), show L + (E - L - 1) = E - 1 by omega]; exact hcut.last

theorem twoReady_mk {h : Heap} {m e0 cmp noh filt tb n1 n2 i1 i2 ia kk mo mt mu : Nat} {k1 ka1 VL1 va1 vs1 vva1 k2 ka2 VL2 va2 vs2 vva2 : Nat} {mfs ffs cfs : Array Value} {d varr1 varr2 : Array Ref} {kd1 vd1 kd2 vd2 : Array I32} {mc sz hs1 hs2 vmc1 vmc2 : I32} {x : Ref}
    (hR : OfReady h e0 cmp noh) (hU : h.started 12763 = true) (hM : h.started 2251 = true) (hI2 : h.started 11886 = true) (hA : h.started 3417 = true) (hIC : h.started 3582 = true) (h12 : h.started 3588 = true) (hAr : h.started 3424 = true) (hS : h.started 2322 = true) (hE : h.started 3745 = true) (hCo : h.started 3440 = true) (hUM : h.started 3467 = true) (hr : StringReady h) (hLR : LatinReady h ia) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs)) (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb))) (hm4 : mfs[4]? = some (.int sz)) (hsz : BitVec.sle sz 0#32 = false) (hm5 : mfs[5]? = some (.int mc)) (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16) (hi12 : i1 < i2) (hi2 : i2 < 16) (hd1 : d[i1]? = some (.addr n1)) (hd2 : d[i2]? = some (.addr n2)) (hnull : ∀ j, j < 16 → j ≠ i1 → j ≠ i2 → d[j]? = some .null) (hn1 : h.get? n1 = some (.obj 3548 (nodeFields hs1 (.addr k1) (.addr VL1) .null))) (hn2 : h.get? n2 = some (.obj 3548 (nodeFields hs2 (.addr k2) (.addr VL2) .null))) (F1 : FieldFacts h k1 ka1 VL1 va1 vs1 vva1 kd1 vd1 varr1 vmc1) (F2 : FieldFacts h k2 ka2 VL2 va2 vs2 vva2 kd2 vd2 varr2 vmc2) (q1 : kk < kd2.size) (q2 : kk < kd1.size) (heq : ∀ i < kk, ubyte kd2 i = ubyte kd1 i) (hdiff : ubyte kd2 kk ≠ ubyte kd1 kk) (t1 : ubyte kd2 kk ∈ tchars) (t2 : ubyte kd1 kk ∈ tchars) (c1 : NoCap (ubyte kd2 kk)) (c2 : NoCap (ubyte kd1 kk)) (hX : EmptyIs h x) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo) (hmt : h.mirrors.lookup (.cls 3742) = some mt) (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    TwoReady h m filt k1 vs1 k2 vs2 (decide (ubyte kd2 kk < ubyte kd1 kk)) x := by
  obtain ⟨hk1, hk10, hk11, hk12, hVL1, hva1, hv10, hv12, hv1s, hv1, hvd10, hvd11, hvd12, b2⟩ := F1
  obtain ⟨hk2, hk20, hk21, hk22, hVL2, hva2, hv20, hv22, hv2s, hv2, hvd20, hvd21, hvd22, b1⟩ := F2
  exact ⟨e0, cmp, noh, tb, n1, n2, i1, i2, ia, kk, mo, mt, mu, ka1, VL1, va1, vva1, ka2, VL2, va2, vva2, mfs, ffs, cfs, d, varr1, varr2, kd1, vd1, kd2, vd2, mc, sz, hs1, hs2, vmc1, vmc2, hR, hU, hM, hI2, hA, hIC, h12, hAr, hS, hE, hCo, hUM, hr, hLR, hf, hc, hm, hm2, hm4, hsz, hm5, htb, hd, hi12, hi2, hd1, hd2, hnull, hn1, hn2, hk1, hk10, hk11, hk12, hVL1, hva1, hv10, hv12, hv1s, hv1, hvd10, hvd11, hvd12, hk2, hk20, hk21, hk22, hVL2, hva2, hv20, hv22, hv2s, hv2, hvd20, hvd21, hvd22, b1, b2, q1, q2, heq, hdiff, t1, t2, c1, c2, hX, hmo, hmt, hmu, hne, rfl⟩

theorem tab2_facts (B1 B2 a b : Nat) (h1 : B1 < 16) (h2 : B2 < 16) (hne : B1 ≠ B2) :
    (((Array.replicate 16 Ref.null).setIfInBounds B1 (.addr a)).setIfInBounds B2 (.addr b)).size = 16 ∧
    (((Array.replicate 16 Ref.null).setIfInBounds B1 (.addr a)).setIfInBounds B2 (.addr b))[B1]? = some (.addr a) ∧
    (((Array.replicate 16 Ref.null).setIfInBounds B1 (.addr a)).setIfInBounds B2 (.addr b))[B2]? = some (.addr b) ∧
    ∀ j, j < 16 → j ≠ B1 → j ≠ B2 →
      (((Array.replicate 16 Ref.null).setIfInBounds B1 (.addr a)).setIfInBounds B2 (.addr b))[j]? = some .null := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hne), Array.getElem?_setIfInBounds_self_of_lt (by simp; omega)]
  · rw [Array.getElem?_setIfInBounds_self_of_lt (by simp; omega)]
  · intro j hj e1 e2
    rw [Array.getElem?_setIfInBounds_ne (Ne.symm e2), Array.getElem?_setIfInBounds_ne (Ne.symm e1)]; simp [hj]

/-- The bucket of a name in a table of 16. -/
abbrev bucketOf (D : Array I32) (idx : Nat) : Nat := ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom D 0 idx))).toNat

/-- What `of_two` needs, from the two fields `addHeaderFromString` filed: the first (`D1`, at
    `n1`, its objects as `Filed` made them) and the second (`Filed2`, into the first's table). The
    entry of the lower bucket comes first. -/
theorem twoReady_of_filed2 {H : Heap} {n1 n2 p m filt e0 cmp noh mo mt mu ia kk : Nat} {pfsB mfs ffs cfs : Array Value}
    {mc MAX : I32} {S1 S2 : I64} {D1 D2 : Array I32} {idx1 L1 E1 idx2 L2 E2 : Nat} {xE : Ref}
    (g1n : H.get? (n1 + 8) = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom D1 0 idx1))) (.addr n1) (.addr (n1 + 7)) .null)))
    (g1name : StrFields H n1 (n1 + 1) 0#32 (Specs.JDKSubstring.ranged D1 0 idx1))
    (g1list : H.get? (n1 + 7) = some (.obj 3417 #[.int 1#32, .ref (.addr (n1 + 9)), .int 1#32]))
    (g1elems : H.get? (n1 + 9) = some (.rarr (.cls 0) ((Array.replicate 10 .null).setIfInBounds 0 (.addr (n1 + 4)))))
    (g1value : StrFields H (n1 + 4) (n1 + 5) 0#32
      (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D1 (idx1 + 1) D1.size) L1 E1))
    (hF2 : Filed2 H n2 p m (n1 + 6) pfsB (mapAfter mfs (n1 + 6) mc) (mc + 1#32) (0#32 + 1#32) S2 D2 idx2 L2 E2
      ((Array.replicate 16 .null).setIfInBounds (bucketOf D1 idx1) (.addr (n1 + 8))))
    (hmsz : 7 ≤ mfs.size) (hA1 : AddPre D1 idx1 L1 E1 MAX S1) (hA2 : AddPre D2 idx2 L2 E2 MAX S2)
    (hne12 : bucketOf D1 idx1 ≠ bucketOf D2 idx2)
    (hk1 : kk < idx1) (hk2 : kk < idx2) (heq : ∀ i < kk, ubyte D1 i = ubyte D2 i) (hdiff : ubyte D1 kk ≠ ubyte D2 kk)
    (hOf : OfReady H e0 cmp noh) (a1 : H.started 12763 = true) (a2 : H.started 2251 = true)
    (a3 : H.started 11886 = true) (a4 : H.started 3417 = true) (a5 : H.started 3582 = true)
    (a6 : H.started 3588 = true) (a7 : H.started 3424 = true) (a8 : H.started 2322 = true)
    (a9 : H.started 3745 = true) (a10 : H.started 3440 = true) (a11 : H.started 3467 = true)
    (hr : StringReady H) (hLR : LatinReady H ia) (hf : H.get? filt = some (.obj 12764 ffs))
    (hc : H.get? cmp = some (.obj 2312 cfs))
    (hX : EmptyIs H xE) (hmo : H.mirrors.lookup (.arr (.cls 0)) = some mo)
    (hmt : H.mirrors.lookup (.cls 3742) = some mt) (hmu : H.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    ∃ left, (bucketOf D1 idx1 < bucketOf D2 idx2 ∧ TwoReady H m filt n1 (n1 + 4) n2 (n2 + 4) left xE) ∨
      (bucketOf D2 idx2 < bucketOf D1 idx1 ∧ TwoReady H m filt n2 (n2 + 4) n1 (n1 + 4) left xE) := by
  have F1 := fieldFacts_of hA1 g1name g1list g1elems g1value
  have F2 := fieldFacts_of hA2 hF2.name hF2.list hF2.elems hF2.value
  have u1 : ∀ i < idx1, ubyte (Specs.JDKSubstring.ranged D1 0 idx1) i = ubyte D1 i := by
    intro i hi; rw [ubyte_ranged _ _ _ _ (by omega) (by have := hA1.lt; omega)]; simp
  have u2 : ∀ i < idx2, ubyte (Specs.JDKSubstring.ranged D2 0 idx2) i = ubyte D2 i := by
    intro i hi; rw [ubyte_ranged _ _ _ _ (by omega) (by have := hA2.lt; omega)]; simp
  have s1 : (Specs.JDKSubstring.ranged D1 0 idx1).size = idx1 := by rw [ranged_size]; omega
  have s2 : (Specs.JDKSubstring.ranged D2 0 idx2).size = idx2 := by rw [ranged_size]; omega
  have b1lt := and15_lt (spread (hashFrom 0#32 (lineFrom D1 0 idx1)))
  have b2lt := and15_lt (spread (hashFrom 0#32 (lineFrom D2 0 idx2)))
  have hM := hF2.map
  have hT := hF2.table
  obtain ⟨n1t, n1c⟩ := hA1.name kk hk1
  obtain ⟨n2t, n2c⟩ := hA2.name kk hk2
  have m2 : (((mapAfter mfs (n1 + 6) mc).setIfInBounds 5 (.int (mc + 1#32 + 1#32))).setIfInBounds 4
      (.int (0#32 + 1#32 + 1#32)))[2]? = some (.ref (.addr (n1 + 6))) := by simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have m4 : (((mapAfter mfs (n1 + 6) mc).setIfInBounds 5 (.int (mc + 1#32 + 1#32))).setIfInBounds 4
      (.int (0#32 + 1#32 + 1#32)))[4]? = some (.int (0#32 + 1#32 + 1#32)) := by simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have m5 : (((mapAfter mfs (n1 + 6) mc).setIfInBounds 5 (.int (mc + 1#32 + 1#32))).setIfInBounds 4
      (.int (0#32 + 1#32 + 1#32)))[5]? = some (.int (mc + 1#32 + 1#32)) := by simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  obtain ⟨hd, d1, d2, dn⟩ := tab2_facts _ _ (n1 + 8) (n2 + 7) b1lt b2lt hne12
  rcases Nat.lt_or_gt_of_ne hne12 with hlt | hgt
  · refine ⟨_, Or.inl ⟨hlt, twoReady_mk hOf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hr hLR hf hc hM m2 m4 (by decide) m5 hT hd hlt
      (by omega) d1 d2 dn g1n hF2.node F1 F2 (by rw [s2]; omega) (by rw [s1]; omega)
      (fun i hi => by rw [u1 i (by omega), u2 i (by omega)]; exact (heq i hi).symm)
      (by rw [u1 kk hk1, u2 kk hk2]; exact Ne.symm hdiff) (by rw [u2 kk hk2]; exact n2t) (by rw [u1 kk hk1]; exact n1t)
      (by rw [u2 kk hk2]; exact n2c) (by rw [u1 kk hk1]; exact n1c) hX hmo hmt hmu hne⟩⟩
  · refine ⟨_, Or.inr ⟨hgt, twoReady_mk hOf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hr hLR hf hc hM m2 m4 (by decide) m5 hT hd hgt
      (by omega) d2 d1 (fun j hj h1 h2 => dn j hj h2 h1) hF2.node g1n F2 F1 (by rw [s1]; omega) (by rw [s2]; omega)
      (fun i hi => by rw [u1 i (by omega), u2 i (by omega)]; exact heq i hi)
      (by rw [u1 kk hk1, u2 kk hk2]; exact hdiff) (by rw [u1 kk hk1]; exact n1t) (by rw [u2 kk hk2]; exact n2t)
      (by rw [u1 kk hk1]; exact n1c) (by rw [u2 kk hk2]; exact n2c) hX hmo hmt hmu hne⟩⟩


theorem TwoHeader.frame {h h' : Heap} {hh k1 v1 k2 v2 : Nat} {left : Bool} {x : Ref} (hT : TwoHeader h hh k1 v1 k2 v2 left x)
    (hobj : ∀ a o, h.get? a = some o → (∀ fs, o ≠ .obj 12176 fs) → h'.get? a = some o) :
    TwoHeader h' hh k1 v1 k2 v2 left x := by
  obtain ⟨um, t, e1, e2, l1, l2, tfs, ufs, e1fs, e2fs, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16,
    o17, o18, o19⟩ := hT
  exact ⟨um, t, e1, e2, l1, l2, tfs, ufs, e1fs, e2fs, hobj _ _ o1 (by simp), hobj _ _ o2 (by simp), o3, hobj _ _ o4 (by simp),
    o5, o6, hobj _ _ o7 (by simp), o8, o9, o10, o11, hobj _ _ o12 (by simp), o13, o14, o15, o16, o17, hobj _ _ o18 (by simp),
    hobj _ _ o19 (by simp)⟩

/-- **`resumeOrEndHeaders(input)`** (state `HEADER_FOUND_CR_LF_CR`) on an LF: the state becomes
    `FINISHED` (static 12), the headers `HttpHeaders.of(privateMap, ACCEPT_ALL)` — for a map with
    two entries, an `HttpHeaders` with those two fields — and the map null; the buffer moves past the LF. -/
theorem resumeOrEndHeaders_lf2 (env : Env) {h : Heap} {p sbA m b hb filt k1 vs1 k2 vs2 : Nat} {left : Bool} {pfs vs' fs us : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {x fin : Ref}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hfin : vs'[12]? = some (.ref fin))
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hO : TwoReady h m filt k1 vs1 k2 vs2 left x) (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc : ubyte data (pos + off) = 10) (hpb : p ≠ b) :
    ∃ h' hh, Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrEndHeaders».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      h'.get? p = some (.obj 12176 (((pfs.setIfInBounds 6 (.ref fin)).setIfInBounds 3 (.ref (.addr hh))).setIfInBounds 4
        (.ref .null))) ∧ TwoHeader h' hh k1 vs1 k2 vs2 left x ∧ (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧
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


/-- `FieldReady` carried over a step that changed the parser, the buffer and the map. -/
theorem _root_.Specs.HttpHeaderAdd.FieldReady.keep3 {h H : Heap} {e0 f loc p b m : Nat} {MAX : I32}
    {pfs bfs mfs : Array Value}
    (hR : FieldReady h e0 f loc MAX) (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs))
    (hm : h.get? m = some (.obj 3539 mfs))
    (hs : H.statics = h.statics) (hd : H.done = h.done)
    (hkeep : ∀ x, x < h.size → x ≠ p → x ≠ b → x ≠ m → H.get? x = h.get? x) : FieldReady H e0 f loc MAX := by
  have hso : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, hs]
  have hst : ∀ c, H.started c = h.started c := fun c => started_of hs hd c
  have kept : ∀ x o, h.get? x = some o → (∀ fs, o ≠ .obj 12176 fs) → (∀ fs, o ≠ .obj 2935 fs) →
      (∀ fs, o ≠ .obj 3539 fs) → H.get? x = some o := by
    intro x o hx n1 n2 n3
    rw [hkeep x (get?_lt hx) (by intro e; rw [e, hp] at hx; cases hx; exact n1 _ rfl)
      (by intro e; rw [e, hb] at hx; cases hx; exact n2 _ rfl) (by intro e; rw [e, hm] at hx; cases hx; exact n3 _ rfl)]; exact hx
  obtain ⟨sb, ha, hb', hhm, hn, ⟨us, t, T, hu, hu30, ht, hT, hTc⟩, ⟨us', t', T', hu', hu31, ht', hT', hTc'⟩,
    ⟨vs, ia, fs, ba, B, hv, hv2, hia, hv4, hB, hBs, hBs2, hBc⟩, ⟨ws, hw, hw3, he0⟩, ⟨ls, ffs, hl, hl0, hf⟩,
    ⟨cs, hc, hc15⟩, ⟨ps, hps, hps5, D, hD, hD0⟩⟩ := hR
  refine ⟨sb.of_statics hs hd, by rw [hst]; exact ha, by rw [hst]; exact hb', by rw [hst]; exact hhm, by rw [hst]; exact hn,
    ⟨us, t, T, by rw [hso]; exact hu, hu30, kept _ _ ht (by simp) (by simp) (by simp), hT, hTc⟩,
    ⟨us', t', T', by rw [hso]; exact hu', hu31, kept _ _ ht' (by simp) (by simp) (by simp), hT', hTc'⟩,
    ⟨vs, ia, fs, ba, B, by rw [hso]; exact hv, hv2, kept _ _ hia (by simp) (by simp) (by simp), hv4,
      kept _ _ hB (by simp) (by simp) (by simp), hBs, hBs2, hBc⟩,
    ⟨ws, by rw [hso]; exact hw, hw3, kept _ _ he0 (by simp) (by simp) (by simp)⟩,
    ⟨ls, ffs, by rw [hso]; exact hl, hl0, kept _ _ hf (by simp) (by simp) (by simp)⟩,
    ⟨cs, by rw [hso]; exact hc, hc15⟩, ⟨ps, by rw [hso]; exact hps, hps5, D, hD, hD0⟩⟩

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **The second field and the end of the head**: from `HEADER_FOUND_CR_LF` with the first field's
    line `cs1` in the builder and the parser's map new, on a buffer holding the second field's
    line (its first character, then `n2` more, no CR or LF among them), CR LF, CR LF, the
    parser's five steps (`resumeOrSecondCR`, `readResumeHeader`, `resumeOrLF`,
    `resumeOrSecondCR`, `resumeOrEndHeaders`) file both fields and leave the parser `FINISHED`,
    with no map and as its headers an `HttpHeaders` with the two fields: the field of the lower
    bucket of the map's table first. The names are to differ (`hpair`), and to hash to different
    buckets of a table of 16. -/
theorem fieldsTwo_runs (env : Env) {h : Heap} {p sbA va b hb m e0 f loc cmp noh filt mo mt mu ia : Nat} {cs1 : List Nat}
    {pos lim off n2 idx1 L1 E1 idx2 L2 E2 : Nat} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64}
    {MAX mc : I32} {x7 x8 x9 x10 xcr fin xE : Ref}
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
    (hok2 : MaxOK MAX (grown S idx1 (E1 - L1)) (BitVec.ofNat 32 1)) (hlen2 : 1 + n2 < 16)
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
    resumeOrSecondCR_cr2 env P6 (by (repeat rw [setIf_other (by decide)]); exact hp4)
      (by simp; omega) sb6 (by simp) hR6 hm6' M2 M4 M5 M6 (by decide) (by simp [mapAfter]; omega) htb6 (by simp) hB6
      (by omega) (by rw [show pos + 1 + n2 + 1 + 1 + off = pos + n2 + 3 + off by omega]; exact hcr2) hx11
      ⟨npb, by omega, by omega, by omega, by omega⟩ hpre2'
  have hRep2' : Rep D2 (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) := by simpa using hRep2
  have hA2 := hpre2 D2 hRep2'
  obtain ⟨hne12, kk, hk1, hk2, heq, hdiff⟩ := hpair D1 D2 hRep1 hRep2'
  -- (5) what the last step needs: both fields, the classes
  have kA2 : ∀ a, a ≠ p → g7.get? a = HA2.get? a := fun a hap => by rw [eg7, get?_put_ne hap]
  have fwd1 : ∀ a o, HA.get? a = some o → h.size + 4 ≤ a → a ≠ h.size + 4 + 6 → HA2.get? a = some o := by
    intro a o ha h4 h6
    have e6 : g6.get? a = some o := by rw [kHA6 a (by omega) (by omega) (by omega) (by omega)]; exact ha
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
    have e5 : g5.get? a = some (.obj 12181 sfs) := by rw [o5 a hap hab (by omega) (by omega)]; exact e4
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
/-- **A head with two header fields**, from the status line's LF to its end: as `head_oneField`,
    with a second field's line after the first's CR LF. The parser's nine steps leave it
    `FINISHED`, with no map, and as its headers an `HttpHeaders` with both fields: each name with a
    list of its value, the field of the lower bucket of a table of 16 at the root of the
    `TreeMap`. The two names are to differ and to fall in different buckets (`hpair`). -/
theorem head_twoFields (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu ia : Nat} {cs : List Nat}
    {pos lim off n n2 idx L E idx2 L2 E2 : Nat} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64} {MAX mc : I32}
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
    (hLR : LatinReady h ia) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hX : EmptyIs h xE) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo)
    (hmt : h.mirrors.lookup (.cls 3742) = some mt) (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu)
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null)) (hm4 : mfs[4]? = some (.int 0#32))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32)) (hmsz : 8 ≤ mfs.size)
    (hB : BufAt h b hb fs pos lim off data) (hroom : pos + n + n2 + 8 < lim)
    (hlf : ubyte data (pos + off) = 10)
    (hc0 : ubyte data (pos + 1 + off) ≠ 13 ∧ ubyte data (pos + 1 + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + 1 + off + 1 + i) ≠ 13 ∧ ubyte data (pos + 1 + off + 1 + i) ≠ 10)
    (hcr : ubyte data (pos + 1 + off + 1 + n) = 13) (hlf1 : ubyte data (pos + 1 + off + 2 + n) = 10)
    (hc1 : ubyte data (pos + n + 4 + off) ≠ 13 ∧ ubyte data (pos + n + 4 + off) ≠ 10 ∧ ubyte data (pos + n + 4 + off) ≠ 32 ∧
      ubyte data (pos + n + 4 + off) ≠ 9)
    (hline2 : ∀ i < n2, ubyte data (pos + n + 4 + 1 + off + i) ≠ 13 ∧ ubyte data (pos + n + 4 + 1 + off + i) ≠ 10)
    (hcr2 : ubyte data (pos + n + 4 + 1 + off + n2) = 13) (hlf2 : ubyte data (pos + n + 4 + n2 + 2 + off) = 10)
    (hcr3 : ubyte data (pos + n + 4 + n2 + 3 + off) = 13) (hlf3 : ubyte data (pos + n + 4 + n2 + 4 + off) = 10)
    (hn16 : n + 1 < 16)
    (hok : MaxOK MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)) 1).toInt)
    (hfield : ∀ D, Rep D (ubyte data (pos + 1 + off) :: headerFrom data (pos + 1 + off + 1) n) → AddPre D idx L E MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)))
    (hok2 : MaxOK MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)) idx (E - L)) (BitVec.ofNat 32 1)) (hlen2 : 1 + n2 < 16)
    (hM2 : (n2 : Int) ≤ (readMax MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)) idx (E - L)) 1).toInt)
    (hfield2 : ∀ D, Rep D (ubyte data (pos + n + 4 + off) :: headerFrom data (pos + n + 4 + 1 + off) n2) → AddPre D idx2 L2 E2 MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)) idx (E - L)))
    (hpair : ∀ D1 D2, Rep D1 (ubyte data (pos + 1 + off) :: headerFrom data (pos + 1 + off + 1) n) → Rep D2 (ubyte data (pos + n + 4 + off) :: headerFrom data (pos + n + 4 + 1 + off) n2) →
      bucketOf D1 idx ≠ bucketOf D2 idx2 ∧
      ∃ kk, kk < idx ∧ kk < idx2 ∧ (∀ i < kk, ubyte D1 i = ubyte D2 i) ∧ ubyte D1 kk ≠ ubyte D2 kk) :
    ∃ h1 h2 h3 h4 h5 h6 h7 h8 h9,
      Runs (GenHttp.Prog env) (.invoke (.special «readStatusLineFeed».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h1) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «maybeStartHeaders».id) [.ref (.addr p), .ref (.addr b)] h1) (.returned none h2) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] h2) (.returned none h3) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrLF».id) [.ref (.addr p), .ref (.addr b)] h3) (.returned none h4) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h4) (.returned none h5) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] h5) (.returned none h6) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrLF».id) [.ref (.addr p), .ref (.addr b)] h6) (.returned none h7) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h7) (.returned none h8) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrEndHeaders».id) [.ref (.addr p), .ref (.addr b)] h8) (.returned none h9) ∧
      ∃ pf S1 va1 d1 hh k1 k2 D1 D2, h9.get? p = some (.obj 12176 pf) ∧ pf[1]? = some (.ref (.addr S1)) ∧
        StrFields h9 S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = cs ∧
        pf[2]? = some (.int (BitVec.ofNat 32 (decVal ((cs.drop 9).take 3)))) ∧
        pf[3]? = some (.ref (.addr hh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = some (.ref fin) ∧
        Rep D1 (ubyte data (pos + 1 + off) :: headerFrom data (pos + 1 + off + 1) n) ∧ Rep D2 (ubyte data (pos + n + 4 + off) :: headerFrom data (pos + n + 4 + 1 + off) n2) ∧
        (∃ ka kb left, ((bucketOf D1 idx < bucketOf D2 idx2 ∧ ka = k1 ∧ kb = k2) ∨
            (bucketOf D2 idx2 < bucketOf D1 idx ∧ ka = k2 ∧ kb = k1)) ∧ TwoHeader h9 hh ka (ka + 4) kb (kb + 4) left xE) ∧
        StrFields h9 k1 (k1 + 1) 0#32 (Specs.JDKSubstring.ranged D1 0 idx) ∧
        StrFields h9 (k1 + 4) (k1 + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D1 (idx + 1) D1.size) L E) ∧
        StrFields h9 k2 (k2 + 1) 0#32 (Specs.JDKSubstring.ranged D2 0 idx2) ∧
        StrFields h9 (k2 + 4) (k2 + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D2 (idx2 + 1) D2.size) L2 E2) ∧
        (∃ fs', BufAt h9 b hb fs' (pos + n + n2 + 9) lim off data) := by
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
  -- (3) the readiness facts, after the first line
  have stdg : ∀ c, g3.started c = h.started c := fun c => started_of st3 dn3 c
  have sog : ∀ c, g3.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st3]
  have kept3 : ∀ a o, h.get? a = some o → a ≠ p → a ≠ b → g3.get? a = some o := fun a o ha hap hab => by
    rw [kh3 a (get?_lt ha) hap hab]; exact ha
  have hOf3 : OfReady g3 e0 cmp noh := by
    obtain ⟨r1', r2', ⟨svs, s1', s2'⟩, ⟨lws, l1, l2, l3⟩, r5', ⟨hvs', v1, v2⟩⟩ := hOf
    exact ⟨by rw [stdg]; exact r1', by rw [stdg]; exact r2', ⟨svs, by rw [sog]; exact s1', s2'⟩,
      ⟨lws, by rw [sog]; exact l1, l2, kept3 e0 _ l3 (ne_rarr l3 hP.obj) (ne_rarr l3 hB.obj)⟩,
      by rw [stdg]; exact r5', ⟨hvs', by rw [sog]; exact v1, v2⟩⟩
  have hLR3 : LatinReady g3 ia := by
    obtain ⟨l1, l2, lvs, lfs, l3, l4, l5⟩ := hLR
    exact ⟨by rw [stdg]; exact l1, by rw [stdg]; exact l2, lvs, lfs, by rw [sog]; exact l3, l4,
      kept3 ia _ l5 (ne_obj l5 hP.obj (by decide)) (ne_obj l5 hB.obj (by decide))⟩
  rw [show pos + 1 + n + 3 = pos + n + 4 by omega] at hB4
  -- (4) the second field, and the end of the head
  obtain ⟨g4, g5, g6, g7, g8, r5, r6, r7, r8, r9, -, -, -, -, -, pf, hh, k1', k2', D1, D2, g8p, pf1, pf2, pf3, pf4, pf6, hRep1, hRep2,
    hTH, n1s, v1s, n2s, v2s, ⟨fs8, hB8⟩, back8, -⟩ := fieldsTwo_runs (pos := pos + n + 4) (n2 := n2) env hR3 hP3
      (by simp; rw [sz1]; omega) (by rw [setIf_other (by decide), f1_4]; exact hp4) hx7 hx8 hx9 hx10 h89 hx11 hfin sb4
      (by simp) (by rw [sog]; exact hU) hU10 hOf3 (by rw [stdg]; exact a1) (by rw [stdg]; exact a2) (by rw [stdg]; exact a3)
      (by rw [stdg]; exact a4) (by rw [stdg]; exact a5) (by rw [stdg]; exact a6) (by rw [stdg]; exact a7)
      (by rw [stdg]; exact a8) (by rw [stdg]; exact a9) (by rw [stdg]; exact a10) (by rw [stdg]; exact a11) hLR3
      (kept3 filt _ hf (ne_obj hf hP.obj (by decide)) (ne_obj hf hB.obj (by decide)))
      (kept3 cmp _ hc (ne_obj hc hP.obj (by decide)) (ne_obj hc hB.obj (by decide)))
      (by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [sog]; exact x1, x2⟩)
      (by rw [mi3]; exact hmo) (by rw [mi3]; exact hmt) (by rw [mi3]; exact hmu) hne hm3 hm2 hm4 hm5 hm6 hmsz hB4
      (by omega) hc1 hline2 hcr2 hlf2 hcr3 hlf3 ⟨npb, nbn, nbv, nhn, nhv⟩ hfield hok2 hlen2 hM2 hfield2 hpair
  -- the status line, as it was
  obtain ⟨sfs, so, sf0, sf1⟩ := hsf1.obj
  have hm1 : h1.get? m = some (.obj 3539 mfs) := by rw [k1.objs m hml nmp nmb]; exact hm
  have nSn : S1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb1.obj; exact ne_obj so o (by decide)
  have nSv : S1 ≠ nva := by obtain ⟨_, o, _⟩ := hsb1.arr; intro e; rw [e, o] at so; cases so
  have nvn : va1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb1.obj; intro e; have := hsf1.arr; rw [e, o] at this; cases this
  have nvv : va1 ≠ nva := by
    obtain ⟨dd, o, hdd, _⟩ := hsb1.arr; intro e; have hx := hsf1.arr; rw [e, o] at hx; simp at hx
    have hl1 := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu1] at hl1; simp at hl1
    have := hsb.short; rw [← hx, hdd] at hl1; omega
  have back : ∀ a o, h1.get? a = some o → a ≠ p → a ≠ b → a ≠ nsb → a ≠ nva → a ≠ m → g8.get? a = some o := by
    intro a o ha hap hab han hav ham
    have e3 : g3.get? a = some o := by rw [o4 a hap hab han hav]; exact ha
    exact back8 a o e3 hap hab ham
  have hsfin : StrFields g8 S1 va1 0#32 d1 :=
    ⟨⟨sfs, back S1 _ so (ne_obj so h1p (by decide)) (ne_obj so hB1.obj (by decide)) nSn nSv (ne_obj so hm1 (by decide)),
      sf0, sf1⟩,
      back va1 _ hsf1.arr (ne_iarr hsf1.arr h1p) (ne_iarr hsf1.arr hB1.obj) nvn nvv (ne_iarr hsf1.arr hm1),
      hsf1.coder01, hsf1.small, hsf1.even⟩
  refine ⟨h1, g1, g2, g3, g4, g5, g6, g7, g8, r1, r2, r3, r4, r5, r6, r7, r8, r9, pf, S1, va1, d1, hh, k1', k2', D1, D2,
    g8p, ?_, hsfin, hu1, ?_, pf3, pf4, pf6, hRep1, hRep2, hTH, n1s, v1s, n2s, v2s,
    ⟨fs8, by rw [show pos + n + n2 + 9 = pos + n + 4 + n2 + 5 by omega]; exact hB8⟩⟩
  · rw [pf1, setIf_other (by decide)]; exact f1_1
  · rw [pf2, setIf_other (by decide)]; exact f1_2

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`parse(input)`** (virtual) on a whole head with **two header fields**, from `INITIAL`: as
    `parse_oneField`, with a second field's line after the first's CR LF. It returns true; the
    parser is `FINISHED` with the status line and code, no map, and as its headers an
    `HttpHeaders` with both fields (`TwoHeader`, the field of the lower bucket at the root); the
    buffer is past the head. The names are to differ and to fall in different buckets
    (`hpair`). -/
theorem parse_twoFields (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu ia : Nat}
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
    n2s, v2s, ⟨fs10, B10⟩, back8, st8⟩ := fieldsTwo_runs (pos := pos + n0 + n + 5) (n2 := n2) env hR5 hP5
      (by simp only [Array.size_setIfInBounds, sz2]; omega)
      (by rw [setIf_other (by decide), f2_4, setIf_other (by decide), setIf_other (by decide)]; exact hp4)
      v7 v8 v9 v10 (by simpa using n89) v11 v12 sb5 (by simp) (by rw [sog]; exact hU) hU10 hOf5
      (by rw [stdg]; exact a1) (by rw [stdg]; exact a2) (by rw [stdg]; exact a3)
      (by rw [stdg]; exact a4) (by rw [stdg]; exact a5) (by rw [stdg]; exact a6) (by rw [stdg]; exact a7)
      (by rw [stdg]; exact a8) (by rw [stdg]; exact a9) (by rw [stdg]; exact a10) (by rw [stdg]; exact a11) hLR5
      (g5f hf (by decide) (by decide) (by decide)) (g5f hc (by decide) (by decide) (by decide))
      (by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [sog]; exact x1, x2⟩)
      (by rw [mi5']; exact hmo) (by rw [mi5']; exact hmt) (by rw [mi5']; exact hmu) hne hm5' hm2 hm4 hm5 hm6 hmsz B5
      (by omega) hc1 hline2 hcr2 hlf2 hcr3 hlf3 ⟨npb, nbn, nbv', nhn, nhv'⟩ hfield hok2 hlen2 hM2 hfield2 hpair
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

end Specs.HttpTwo
