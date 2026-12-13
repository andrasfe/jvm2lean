import Specs.HttpHeadOne

/-! # A head with two header fields (issue #16, stage 3): the pieces

The second field's line goes into a map that already holds one entry: `HashMap.computeIfAbsent`
on a map with a table. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpTwo

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.HttpHeadOne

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
      h'.size = h.size + 2 ∧ h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors := by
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
  refine ⟨h7, ?_, h7m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

end Specs.HttpTwo
