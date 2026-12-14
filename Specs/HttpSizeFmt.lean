/-
  Specs/HttpSizeFmt.lean — `String.format("Header size too big: %s > %s", s, max)` (issue #16).

  NOT trusted.  The format ends with its second `%s`: `Formatter.parse` makes four pieces, not
  five (`parse_twoSpecEnd`, from `parse_twoSpec`), and the format loop prints them.
-/
import Specs.HttpNumGen

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpSizeFmt

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto Specs.HttpCaps Specs.HttpLong Specs.HttpBadStatus Specs.HttpChar Specs.HttpTwoArg
  Specs.HttpNull Specs.JDKSubstring Specs.HttpNFE Specs.HttpNum Specs.HttpNumGen

/-- **`Formatter.parse(s)` of a format `P%sM%s`** (`P`, `M` not empty and without `%`, nothing after
    the second `%s`): a new `ArrayList` of four pieces — `P`, the specifier of `%s`, `M`, another —
    in a new `Object[10]`. -/
theorem parse_twoSpecEnd (env : Env) {h : Heap} {s sva e0 ia n n2 : Nat} {data : Array I32} (hR : ParseReady h e0 ia)
    (hf : StrFields h s sva 0#32 data)
    (hpct : scanFrom data 37#32 0 data.size = some n) (hn0 : 0 < n) (hsl : latin1At data (n + 1) = 115)
    (hmid : scanFrom data 37#32 (n + 2) (data.size - (n + 2)) = some n2) (hn12 : n + 2 < n2)
    (hsl2 : latin1At data (n2 + 1) = 115)
    (hn2 : n2 + 2 = data.size) :
    ∃ h' arr, Calls (GenHttp.Prog env) 3527 18213 [.ref (.addr s)] h (.returned (some (.ref (.addr h.size))) h') ∧
      (∃ lf, h'.get? h.size = some (.obj 3417 lf) ∧ lf[1]? = some (.ref (.addr (h.size + 2))) ∧
        lf[2]? = some (.int (BitVec.ofNat 32 4)) ∧ ∃ mc, lf[0]? = some (.int mc)) ∧
      h'.get? (h.size + 2) = some (.rarr (.cls 0) arr) ∧ arr.size = 10 ∧
      arr[0]? = some (.addr (h.size + 1)) ∧ arr[1]? = some (.addr (h.size + 3)) ∧ arr[2]? = some (.addr (h.size + 4)) ∧
      arr[3]? = some (.addr (h.size + 5)) ∧
      h'.get? (h.size + 1) = some (.obj 3531 (fixedOf s 0 n)) ∧
      h'.get? (h.size + 3) = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) ∧
      h'.get? (h.size + 4) = some (.obj 3531 (fixedOf s (n + 2) n2)) ∧
      h'.get? (h.size + 5) = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) ∧
      h'.size = h.size + 6 ∧ (∀ x, x < h.size → h'.get? x = h.get? x) ∧ h'.statics = h.statics ∧ h'.done = h.done := by
  obtain ⟨hstr, hm, hfmt, hl, hfx, hsp, hcv, hL, hLR, hLo⟩ := hR
  have hQ := strProg_http env
  have hsm := hf.small
  have hvl := get?_lt hf.arr
  have hso := get?_lt (hf.obj.choose_spec.1)
  obtain ⟨ws, hsw, hw3, he0⟩ := hL
  have he0l := get?_lt he0
  -- the layers of the heap
  have hfl : (GenHttp.Prog env).fieldsOf 3417 = #[.int 0#32, .ref .null, .int 0#32] := by kernel_rfl
  have hff : (GenHttp.Prog env).fieldsOf 3531 = #[.ref .null, .int 0#32, .int 0#32] := by kernel_rfl
  have hfs : (GenHttp.Prog env).fieldsOf 3533 = #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32] := by
    kernel_rfl
  obtain ⟨H0, eH0⟩ : ∃ y, y = h.alloc (.obj 3417 #[.int 0#32, .ref .null, .int 0#32]) := ⟨_, rfl⟩
  have sH0 : H0.size = h.size + 1 := by rw [eH0, size_alloc]
  obtain ⟨H1, eH1⟩ : ∃ y, y = H0.put h.size (.obj 3417 (emptyList 0#32 e0)) := ⟨_, rfl⟩
  have sH1 : H1.size = h.size + 1 := by rw [eH1, size_put, sH0]
  have k1 : ∀ x, x < h.size → H1.get? x = h.get? x := fun x hx => by
    rw [eH1, get?_put_ne (by omega), eH0, get?_alloc_lt hx]
  have h1al : H1.get? h.size = some (.obj 3417 (emptyList 0#32 e0)) := by rw [eH1]; exact get?_put_self (by omega)
  have hLk : ∀ X : Heap, X.statics = h.statics → X.get? e0 = h.get? e0 → ListReady X e0 := fun X e g =>
    ⟨ws, by simp only [Heap.staticsOf?, e]; exact hsw, hw3, by rw [g]; exact he0⟩
  have st1 : H1.statics = h.statics := by rw [eH1, eH0]; rfl
  have dn1 : H1.done = h.done := by rw [eH1, eH0]; rfl
  have hinit : Runs (GenHttp.Prog env) (.invoke (.special 17102) [.ref (.addr h.size)] H0) (.returned none H1) := by
    have := arrayListInit_runs env (hLk H0 (by rw [eH0]; rfl) (by rw [eH0, get?_alloc_lt he0l])) (b := h.size)
      (by rw [eH0]; exact get?_alloc_self _ _)
    rw [put_put] at this; rw [eH1]; exact this
  -- the first piece: FixedString(s, 0, n) at h.size + 1, into the list
  obtain ⟨H2, eH2⟩ : ∃ y, y = (H1.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])).put (h.size + 1) (.obj 3531 (fixedOf s 0 n)) :=
    ⟨_, rfl⟩
  have sH2 : H2.size = h.size + 2 := by rw [eH2, size_put, size_alloc, sH1]
  have k2 : ∀ x, x < h.size + 1 → H2.get? x = H1.get? x := fun x hx => by
    rw [eH2, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have h2f : H2.get? (h.size + 1) = some (.obj 3531 (fixedOf s 0 n)) := by
    rw [eH2]; exact get?_put_self (by rw [size_alloc, sH1]; omega)
  have hfix1 : Runs (GenHttp.Prog env) (.invoke (.special 18109) [.ref (.addr (h.size + 1)), .ref (.addr s), .int 0#32,
      .int (BitVec.ofNat 32 n)] (H1.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32]))) (.returned none H2) := by
    have := fixedInit_runs env (h := H1.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])) (b := h.size + 1)
      (by rw [← sH1]; exact get?_alloc_self _ _) (.addr s) 0#32 (BitVec.ofNat 32 n)
    rw [eH2]; exact this
  have st2 : H2.statics = h.statics := by rw [eH2]; exact st1
  have dn2 : H2.done = h.done := by rw [eH2]; exact dn1
  have h2al : H2.get? h.size = some (.obj 3417 (emptyList 0#32 e0)) := by rw [k2 _ (by omega)]; exact h1al
  have he02 : H2.get? e0 = h.get? e0 := by rw [k2 _ (by omega), k1 _ he0l]
  have hadd1 := addV_emptyList env (hLk H2 st2 he02) (by simpa [Heap.started, Heap.staticsOf?, st2, dn2] using hm) h2al h2f
  obtain ⟨H3, eH3⟩ : ∃ y, y = addedHeap (H2.put h.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) h.size (h.size + 1) e0
      (0#32 + 1#32) := ⟨_, rfl⟩
  rw [← eH3] at hadd1
  have sH3 : H3.size = h.size + 3 := by rw [eH3]; simp [addedHeap, size_put, size_alloc, sH2]
  have k3 : ∀ x, x < h.size + 2 → x ≠ h.size → H3.get? x = H2.get? x := fun x hx hxa => by
    rw [eH3]; simp only [addedHeap]
    rw [get?_put_ne hxa, get?_put_ne (by simp [size_put, sH2]; omega), get?_put_ne hxa,
      get?_alloc_lt (by simp [size_put, sH2]; omega), get?_put_ne hxa]
  have h3al : H3.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32) (h.size + 2) 1)) := by
    rw [eH3]; simp only [addedHeap]; rw [get?_put_self (by simp [size_put, size_alloc, sH2]; omega)]
    simp only [size_put, sH2]; rfl
  have h3ea : H3.get? (h.size + 2) = some (.rarr (.cls 0) ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr (h.size + 1)))) := by
    rw [eH3]; simp only [addedHeap]; rw [get?_put_ne (by simp [size_put, sH2]), size_put, sH2]
    exact get?_put_self (by simp [size_put, size_alloc, sH2])
  have st3 : H3.statics = h.statics := by rw [eH3]; simp only [addedHeap]; exact st2
  have dn3 : H3.done = h.done := by rw [eH3]; simp only [addedHeap]; exact dn2
  -- the second piece: the specifier of %s at h.size + 3
  obtain ⟨H4, eH4⟩ : ∃ y, y = (H3.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])).put
      (h.size + 3) (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) := ⟨_, rfl⟩
  have sH4 : H4.size = h.size + 4 := by rw [eH4, size_put, size_alloc, sH3]
  have k4 : ∀ x, x < h.size + 3 → H4.get? x = H3.get? x := fun x hx => by
    rw [eH4, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have st4 : H4.statics = h.statics := by rw [eH4]; exact st3
  have dn4 : H4.done = h.done := by rw [eH4]; exact dn3
  have kh4 : ∀ x, x < h.size → H4.get? x = h.get? x := fun x hx => by
    rw [k4 _ (by omega), k3 _ (by omega) (by omega), k2 _ (by omega), k1 _ hx]
  have hspec : Runs (GenHttp.Prog env) (.invoke (.special 18130) [.ref (.addr (h.size + 3)), .int 115#32]
      (H3.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32]))) (.returned none H4) := by
    rw [eH4]
    obtain ⟨hC, hD, vs, fs', hvs, hv2, hia⟩ := hLR
    have hial := get?_lt hia
    have k3' : ∀ x, x < h.size → (H3.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])).get? x
        = h.get? x := fun x hx => by
      rw [get?_alloc_lt (by omega), k3 _ (by omega) (by omega), k2 _ (by omega), k1 _ hx]
    refine specInit_s env (ia := ia) (by rw [← sH3]; exact get?_alloc_self _ _) ?_ ?_ (by simpa [Heap.started, Heap.staticsOf?, st3, dn3] using hcv)
    · exact ⟨by simpa [Heap.started, Heap.staticsOf?, st3, dn3] using hC, by simpa [Heap.started, Heap.staticsOf?, st3, dn3] using hD,
        vs, fs', by simpa [Heap.staticsOf?, st3] using hvs, hv2, by rw [k3' _ hial]; exact hia⟩
    · obtain ⟨vs, ia', fs'', ba, B, l1, l2, l3, l4, l5, l6, l7, l8⟩ := hLo
      exact ⟨vs, ia', fs'', ba, B, by simpa [Heap.staticsOf?, st3] using l1, l2, by rw [k3' _ (get?_lt l3)]; exact l3, l4,
        by rw [k3' _ (get?_lt l5)]; exact l5, l6, l7, l8⟩
  -- the specifier into the list
  have h4al : H4.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32) (h.size + 2) 1)) := by rw [k4 _ (by omega)]; exact h3al
  have h4ea : H4.get? (h.size + 2) = some (.rarr (.cls 0) ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr (h.size + 1)))) := by
    rw [k4 _ (by omega)]; exact h3ea
  have h4sp : H4.get? (h.size + 3) = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) := by
    rw [eH4]; exact get?_put_self (by rw [size_alloc, sH3]; omega)
  have hadd2 := addV_roomList env h4al h4ea (by simp) (by simp) h4sp (by omega)
  obtain ⟨arr2, earr2⟩ : ∃ y, y = ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr (h.size + 1))).setIfInBounds 1
      (.addr (h.size + 3)) := ⟨_, rfl⟩
  have el2 : (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 1).setIfInBounds 2 (.int (BitVec.ofNat 32 1 + 1#32)) =
      listOf (0#32 + 1#32 + 1#32) (h.size + 2) 2 := by simp [listOf]
  obtain ⟨H5, eH5⟩ : ∃ y, y = ((H4.put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 1))).put (h.size + 2)
      (.rarr (.cls 0) arr2)).put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 2)) := ⟨_, rfl⟩
  rw [el2, ← earr2, ← eH5] at hadd2
  have sH5 : H5.size = h.size + 4 := by rw [eH5]; simp [size_put, sH4]
  have k5 : ∀ x, x < h.size + 4 → x ≠ h.size → x ≠ h.size + 2 → H5.get? x = H4.get? x := fun x _ h1 h2 => by
    rw [eH5, get?_put_ne h1, get?_put_ne h2, get?_put_ne h1]
  have h5al : H5.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 2)) := by
    rw [eH5]; exact get?_put_self (by simp [size_put, sH4])
  have h5ea : H5.get? (h.size + 2) = some (.rarr (.cls 0) arr2) := by
    rw [eH5, get?_put_ne (by omega)]; exact get?_put_self (by simp [size_put, sH4])
  have st5 : H5.statics = h.statics := by rw [eH5]; exact st4
  have dn5 : H5.done = h.done := by rw [eH5]; exact dn4
  -- the third piece: FixedString(s, n + 2, n2) at h.size + 4, into the list
  obtain ⟨H6, eH6⟩ : ∃ y, y = (H5.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])).put (h.size + 4)
      (.obj 3531 (fixedOf s (n + 2) n2)) := ⟨_, rfl⟩
  have sH6 : H6.size = h.size + 5 := by rw [eH6, size_put, size_alloc, sH5]
  have k6 : ∀ x, x < h.size + 4 → H6.get? x = H5.get? x := fun x hx => by
    rw [eH6, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have h6f : H6.get? (h.size + 4) = some (.obj 3531 (fixedOf s (n + 2) n2)) := by
    rw [eH6]; exact get?_put_self (by rw [size_alloc, sH5]; omega)
  have hfix2 : Runs (GenHttp.Prog env) (.invoke (.special 18109) [.ref (.addr (h.size + 4)), .ref (.addr s),
      .int (BitVec.ofNat 32 (n + 2)), .int (BitVec.ofNat 32 n2)] (H5.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])))
      (.returned none H6) := by
    have := fixedInit_runs env (h := H5.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])) (b := h.size + 4)
      (by rw [← sH5]; exact get?_alloc_self _ _) (.addr s) (BitVec.ofNat 32 (n + 2)) (BitVec.ofNat 32 n2)
    rw [eH6]; exact this
  have hadd3 := addV_roomList env (h := H6) (b := h.size) (a := h.size + 2) (e := h.size + 4) (by rw [k6 _ (by omega)]; exact h5al)
    (by rw [k6 _ (by omega)]; exact h5ea) (n := 2) (by rw [earr2]; simp) (by rw [earr2]; simp) h6f (by omega)
  obtain ⟨arr3, earr3⟩ : ∃ y, y = arr2.setIfInBounds 2 (.addr (h.size + 4)) := ⟨_, rfl⟩
  have el3 : (listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 2).setIfInBounds 2 (.int (BitVec.ofNat 32 2 + 1#32)) =
      listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3 := by simp [listOf]
  obtain ⟨H7, eH7⟩ : ∃ y, y = ((H6.put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 2))).put (h.size + 2)
      (.rarr (.cls 0) arr3)).put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3)) := ⟨_, rfl⟩
  rw [el3, ← earr3, ← eH7] at hadd3
  have sH7 : H7.size = h.size + 5 := by rw [eH7]; simp [size_put, sH6]
  have k7 : ∀ x, x ≠ h.size → x ≠ h.size + 2 → H7.get? x = H6.get? x := fun x h1 h2 => by
    rw [eH7, get?_put_ne h1, get?_put_ne h2, get?_put_ne h1]
  have h7al : H7.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3)) := by
    rw [eH7]; exact get?_put_self (by simp [size_put, sH6])
  have h7ea : H7.get? (h.size + 2) = some (.rarr (.cls 0) arr3) := by
    rw [eH7, get?_put_ne (by omega)]; exact get?_put_self (by simp [size_put, sH6])
  have st7 : H7.statics = h.statics := by rw [eH7, eH6]; exact st5
  have dn7 : H7.done = h.done := by rw [eH7, eH6]; exact dn5
  have kh7 : ∀ x, x < h.size → H7.get? x = h.get? x := fun x hx => by
    rw [k7 _ (by omega) (by omega), k6 _ (by omega), k5 _ (by omega) (by omega) (by omega), kh4 _ hx]
  -- the fourth piece: the specifier of the second %s at h.size + 5, into the list
  obtain ⟨H8, eH8⟩ : ∃ y, y = (H7.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])).put
      (h.size + 5) (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) := ⟨_, rfl⟩
  have sH8 : H8.size = h.size + 6 := by rw [eH8, size_put, size_alloc, sH7]
  have k8 : ∀ x, x < h.size + 5 → H8.get? x = H7.get? x := fun x hx => by
    rw [eH8, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have st8 : H8.statics = h.statics := by rw [eH8]; exact st7
  have dn8 : H8.done = h.done := by rw [eH8]; exact dn7
  have hspec2 : Runs (GenHttp.Prog env) (.invoke (.special 18130) [.ref (.addr (h.size + 5)), .int 115#32]
      (H7.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32]))) (.returned none H8) := by
    rw [eH8]
    obtain ⟨hC, hD, vs, fs', hvs, hv2, hia⟩ := hLR
    have hial := get?_lt hia
    have k7' : ∀ x, x < h.size → (H7.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])).get? x = h.get? x := fun x hx => by
      rw [get?_alloc_lt (by omega), kh7 _ hx]
    refine specInit_s env (ia := ia) (by rw [← sH7]; exact get?_alloc_self _ _) ?_ ?_ (by simpa [Heap.started, Heap.staticsOf?, st7, dn7] using hcv)
    · exact ⟨by simpa [Heap.started, Heap.staticsOf?, st7, dn7] using hC, by simpa [Heap.started, Heap.staticsOf?, st7, dn7] using hD,
        vs, fs', by simpa [Heap.staticsOf?, st7] using hvs, hv2, by rw [k7' _ hial]; exact hia⟩
    · obtain ⟨vs, ia', fs'', ba, B, l1, l2, l3, l4, l5, l6, l7, l8⟩ := hLo
      exact ⟨vs, ia', fs'', ba, B, by simpa [Heap.staticsOf?, st7] using l1, l2, by rw [k7' _ (get?_lt l3)]; exact l3, l4,
        by rw [k7' _ (get?_lt l5)]; exact l5, l6, l7, l8⟩
  have h8al : H8.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3)) := by
    rw [k8 _ (by omega)]; exact h7al
  have h8ea : H8.get? (h.size + 2) = some (.rarr (.cls 0) arr3) := by rw [k8 _ (by omega)]; exact h7ea
  have h8sp : H8.get? (h.size + 5) = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) := by
    rw [eH8]; exact get?_put_self (by rw [size_alloc, sH7]; omega)
  have hadd4 := addV_roomList env h8al h8ea (by rw [earr3, earr2]; simp) (by rw [earr3, earr2]; simp) h8sp (by omega)
  obtain ⟨arr4, earr4⟩ : ∃ y, y = arr3.setIfInBounds 3 (.addr (h.size + 5)) := ⟨_, rfl⟩
  have el4 : (listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3).setIfInBounds 2 (.int (BitVec.ofNat 32 3 + 1#32)) =
      listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 4 := by simp [listOf]
  obtain ⟨H9, eH9⟩ : ∃ y, y = ((H8.put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3))).put (h.size + 2)
      (.rarr (.cls 0) arr4)).put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 4)) := ⟨_, rfl⟩
  rw [el4, ← earr4, ← eH9] at hadd4
  have sH9 : H9.size = h.size + 6 := by rw [eH9]; simp [size_put, sH8]
  have k9 : ∀ x, x ≠ h.size → x ≠ h.size + 2 → H9.get? x = H8.get? x := fun x h1 h2 => by
    rw [eH9, get?_put_ne h1, get?_put_ne h2, get?_put_ne h1]
  have h9al : H9.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 4)) := by
    rw [eH9]; exact get?_put_self (by simp [size_put, sH8])
  have h9ea : H9.get? (h.size + 2) = some (.rarr (.cls 0) arr4) := by
    rw [eH9, get?_put_ne (by omega)]; exact get?_put_self (by simp [size_put, sH8])
  have st9 : H9.statics = h.statics := by rw [eH9]; exact st8
  have dn9 : H9.done = h.done := by rw [eH9]; exact dn8
  have kh9 : ∀ x, x < h.size → H9.get? x = h.get? x := fun x hx => by
    rw [k9 _ (by omega) (by omega), k8 _ (by omega), kh7 _ hx]
  -- the format string, and what strings need, at each heap
  have sf : ∀ X : Heap, (∀ x, x < h.size → X.get? x = h.get? x) → StrFields X s sva 0#32 data := fun X hk => by
    obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
    exact ⟨⟨fs, by rw [hk _ (get?_lt hobj)]; exact hobj, h0, h1⟩, by rw [hk _ hvl]; exact hf.arr, hf.coder01, hf.small, hf.even⟩
  have sr : ∀ X : Heap, X.statics = h.statics → X.done = h.done → StringReady X := fun X e d => by
    obtain ⟨⟨vs, hv, hv1⟩, hl', ⟨ws', hw, hw0, hw1, x, hx⟩, ⟨us, f, hu, hu0⟩⟩ := hstr
    have hs : ∀ c, X.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, e]
    have hst : ∀ c, X.started c = h.started c := fun c => by simp [Heap.started, hs, d]
    exact ⟨⟨vs, by rw [hs]; exact hv, hv1⟩, by rw [hst]; exact hl', ⟨ws', by rw [hs]; exact hw, hw0, hw1, x, hx⟩,
      ⟨us, f, by rw [hs]; exact hu, hu0⟩⟩
  have stt : ∀ (X : Heap) (c : Nat), X.statics = h.statics → X.done = h.done → h.started c = true → X.started c = true :=
    fun X c e d hc => by simpa [Heap.started, Heap.staticsOf?, e, d] using hc
  have kh3 : ∀ x, x < h.size → H3.get? x = h.get? x := fun x hx => by
    rw [k3 _ (by omega) (by omega), k2 _ (by omega), k1 _ hx]
  have kh5 : ∀ x, x < h.size → H5.get? x = h.get? x := fun x hx => by
    rw [k5 _ (by omega) (by omega) (by omega), kh4 _ hx]
  -- the values of the loop
  have hsz : data.size < 2 ^ 31 := hsm
  have hn : n < data.size := by omega
  have e37 : BitVec.signExtend 32 (BitVec.setWidth 8 (37#32 : I32)) = 37#32 := by decide
  have encode : (!(37#32 : I32).slt 0#32 && !BitVec.slt 255#32 (37#32 : I32)) = true := by decide
  have i1 : BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have i2 : BitVec.ofNat 32 (n + 1) + 1#32 = BitVec.ofNat 32 (n + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have ltb : ∀ a b : Nat, a < 2 ^ 31 → b < 2 ^ 31 → BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
    intro a b ha hb; simp [BitVec.slt_eq_decide, toInt_ofNat_small ha, toInt_ofNat_small hb]
  have leb : ∀ a b : Nat, a < 2 ^ 31 → b < 2 ^ 31 → BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
    intro a b ha hb; simp [BitVec.sle_eq_decide, toInt_ofNat_small ha, toInt_ofNat_small hb]
  have hlen : (fieldUnits 0#32 data).length = data.size := by simp [fieldUnits]
  have i3 : BitVec.ofNat 32 n2 + 1#32 = BitVec.ofNat 32 (n2 + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have i4 : BitVec.ofNat 32 (n2 + 1) + 1#32 = BitVec.ofNat 32 (n2 + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  refine ⟨H9, arr4, ?run, ?_⟩
  case run =>
    rw [GenHttp.java_util_Formatter.«parse».calls_iff env _ h hfmt]
    simp only [AReaches, GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hl) ?_
    rw [hfl, ← eH0]
    refine ARun.callRet hinit rfl ?_
    have hlenr := length_runs hQ (sr H1 st1 dn1) (sf H1 k1)
    rw [hlen] at hlenr
    refine ARun.callRet hlenr rfl ?_
    refine ARun.jump ?_
    have m0 : BitVec.sle (BitVec.ofNat 32 data.size) 0#32 = false := by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, leb data.size 0 hsz (by decide)]; simp only [decide_eq_false_iff_not]; omega
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b11, m0, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b14]
    have hix := indexOfFrom_latin1 env (sr H1 st1 dn1) (stt H1 _ st1 dn1 hm) (sf H1 k1) 37#32 0 (by omega)
    simp only [e37, encode, Bool.cond_true, Nat.sub_zero, hpct, indexResult, show BitVec.ofNat 32 0 = 0#32 from rfl] at hix
    refine ARun.callRet hix rfl ?_
    have p0 : BitVec.sle (0#32 : I32) (BitVec.ofNat 32 n) = true := by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, leb 0 n (by decide) (by omega)]; simp
    simp only [p0, Bool.cond_true]
    refine ARun.jump ?_
    have q0 : decide ((0#32 : I32) = BitVec.ofNat 32 n) = false := by
      apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b31, q0, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b34]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H1 _ st1 dn1 hfx)) ?_
    rw [hff, sH1]
    refine ARun.callRet hfix1 rfl ?_
    refine ARun.callRet hadd1 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b43]
    rw [i1]
    simp only [ltb _ _ (show n + 1 < 2 ^ 31 by omega) hsz, show n + 1 < data.size by omega,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b55]
    have hca := charAt_latin1 hQ (sr H3 st3 dn3) (sf H3 kh3) (BitVec.ofNat 32 (n + 1))
      (by rw [toInt_ofNat_small (show n + 1 < 2 ^ 31 by omega)]; omega)
      (by simp [BitVec.toNat_ofNat]; omega)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n + 1 < 2 ^ 32 by omega), hsl] at hca
    refine ARun.callRet hca rfl ?_
    refine ARun.callRet (isValid_s env (stt H3 _ st3 dn3 hcv)) rfl ?_
    simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b62]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H3 _ st3 dn3 hsp)) ?_
    rw [hfs, sH3]
    refine ARun.callRet hspec rfl ?_
    refine ARun.callRet hadd2 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b103]
    refine ARun.jump ?_
    rw [i2]
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b11, leb _ _ hsz (show n + 2 < 2 ^ 31 by omega), show ¬ data.size ≤ n + 2 by omega,
      decide_false, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b14]
    have hix2 := indexOfFrom_latin1 env (sr H5 st5 dn5) (stt H5 _ st5 dn5 hm) (sf H5 kh5) 37#32 (n + 2) (by omega)
    simp only [e37, encode, Bool.cond_true, hmid, indexResult] at hix2
    refine ARun.callRet hix2 rfl ?_
    have p1 : BitVec.sle (0#32 : I32) (BitVec.ofNat 32 n2) = true := by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, leb 0 n2 (by decide) (by omega)]; simp
    simp only [p1, Bool.cond_true]
    refine ARun.jump ?_
    have q1 : decide (BitVec.ofNat 32 (n + 2) = BitVec.ofNat 32 n2) = false := by
      apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b31, q1, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b34]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H5 _ st5 dn5 hfx)) ?_
    rw [hff, sH5]
    refine ARun.callRet hfix2 rfl ?_
    refine ARun.callRet hadd3 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b43]
    rw [i3]
    simp only [ltb _ _ (show n2 + 1 < 2 ^ 31 by omega) hsz, show n2 + 1 < data.size by omega,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b55]
    have hca2 := charAt_latin1 hQ (sr H7 st7 dn7) (sf H7 kh7) (BitVec.ofNat 32 (n2 + 1))
      (by rw [toInt_ofNat_small (show n2 + 1 < 2 ^ 31 by omega)]; omega)
      (by simp [BitVec.toNat_ofNat]; omega)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n2 + 1 < 2 ^ 32 by omega), hsl2] at hca2
    refine ARun.callRet hca2 rfl ?_
    refine ARun.callRet (isValid_s env (stt H7 _ st7 dn7 hcv)) rfl ?_
    simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b62]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H7 _ st7 dn7 hsp)) ?_
    rw [hfs, sH7]
    refine ARun.callRet hspec2 rfl ?_
    refine ARun.callRet hadd4 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b103]
    refine ARun.jump ?_
    rw [i4]
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b11, leb _ _ hsz (show n2 + 2 < 2 ^ 31 by omega), show data.size ≤ n2 + 2 by omega,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b104]
    exact ARun.halt
  refine ⟨⟨_, h9al, by simp [listOf], by simp [listOf], 0#32 + 1#32 + 1#32 + 1#32 + 1#32, rfl⟩,
    h9ea, by rw [earr4, earr3, earr2]; simp, by rw [earr4, earr3, earr2]; simp, by rw [earr4, earr3, earr2]; simp,
    by rw [earr4, earr3, earr2]; simp, by rw [earr4, earr3, earr2]; simp,
    ?_, ?_, ?_, ?_, sH9, kh9, st9, dn9⟩
  · rw [k9 _ (by omega) (by omega), k8 _ (by omega), k7 _ (by omega) (by omega),
      k6 _ (by omega), k5 _ (by omega) (by omega) (by omega), k4 _ (by omega), k3 _ (by omega) (by omega)]; exact h2f
  · rw [k9 _ (by omega) (by omega), k8 _ (by omega), k7 _ (by omega) (by omega),
      k6 _ (by omega), k5 _ (by omega) (by omega) (by omega)]; exact h4sp
  · rw [k9 _ (by omega) (by omega), k8 _ (by omega), k7 _ (by omega) (by omega)]
    exact h6f
  · rw [k9 _ (by omega) (by omega)]; exact h8sp

/-- **`formatter.format(l, "P%sM%s", args)`** — as `format_twoSpecGen`, the format ending with its second `%s`. -/
theorem format_twoSpecEndGen (env : Env) {h : Heap} {fm b va cap s sva a a2 ar e0 ia n n2 ca ca2 : Nat} {ffs afs afs2 : Array Value}
    {cs units units2 : List Nat} {fdata : Array I32} {argv : Array Ref} (l : Ref)
    (hfm : h.get? fm = some (.obj 3527 ffs)) (hfa : ffs[0]? = some (.ref (.addr b)))
    (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hsb : SBC h b va cs cap) (hf : StrFields h s sva 0#32 fdata) (hfb : ByteVals fdata)
    (hpct : scanFrom fdata 37#32 0 fdata.size = some n) (hn0 : 0 < n) (hsl : latin1At fdata (n + 1) = 115)
    (hmid : scanFrom fdata 37#32 (n + 2) (fdata.size - (n + 2)) = some n2) (hn12 : n + 2 < n2)
    (hsl2 : latin1At fdata (n2 + 1) = 115)
    (hn2 : n2 + 2 = fdata.size)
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
      SBC h' b va' (cs ++ lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) (n2 - (n + 2)) ++ units2) cap' ∧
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
  obtain ⟨H1, arr, hparse, ⟨lf, hlf, hlf1, hlf2, mc, hlf0⟩, hea, hasz, hp0, hp1, hp2, hp3, hfx1, hsp, hfx2, hsp2,
    hsz1, hk1, hst1, hdn1⟩ := parse_twoSpecEnd env hR hf hpct hn0 hsl hmid hn12 hsl2 hn2
  obtain ⟨m, hm⟩ : ∃ m, n2 - (n + 2) = m := ⟨_, rfl⟩
  have hm' : n2 = n + 2 + m := by omega
  rw [hm]
  have hits1 : H1.started 3419 = true := by simpa [Heap.started, Heap.staticsOf?, hst1, hdn1] using hits
  obtain ⟨H2, eH2⟩ : ∃ y, y = H1.alloc (.obj 3419 (itrOf 0#32 (-1#32) mc h.size)) := ⟨_, rfl⟩
  have sH2 : H2.size = h.size + 7 := by rw [eH2, size_alloc, hsz1]
  have k2 : ∀ x, x < H1.size → H2.get? x = H1.get? x := fun x hx => by rw [eH2]; exact get?_alloc_lt hx
  have k2h : ∀ x, x < h.size → H2.get? x = h.get? x := fun x hx => by rw [k2 x (by omega)]; exact hk1 x hx
  have hit2 : H2.get? (h.size + 6) = some (.obj 3419 (itrOf 0#32 (-1#32) mc h.size)) := by
    rw [eH2, ← hsz1]; exact get?_alloc_self _ _
  have st2 : H2.statics = h.statics := by rw [eH2]; exact hst1
  have dn2 : H2.done = h.done := by rw [eH2]; exact hdn1
  have I0 : FmtInv H2 H2 b va (h.size + 6) va := ⟨fun _ _ _ _ _ => rfl, Or.inl rfl, Nat.le_refl _, rfl, rfl⟩
  have stG : ∀ {G : Heap}, G.statics = H2.statics → G.done = H2.done → ∀ c, G.started c = h.started c := by
    intro G e1 e2 c; simp [Heap.started, Heap.staticsOf?, e1, e2, st2, dn2]
  have preG : ∀ {G : Heap}, G.statics = H2.statics → ∃ ps, G.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f) := by
    intro G e1; simpa [Heap.staticsOf?, e1, st2] using hpre
  have rG : ∀ {G : Heap}, G.statics = H2.statics → G.done = H2.done → SBGrowReady G := fun e1 e2 =>
    hr.of_statics (by rw [e1, st2]) (by rw [e2, dn2])
  -- the objects below `H2`'s size that the loop reads
  have kI : ∀ {G v}, FmtInv H2 G b va (h.size + 6) v → ∀ x, x < h.size → x ≠ b → x ≠ va → G.get? x = h.get? x :=
    fun I x hx h1 h2 => by rw [I.keep x (by omega) h1 h2 (by omega)]; exact k2h x hx
  have kN : ∀ {G v}, FmtInv H2 G b va (h.size + 6) v → ∀ x, h.size ≤ x → x < h.size + 6 → G.get? x = H1.get? x :=
    fun I x h1 h2 => by rw [I.keep x (by omega) (by omega) (by omega) (by omega)]; exact k2 x (by omega)
  have hel : ∀ {G v}, FmtInv H2 G b va (h.size + 6) v → G.get? h.size = some (.obj 3417 lf) :=
    fun I => by rw [kN I h.size (Nat.le_refl _) (by omega)]; exact hlf
  have hea' : ∀ {G v}, FmtInv H2 G b va (h.size + 6) v → G.get? (h.size + 2) = some (.rarr (.cls 0) arr) :=
    fun I => by rw [kN I (h.size + 2) (by omega) (by omega)]; exact hea
  have g0 : arr.getD 0 .null = .addr (h.size + 1) := by simp [Array.getD_eq_getD_getElem?, hp0]
  have g1 : arr.getD 1 .null = .addr (h.size + 3) := by simp [Array.getD_eq_getD_getElem?, hp1]
  have g2 : arr.getD 2 .null = .addr (h.size + 4) := by simp [Array.getD_eq_getD_getElem?, hp2]
  have g3 : arr.getD 3 .null = .addr (h.size + 5) := by simp [Array.getD_eq_getD_getElem?, hp3]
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
  obtain ⟨G1, eG1⟩ : ∃ y, y = H2.put (h.size + 6) (.obj 3419 (itrOf (BitVec.ofNat 32 (0 + 1)) (BitVec.ofNat 32 0) mc h.size)) := ⟨_, rfl⟩
  have I0' : FmtInv H2 G1 b va (h.size + 6) va := by rw [eG1]; exact I0.put_it _
  have hfxG1 : G1.get? (h.size + 1) = some (.obj 3531 (fixedOf s 0 n)) := by rw [kN I0' _ (by omega) (by omega)]; exact hfx1
  have hsbG1 : SBC G1 b va cs cap := Specs.HttpFormat.SBC.keep hsb (by rw [eG1, get?_put_ne (by omega)]; exact k2h b hbs)
    (by rw [eG1, get?_put_ne (by omega)]; exact k2h va hvs)
  have hfG1 : StrFields G1 s sva 0#32 fdata := Specs.HttpFormat.StrFields.keep hf (kI I0' s hss sb sv) (kI I0' sva hsvs svb hsv)
  obtain ⟨G1', v1, c1, hrun1, hsb1, hc1, hv1, hsz1', hk1', hst1', hdn1', -, -⟩ :=
    fixedPrint_runs env .null l hfxG1 (by rw [kI I0' fm hfms fmb fmv]; exact hfm) hfa (rG I0'.statics I0'.done) hsbG1 hfG1 hfb
      (Nat.zero_le n) (by omega) (preG I0'.statics) (bound_step (by omega) (by simp only [Nat.sub_zero]; omega))
  simp only [Nat.sub_zero] at hsb1 hc1
  replace hc1 := Nat.le_trans hc1 (max_le_sum _ _)
  have I1 : FmtInv H2 G1' b va (h.size + 6) v1 := I0'.print hk1' hv1 hsz1' hst1' hdn1'
  have hit1 : G1'.get? (h.size + 6) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (0 + 1)) (BitVec.ofNat 32 0) mc h.size)) := by
    rw [hk1' _ (by have := I0'.size; omega) (by omega) (by omega), eG1]; exact get?_put_self (by rw [sH2]; omega)
  -- piece 2: the first `%s`
  obtain ⟨G2, eG2⟩ : ∃ y, y = G1'.put (h.size + 6) (.obj 3419 (itrOf (BitVec.ofNat 32 (1 + 1)) (BitVec.ofNat 32 1) mc h.size)) := ⟨_, rfl⟩
  have I1' : FmtInv H2 G2 b va (h.size + 6) v1 := by rw [eG2]; exact I1.put_it _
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
  have I2 : FmtInv H2 G2' b va (h.size + 6) v2 := I1'.print hk2' hv2 hsz2' hst2' hdn2'
  have hit2' : G2'.get? (h.size + 6) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (1 + 1)) (BitVec.ofNat 32 1) mc h.size)) := by
    rw [hk2' _ (by have := I1'.size; omega) (by omega) v1ne.symm, eG2]
    exact get?_put_self (by have := I1.size; omega)
  -- piece 3: `M`
  obtain ⟨G3, eG3⟩ : ∃ y, y = G2'.put (h.size + 6) (.obj 3419 (itrOf (BitVec.ofNat 32 (2 + 1)) (BitVec.ofNat 32 2) mc h.size)) := ⟨_, rfl⟩
  have I2' : FmtInv H2 G3 b va (h.size + 6) v2 := by rw [eG3]; exact I2.put_it _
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
  have I3 : FmtInv H2 G3' b va (h.size + 6) v3 := I2'.print hk3' hv3 hsz3' hst3' hdn3'
  have hit3 : G3'.get? (h.size + 6) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (2 + 1)) (BitVec.ofNat 32 2) mc h.size)) := by
    rw [hk3' _ (by have := I2'.size; omega) (by omega) v2ne.symm, eG3]
    exact get?_put_self (by have := I2.size; omega)
  -- piece 4: the second `%s`
  obtain ⟨G4, eG4⟩ : ∃ y, y = G3'.put (h.size + 6) (.obj 3419 (itrOf (BitVec.ofNat 32 (3 + 1)) (BitVec.ofNat 32 3) mc h.size)) := ⟨_, rfl⟩
  have I3' : FmtInv H2 G4 b va (h.size + 6) v3 := by rw [eG4]; exact I3.put_it _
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
  have I4 : FmtInv H2 G4' b va (h.size + 6) v4 := I3'.print hk4' hv4 hsz4' hst4' hdn4'
  have hit4 : G4'.get? (h.size + 6) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (3 + 1)) (BitVec.ofNat 32 3) mc h.size)) := by
    rw [hk4' _ (by have := I3'.size; omega) (by omega) v3ne.symm, eG4]
    exact get?_put_self (by have := I3.size; omega)
  refine ⟨G4', v4, c4, ?_, by simpa only [List.append_assoc] using hsb4, by have := I4.size; omega,
    fun x hx h1 h2 => kI I4 x hx h1 h2, by rw [I4.statics, st2], by rw [I4.done, dn2]⟩
  -- the run
  refine runs_virtual_of_select hfm (show (GenHttp.Prog env).select 3527 18202 = some 18202 by kernel_rfl)
    (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».at_prog env) rfl ((GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b0]
  refine ARun.callRet (ensureOpen_runs env hfm hfa) rfl ?_
  refine ARun.callRet hparse rfl ?_
  refine ARun.callRet (iterator_runs env hlf hlf0 hits1) rfl ?_
  rw [← eH2, hsz1]
  refine ARun.jump ?_
  refine fmtLoop_fixed env (c := 0) (k := 4) hit2 (hel I0) hlf0 hlf1 hlf2 (hea' I0) (by omega) (by omega) (by omega) (by omega)
    g0 (by rw [kN I0 (h.size + 1) (by omega) (by omega)]; exact hfx1) (by omega) (by rw [← eG1]; exact hrun1) ?_
  refine fmtLoop_spec env (c := 1) (k := 4) (j := 0) hit1 (hel I1) hlf0 hlf1 hlf2 (hea' I1) (by omega) (by omega) (by omega)
    (by omega) g1 (by rw [kN I1 (h.size + 3) (by omega) (by omega)]; exact hsp) (by omega) rfl
    (by rw [kI I1 ar hars arb arv]; exact har) (by omega) (by decide) (by omega) hargs (by rw [ga, ← eG2]; exact hrun2) ?_
  refine fmtLoop_fixed env (c := 2) (k := 4) hit2' (hel I2) hlf0 hlf1 hlf2 (hea' I2) (by omega) (by omega) (by omega) (by omega)
    g2 (by rw [kN I2 (h.size + 4) (by omega) (by omega)]; exact hfx2) (by omega) (by rw [← eG3]; exact hrun3) ?_
  refine fmtLoop_spec env (c := 3) (k := 4) (j := 1) hit3 (hel I3) hlf0 hlf1 hlf2 (hea' I3) (by omega) (by omega) (by omega)
    (by omega) g3 (by rw [kN I3 (h.size + 5) (by omega) (by omega)]; exact hsp2) (by omega) rfl
    (by rw [kI I3 ar hars arb arv]; exact har) (by omega) (by decide) hj1 hargs (by rw [ga1, ← eG4]; exact hrun4) ?_
  exact fmtLoop_end env hit4 (hel I4) hlf2

/-- **`String.format("P%sM%s", args)`** with two arguments of known `toString()`, the format ending with its second `%s`. -/
theorem stringFormatTwoEndGen (env : Env) {h : Heap} {s sva a a2 ar e0 ia n n2 loc f ca ca2 : Nat} {afs afs2 : Array Value}
    {fdata : Array I32} {units units2 : List Nat} {argv : Array Ref}
    (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hf : StrFields h s sva 0#32 fdata) (hfb : ByteVals fdata)
    (hpct : scanFrom fdata 37#32 0 fdata.size = some n) (hn0 : 0 < n) (hsl : latin1At fdata (n + 1) = 115)
    (hmid : scanFrom fdata 37#32 (n + 2) (fdata.size - (n + 2)) = some n2) (hn12 : n + 2 < n2)
    (hsl2 : latin1At fdata (n2 + 1) = 115)
    (hn2 : n2 + 2 = fdata.size)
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
      fieldUnits 0#32 data' = lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) (n2 - (n + 2)) ++ units2 ∧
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
    format_twoSpecEndGen env (.addr loc) hfmK rfl (hR.keep stK dnK kK) hrK (by rw [hstK]; exact hits) (by rw [hstK]; exact hfl)
      (by simp only [hsK]; exact hpre) hsbK hfK hfb hpct hn0 hsl hmid hn12 hsl2 hn2 (by rw [kK a (get?_lt ha)]; exact ha) hnf hca
      (fun G e1 e2 hk => hts G (e1.trans stK) (e2.trans dnK) (fun x hx => (hk x (by omega) (by omega) (by omega)).trans (kK x hx)))
      (by rw [kK a2 (get?_lt ha2)]; exact ha2) hnf2 hca2
      (fun G e1 e2 hk => hts2 G (e1.trans stK) (e2.trans dnK) (fun x hx => (hk x (by omega) (by omega) (by omega)).trans (kK x hx)))
      (by rw [kK ar (get?_lt har)]; exact har) ha0 ha1 hargs (by omega) (by simpa using hL)
  have hne : ([] ++ lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) (n2 - (n + 2)) ++ units2) ≠ [] := by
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


/-! ### `checkMaxHeaderSize(sz)` over the limit -/

/-- The format of the size error. -/
abbrev sizeFmt : String := "Header size too big: %s > %s"

theorem sizeFmt_facts : strCoder (utf16 sizeFmt) = 0#32 ∧ (strBytes (utf16 sizeFmt)).size = 28 ∧
    scanFrom (strBytes (utf16 sizeFmt)) 37#32 0 28 = some 21 ∧ latin1At (strBytes (utf16 sizeFmt)) 22 = 115 ∧
    scanFrom (strBytes (utf16 sizeFmt)) 37#32 23 5 = some 26 ∧ latin1At (strBytes (utf16 sizeFmt)) 27 = 115 ∧
    lineFrom (strBytes (utf16 sizeFmt)) 0 21 = utf16 "Header size too big: " ∧
    lineFrom (strBytes (utf16 sizeFmt)) 23 3 = utf16 " > " := by
  decide +kernel

/-- The three digit characters of a number of three digits. -/
abbrev dig3 (v : Nat) : List Nat := [48 + v / 100, 48 + v / 10 % 10, 48 + v % 10]

theorem lcmp_gt (s m : Nat) (hm : m < s) (hs : s < 2 ^ 31) :
    lcmpVal (BitVec.ofNat 64 s) (BitVec.signExtend 64 (BitVec.ofNat 32 m)) = 1#32 := by
  have hmsb : (BitVec.ofNat 32 m).msb = false := by simp [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  have e : BitVec.setWidth 64 (BitVec.ofNat 32 m) = BitVec.ofNat 64 m := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [e]
  have h1 : BitVec.slt (BitVec.ofNat 64 s) (BitVec.ofNat 64 m) = false := by
    simp [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
  have h2 : decide (BitVec.ofNat 64 s = BitVec.ofNat 64 m) = false := by
    simp only [decide_eq_false_iff_not]; intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; omega
  simp only [lcmpVal, h1, h2, Bool.cond_false]

/-- **`checkMaxHeaderSize(sz)`** when `size + sz + 32` (a number `s` below 10^9) is above
    `MAX_HTTP_HEADER_SIZE` (a number `m`, at least 128): it throws a new
    `ProtocolException` whose message is `Header size too big: `, `s`, ` > `, `m`. -/
theorem checkMax_throws (env : Env) {h : Heap} {p e0 ia loc f : Nat} {pfs vsP : Array Value} {S : I64} {sz : I32} {sv mv : Nat}
    (hp : h.get? p = some (.obj 12176 pfs)) (hp5 : pfs[5]? = some (.long S))
    (hcs : h.staticsOf? 12176 = some vsP) (hm5 : vsP[5]? = some (.int (BitVec.ofNat 32 mv)))
    (hsS : (S + BitVec.signExtend 64 sz) + 32#64 = BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 10 ^ 9)
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hlF : LatinLitOK h sizeFmt) (hB : BoxReady h) (hC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«checkMaxHeaderSize».id) [.ref (.addr p), .int sz] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ decStr sv ++ utf16 " > " ++ decStr mv ∧
      (∀ x, x < h.size → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  obtain ⟨cF, hszF, hscan, hlat, hmidF, hlat2, hPf, hMf⟩ := sizeFmt_facts
  -- the new exception
  obtain ⟨H0, eH0⟩ : ∃ y, y = h.alloc (.obj 11404 pNew) := ⟨_, rfl⟩
  have g0 : Grown h H0 := ⟨by rw [eH0]; rfl, by rw [eH0]; rfl, fun x hx => by rw [eH0]; exact get?_alloc_lt hx,
    by rw [eH0, size_alloc]; omega, by rw [eH0]; rfl⟩
  have hpe0 : H0.get? h.size = some (.obj 11404 pNew) := by rw [eH0]; exact get?_alloc_self _ _
  -- the format
  obtain ⟨vF, hsfF, giF⟩ := intern_grown cF (by rw [hszF]; decide) (LatinLitOK.mono hlF g0 (by rw [eH0]; rfl))
  obtain ⟨F, eF⟩ : ∃ y, y = (H0.intern sizeFmt).2 := ⟨_, rfl⟩
  obtain ⟨fr, efr⟩ : ∃ y, y = (H0.intern sizeFmt).1 := ⟨_, rfl⟩
  rw [← eF, ← efr] at hsfF; rw [← eF] at giF
  have gF := g0.trans giF
  -- `new Object[2]`
  obtain ⟨A, eA⟩ : ∃ y, y = F.alloc (.rarr (.cls 0) (Array.replicate (BitVec.toNat 2#32) Ref.null)) := ⟨_, rfl⟩
  have gA : Grown F A := ⟨by rw [eA]; rfl, by rw [eA]; rfl, fun x hx => by rw [eA]; exact get?_alloc_lt hx,
    by rw [eA, size_alloc]; omega, by rw [eA]; rfl⟩
  have hAar : A.get? F.size = some (.rarr (.cls 0) (Array.replicate (BitVec.toNat 2#32) Ref.null)) := by
    rw [eA]; exact get?_alloc_self _ _
  -- `Long.valueOf(s)`
  have hLA : A.started 2248 = true := by rw [started_of (gF.trans gA).statics (gF.trans gA).done]; exact hB.long
  obtain ⟨A1, eA1⟩ : ∃ y, y = A.alloc (.obj 2248 #[.long (BitVec.ofNat 64 sv)]) := ⟨_, rfl⟩
  have hlv := longValueOf_gen env hLA (show 128 ≤ sv by omega) (by omega)
  rw [← eA1] at hlv
  have gA1 : Grown A A1 := ⟨by rw [eA1]; rfl, by rw [eA1]; rfl, fun x hx => by rw [eA1]; exact get?_alloc_lt hx,
    by rw [eA1, size_alloc]; omega, by rw [eA1]; rfl⟩
  have hbox1 : A1.get? A.size = some (.obj 2248 #[.long (BitVec.ofNat 64 sv)]) := by rw [eA1]; exact get?_alloc_self _ _
  obtain ⟨A2, eA2⟩ : ∃ y, y = A1.put F.size (.rarr (.cls 0) ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds
      (BitVec.toNat 0#32) (.addr A.size))) := ⟨_, rfl⟩
  have hFA : F.size < A.size := by rw [eA, size_alloc]; omega
  have kA2 : ∀ x, x ≠ F.size → A2.get? x = A1.get? x := fun x hx => by rw [eA2, get?_put_ne hx]
  have sA2 : A2.size = A.size + 1 := by rw [eA2, size_put, eA1, size_alloc]
  -- `Integer.valueOf(MAX)`
  have stA2 : A2.statics = h.statics := by rw [eA2]; show A1.statics = _; exact (gF.trans (gA.trans gA1)).statics
  have dnA2 : A2.done = h.done := by rw [eA2]; show A1.done = _; exact (gF.trans (gA.trans gA1)).done
  have hIA2 : A2.started 2240 = true := by rw [started_of stA2 dnA2]; exact hB.int
  have hCA2 : ∃ cs, A2.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32) := by
    obtain ⟨cs, h1, h2⟩ := hC; exact ⟨cs, by simp only [Heap.staticsOf?, stA2]; exact h1, h2⟩
  obtain ⟨A3, eA3⟩ : ∃ y, y = A2.alloc (.obj 2240 #[.int (BitVec.ofNat 32 mv)]) := ⟨_, rfl⟩
  have hiv := intValueOf_gen env hIA2 hCA2 (show 128 ≤ mv by omega) (by omega)
  rw [← eA3] at hiv
  have hbox2 : A3.get? A2.size = some (.obj 2240 #[.int (BitVec.ofNat 32 mv)]) := by rw [eA3]; exact get?_alloc_self _ _
  obtain ⟨A4, eA4⟩ : ∃ y, y = A3.put F.size (.rarr (.cls 0) #[.addr A.size, .addr A2.size]) := ⟨_, rfl⟩
  have kA4 : ∀ x, x ≠ F.size → A4.get? x = A3.get? x := fun x hx => by rw [eA4, get?_put_ne hx]
  have sA4 : A4.size = A.size + 2 := by rw [eA4, size_put, eA3, size_alloc, sA2]
  have stA4 : A4.statics = h.statics := by
    rw [eA4]; show A3.statics = _; rw [eA3]; show A2.statics = _; rw [eA2]; show A1.statics = _
    exact (gF.trans (gA.trans gA1)).statics
  have dnA4 : A4.done = h.done := by
    rw [eA4]; show A3.done = _; rw [eA3]; show A2.done = _; rw [eA2]; show A1.done = _
    exact (gF.trans (gA.trans gA1)).done
  have bA4 : ∀ x, x < F.size → A4.get? x = F.get? x := fun x hx => by
    rw [kA4 x (by omega), eA3, get?_alloc_lt (by rw [sA2]; omega), kA2 x (by omega), gA1.below x (by omega), gA.below x hx]
  have khA4 : ∀ x, x < h.size → A4.get? x = h.get? x := fun x hx => by
    rw [bA4 x (by have := gF.grows; omega)]; exact gF.below x hx
  have hsA4 : ∀ c, A4.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stA4]
  have hstA4 : ∀ c, A4.started c = h.started c := fun c => by simp [Heap.started, hsA4, dnA4]
  have hb1 : A4.get? A.size = some (.obj 2248 #[.long (BitVec.ofNat 64 sv)]) := by
    rw [kA4 _ (by omega), eA3, get?_alloc_lt (by rw [sA2]; omega), kA2 _ (by omega)]; exact hbox1
  have hb2 : A4.get? A2.size = some (.obj 2240 #[.int (BitVec.ofNat 32 mv)]) := by
    rw [kA4 _ (by rw [sA2]; omega)]; exact hbox2
  have har4 : A4.get? F.size = some (.rarr (.cls 0) #[.addr A.size, .addr A2.size]) := by
    rw [eA4]; exact get?_put_self (by rw [eA3, size_alloc, sA2]; omega)
  have hBA4 : BoxReady A4 := hB.keep stA4 dnA4 khA4
  have hsfF4 : StrFields A4 fr vF 0#32 (strBytes (utf16 sizeFmt)) := Specs.HttpFormat.StrFields.keep hsfF
    (bA4 _ (get?_lt hsfF.obj.choose_spec.1)) (bA4 _ (get?_lt hsfF.arr))
  -- `String.format(fmt, args)`
  obtain ⟨K, r, d', hcall, hsf, hfu, hszK, hkK, hstK, hdnK⟩ :=
    stringFormatTwoEndGen env (n := 21) (n2 := 26) (hR.keep stA4 dnA4 khA4) (hr.of_statics stA4 dnA4) (hLR.of_statics stA4 dnA4)
      (by simp only [hsA4]; exact hff) (by rw [hstA4]; exact hits) (by rw [hstA4]; exact hfl) (by simp only [hsA4]; exact hpre)
      hsfF4 (byteVals_strBytes cF) (by rw [hszF]; exact hscan) (by decide) hlat (by rw [hszF]; exact hmidF) (by decide) hlat2
      (by rw [hszF]) hb1 (by kernel_rfl) (by decide) (longTSg env hBA4 hs1 hb1) hb2 (by kernel_rfl) (by decide)
      (intTSg env hBA4 (by omega) hb2) har4 rfl rfl (by simp)
      (by have h1 : (decStr sv).length ≤ 9 := ndig_le (by omega) hs1
          have h2 : (decStr mv).length ≤ 9 := ndig_le (by omega) (by omega)
          simp; unfold softMax; omega)
  -- `new ProtocolException(message)`
  have sH0 : H0.size = h.size + 1 := by rw [eH0, size_alloc]
  have hFs : H0.size ≤ F.size := giF.grows
  have hhK : h.size < K.size := by omega
  have hpK : K.get? h.size = some (.obj 11404 pNew) := by
    rw [hkK h.size (by omega), bA4 _ (by omega), giF.below _ (by omega)]; exact hpe0
  obtain ⟨tw, u, s3, htw, ht1, ht2, ht3⟩ := hPR.thr
  have hsK : ∀ c, K.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, hstK, stA4]
  obtain ⟨Y, hinit, fs', hYa, hY1, hYk, hYs, hYst, hYdn, -⟩ := protoInit_runs env (msg := .addr r) hpK
    (by simp [Heap.started, hsK, htw]) (by rw [hsK]; exact htw) ht1 ht2 ht3
  obtain ⟨sfs, hro, -, -⟩ := hsf.obj
  have hrne : r ≠ h.size := by intro e; rw [e, hpK] at hro; cases hro
  have hr1ne : r + 1 ≠ h.size := by intro e; have := hsf.arr; rw [e, hpK] at this; cases this
  refine ⟨Y, h.size, r, d', fs', ?_, hYa, hY1, Specs.HttpFormat.StrFields.keep hsf (hYk r (get?_lt hro) hrne)
    (hYk (r + 1) (get?_lt hsf.arr) hr1ne), ?_,
    fun x hx => by rw [hYk x (by omega) (by omega), hkK x (by omega), khA4 x hx],
    by rw [hYst, hstK, stA4], by rw [hYdn, hdnK, dnA4]⟩
  rotate_left
  · rw [hfu, hPf, show (26 - (21 + 2) : Nat) = 3 from rfl, show (21 + 2 : Nat) = 23 from rfl, hMf]
  have hsub1 : (GenHttp.Prog env).subTy (.cls 2248) (.cls 0) = true := by kernel_rfl
  have hsub2 : (GenHttp.Prog env).subTy (.cls 2240) (.cls 0) = true := by kernel_rfl
  have hm0 : BitVec.sle (BitVec.ofNat 32 mv) 0#32 = false := by
    simp [BitVec.sle, toInt_ofNat_small (show mv < 2 ^ 31 by omega)]; omega
  have hcs2 : A2.staticsOf? 12176 = some vsP := by simp only [Heap.staticsOf?, stA2]; exact hcs
  refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«checkMaxHeaderSize».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«checkMaxHeaderSize».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«checkMaxHeaderSize».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«checkMaxHeaderSize».step_b0, Heap.withField, Heap.withObj, hp, hp5, RetTy.proj]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hcs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs, hm5, RetTy.proj, hsS, hm0, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«checkMaxHeaderSize».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«checkMaxHeaderSize».step_b10]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hcs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs, hm5, RetTy.proj, lcmp_gt sv mv hms (by omega),
    show BitVec.sle (1#32 : I32) 0#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«checkMaxHeaderSize».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«checkMaxHeaderSize».step_b15]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hPR.pe) ?_
  simp only [show BitVec.slt (2#32 : I32) 0#32 = false by decide, Bool.cond_false]
  rw [show (GenHttp.Prog env).fieldsOf 11404 = pNew by kernel_rfl, ← eH0, ← eF, ← efr, ← eA]
  refine ARun.callRet hlv rfl ?_
  simp only [Heap.withRArr]
  rw [show A1.get? F.size = some (.rarr (.cls 0) (Array.replicate (BitVec.toNat 2#32) Ref.null)) by
    rw [gA1.below _ hFA]; exact hAar]
  simp only [show inBounds 0#32 (Array.replicate (BitVec.toNat 2#32) Ref.null).size = true by decide, Bool.cond_true,
    Heap.withAssignable, Heap.tyOf?, hbox1, hsub1]
  rw [← eA2]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hcs2])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs2, hm5, RetTy.proj]
  refine ARun.callRet hiv rfl ?_
  simp only [Heap.withRArr]
  rw [show A3.get? F.size = some (.rarr (.cls 0) ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds
      (BitVec.toNat 0#32) (.addr A.size))) by
    rw [eA3, get?_alloc_lt (by rw [sA2]; omega), eA2]; exact get?_put_self (by rw [eA1, size_alloc]; omega)]
  have e2 : ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds (BitVec.toNat 0#32) (Ref.addr A.size)).setIfInBounds
      (BitVec.toNat 1#32) (Ref.addr A2.size) = #[.addr A.size, .addr A2.size] := rfl
  simp only [show inBounds 1#32 ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds (BitVec.toNat 0#32)
      (Ref.addr A.size)).size = true by simp only [Array.size_setIfInBounds]; decide, Bool.cond_true,
    Heap.withAssignable, Heap.tyOf?, hbox2, hsub2, e2]
  rw [← eA4]
  refine ARun.callRet hcall rfl ?_
  refine ARun.callRet (rv := none) hinit rfl ?_
  simp only [Heap.withObj, hYa]
  exact ARun.halt

/-- **`newSize(size, name, value)`** when `size + name + value + 32` (a number `s` below 10^9)
    is above `MAX_HTTP_HEADER_SIZE` (a number `m`, at least 128): it throws a new
    `ProtocolException` whose message is `Header size too big: `, `s`, ` > `, `m`. -/
theorem newSize_throws (env : Env) {h : Heap} {e0 ia loc f : Nat} {vsP : Array Value} {S : I64} {nl vl sv mv : Nat}
    (hcs : h.staticsOf? 12176 = some vsP) (hm5 : vsP[5]? = some (.int (BitVec.ofNat 32 mv)))
    (hsS : grown S nl vl = BitVec.ofNat 64 sv)
    (hm1 : 128 ≤ mv) (hms : mv < sv) (hs1 : sv < 10 ^ 9)
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hlF : LatinLitOK h sizeFmt) (hB : BoxReady h) (hC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32)) :
    ∃ Y e r d' fs', Calls (GenHttp.Prog env) 12176 GenHttp.jdk_internal_net_http_Http1HeaderParser.«newSize».id [.long S, .int (BitVec.ofNat 32 nl), .int (BitVec.ofNat 32 vl)] h (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Header size too big: " ++ decStr sv ++ utf16 " > " ++ decStr mv ∧
      (∀ x, x < h.size → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  obtain ⟨cF, hszF, hscan, hlat, hmidF, hlat2, hPf, hMf⟩ := sizeFmt_facts
  -- the new exception
  obtain ⟨H0, eH0⟩ : ∃ y, y = h.alloc (.obj 11404 pNew) := ⟨_, rfl⟩
  have g0 : Grown h H0 := ⟨by rw [eH0]; rfl, by rw [eH0]; rfl, fun x hx => by rw [eH0]; exact get?_alloc_lt hx,
    by rw [eH0, size_alloc]; omega, by rw [eH0]; rfl⟩
  have hpe0 : H0.get? h.size = some (.obj 11404 pNew) := by rw [eH0]; exact get?_alloc_self _ _
  -- the format
  obtain ⟨vF, hsfF, giF⟩ := intern_grown cF (by rw [hszF]; decide) (LatinLitOK.mono hlF g0 (by rw [eH0]; rfl))
  obtain ⟨F, eF⟩ : ∃ y, y = (H0.intern sizeFmt).2 := ⟨_, rfl⟩
  obtain ⟨fr, efr⟩ : ∃ y, y = (H0.intern sizeFmt).1 := ⟨_, rfl⟩
  rw [← eF, ← efr] at hsfF; rw [← eF] at giF
  have gF := g0.trans giF
  -- `new Object[2]`
  obtain ⟨A, eA⟩ : ∃ y, y = F.alloc (.rarr (.cls 0) (Array.replicate (BitVec.toNat 2#32) Ref.null)) := ⟨_, rfl⟩
  have gA : Grown F A := ⟨by rw [eA]; rfl, by rw [eA]; rfl, fun x hx => by rw [eA]; exact get?_alloc_lt hx,
    by rw [eA, size_alloc]; omega, by rw [eA]; rfl⟩
  have hAar : A.get? F.size = some (.rarr (.cls 0) (Array.replicate (BitVec.toNat 2#32) Ref.null)) := by
    rw [eA]; exact get?_alloc_self _ _
  -- `Long.valueOf(s)`
  have hLA : A.started 2248 = true := by rw [started_of (gF.trans gA).statics (gF.trans gA).done]; exact hB.long
  obtain ⟨A1, eA1⟩ : ∃ y, y = A.alloc (.obj 2248 #[.long (BitVec.ofNat 64 sv)]) := ⟨_, rfl⟩
  have hlv := longValueOf_gen env hLA (show 128 ≤ sv by omega) (by omega)
  rw [← eA1] at hlv
  have gA1 : Grown A A1 := ⟨by rw [eA1]; rfl, by rw [eA1]; rfl, fun x hx => by rw [eA1]; exact get?_alloc_lt hx,
    by rw [eA1, size_alloc]; omega, by rw [eA1]; rfl⟩
  have hbox1 : A1.get? A.size = some (.obj 2248 #[.long (BitVec.ofNat 64 sv)]) := by rw [eA1]; exact get?_alloc_self _ _
  obtain ⟨A2, eA2⟩ : ∃ y, y = A1.put F.size (.rarr (.cls 0) ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds
      (BitVec.toNat 0#32) (.addr A.size))) := ⟨_, rfl⟩
  have hFA : F.size < A.size := by rw [eA, size_alloc]; omega
  have kA2 : ∀ x, x ≠ F.size → A2.get? x = A1.get? x := fun x hx => by rw [eA2, get?_put_ne hx]
  have sA2 : A2.size = A.size + 1 := by rw [eA2, size_put, eA1, size_alloc]
  -- `Integer.valueOf(MAX)`
  have stA2 : A2.statics = h.statics := by rw [eA2]; show A1.statics = _; exact (gF.trans (gA.trans gA1)).statics
  have dnA2 : A2.done = h.done := by rw [eA2]; show A1.done = _; exact (gF.trans (gA.trans gA1)).done
  have hIA2 : A2.started 2240 = true := by rw [started_of stA2 dnA2]; exact hB.int
  have hCA2 : ∃ cs, A2.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32) := by
    obtain ⟨cs, h1, h2⟩ := hC; exact ⟨cs, by simp only [Heap.staticsOf?, stA2]; exact h1, h2⟩
  obtain ⟨A3, eA3⟩ : ∃ y, y = A2.alloc (.obj 2240 #[.int (BitVec.ofNat 32 mv)]) := ⟨_, rfl⟩
  have hiv := intValueOf_gen env hIA2 hCA2 (show 128 ≤ mv by omega) (by omega)
  rw [← eA3] at hiv
  have hbox2 : A3.get? A2.size = some (.obj 2240 #[.int (BitVec.ofNat 32 mv)]) := by rw [eA3]; exact get?_alloc_self _ _
  obtain ⟨A4, eA4⟩ : ∃ y, y = A3.put F.size (.rarr (.cls 0) #[.addr A.size, .addr A2.size]) := ⟨_, rfl⟩
  have kA4 : ∀ x, x ≠ F.size → A4.get? x = A3.get? x := fun x hx => by rw [eA4, get?_put_ne hx]
  have sA4 : A4.size = A.size + 2 := by rw [eA4, size_put, eA3, size_alloc, sA2]
  have stA4 : A4.statics = h.statics := by
    rw [eA4]; show A3.statics = _; rw [eA3]; show A2.statics = _; rw [eA2]; show A1.statics = _
    exact (gF.trans (gA.trans gA1)).statics
  have dnA4 : A4.done = h.done := by
    rw [eA4]; show A3.done = _; rw [eA3]; show A2.done = _; rw [eA2]; show A1.done = _
    exact (gF.trans (gA.trans gA1)).done
  have bA4 : ∀ x, x < F.size → A4.get? x = F.get? x := fun x hx => by
    rw [kA4 x (by omega), eA3, get?_alloc_lt (by rw [sA2]; omega), kA2 x (by omega), gA1.below x (by omega), gA.below x hx]
  have khA4 : ∀ x, x < h.size → A4.get? x = h.get? x := fun x hx => by
    rw [bA4 x (by have := gF.grows; omega)]; exact gF.below x hx
  have hsA4 : ∀ c, A4.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stA4]
  have hstA4 : ∀ c, A4.started c = h.started c := fun c => by simp [Heap.started, hsA4, dnA4]
  have hb1 : A4.get? A.size = some (.obj 2248 #[.long (BitVec.ofNat 64 sv)]) := by
    rw [kA4 _ (by omega), eA3, get?_alloc_lt (by rw [sA2]; omega), kA2 _ (by omega)]; exact hbox1
  have hb2 : A4.get? A2.size = some (.obj 2240 #[.int (BitVec.ofNat 32 mv)]) := by
    rw [kA4 _ (by rw [sA2]; omega)]; exact hbox2
  have har4 : A4.get? F.size = some (.rarr (.cls 0) #[.addr A.size, .addr A2.size]) := by
    rw [eA4]; exact get?_put_self (by rw [eA3, size_alloc, sA2]; omega)
  have hBA4 : BoxReady A4 := hB.keep stA4 dnA4 khA4
  have hsfF4 : StrFields A4 fr vF 0#32 (strBytes (utf16 sizeFmt)) := Specs.HttpFormat.StrFields.keep hsfF
    (bA4 _ (get?_lt hsfF.obj.choose_spec.1)) (bA4 _ (get?_lt hsfF.arr))
  -- `String.format(fmt, args)`
  obtain ⟨K, r, d', hcall, hsf, hfu, hszK, hkK, hstK, hdnK⟩ :=
    stringFormatTwoEndGen env (n := 21) (n2 := 26) (hR.keep stA4 dnA4 khA4) (hr.of_statics stA4 dnA4) (hLR.of_statics stA4 dnA4)
      (by simp only [hsA4]; exact hff) (by rw [hstA4]; exact hits) (by rw [hstA4]; exact hfl) (by simp only [hsA4]; exact hpre)
      hsfF4 (byteVals_strBytes cF) (by rw [hszF]; exact hscan) (by decide) hlat (by rw [hszF]; exact hmidF) (by decide) hlat2
      (by rw [hszF]) hb1 (by kernel_rfl) (by decide) (longTSg env hBA4 hs1 hb1) hb2 (by kernel_rfl) (by decide)
      (intTSg env hBA4 (by omega) hb2) har4 rfl rfl (by simp)
      (by have h1 : (decStr sv).length ≤ 9 := ndig_le (by omega) hs1
          have h2 : (decStr mv).length ≤ 9 := ndig_le (by omega) (by omega)
          simp; unfold softMax; omega)
  -- `new ProtocolException(message)`
  have sH0 : H0.size = h.size + 1 := by rw [eH0, size_alloc]
  have hFs : H0.size ≤ F.size := giF.grows
  have hhK : h.size < K.size := by omega
  have hpK : K.get? h.size = some (.obj 11404 pNew) := by
    rw [hkK h.size (by omega), bA4 _ (by omega), giF.below _ (by omega)]; exact hpe0
  obtain ⟨tw, u, s3, htw, ht1, ht2, ht3⟩ := hPR.thr
  have hsK : ∀ c, K.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, hstK, stA4]
  obtain ⟨Y, hinit, fs', hYa, hY1, hYk, hYs, hYst, hYdn, -⟩ := protoInit_runs env (msg := .addr r) hpK
    (by simp [Heap.started, hsK, htw]) (by rw [hsK]; exact htw) ht1 ht2 ht3
  obtain ⟨sfs, hro, -, -⟩ := hsf.obj
  have hrne : r ≠ h.size := by intro e; rw [e, hpK] at hro; cases hro
  have hr1ne : r + 1 ≠ h.size := by intro e; have := hsf.arr; rw [e, hpK] at this; cases this
  refine ⟨Y, h.size, r, d', fs', ?_, hYa, hY1, Specs.HttpFormat.StrFields.keep hsf (hYk r (get?_lt hro) hrne)
    (hYk (r + 1) (get?_lt hsf.arr) hr1ne), ?_,
    fun x hx => by rw [hYk x (by omega) (by omega), hkK x (by omega), khA4 x hx],
    by rw [hYst, hstK, stA4], by rw [hYdn, hdnK, dnA4]⟩
  rotate_left
  · rw [hfu, hPf, show (26 - (21 + 2) : Nat) = 3 from rfl, show (21 + 2 : Nat) = 23 from rfl, hMf]
  have hsub1 : (GenHttp.Prog env).subTy (.cls 2248) (.cls 0) = true := by kernel_rfl
  have hsub2 : (GenHttp.Prog env).subTy (.cls 2240) (.cls 0) = true := by kernel_rfl
  have hm0 : BitVec.sle (BitVec.ofNat 32 mv) 0#32 = false := by
    simp [BitVec.sle, toInt_ofNat_small (show mv < 2 ^ 31 by omega)]; omega
  have hcs2 : A2.staticsOf? 12176 = some vsP := by simp only [Heap.staticsOf?, stA2]; exact hcs
  rw [GenHttp.jdk_internal_net_http_Http1HeaderParser.«newSize».calls_iff env _ _ _ h (by simp [Heap.started, hcs])]
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«newSize».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«newSize».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hcs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs, hm5, RetTy.proj, hm0, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«newSize».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«newSize».step_b12]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hcs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs, hm5, RetTy.proj, show
      ((S + BitVec.signExtend 64 (BitVec.ofNat 32 nl)) + BitVec.signExtend 64 (BitVec.ofNat 32 vl)) + 32#64 = grown S nl vl
      from rfl, hsS, lcmp_gt sv mv hms (by omega), show BitVec.sle (1#32 : I32) 0#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«newSize».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«newSize».step_b17]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hPR.pe) ?_
  simp only [show BitVec.slt (2#32 : I32) 0#32 = false by decide, Bool.cond_false]
  rw [show (GenHttp.Prog env).fieldsOf 11404 = pNew by kernel_rfl, ← eH0, ← eF, ← efr, ← eA]
  refine ARun.callRet hlv rfl ?_
  simp only [Heap.withRArr]
  rw [show A1.get? F.size = some (.rarr (.cls 0) (Array.replicate (BitVec.toNat 2#32) Ref.null)) by
    rw [gA1.below _ hFA]; exact hAar]
  simp only [show inBounds 0#32 (Array.replicate (BitVec.toNat 2#32) Ref.null).size = true by decide, Bool.cond_true,
    Heap.withAssignable, Heap.tyOf?, hbox1, hsub1]
  rw [← eA2]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hcs2])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs2, hm5, RetTy.proj]
  refine ARun.callRet hiv rfl ?_
  simp only [Heap.withRArr]
  rw [show A3.get? F.size = some (.rarr (.cls 0) ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds
      (BitVec.toNat 0#32) (.addr A.size))) by
    rw [eA3, get?_alloc_lt (by rw [sA2]; omega), eA2]; exact get?_put_self (by rw [eA1, size_alloc]; omega)]
  have e2 : ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds (BitVec.toNat 0#32) (Ref.addr A.size)).setIfInBounds
      (BitVec.toNat 1#32) (Ref.addr A2.size) = #[.addr A.size, .addr A2.size] := rfl
  simp only [show inBounds 1#32 ((Array.replicate (BitVec.toNat 2#32) Ref.null).setIfInBounds (BitVec.toNat 0#32)
      (Ref.addr A.size)).size = true by simp only [Array.size_setIfInBounds]; decide, Bool.cond_true,
    Heap.withAssignable, Heap.tyOf?, hbox2, hsub2, e2]
  rw [← eA4]
  refine ARun.callRet hcall rfl ?_
  refine ARun.callRet (rv := none) hinit rfl ?_
  simp only [Heap.withObj, hYa]
  exact ARun.halt

end Specs.HttpSizeFmt
