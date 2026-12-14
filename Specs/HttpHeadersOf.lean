import Specs.HttpHeadEnd
import Specs.PipeIO
import GenHttp.Facts.java_net_http_HttpHeaders
import GenHttp.Facts.java_net_http_HttpHeaders_S__S_Indy_S_2
import GenHttp.Facts.jdk_internal_net_http_common_Utils_S__S_Indy_S_1
import GenHttp.Facts.jdk_internal_net_http_common_Utils
import GenHttp.Facts.java_util_ArrayList
import GenHttp.Facts.java_util_List
import GenHttp.Facts.java_util_ImmutableCollections
import GenHttp.Facts.java_util_ImmutableCollections_S_List12
import GenHttp.Facts.java_util_ImmutableCollections_S_AbstractImmutableList
import GenHttp.Facts.java_util_ImmutableCollections_S_AbstractImmutableCollection
import GenHttp.Facts.java_util_Arrays
import GenHttp.Facts.java_util_TreeMap
import GenHttp.Facts.java_util_TreeMap_S_Entry
import GenHttp.Facts.java_lang_String_S_CaseInsensitiveComparator
import GenHttp.Facts.java_lang_StringLatin1
import GenHttp.Facts.java_util_Collections
import GenHttp.Facts.java_util_Collections_S_UnmodifiableMap
import GenHttp.Facts.java_util_HashMap
import GenHttp.Facts.java_util_AbstractMap

/-! # `HttpHeaders.of` of a map with one field (issue #16, stage 3)

The parser's `maybeEndHeaders` makes its headers with `HttpHeaders.of(privateMap, ACCEPT_ALL)`.
For a map with one name and one value, `headersOf` walks the map (`HashMap.forEach`), trims the
name and the value, keeps the value (`ACCEPT_ALL`), files a copy of the list
(`List.copyOf`, a `List12`) under the name in a `TreeMap` ordered by
`CASE_INSENSITIVE_ORDER`, and wraps it (`Collections.unmodifiableMap`, `new HttpHeaders`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpHeadersOf

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderField Specs.HttpHeaderMap Specs.HttpHeadEnd
  Specs.PipeIO

/-! ### What the intermediate heaps hold -/

/-- What a heap keeps that the parser's code reads, and the objects it leaves as they were. -/
structure Upd (h h' : Heap) (xs : List Nat) : Prop where
  statics : h'.statics = h.statics
  done : h'.done = h.done
  strings : h'.strings = h.strings
  mirrors : h'.mirrors = h.mirrors
  grows : h.size ≤ h'.size
  objs : ∀ a, a < h.size → a ∉ xs → h'.get? a = h.get? a

theorem Upd.trans {h1 h2 h3 : Heap} {xs ys : List Nat} (a : Upd h1 h2 xs) (b : Upd h2 h3 ys) : Upd h1 h3 (xs ++ ys) :=
  ⟨b.statics.trans a.statics, b.done.trans a.done, b.strings.trans a.strings, b.mirrors.trans a.mirrors,
    Nat.le_trans a.grows b.grows, fun x hx hn => by
      rw [b.objs x (Nat.lt_of_lt_of_le hx a.grows) (fun m => hn (List.mem_append_right _ m)),
        a.objs x hx (fun m => hn (List.mem_append_left _ m))]⟩

theorem Upd.started {h h' : Heap} {xs : List Nat} (u : Upd h h' xs) (c : Nat) : h'.started c = h.started c := by
  simp only [Heap.started, Heap.staticsOf?, u.statics, u.done]

theorem Upd.staticsOf {h h' : Heap} {xs : List Nat} (u : Upd h h' xs) (c : Nat) : h'.staticsOf? c = h.staticsOf? c := by
  simp only [Heap.staticsOf?, u.statics]

theorem Upd.put (h : Heap) (a : Nat) (o : HeapObj) : Upd h (h.put a o) [a] :=
  ⟨rfl, rfl, rfl, rfl, by rw [size_put]; exact Nat.le_refl _, fun x _ hn => get?_put_ne (by simpa using hn)⟩

theorem Upd.alloc (h : Heap) (o : HeapObj) : Upd h (h.alloc o) [] :=
  ⟨rfl, rfl, rfl, rfl, by rw [size_alloc]; omega, fun x hx _ => get?_alloc_lt hx⟩

theorem Upd.restrict {h h' : Heap} {xs ys : List Nat} (u : Upd h h' xs) (hs : ∀ x, x ∈ xs → x < h.size → x ∈ ys) :
    Upd h h' ys :=
  ⟨u.statics, u.done, u.strings, u.mirrors, u.grows, fun x hx hn => u.objs x hx (fun m => hn (hs x m hx))⟩

theorem Upd.mono {h h' : Heap} {xs ys : List Nat} (u : Upd h h' xs) (hs : ∀ x, x ∈ xs → x ∈ ys) : Upd h h' ys :=
  ⟨u.statics, u.done, u.strings, u.mirrors, u.grows, fun x hx hn => u.objs x hx (fun m => hn (hs x m))⟩

theorem _root_.Specs.JDKString.StringReady.upd {h h' : Heap} {xs : List Nat} (hr : StringReady h) (u : Upd h h' xs) : StringReady h' := by
  obtain ⟨⟨vs, h1, h2⟩, hl, ⟨us, u1, u2⟩, ⟨ps, f, p1, p2⟩⟩ := hr
  exact ⟨⟨vs, by rw [u.staticsOf]; exact h1, h2⟩, by rw [u.started]; exact hl, ⟨us, by rw [u.staticsOf]; exact u1, u2⟩,
    ⟨ps, f, by rw [u.staticsOf]; exact p1, p2⟩⟩

theorem _root_.Specs.JDKString.StrFields.upd {h h' : Heap} {xs : List Nat} {a va : Nat} {coder : I32} {data : Array I32}
    (hf : StrFields h a va coder data) (u : Upd h h' xs) (ha : a ∉ xs) (hva : va ∉ xs) : StrFields h' a va coder data := by
  obtain ⟨fs, ho, h0, h1⟩ := hf.obj
  exact ⟨⟨fs, by rw [u.objs a (get?_lt ho) ha]; exact ho, h0, h1⟩, by rw [u.objs va (get?_lt hf.arr) hva]; exact hf.arr,
    hf.coder01, hf.small, hf.even⟩

/-- **`ACCEPT_ALL.test(name, value)`** (`Utils.ACCEPT_ALL`, `(x, y) -> true`) on two strings: true. -/
theorem acceptAll_runs (env : Env) {h : Heap} {f x y : Nat} {ffs xfs yfs : Array Value}
    (hf : h.get? f = some (.obj 12764 ffs)) (hx : h.get? x = some (.obj 1 xfs)) (hy : h.get? y = some (.obj 1 yfs))
    (hU : h.started 12763 = true) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3937 21480) [.ref (.addr f), .ref (.addr x), .ref (.addr y)] h)
      (.returned (some (.int 1#32)) h) := by
  have hl : Calls (GenHttp.Prog env) 12763 71061 [.ref (.addr x), .ref (.addr y)] h (.returned (some (.int (1#32 &&& 1#32))) h) := by
    rw [GenHttp.jdk_internal_net_http_common_Utils.«lambda_S_static_S_0».calls_iff env _ _ h hU]
    simp only [AReaches, GenHttp.jdk_internal_net_http_common_Utils.«lambda_S_static_S_0».step,
      GenHttp.jdk_internal_net_http_common_Utils.«lambda_S_static_S_0».step_b0]
    exact ARun.halt
  refine runs_interface_of_select hf rfl rfl (GenHttp.jdk_internal_net_http_common_Utils_S__S_Indy_S_1.«test».at_prog env) rfl
    ((GenHttp.jdk_internal_net_http_common_Utils_S__S_Indy_S_1.«test».correct _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_common_Utils_S__S_Indy_S_1.«test».step,
    GenHttp.jdk_internal_net_http_common_Utils_S__S_Indy_S_1.«test».step_b0, Heap.withAssignable, Heap.tyOf?, hx, hy,
    show (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true from rfl, Bool.cond_true]
  exact ARun.callRet hl rfl ARun.halt

/-- **`list.add(e)`** (virtual) on an empty `ArrayList` on the shared empty array. -/
theorem addV_empty (env : Env) {h : Heap} {b e e0 c : Nat} {mc : I32} {efs : Array Value} (hL : ListReady h e0)
    (hM : h.started 2251 = true) (hb : h.get? b = some (.obj 3417 (emptyList mc e0)))
    (he : h.get? e = some (.obj c efs))
    (hsub : (GenHttp.Prog env).subTy (.cls c) (.cls 0) = true := by rfl) (hc : c ≠ 3417 := by decide) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 17106) [.ref (.addr b), .ref (.addr e)] h)
      (.returned (some (.int (1#32 &&& 1#32)))
        (addedHeap (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))) b e e0 (mc + 1#32))) := by
  obtain ⟨ws, hsw, hw3, he0⟩ := hL
  have hne0 : e0 ≠ b := by intro x; rw [x, hb] at he0; cases he0
  have hneE : e ≠ b := by intro x; rw [x, hb] at he; simp at he; exact absurd he.1.symm hc
  have hL0 : ListReady (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))) e0 :=
    ⟨ws, hsw, hw3, by rw [get?_put_ne hne0]; exact he0⟩
  have hb0 : (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))).get? b = some (.obj 3417 (emptyList (mc + 1#32) e0)) :=
    get?_put_self (get?_lt hb)
  have he' : (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))).get? e = some (.obj c efs) := by
    rw [get?_put_ne hneE]; exact he
  refine runs_virtual_of_select hb rfl (GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».at_prog env) rfl
    ((GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step,
    GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step_b0, Heap.withField, Heap.withObj, hb, emptyList_0,
    RetTy.proj]
  rw [show (emptyList mc e0).setIfInBounds 0 (.int (mc + 1#32)) = emptyList (mc + 1#32) e0 from rfl]
  simp only [hb0, emptyList_1, emptyList_2, RetTy.proj]
  exact ARun.callRet (add3_empty env hL0 hM hb0 he' hsub hc) rfl ARun.halt

/-! ### The inner lambda: `headerValue -> { ... tempList.add(headerValue) }` -/

/-- **`HttpHeaders$$Indy$2.make(filter, name, tempList)`**: the lambda's object, a new
    `HttpHeaders$$Indy$2` holding the three. -/
theorem indy2Make_runs (env : Env) {h : Heap} (hI : h.started 11886 = true) (f n t : Ref) :
    ∃ h', Calls (GenHttp.Prog env) 11886 66836 [.ref f, .ref n, .ref t] h (.returned (some (.ref (.addr h.size))) h') ∧
      Upd h h' [] ∧ h'.size = h.size + 1 ∧ h'.get? h.size = some (.obj 11886 #[.ref f, .ref n, .ref t]) := by
  have hfl : (GenHttp.Prog env).fieldsOf 11886 = #[.ref .null, .ref .null, .ref .null] := by kernel_rfl
  obtain ⟨H0, eH0⟩ : ∃ x, x = h.alloc (.obj 11886 #[.ref .null, .ref .null, .ref .null]) := ⟨_, rfl⟩
  have s0 : h.size < H0.size := by rw [eH0, size_alloc]; omega
  have g0 : H0.get? h.size = some (.obj 11886 #[.ref .null, .ref .null, .ref .null]) := by rw [eH0]; exact get?_alloc_self _ _
  refine ⟨((H0.put h.size (.obj 11886 (#[.ref .null, .ref .null, .ref .null].setIfInBounds 0 (.ref f)))).put h.size
      (.obj 11886 ((#[.ref .null, .ref .null, .ref .null].setIfInBounds 0 (.ref f)).setIfInBounds 1 (.ref n)))).put h.size
      (.obj 11886 (((#[.ref .null, .ref .null, .ref .null].setIfInBounds 0 (.ref f)).setIfInBounds 1 (.ref n)).setIfInBounds 2
        (.ref t))), ?_, ?_, ?_, ?_⟩
  · rw [GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_2.«make».calls_iff env _ _ _ h]
    simp only [AReaches, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_2.«make».step, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_2.«make».step_b0, hfl]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hI) ?_
    rw [← eH0]
    have hinit : Runs (GenHttp.Prog env) (.invoke (.special 66834) [.ref (.addr h.size), .ref f, .ref n, .ref t] H0)
        (.returned none (((H0.put h.size (.obj 11886 (#[.ref .null, .ref .null, .ref .null].setIfInBounds 0 (.ref f)))).put h.size
          (.obj 11886 ((#[.ref .null, .ref .null, .ref .null].setIfInBounds 0 (.ref f)).setIfInBounds 1 (.ref n)))).put h.size
          (.obj 11886 (((#[.ref .null, .ref .null, .ref .null].setIfInBounds 0 (.ref f)).setIfInBounds 1 (.ref n)).setIfInBounds 2
            (.ref t))))) := by
      refine runs_special (GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_2.«new».at_prog env) rfl ((GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_2.«new».correct _ _ _ _ _ H0 _).2 ?_)
      simp only [AReaches, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_2.«new».step, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_2.«new».step_b0]
      refine ARun.callRet (objectInit_runs env H0 h.size) rfl ?_
      simp only [Heap.withObj, g0, get?_put_self, size_put, s0]
      exact ARun.halt
    rw [eH0] at hinit ⊢
    exact ARun.callRet hinit rfl ARun.halt
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eH0]; rfl
    · rw [eH0]; rfl
    · rw [eH0]; rfl
    · rw [eH0]; rfl
    · simp only [size_put, eH0, size_alloc]; omega
    · intro a ha _; rw [get?_put_ne (by omega), get?_put_ne (by omega), get?_put_ne (by omega), eH0, get?_alloc_lt ha]
  · simp only [size_put, eH0, size_alloc]
  · rw [get?_put_self (by simp only [size_put]; exact s0)]; rfl

/-- **`lambda$headersOf$1(filter, name, tempList, value)`** with `ACCEPT_ALL`, on a value that
    `trim` leaves as it is, and an empty `tempList`: the value goes into `tempList`. -/
theorem lambda1_runs (env : Env) {h : Heap} {f n t v va e0 : Nat} {ffs nfs : Array Value} {mc : I32} {data : Array I32}
    (hH : h.started 11884 = true) (hU : h.started 12763 = true) (hM : h.started 2251 = true)
    (hr : StringReady h) (hf : h.get? f = some (.obj 12764 ffs)) (hn : h.get? n = some (.obj 1 nfs))
    (hv : StrFields h v va 0#32 data) (hne : 0 < data.size) (hfirst : 32 < ubyte data 0)
    (hlast : 32 < ubyte data (data.size - 1)) (hL : ListReady h e0) (ht : h.get? t = some (.obj 3417 (emptyList mc e0))) :
    Calls (GenHttp.Prog env) 11884 66852 [.ref (.addr f), .ref (.addr n), .ref (.addr t), .ref (.addr v)] h
      (.returned none (addedHeap (h.put t (.obj 3417 (emptyList (mc + 1#32) e0))) t v e0 (mc + 1#32))) := by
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
  refine ARun.callRet (addV_empty env hL hM ht hvo) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_1».step, GenHttp.java_net_http_HttpHeaders.«lambda_S_headersOf_S_1».step_b14]
  exact ARun.halt

/-- **`action.accept(v)`** on the inner lambda's object: `lambda$headersOf$1(filter, name, tempList, v)`. -/
theorem indy2Accept_runs (env : Env) {h : Heap} {act v : Nat} {f n t : Ref} {vfs : Array Value} {o : Outcome}
    (ha : h.get? act = some (.obj 11886 #[.ref f, .ref n, .ref t])) (hv : h.get? v = some (.obj 1 vfs))
    (hl : Calls (GenHttp.Prog env) 11884 66852 [.ref f, .ref n, .ref t, .ref (.addr v)] h o) (ho : ∃ h', o = .returned none h') :
    Runs (GenHttp.Prog env) (.invoke (.interface 3942 21492) [.ref (.addr act), .ref (.addr v)] h) o := by
  obtain ⟨h', rfl⟩ := ho
  refine runs_interface_of_select ha rfl rfl (GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_2.«accept».at_prog env) rfl ((GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_2.«accept».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_2.«accept».step, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_2.«accept».step_b0, Heap.withField, Heap.withObj, ha, RetTy.proj,
    Heap.withAssignable, Heap.tyOf?, hv, show (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true from rfl, Bool.cond_true]
  have : (#[Value.ref f, .ref n, .ref t] : Array Value)[0]? = some (.ref f) := rfl
  have : (#[Value.ref f, .ref n, .ref t] : Array Value)[1]? = some (.ref n) := rfl
  have : (#[Value.ref f, .ref n, .ref t] : Array Value)[2]? = some (.ref t) := rfl
  simp only [*]
  exact ARun.callRet hl rfl ARun.halt

/-- **`ArrayList.elementAt(es, 0)`**. -/
theorem elementAt0_runs (env : Env) {h : Heap} {a : Nat} {arr : Array Ref} (hA : h.started 3417 = true)
    (ha : h.get? a = some (.rarr (.cls 0) arr)) (hn : 0 < arr.size) (hsz : arr.size < 2 ^ 31) :
    Calls (GenHttp.Prog env) 3417 17116 [.ref (.addr a), .int 0#32] h (.returned (some (.ref (arr.getD 0 .null))) h) := by
  rw [GenHttp.java_util_ArrayList.«elementAt».calls_iff env _ _ h hA]
  simp only [AReaches, GenHttp.java_util_ArrayList.«elementAt».step, GenHttp.java_util_ArrayList.«elementAt».step_b0, Heap.withRArr, ha,
    show inBounds 0#32 arr.size = true from inBounds_ofNat 0 arr.size hn hsz, Bool.cond_true]
  exact ARun.halt

/-- **`list.forEach(action)`** (through `List`) on an `ArrayList` with one element `v`, for an
    action whose run on `v` leaves the list as it is. -/
theorem forEach_one (env : Env) {h h1 : Heap} {L a v act : Nat} {mc : I32} {arr : Array Ref}
    (hA : h.started 3417 = true) (hL : h.get? L = some (.obj 3417 (listOf mc a 1)))
    (ha : h.get? a = some (.rarr (.cls 0) arr)) (h0 : arr[0]? = some (.addr v)) (hsz : arr.size < 2 ^ 31)
    (hrun : Runs (GenHttp.Prog env) (.invoke (.interface 3942 21492) [.ref (.addr act), .ref (.addr v)] h) (.returned none h1))
    (hL1 : h1.get? L = h.get? L) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3622 9131) [.ref (.addr L), .ref (.addr act)] h) (.returned none h1) := by
  have hn : 0 < arr.size := by
    rcases Nat.lt_or_ge 0 arr.size with x | x
    · exact x
    · rw [Array.getElem?_eq_none x] at h0; cases h0
  have hg : arr.getD 0 .null = .addr v := by simp [Array.getD, hn]; simpa [hn] using h0
  refine runs_interface_of_select hL rfl rfl (GenHttp.java_util_ArrayList.«forEach».at_prog env) rfl ((GenHttp.java_util_ArrayList.«forEach».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b0]
  refine ARun.callRet (requireNonNull_runs env h act) rfl ?_
  simp only [Heap.withField, Heap.withObj, hL, listOf_0, listOf_1, listOf_2, RetTy.proj]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b14, Heap.withField, Heap.withObj, hL, listOf_0, RetTy.proj, decide_true,
    Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b18, show BitVec.sle (BitVec.ofNat 32 1 : I32) 0#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b21]
  refine ARun.callRet (elementAt0_runs env hA ha hn hsz) rfl ?_
  rw [hg]
  refine ARun.callRet hrun rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b14, Heap.withField, Heap.withObj, hL1, hL, listOf_0, RetTy.proj, decide_true,
    Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b18, show BitVec.sle (BitVec.ofNat 32 1 : I32) (0#32 + 1#32) = true by decide,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b28, Heap.withField, Heap.withObj, hL1, hL, listOf_0, RetTy.proj, decide_true,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«forEach».step, GenHttp.java_util_ArrayList.«forEach».step_b36]
  exact ARun.halt

/-- **`isEmpty()`** of an `ArrayList` of size 1: false. -/
theorem listIsEmpty_one (env : Env) {h : Heap} {L a : Nat} {mc : I32} (hL : h.get? L = some (.obj 3417 (listOf mc a 1))) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 17133) [.ref (.addr L)] h) (.returned (some (.int (0#32 &&& 1#32))) h) := by
  refine runs_virtual_of_select hL rfl (GenHttp.java_util_ArrayList.«isEmpty».at_prog env) rfl ((GenHttp.java_util_ArrayList.«isEmpty».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b0, Heap.withField, Heap.withObj, hL, listOf_2, RetTy.proj,
    show decide ((BitVec.ofNat 32 1 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b5]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b6]
  exact ARun.halt

/-! ### `List.copyOf(tempList)`: `toArray()`, `Arrays.copyOf`, `List.of` -/

theorem nativeCall_getClass (env : Env) (R : Meta) (P : ClassTable) (h : Heap) (a : Nat) :
    nativeCall env R P "java/lang/Object.getClass:()Ljava/lang/Class;" [.ref (.addr a)] h =
    NativeResult.keepDone (match h.tyOf? a with
     | some t => .ret (some (.ref (.addr (h.mirror P t).1))) (h.mirror P t).2
     | none => .fail (badObj (h.get? a))) h := by kernel_rfl

/-- **`a.getClass()`** on an `Object[]`, when its class object `mo` exists. -/
theorem getClass_arr (env : Env) {h : Heap} {a mo : Nat} {arr : Array Ref} (ha : h.get? a = some (.rarr (.cls 0) arr))
    (hm : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 9333) [.ref (.addr a)] h) (.returned (some (.ref (.addr mo))) h) := by
  refine ⟨1, ?_⟩
  simp only [run, invokeStep, resolve, Heap.dispatchClass, ha, selectFor]
  rw [show (GenHttp.Prog env).select Cls.object 9333 = some 9333 by kernel_rfl]
  simp only [thenOk]
  rw [show (GenHttp.Prog env).methods 9333 = some GenHttp.java_lang_Object.«getClass».method by kernel_rfl]
  simp only [GenHttp.java_lang_Object.«getClass».method, Bool.cond_true]
  rw [show (GenHttp.Prog env).native = nativeCall env GenHttp.refl from rfl, nativeCall_getClass]
  simp only [Heap.tyOf?, ha, Heap.mirror, hm, NativeResult.keepDone]

/-- **`Math.min(a, b)`** for `b ≤ a` (signed): `b`. -/
theorem min_le_runs (env : Env) {h : Heap} (hM : h.started 2251 = true) {a b : I32} (hba : BitVec.slt b a = true) :
    Calls (GenHttp.Prog env) 2251 9209 [.int a, .int b] h (.returned (some (.int b)) h) := by
  rw [GenHttp.java_lang_Math.«min_II_I».calls_iff env _ _ h hM]
  simp only [AReaches, GenHttp.java_lang_Math.«min_II_I».step, GenHttp.java_lang_Math.«min_II_I».step_b0, hba, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Math.«min_II_I».step, GenHttp.java_lang_Math.«min_II_I».step_b5]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Math.«min_II_I».step, GenHttp.java_lang_Math.«min_II_I».step_b6]
  exact ARun.halt

/-- **`System.arraycopy(src, 0, dst, 0, 1)`** between two `Object[]`. -/
theorem arraycopy1_runs (env : Env) {h : Heap} (hsys : h.started 2322 = true) {s d : Nat} {a1 a2 : Array Ref}
    (hs : h.get? s = some (.rarr (.cls 0) a1)) (hd : h.get? d = some (.rarr (.cls 0) a2)) (h1 : 1 ≤ a1.size) (h2 : 1 ≤ a2.size)
    (hsmall : a1.size < 2 ^ 31) (hsmall2 : a2.size < 2 ^ 31) :
    Runs (GenHttp.Prog env) (.invoke (.static 2322 9952) [.ref (.addr s), .int 0#32, .ref (.addr d), .int 0#32, .int 1#32] h)
      (.returned none (h.put d (.rarr (.cls 0) (copyWithin a1 0 a2 0 1)))) := by
  obtain ⟨k, hk⟩ := init_of (Q := GenHttp.Prog env) ⟨_, rfl⟩ hsys
  refine ⟨k + 1 + 1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve]
  rw [run_mono_le _ hk (by omega)]
  simp only [thenOk]
  rw [show (GenHttp.Prog env).methods 9952 = some GenHttp.java_lang_System.«arraycopy».method by kernel_rfl]
  simp only [GenHttp.java_lang_System.«arraycopy».method, Bool.cond_true]
  rw [show (GenHttp.Prog env).native = nativeCall env GenHttp.refl from rfl, nativeCall_arraycopy]
  have hr : copyInRange 0#32 0#32 1#32 a1.size a2.size = true := by
    simp only [copyInRange]
    simp [show (1#32 : I32).toNat = 1 from rfl, show (0#32 : I32).toNat = 0 from rfl]; omega
  have hsub : (GenHttp.Prog env).classes.subTy (.cls 0) (.cls 0) = true := by kernel_rfl
  simp [hs, hd, hr, hsub, NativeResult.keepDone]
  rfl

@[simp] theorem started_alloc'' (h : Heap) (o : HeapObj) (c : Nat) : (h.alloc o).started c = h.started c := rfl
@[simp] theorem started_put'' (h : Heap) (a : Nat) (o : HeapObj) (c : Nat) : (h.put a o).started c = h.started c := rfl

theorem copy_one {arr : Array Ref} {v : Nat} (h0 : arr[0]? = some (.addr v)) :
    copyWithin arr 0 (Array.replicate 1 Ref.null) 0 1 = #[.addr v] := by
  simp [copyWithin, h0]

/-- The new `Object[1]` that `Arrays.copyOf(original, 1)` makes, holding `original[0]`. -/
def copied (h : Heap) (v : Nat) : Heap :=
  (h.alloc (.rarr (.cls 0) (Array.replicate 1 Ref.null))).put h.size (.rarr (.cls 0) #[.addr v])

/-- **`Arrays.copyOf(original, 1, Object[].class)`**. -/
theorem copyOf3_runs (env : Env) {h : Heap} {o mo v : Nat} {arr : Array Ref} (hAr : h.started 3424 = true)
    (hM : h.started 2251 = true) (hS : h.started 2322 = true)
    (ho : h.get? o = some (.rarr (.cls 0) arr)) (h0 : arr[0]? = some (.addr v)) (h2 : 2 ≤ arr.size) (hsz : arr.size < 2 ^ 31)
    (hm : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    Calls (GenHttp.Prog env) 3424 17201 [.ref (.addr o), .int 1#32, .ref (.addr mo)] h
      (.returned (some (.ref (.addr h.size))) (copied h v)) := by
  rw [GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».calls_iff env _ _ _ h hAr]
  simp only [AReaches, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step_b0, Heap.mirror, hm, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step_b3, show BitVec.slt (1#32 : I32) 0#32 = false by decide, Bool.cond_false,
    show (1#32 : I32).toNat = 1 from rfl]
  refine ARun.jump ?_
  have hol : o < h.size := get?_lt ho
  have hoA : (h.alloc (.rarr (.cls 0) (Array.replicate 1 Ref.null))).get? o = some (.rarr (.cls 0) arr) := by
    rw [get?_alloc_lt hol]; exact ho
  simp only [GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectILjava_lang_Class_ALjava_lang_Object».step_b11, Heap.withArrLen, hoA]
  have hlt : BitVec.slt (1#32 : I32) (BitVec.ofNat 32 arr.size) = true := by
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq]
    rw [toInt_ofNat_small (n := arr.size) hsz]; simp; omega
  refine ARun.callRet (min_le_runs env (by rw [started_alloc'']; exact hM) hlt) rfl ?_
  have hcp := arraycopy1_runs env (h := h.alloc (.rarr (.cls 0) (Array.replicate 1 Ref.null))) (by rw [started_alloc'']; exact hS)
    hoA (get?_alloc_self _ _) (by omega) (by simp) hsz (by simp)
  rw [copy_one h0] at hcp
  exact ARun.callRet hcp rfl ARun.halt

/-- **`Arrays.copyOf(original, 1)`**, when `Object[]`'s class object exists. -/
theorem copyOf2_runs (env : Env) {h : Heap} {o mo v : Nat} {arr : Array Ref} (hAr : h.started 3424 = true)
    (hM : h.started 2251 = true) (hS : h.started 2322 = true)
    (ho : h.get? o = some (.rarr (.cls 0) arr)) (h0 : arr[0]? = some (.addr v)) (h2 : 2 ≤ arr.size) (hsz : arr.size < 2 ^ 31)
    (hm : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    Calls (GenHttp.Prog env) 3424 17200 [.ref (.addr o), .int 1#32] h
      (.returned (some (.ref (.addr h.size))) (copied h v)) := by
  rw [GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectI_ALjava_lang_Object».calls_iff env _ _ h hAr]
  simp only [AReaches, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectI_ALjava_lang_Object».step, GenHttp.java_util_Arrays.«copyOf_ALjava_lang_ObjectI_ALjava_lang_Object».step_b0]
  refine ARun.callRet (getClass_arr env ho hm) rfl ?_
  exact ARun.callRet (copyOf3_runs env hAr hM hS ho h0 h2 hsz hm) rfl ARun.halt

/-- **`list.toArray()`** (through `Collection`) on an `ArrayList` with one element. -/
theorem toArray_one (env : Env) {h : Heap} {L a mo v : Nat} {mc : I32} {arr : Array Ref} (hAr : h.started 3424 = true)
    (hM : h.started 2251 = true) (hS : h.started 2322 = true) (hL : h.get? L = some (.obj 3417 (listOf mc a 1)))
    (ha : h.get? a = some (.rarr (.cls 0) arr)) (h0 : arr[0]? = some (.addr v)) (h2 : 2 ≤ arr.size) (hsz : arr.size < 2 ^ 31)
    (hm : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3439 17405) [.ref (.addr L)] h)
      (.returned (some (.ref (.addr h.size))) (copied h v)) := by
  refine runs_interface_of_select hL rfl rfl (GenHttp.java_util_ArrayList.«toArray__ALjava_lang_Object».at_prog env) rfl ((GenHttp.java_util_ArrayList.«toArray__ALjava_lang_Object».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«toArray__ALjava_lang_Object».step, GenHttp.java_util_ArrayList.«toArray__ALjava_lang_Object».step_b0, Heap.withField, Heap.withObj, hL, listOf_1, listOf_2, RetTy.proj]
  exact ARun.callRet (copyOf2_runs env hAr hM hS ha h0 h2 hsz hm) rfl ARun.halt

/-- **`isEmpty()`** (through `Collection`) of an `ArrayList` of size 1: false. -/
theorem listIsEmptyI_one (env : Env) {h : Heap} {L a : Nat} {mc : I32} (hL : h.get? L = some (.obj 3417 (listOf mc a 1))) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3439 17398) [.ref (.addr L)] h) (.returned (some (.int (0#32 &&& 1#32))) h) := by
  refine runs_interface_of_select hL rfl rfl (GenHttp.java_util_ArrayList.«isEmpty».at_prog env) rfl ((GenHttp.java_util_ArrayList.«isEmpty».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b0, Heap.withField, Heap.withObj, hL, listOf_2, RetTy.proj,
    show decide ((BitVec.ofNat 32 1 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b5]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«isEmpty».step, GenHttp.java_util_ArrayList.«isEmpty».step_b6]
  exact ARun.halt

/-- `AbstractCollection()`: `Object()`, nothing. -/
theorem absCollInit' (env : Env) (h : Heap) (b : Nat) :
    Runs (GenHttp.Prog env) (.invoke (.special 16809) [.ref (.addr b)] h) (.returned none h) := by
  refine runs_special (GenHttp.java_util_AbstractCollection.«new».at_prog env) rfl
    ((GenHttp.java_util_AbstractCollection.«new».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_AbstractCollection.«new».step, GenHttp.java_util_AbstractCollection.«new».step_b0]
  exact ARun.callRet (objectInit_runs env h b) rfl ARun.halt

/-- `AbstractImmutableList()`: nothing. -/
theorem ailInit_runs (env : Env) (h : Heap) (b : Nat) :
    Runs (GenHttp.Prog env) (.invoke (.special 18619) [.ref (.addr b)] h) (.returned none h) := by
  have hc : Runs (GenHttp.Prog env) (.invoke (.special 18612) [.ref (.addr b)] h) (.returned none h) := by
    refine runs_special (GenHttp.java_util_ImmutableCollections_S_AbstractImmutableCollection.«new».at_prog env) rfl ((GenHttp.java_util_ImmutableCollections_S_AbstractImmutableCollection.«new».correct _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_ImmutableCollections_S_AbstractImmutableCollection.«new».step, GenHttp.java_util_ImmutableCollections_S_AbstractImmutableCollection.«new».step_b0]
    exact ARun.callRet (absCollInit' env h b) rfl ARun.halt
  refine runs_special (GenHttp.java_util_ImmutableCollections_S_AbstractImmutableList.«new».at_prog env) rfl ((GenHttp.java_util_ImmutableCollections_S_AbstractImmutableList.«new».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ImmutableCollections_S_AbstractImmutableList.«new».step, GenHttp.java_util_ImmutableCollections_S_AbstractImmutableList.«new».step_b0]
  exact ARun.callRet hc rfl ARun.halt

/-- `ImmutableCollections`' `EMPTY` (static 3), the second element of a `List12` of one. -/
def EmptyIs (h : Heap) (x : Ref) : Prop := ∃ ws, h.staticsOf? 3582 = some ws ∧ ws[3]? = some (.ref x)

/-- **`new List12(e0)`**'s constructor: the list holds `e0` and `EMPTY`. -/
theorem list12Init_runs (env : Env) {h : Heap} {b e : Nat} {fs : Array Value} {x : Ref} (hI : h.started 3582 = true)
    (hE : EmptyIs h x) (hb : h.get? b = some (.obj 3588 fs)) :
    Runs (GenHttp.Prog env) (.invoke (.special 18651) [.ref (.addr b), .ref (.addr e)] h)
      (.returned none ((h.put b (.obj 3588 (fs.setIfInBounds 0 (.ref (.addr e))))).put b
        (.obj 3588 ((fs.setIfInBounds 0 (.ref (.addr e))).setIfInBounds 1 (.ref x))))) := by
  obtain ⟨ws, hws, hw3⟩ := hE
  have hbl := get?_lt hb
  refine runs_special (GenHttp.java_util_ImmutableCollections_S_List12.«new_Ljava_lang_Object_V».at_prog env) rfl ((GenHttp.java_util_ImmutableCollections_S_List12.«new_Ljava_lang_Object_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ImmutableCollections_S_List12.«new_Ljava_lang_Object_V».step, GenHttp.java_util_ImmutableCollections_S_List12.«new_Ljava_lang_Object_V».step_b0]
  refine ARun.callRet (ailInit_runs env h b) rfl ?_
  refine ARun.callRet (requireNonNull_runs env h e) rfl ?_
  simp only [Heap.withObj, hb]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [started_put'']; exact hI)) ?_
  have hws' : (h.put b (.obj 3588 (fs.setIfInBounds 0 (.ref (.addr e))))).staticsOf? 3582 = some ws := hws
  simp only [Heap.withStatic, Heap.withStatics, hws', hw3, RetTy.proj, Heap.withObj, get?_put_self hbl]
  exact ARun.halt

/-- The heap after `List.of(elements)` on the `Object[1]` at `c` (made by `copied`): a `List12` at
    the end, holding the element and `EMPTY`. -/
def listed (h : Heap) (v : Nat) (x : Ref) : Heap :=
  ((h.alloc (.obj 3588 #[.ref .null, .ref .null])).put h.size (.obj 3588 (#[.ref .null, .ref .null].setIfInBounds 0 (.ref (.addr v))))).put
    h.size (.obj 3588 ((#[.ref .null, .ref .null].setIfInBounds 0 (.ref (.addr v))).setIfInBounds 1 (.ref x)))

/-- **`List.of(elements)`** for an `Object[]` of one element: a `List12` of it. -/
theorem listOf1_runs (env : Env) {h : Heap} {c v : Nat} {x : Ref} (hI : h.started 3582 = true) (hT : h.started 3588 = true)
    (hE : EmptyIs h x) (hc : h.get? c = some (.rarr (.cls 0) #[.addr v])) :
    Calls (GenHttp.Prog env) 3622 18994 [.ref (.addr c)] h (.returned (some (.ref (.addr h.size))) (listed h v x)) := by
  have hfl : (GenHttp.Prog env).fieldsOf 3588 = #[.ref .null, .ref .null] := by kernel_rfl
  have hcl := get?_lt hc
  rw [GenHttp.java_util_List.«of_ALjava_lang_Object_Ljava_util_List».calls_iff env _ h]
  simp only [AReaches, GenHttp.java_util_List.«of_ALjava_lang_Object_Ljava_util_List».step, GenHttp.java_util_List.«of_ALjava_lang_Object_Ljava_util_List».step_b0, Heap.withArrLen, hc, List.size_toArray, List.length_cons,
    List.length_nil, show decide ((BitVec.ofNat 32 (0 + 1) : I32) = 0#32) = false by decide, Bool.cond_false,
    show decide ((BitVec.ofNat 32 (0 + 1) : I32) = 1#32) = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_List.«of_ALjava_lang_Object_Ljava_util_List».step, GenHttp.java_util_List.«of_ALjava_lang_Object_Ljava_util_List».step_b7, hfl]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hT) ?_
  simp only [Heap.withRArr, get?_alloc_lt hcl, hc, show inBounds 0#32 (#[Ref.addr v] : Array Ref).size = true from rfl,
    Bool.cond_true, show (0#32 : I32).toNat = 0 from rfl]
  have hE' : EmptyIs (h.alloc (.obj 3588 #[.ref .null, .ref .null])) x := hE
  have := list12Init_runs env (h := h.alloc (.obj 3588 #[.ref .null, .ref .null])) (b := h.size) (e := v)
    (by rw [started_alloc'']; exact hI) hE' (get?_alloc_self _ _)
  exact ARun.callRet this rfl ARun.halt

theorem copied_facts (h : Heap) (v : Nat) :
    (copied h v).get? h.size = some (.rarr (.cls 0) #[.addr v]) ∧ (copied h v).size = h.size + 1 ∧
    (∀ a, a < h.size → (copied h v).get? a = h.get? a) ∧ (copied h v).statics = h.statics ∧
    (copied h v).done = h.done ∧ (copied h v).strings = h.strings ∧ (copied h v).mirrors = h.mirrors := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp only [copied]; rw [get?_put_self (by rw [size_alloc]; omega)]
  · simp only [copied, size_put, size_alloc]
  · intro a ha; simp only [copied]; rw [get?_put_ne (by omega), get?_alloc_lt ha]

/-- **`ImmutableCollections.listCopy(list)`** of an `ArrayList` with one element: a new `List12`. -/
theorem listCopy_one (env : Env) {h : Heap} {L a mo v : Nat} {mc : I32} {arr : Array Ref} {x : Ref}
    (hIC : h.started 3582 = true) (h12 : h.started 3588 = true) (hAr : h.started 3424 = true)
    (hM : h.started 2251 = true) (hS : h.started 2322 = true) (hE : EmptyIs h x)
    (hL : h.get? L = some (.obj 3417 (listOf mc a 1)))
    (ha : h.get? a = some (.rarr (.cls 0) arr)) (h0 : arr[0]? = some (.addr v)) (h2 : 2 ≤ arr.size) (hsz : arr.size < 2 ^ 31)
    (hm : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    Calls (GenHttp.Prog env) 3582 18746 [.ref (.addr L)] h
      (.returned (some (.ref (.addr (h.size + 1)))) (listed (copied h v) v x)) := by
  obtain ⟨c0, c1, -, c3, c4, -, -⟩ := copied_facts h v
  rw [GenHttp.java_util_ImmutableCollections.«listCopy».calls_iff env _ h hIC]
  simp only [AReaches, GenHttp.java_util_ImmutableCollections.«listCopy».step, GenHttp.java_util_ImmutableCollections.«listCopy».step_b0, Heap.withAssignable, Heap.tyOf?, hL,
    show (GenHttp.Prog env).subTy (.cls 3417) (.cls 3588) = false by kernel_rfl, Bool.cond_false, decide_true,
    Bool.not_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ImmutableCollections.«listCopy».step, GenHttp.java_util_ImmutableCollections.«listCopy».step_b3, Heap.withAssignable, Heap.tyOf?, hL,
    show (GenHttp.Prog env).subTy (.cls 3417) (.cls 3590) = false by kernel_rfl, Bool.cond_false, decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ImmutableCollections.«listCopy».step, GenHttp.java_util_ImmutableCollections.«listCopy».step_b15]
  refine ARun.callRet (listIsEmptyI_one env hL) rfl ?_
  simp only [show decide ((0#32 &&& 1#32 : I32) = 0#32) = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ImmutableCollections.«listCopy».step, GenHttp.java_util_ImmutableCollections.«listCopy».step_b20]
  refine ARun.callRet (toArray_one env hAr hM hS hL ha h0 h2 hsz hm) rfl ?_
  have := listOf1_runs env (h := copied h v) (c := h.size) (v := v) (x := x)
    (by simp only [Heap.started, Heap.staticsOf?, c3, c4] at hIC ⊢; exact hIC)
    (by simp only [Heap.started, Heap.staticsOf?, c3, c4] at h12 ⊢; exact h12)
    (by obtain ⟨ws, h1, h2⟩ := hE; exact ⟨ws, by simp only [Heap.staticsOf?, c3] at h1 ⊢; exact h1, h2⟩) c0
  rw [c1] at this
  exact ARun.callRet this rfl ARun.halt

/-- **`List.copyOf(list)`** of an `ArrayList` with one element. -/
theorem copyOf_one (env : Env) {h : Heap} {L a mo v : Nat} {mc : I32} {arr : Array Ref} {x : Ref}
    (hIC : h.started 3582 = true) (h12 : h.started 3588 = true) (hAr : h.started 3424 = true)
    (hM : h.started 2251 = true) (hS : h.started 2322 = true) (hE : EmptyIs h x)
    (hL : h.get? L = some (.obj 3417 (listOf mc a 1)))
    (ha : h.get? a = some (.rarr (.cls 0) arr)) (h0 : arr[0]? = some (.addr v)) (h2 : 2 ≤ arr.size) (hsz : arr.size < 2 ^ 31)
    (hm : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    Calls (GenHttp.Prog env) 3622 18975 [.ref (.addr L)] h
      (.returned (some (.ref (.addr (h.size + 1)))) (listed (copied h v) v x)) := by
  rw [GenHttp.java_util_List.«copyOf».calls_iff env _ h]
  simp only [AReaches, GenHttp.java_util_List.«copyOf».step, GenHttp.java_util_List.«copyOf».step_b0]
  exact ARun.callRet (listCopy_one env hIC h12 hAr hM hS hE hL ha h0 h2 hsz hm) rfl ARun.halt

/-! ### `TreeMap.put` on an empty map ordered by `CASE_INSENSITIVE_ORDER` -/

/-- **`Math.min(a, a)`**: `a`. -/
theorem min_self_runs (env : Env) {h : Heap} (hM : h.started 2251 = true) (a : I32) :
    Calls (GenHttp.Prog env) 2251 9209 [.int a, .int a] h (.returned (some (.int a)) h) := by
  rw [GenHttp.java_lang_Math.«min_II_I».calls_iff env _ _ h hM]
  simp only [AReaches, GenHttp.java_lang_Math.«min_II_I».step, GenHttp.java_lang_Math.«min_II_I».step_b0, show BitVec.slt a a = false by simp [BitVec.slt_eq_decide], Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Math.«min_II_I».step, GenHttp.java_lang_Math.«min_II_I».step_b3]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Math.«min_II_I».step, GenHttp.java_lang_Math.«min_II_I».step_b6]
  exact ARun.halt

theorem ci_loop (env : Env) {h : Heap} {a : Nat} {d : Array I32} (ha : h.get? a = some (.iarr .byte d))
    (hsz : d.size < 2 ^ 31) :
    ∀ m k (l6 l7 : Value), k + m = d.size →
      AReaches (GenHttp.Prog env) (GenHttp.java_lang_StringLatin1.«compareToCI».step (GenHttp.Prog env))
        (.b12 (.addr a) (.addr a) (BitVec.ofNat 32 d.size) (BitVec.ofNat 32 d.size) (BitVec.ofNat 32 d.size)
          (BitVec.ofNat 32 k) l6 l7) h
        (.returned (some (.int (BitVec.ofNat 32 d.size - BitVec.ofNat 32 d.size))) h) := by
  intro m
  induction m with
  | zero =>
    intro k l6 l7 hk
    simp only [Nat.add_zero] at hk; subst hk
    simp only [AReaches, GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b12, Specs.JDKBuffer.sle_ofNat' _ _ hsz hsz, Nat.le_refl, decide_true,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b54]
    exact ARun.halt
  | succ m ih =>
    intro k l6 l7 hk
    simp only [AReaches, GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b12, Specs.JDKBuffer.sle_ofNat' d.size k hsz (by omega),
      show decide (d.size ≤ k) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b15, Heap.withIArr, ha, isByteKind, Bool.cond_true,
      inBounds_ofNat k d.size (by omega) hsz, decide_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b52]
    rw [Specs.JDKBuffer.ofNat_add]
    refine ARun.jump ?_
    exact ih (k + 1) l6 l7 (by omega)

/-- **`StringLatin1.compareToCI(v, v)`**: 0. -/
theorem compareToCI_same (env : Env) {h : Heap} {a : Nat} {d : Array I32} (hL : h.started 2318 = true)
    (hM : h.started 2251 = true) (ha : h.get? a = some (.iarr .byte d)) (hsz : d.size < 2 ^ 31) :
    Calls (GenHttp.Prog env) 2318 9812 [.ref (.addr a), .ref (.addr a)] h (.returned (some (.int 0#32)) h) := by
  rw [GenHttp.java_lang_StringLatin1.«compareToCI».calls_iff env _ _ h hL]
  simp only [AReaches, GenHttp.java_lang_StringLatin1.«compareToCI».step, GenHttp.java_lang_StringLatin1.«compareToCI».step_b0, Heap.withArrLen, ha]
  refine ARun.callRet (min_self_runs env hM _) rfl ?_
  refine ARun.jump ?_
  have := ci_loop env ha hsz d.size 0 .top .top (by omega)
  simp only [BitVec.sub_self] at this
  exact this

/-- **`CASE_INSENSITIVE_ORDER.compare(s, s)`** of a LATIN1 string with itself: 0. -/
theorem ciCompare_self (env : Env) {h : Heap} {cmp s va : Nat} {cfs : Array Value} {data : Array I32}
    (hr : StringReady h) (hM : h.started 2251 = true) (hc : h.get? cmp = some (.obj 2312 cfs)) (hf : StrFields h s va 0#32 data) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3477 17832) [.ref (.addr cmp), .ref (.addr s), .ref (.addr s)] h)
      (.returned (some (.int 0#32)) h) := by
  obtain ⟨sfs, so, s0, -⟩ := hf.obj
  have hcoder := coder_runs (strProg_http env) hr hf
  have hci := compareToCI_same env hr.latin1 hM hf.arr hf.small
  have hstr : Runs (GenHttp.Prog env) (.invoke (.virtual 9559) [.ref (.addr cmp), .ref (.addr s), .ref (.addr s)] h)
      (.returned (some (.int 0#32)) h) := by
    refine runs_virtual_of_select hc rfl (GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».at_prog env) rfl ((GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».correct _ _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».step, GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_StringLjava_lang_String_I».step_b0, Heap.withField, Heap.withObj, so, s0, RetTy.proj]
    refine ARun.callRet hcoder rfl ?_
    refine ARun.callRet hcoder rfl ?_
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
  simp only [AReaches, GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_ObjectLjava_lang_Object_I».step, GenHttp.java_lang_String_S_CaseInsensitiveComparator.«compare_Ljava_lang_ObjectLjava_lang_Object_I».step_b0, Heap.withAssignable, Heap.tyOf?, so,
    show (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true from rfl, Bool.cond_true]
  exact ARun.callRet hstr rfl ARun.halt

@[simp] theorem put_put (h : Heap) (a : Nat) (o1 o2 : HeapObj) : (h.put a o1).put a o2 = h.put a o2 := by
  simp [Heap.put]

/-- **`map.compare(k, k)`** of a `TreeMap` ordered by `CASE_INSENSITIVE_ORDER`, for a LATIN1 key: 0. -/
theorem treeCompare_self (env : Env) {h : Heap} {t cmp s va : Nat} {tfs cfs : Array Value} {data : Array I32}
    (hr : StringReady h) (hM : h.started 2251 = true) (ht : h.get? t = some (.obj 3742 tfs))
    (ht2 : tfs[2]? = some (.ref (.addr cmp))) (hc : h.get? cmp = some (.obj 2312 cfs)) (hf : StrFields h s va 0#32 data) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 19999) [.ref (.addr t), .ref (.addr s), .ref (.addr s)] h)
      (.returned (some (.int 0#32)) h) := by
  refine runs_virtual_of_select ht rfl (GenHttp.java_util_TreeMap.«compare».at_prog env) rfl ((GenHttp.java_util_TreeMap.«compare».correct _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_TreeMap.«compare».step, GenHttp.java_util_TreeMap.«compare».step_b0, Heap.withField, Heap.withObj, ht, ht2, RetTy.proj,
    show decide (Ref.addr cmp = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_TreeMap.«compare».step, GenHttp.java_util_TreeMap.«compare».step_b8, Heap.withField, Heap.withObj, ht, ht2, RetTy.proj]
  refine ARun.callRet (ciCompare_self env hr hM hc hf) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_util_TreeMap.«compare».step, GenHttp.java_util_TreeMap.«compare».step_b13]
  exact ARun.halt

/-- An entry of a `TreeMap` as `new Entry<>(key, value, null)` makes it (black, no children). -/
def entryOf (k v : Nat) : Array Value :=
  (((#[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32].setIfInBounds 5 (.int (1#32 &&& 1#32))).setIfInBounds 0
    (.ref (.addr k))).setIfInBounds 1 (.ref (.addr v))).setIfInBounds 4 (.ref .null)

theorem entryInit_runs (env : Env) {h : Heap} {e k v : Nat}
    (he : h.get? e = some (.obj 3745 #[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32])) :
    Runs (GenHttp.Prog env) (.invoke (.special 19913) [.ref (.addr e), .ref (.addr k), .ref (.addr v), .ref .null] h)
      (.returned none (h.put e (.obj 3745 (entryOf k v)))) := by
  have hel := get?_lt he
  refine runs_special (GenHttp.java_util_TreeMap_S_Entry.«new».at_prog env) rfl ((GenHttp.java_util_TreeMap_S_Entry.«new».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_TreeMap_S_Entry.«new».step, GenHttp.java_util_TreeMap_S_Entry.«new».step_b0]
  refine ARun.callRet (objectInit_runs env h e) rfl ?_
  simp only [Heap.withObj, he, get?_put_self, size_put, hel, put_put]
  exact ARun.halt

/-- The map after its first entry (at `n`): root, size 1, one more modification. -/
def treeOne (tfs : Array Value) (n : Nat) (tm : I32) : Array Value :=
  ((tfs.setIfInBounds 3 (.ref (.addr n))).setIfInBounds 4 (.int 1#32)).setIfInBounds 5 (.int (tm + 1#32))

/-- The heap after `put(k, v)` on an empty `TreeMap` `t`: the entry at the end, the map's root. -/
def treePut (h : Heap) (t : Nat) (tfs : Array Value) (tm : I32) (k v : Nat) : Heap :=
  ((h.alloc (.obj 3745 #[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32])).put h.size
    (.obj 3745 (entryOf k v))).put t (.obj 3742 (treeOne tfs h.size tm))

/-- **`map.put(k, v)`** on an empty `TreeMap` ordered by `CASE_INSENSITIVE_ORDER`, for a LATIN1
    key: null; the map has one entry. -/
theorem treePut_empty (env : Env) {h : Heap} {t cmp k va v : Nat} {tfs cfs : Array Value} {tm : I32}
    {data : Array I32} (hr : StringReady h) (hM : h.started 2251 = true) (hE : h.started 3745 = true)
    (ht : h.get? t = some (.obj 3742 tfs)) (ht2 : tfs[2]? = some (.ref (.addr cmp))) (ht3 : tfs[3]? = some (.ref .null))
    (ht5 : tfs[5]? = some (.int tm)) (hc : h.get? cmp = some (.obj 2312 cfs)) (hf : StrFields h k va 0#32 data) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 20032) [.ref (.addr t), .ref (.addr k), .ref (.addr v)] h)
      (.returned (some (.ref .null)) (treePut h t tfs tm k v)) := by
  have hfl : (GenHttp.Prog env).fieldsOf 3745 = #[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32] := by
    kernel_rfl
  have htl := get?_lt ht
  have hcmp := treeCompare_self env hr hM ht ht2 hc hf
  obtain ⟨H1, eH1⟩ : ∃ x, x = (h.alloc (.obj 3745 #[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32])).put
      h.size (.obj 3745 (entryOf k v)) := ⟨_, rfl⟩
  have hent := entryInit_runs env (h := h.alloc (.obj 3745 #[.ref .null, .ref .null, .ref .null, .ref .null, .ref .null, .int 0#32]))
    (e := h.size) (k := k) (v := v) (get?_alloc_self _ _)
  rw [← eH1] at hent
  have h1t : H1.get? t = some (.obj 3742 tfs) := by
    rw [eH1, get?_put_ne (by omega), get?_alloc_lt htl]; exact ht
  have h1l : t < H1.size := by rw [eH1, size_put, size_alloc]; omega
  have hadd : Runs (GenHttp.Prog env) (.invoke (.special 19990) [.ref (.addr t), .ref (.addr k), .ref (.addr v)] h)
      (.returned none (treePut h t tfs tm k v)) := by
    refine runs_special (GenHttp.java_util_TreeMap.«addEntryToEmptyMap».at_prog env) rfl ((GenHttp.java_util_TreeMap.«addEntryToEmptyMap».correct _ _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_TreeMap.«addEntryToEmptyMap».step, GenHttp.java_util_TreeMap.«addEntryToEmptyMap».step_b0]
    refine ARun.callRet hcmp rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ hE) ?_
    simp only [hfl]
    refine ARun.callRet hent rfl ?_
    simp only [Heap.withObj, Heap.withField, h1t, get?_put_self h1l, size_put, RetTy.proj, put_put,
      setIf_other (show 4 ≠ 5 by decide), setIf_other (show 3 ≠ 5 by decide), ht5]
    simp only [treePut, ← eH1, treeOne]
    exact ARun.halt
  have hp3 : Runs (GenHttp.Prog env) (.invoke (.special 20033) [.ref (.addr t), .ref (.addr k), .ref (.addr v), .int 1#32] h)
      (.returned (some (.ref .null)) (treePut h t tfs tm k v)) := by
    refine runs_special (GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».at_prog env) rfl ((GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».correct _ _ _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b0, Heap.withField, Heap.withObj, ht, ht3, RetTy.proj, decide_true,
      Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_ObjectZ_Ljava_lang_Object».step_b5]
    exact ARun.callRet hadd rfl ARun.halt
  refine runs_virtual_of_select ht rfl (GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_Object_Ljava_lang_Object».at_prog env) rfl ((GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_Object_Ljava_lang_Object».correct _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_Object_Ljava_lang_Object».step, GenHttp.java_util_TreeMap.«put_Ljava_lang_ObjectLjava_lang_Object_Ljava_lang_Object».step_b0]
  exact ARun.callRet hp3 rfl ARun.halt

/-! ### `tempList.clear()`, `other.isEmpty()` -/

/-- **`list.clear()`** of an `ArrayList` with one element: size 0, the slot emptied. -/
theorem clear_one (env : Env) {h : Heap} {L a : Nat} {mc : I32} {arr : Array Ref}
    (hL : h.get? L = some (.obj 3417 (listOf mc a 1))) (ha : h.get? a = some (.rarr (.cls 0) arr)) (hn : 0 < arr.size)
    (hsz : arr.size < 2 ^ 31) (haL : a ≠ L) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 17113) [.ref (.addr L)] h)
      (.returned none ((h.put L (.obj 3417 (((listOf mc a 1).setIfInBounds 0 (.int (mc + 1#32))).setIfInBounds 2 (.int 0#32)))).put a
        (.rarr (.cls 0) (arr.setIfInBounds 0 .null)))) := by
  have hLl := get?_lt hL
  refine runs_virtual_of_select hL rfl (GenHttp.java_util_ArrayList.«clear».at_prog env) rfl ((GenHttp.java_util_ArrayList.«clear».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b0, Heap.withField, Heap.withObj, hL, listOf_0, RetTy.proj,
    get?_put_self hLl, setIf_other (show 0 ≠ 1 by decide), setIf_other (show 0 ≠ 2 by decide), listOf_1, listOf_2, put_put]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b17, show BitVec.sle (BitVec.ofNat 32 1 : I32) 0#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b20, Heap.withRArr, get?_put_ne haL, ha, show inBounds 0#32 arr.size = true from
    inBounds_ofNat 0 arr.size hn hsz, Bool.cond_true, Heap.withAssignable, show (0#32 : I32).toNat = 0 from rfl]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b17, show BitVec.sle (BitVec.ofNat 32 1 : I32) (0#32 + 1#32) = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«clear».step, GenHttp.java_util_ArrayList.«clear».step_b26]
  exact ARun.halt

/-- **`isEmpty()`** of a `TreeMap` of size 1: false. -/
theorem treeIsEmpty_one (env : Env) {h : Heap} {t : Nat} {tfs : Array Value}
    (ht : h.get? t = some (.obj 3742 tfs)) (ht4 : tfs[4]? = some (.int 1#32)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 16941) [.ref (.addr t)] h) (.returned (some (.int (0#32 &&& 1#32))) h) := by
  refine runs_virtual_of_select ht rfl (GenHttp.java_util_AbstractMap.«isEmpty».at_prog env) rfl ((GenHttp.java_util_AbstractMap.«isEmpty».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_AbstractMap.«isEmpty».step, GenHttp.java_util_AbstractMap.«isEmpty».step_b0]
  have hsize : Runs (GenHttp.Prog env) (.invoke (.virtual 16946) [.ref (.addr t)] h) (.returned (some (.int 1#32)) h) := by
    refine runs_virtual_of_select ht rfl (GenHttp.java_util_TreeMap.«size».at_prog env) rfl ((GenHttp.java_util_TreeMap.«size».correct _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_TreeMap.«size».step, GenHttp.java_util_TreeMap.«size».step_b0, Heap.withField, Heap.withObj, ht, ht4, RetTy.proj]
    exact ARun.halt
  refine ARun.callRet hsize rfl ?_
  simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_AbstractMap.«isEmpty».step, GenHttp.java_util_AbstractMap.«isEmpty».step_b5]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_AbstractMap.«isEmpty».step, GenHttp.java_util_AbstractMap.«isEmpty».step_b6]
  exact ARun.halt

/-! ### `new HttpHeaders(Collections.unmodifiableMap(other))` -/

/-- **`m.getClass()`** (through `Map`) on a `TreeMap`, when its class object `mt` exists. -/
theorem getClass_tree (env : Env) {h : Heap} {t mt : Nat} {tfs : Array Value} (ht : h.get? t = some (.obj 3742 tfs))
    (hm : h.mirrors.lookup (.cls 3742) = some mt) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3636 9333) [.ref (.addr t)] h) (.returned (some (.ref (.addr mt))) h) := by
  refine ⟨1, ?_⟩
  simp only [run, invokeStep, resolve, Heap.dispatchClass, ht, selectFor]
  rw [show (GenHttp.Prog env).isSub 3742 3636 = true by kernel_rfl, Bool.cond_true]
  rw [show (GenHttp.Prog env).select 3742 9333 = some 9333 by kernel_rfl]
  simp only [thenOk]
  rw [show (GenHttp.Prog env).methods 9333 = some GenHttp.java_lang_Object.«getClass».method by kernel_rfl]
  simp only [GenHttp.java_lang_Object.«getClass».method, Bool.cond_true]
  rw [show (GenHttp.Prog env).native = nativeCall env GenHttp.refl from rfl, nativeCall_getClass]
  simp only [Heap.tyOf?, ht, Heap.mirror, hm, NativeResult.keepDone]

/-- The heap after `Collections.unmodifiableMap(t)`: a new `UnmodifiableMap` on `t`. -/
def wrapped (h : Heap) (t : Nat) : Heap :=
  (h.alloc (.obj 3467 #[.ref .null, .ref .null, .ref .null, .ref .null])).put h.size
    (.obj 3467 (#[.ref .null, .ref .null, .ref .null, .ref .null].setIfInBounds 0 (.ref (.addr t))))

/-- **`Collections.unmodifiableMap(t)`** of a `TreeMap`, when the class objects of `TreeMap` and
    `UnmodifiableMap` exist (and differ). -/
theorem unmodifiable_runs (env : Env) {h : Heap} {t mt mu : Nat} {tfs : Array Value} (hC : h.started 3440 = true)
    (hU : h.started 3467 = true) (ht : h.get? t = some (.obj 3742 tfs)) (hmt : h.mirrors.lookup (.cls 3742) = some mt)
    (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    Calls (GenHttp.Prog env) 3440 17801 [.ref (.addr t)] h (.returned (some (.ref (.addr h.size))) (wrapped h t)) := by
  have hfl : (GenHttp.Prog env).fieldsOf 3467 = #[.ref .null, .ref .null, .ref .null, .ref .null] := by kernel_rfl
  rw [GenHttp.java_util_Collections.«unmodifiableMap».calls_iff env _ h hC]
  simp only [AReaches, GenHttp.java_util_Collections.«unmodifiableMap».step, GenHttp.java_util_Collections.«unmodifiableMap».step_b0]
  refine ARun.callRet (getClass_tree env ht hmt) rfl ?_
  simp only [Heap.mirror, hmu, show decide (Ref.addr mt = Ref.addr mu) = false by simp [hne], Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Collections.«unmodifiableMap».step, GenHttp.java_util_Collections.«unmodifiableMap».step_b6, hfl]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hU) ?_
  have hinit : Runs (GenHttp.Prog env) (.invoke (.special 17730) [.ref (.addr h.size), .ref (.addr t)]
      (h.alloc (.obj 3467 #[.ref .null, .ref .null, .ref .null, .ref .null]))) (.returned none (wrapped h t)) := by
    refine runs_special (GenHttp.java_util_Collections_S_UnmodifiableMap.«new».at_prog env) rfl ((GenHttp.java_util_Collections_S_UnmodifiableMap.«new».correct _ _ _ _ _).2 ?_)
    simp only [AReaches, GenHttp.java_util_Collections_S_UnmodifiableMap.«new».step, GenHttp.java_util_Collections_S_UnmodifiableMap.«new».step_b0]
    refine ARun.callRet (objectInit_runs env _ h.size) rfl ?_
    simp only [show decide (Ref.addr t = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Collections_S_UnmodifiableMap.«new».step, GenHttp.java_util_Collections_S_UnmodifiableMap.«new».step_b8,
      Heap.withObj, get?_alloc_self, wrapped]
    exact ARun.halt
  exact ARun.callRet hinit rfl ARun.halt

/-- **`new HttpHeaders(map)`**'s constructor. -/
theorem httpHeadersInit_runs (env : Env) {h : Heap} {b m : Nat} {fs : Array Value} (hb : h.get? b = some (.obj 11884 fs)) :
    Runs (GenHttp.Prog env) (.invoke (.special 66843) [.ref (.addr b), .ref (.addr m)] h)
      (.returned none (h.put b (.obj 11884 (fs.setIfInBounds 0 (.ref (.addr m)))))) := by
  refine runs_special (GenHttp.java_net_http_HttpHeaders.«new».at_prog env) rfl ((GenHttp.java_net_http_HttpHeaders.«new».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_net_http_HttpHeaders.«new».step, GenHttp.java_net_http_HttpHeaders.«new».step_b0]
  refine ARun.callRet (objectInit_runs env h b) rfl ?_
  simp only [Heap.withObj, hb]
  exact ARun.halt

theorem addedHeap_facts (X : Heap) (b e e0 : Nat) (mc : I32) (hb : b < X.size) :
    (addedHeap X b e e0 mc).get? b = some (.obj 3417 (listOf mc X.size 1)) ∧
    (addedHeap X b e e0 mc).get? X.size = some (.rarr (.cls 0) ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr e))) ∧
    (addedHeap X b e e0 mc).size = X.size + 1 ∧ Upd X (addedHeap X b e e0 mc) [b] := by
  have hne : b ≠ X.size := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [addedHeap]; rw [get?_put_self (by simp only [size_put, size_alloc]; omega)]; rfl
  · simp only [addedHeap]; rw [get?_put_ne (Ne.symm hne), get?_put_self (by simp only [size_put, size_alloc]; omega)]
  · simp only [addedHeap, size_put, size_alloc]
  · refine ⟨rfl, rfl, rfl, rfl, by simp only [addedHeap, size_put, size_alloc]; omega, fun x hx hn => ?_⟩
    have hxb : x ≠ b := by simpa using hn
    simp only [addedHeap]
    rw [get?_put_ne hxb, get?_put_ne (by omega), get?_put_ne hxb, get?_alloc_lt hx]

theorem listed_facts (X : Heap) (v : Nat) (x : Ref) :
    (listed X v x).get? X.size = some (.obj 3588 #[.ref (.addr v), .ref x]) ∧ (listed X v x).size = X.size + 1 ∧
    Upd X (listed X v x) [] := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [listed, put_put]; rw [get?_put_self (by simp only [size_alloc]; omega)]; rfl
  · simp only [listed, size_put, size_alloc]
  · refine ⟨rfl, rfl, rfl, rfl, by simp only [listed, size_put, size_alloc]; omega, fun y hy _ => ?_⟩
    simp only [listed, put_put]; rw [get?_put_ne (by omega), get?_alloc_lt hy]

theorem treePut_facts (X : Heap) (t : Nat) (tfs : Array Value) (tm : I32) (k v : Nat) (ht : t < X.size) :
    (treePut X t tfs tm k v).get? t = some (.obj 3742 (treeOne tfs X.size tm)) ∧
    (treePut X t tfs tm k v).get? X.size = some (.obj 3745 (entryOf k v)) ∧
    (treePut X t tfs tm k v).size = X.size + 1 ∧ Upd X (treePut X t tfs tm k v) [t] := by
  have hne : t ≠ X.size := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [treePut]; rw [get?_put_self (by simp only [size_put, size_alloc]; omega)]
  · simp only [treePut]; rw [get?_put_ne (Ne.symm hne), get?_put_self (by simp only [size_alloc]; omega)]
  · simp only [treePut, size_put, size_alloc]
  · refine ⟨rfl, rfl, rfl, rfl, by simp only [treePut, size_put, size_alloc]; omega, fun y hy hn => ?_⟩
    simp only [treePut]
    rw [get?_put_ne (by simpa using hn), get?_put_ne (by omega), get?_alloc_lt hy]

theorem copied_upd (h : Heap) (v : Nat) : Upd h (copied h v) [] := by
  obtain ⟨-, c1, c2, c3, c4, c5, c6⟩ := copied_facts h v
  exact ⟨c3, c4, c5, c6, by omega, fun x hx _ => c2 x hx⟩

/-! ### The outer lambda: `(key, value) -> { ... }` for one name with one value -/

/-- **`lambda$headersOf$0(filter, tempList, other, notAdded, key, value)`** for a key and a list of
    one value, neither of which `trim` changes, with `ACCEPT_ALL`, an empty `tempList` and an
    empty `other`: `other` gets one entry, the key with a `List12` of the value; `tempList` is
    cleared. -/
theorem lambda0_runs (env : Env) {h : Heap} {f T O k ka VL va vs vva e0 cmp mo : Nat} {NA : Ref} {kd vd : Array I32}
    {varr : Array Ref} {ffs tfs cfs : Array Value} {tmc vmc tm : I32} {x : Ref}
    (hH : h.started 11884 = true) (hU : h.started 12763 = true) (hM : h.started 2251 = true)
    (hI2 : h.started 11886 = true) (hA : h.started 3417 = true) (hIC : h.started 3582 = true)
    (h12 : h.started 3588 = true) (hAr : h.started 3424 = true) (hS : h.started 2322 = true) (hE : h.started 3745 = true)
    (hr : StringReady h) (hf : h.get? f = some (.obj 12764 ffs))
    (hk : StrFields h k ka 0#32 kd) (hk0 : 0 < kd.size) (hk1 : 32 < ubyte kd 0) (hk2 : 32 < ubyte kd (kd.size - 1))
    (hVL : h.get? VL = some (.obj 3417 (listOf vmc va 1))) (hva : h.get? va = some (.rarr (.cls 0) varr))
    (hv0 : varr[0]? = some (.addr vs)) (hv2 : 2 ≤ varr.size) (hvs : varr.size < 2 ^ 31)
    (hv : StrFields h vs vva 0#32 vd) (hvd0 : 0 < vd.size) (hvd1 : 32 < ubyte vd 0) (hvd2 : 32 < ubyte vd (vd.size - 1))
    (hT : h.get? T = some (.obj 3417 (emptyList tmc e0))) (hL : ListReady h e0) (hTV : T ≠ VL)
    (hO : h.get? O = some (.obj 3742 tfs)) (hO2 : tfs[2]? = some (.ref (.addr cmp))) (hO3 : tfs[3]? = some (.ref .null))
    (hO5 : tfs[5]? = some (.int tm)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hX : EmptyIs h x) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo) :
    ∃ h', Calls (GenHttp.Prog env) 11884 66851 [.ref (.addr f), .ref (.addr T), .ref (.addr O), .ref NA, .ref (.addr k),
        .ref (.addr VL)] h (.returned none h') ∧
      Upd h h' [T, O] ∧ h'.size = h.size + 5 ∧
      h'.get? O = some (.obj 3742 (treeOne tfs (h.size + 4) tm)) ∧
      h'.get? (h.size + 4) = some (.obj 3745 (entryOf k (h.size + 3))) ∧
      h'.get? (h.size + 3) = some (.obj 3588 #[.ref (.addr vs), .ref x]) ∧
      h'.get? T = some (.obj 3417 (listOf (tmc + 1#32 + 1#32) (h.size + 1) 0)) ∧
      h'.get? (h.size + 1) = some (.rarr (.cls 0) (((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr vs)).setIfInBounds 0 .null)) := by
  obtain ⟨kfs, hko, -, -⟩ := hk.obj
  obtain ⟨vfs, hvo, -, -⟩ := hv.obj
  have hTl := get?_lt hT
  have hOl := get?_lt hO
  have hVLl := get?_lt hVL
  have hval := get?_lt hva
  -- distinct objects
  have nTO : T ≠ O := by intro e; rw [e, hO] at hT; simp at hT
  have nkT : k ≠ T := by intro e; rw [e, hT] at hko; simp at hko
  have nkO : k ≠ O := by intro e; rw [e, hO] at hko; simp at hko
  have nkaT : ka ≠ T := by intro e; have := hk.arr; rw [e, hT] at this; cases this
  have nkaO : ka ≠ O := by intro e; have := hk.arr; rw [e, hO] at this; cases this
  have nvsT : vs ≠ T := by intro e; rw [e, hT] at hvo; simp at hvo
  have nvsO : vs ≠ O := by intro e; rw [e, hO] at hvo; simp at hvo
  have nvvT : vva ≠ T := by intro e; have := hv.arr; rw [e, hT] at this; cases this
  have nvvO : vva ≠ O := by intro e; have := hv.arr; rw [e, hO] at this; cases this
  have nfT : f ≠ T := by intro e; rw [e, hT] at hf; simp at hf
  have nVO : VL ≠ O := by intro e; rw [e, hO] at hVL; simp at hVL
  have nvaT : va ≠ T := by intro e; rw [e, hT] at hva; cases hva
  have nvaO : va ≠ O := by intro e; rw [e, hO] at hva; cases hva
  have ncT : cmp ≠ T := by intro e; rw [e, hT] at hc; simp at hc
  have ncO : cmp ≠ O := by intro e; rw [e, hO] at hc; simp at hc
  have ne0T : e0 ≠ T := by obtain ⟨_, _, _, he⟩ := hL; intro e; rw [e, hT] at he; cases he
  -- (1) the inner lambda's object, at h.size
  obtain ⟨H1, rm, u1, s1, g1⟩ := indy2Make_runs env hI2 (.addr f) (.addr k) (.addr T)
  have k1 : ∀ a, a < h.size → H1.get? a = h.get? a := fun a ha => u1.objs a ha (by simp)
  -- (2) the value goes into tempList
  have hr1 := hr.upd u1
  have hL1 : ListReady H1 e0 := by
    obtain ⟨ws, a1, a2, a3⟩ := hL; exact ⟨ws, by rw [u1.staticsOf]; exact a1, a2, by rw [k1 e0 (get?_lt a3)]; exact a3⟩
  have hl1 := lambda1_runs env (h := H1) (f := f) (n := k) (t := T) (v := vs) (by rw [u1.started]; exact hH)
    (by rw [u1.started]; exact hU) (by rw [u1.started]; exact hM) hr1 (by rw [k1 f (get?_lt hf)]; exact hf)
    (by rw [k1 k (get?_lt hko)]; exact hko) (hv.upd u1 (by simp) (by simp)) hvd0 hvd1 hvd2 hL1
    (by rw [k1 T hTl]; exact hT)
  obtain ⟨X1, eX1⟩ : ∃ y, y = H1.put T (.obj 3417 (emptyList (tmc + 1#32) e0)) := ⟨_, rfl⟩
  rw [← eX1] at hl1
  have sX1 : X1.size = h.size + 1 := by rw [eX1, size_put, s1]
  obtain ⟨a2b, a2a, s2, u2⟩ := addedHeap_facts X1 T vs e0 (tmc + 1#32) (by omega)
  rw [sX1] at a2b a2a
  have hacc := indy2Accept_runs env (act := h.size) (v := vs) (f := .addr f) (n := .addr k) (t := .addr T)
    g1 (by rw [k1 vs (get?_lt hvo)]; exact hvo) hl1 ⟨_, rfl⟩
  have hfe := forEach_one env (h := H1) (L := VL) (a := va) (v := vs) (act := h.size) (by rw [u1.started]; exact hA)
    (by rw [k1 VL hVLl]; exact hVL) (by rw [k1 va hval]; exact hva) hv0 hvs hacc
    (by rw [u2.objs VL (by rw [eX1, size_put, s1]; omega) (by simpa using Ne.symm hTV), eX1, get?_put_ne (Ne.symm hTV)])
  obtain ⟨H2, eH2⟩ : ∃ y, y = addedHeap X1 T vs e0 (tmc + 1#32) := ⟨_, rfl⟩
  rw [← eH2] at hfe a2b a2a s2 u2
  have uX1 : Upd H1 X1 [T] := by rw [eX1]; exact Upd.put _ _ _
  have u02 : Upd h H2 ([] ++ [T] ++ [T]) := (u1.trans uX1).trans u2
  have k2 : ∀ a, a < h.size → a ≠ T → H2.get? a = h.get? a := fun a ha hne => u02.objs a ha (by simpa using hne)
  have sH2 : H2.size = h.size + 2 := by rw [s2, sX1]
  -- (3) List.copyOf(tempList)
  have harr0 : ((Array.replicate 10 Ref.null).setIfInBounds 0 (Ref.addr vs))[0]? = some (.addr vs) := by simp
  have hX2 : EmptyIs H2 x := by obtain ⟨ws, a1, a2⟩ := hX; exact ⟨ws, by rw [u02.staticsOf]; exact a1, a2⟩
  have hcp := copyOf_one env (h := H2) (by rw [u02.started]; exact hIC) (by rw [u02.started]; exact h12)
    (by rw [u02.started]; exact hAr) (by rw [u02.started]; exact hM) (by rw [u02.started]; exact hS) hX2 a2b a2a harr0
    (by simp) (by simp) (by rw [u02.mirrors]; exact hmo)
  obtain ⟨H3, eH3⟩ : ∃ y, y = listed (copied H2 vs) vs x := ⟨_, rfl⟩
  rw [← eH3] at hcp
  obtain ⟨l3, s3, u3⟩ := listed_facts (copied H2 vs) vs x
  rw [← eH3] at l3 s3 u3
  have u23 : Upd H2 H3 ([] ++ []) := (copied_upd H2 vs).trans u3
  have sc : (copied H2 vs).size = h.size + 3 := by rw [(copied_facts H2 vs).2.1, sH2]
  rw [sc] at l3 s3
  have u03 : Upd h H3 ([] ++ [T] ++ [T] ++ ([] ++ [])) := u02.trans u23
  have k3 : ∀ a, a < h.size → a ≠ T → H3.get? a = h.get? a := fun a ha hne => u03.objs a ha (by simpa using hne)
  -- (4) other.put(name, copy)
  have hpt := treePut_empty env (h := H3) (v := h.size + 3) (hr.upd u03) (by rw [u03.started]; exact hM)
    (by rw [u03.started]; exact hE) (by rw [k3 O hOl (Ne.symm nTO)]; exact hO) hO2 hO3 hO5
    (by rw [k3 cmp (get?_lt hc) ncT]; exact hc) (hk.upd u03 (by simpa using nkT) (by simpa using nkaT))
  rw [show H2.size + 1 = h.size + 3 by omega] at hcp
  obtain ⟨t4o, t4e, s4, u4⟩ := treePut_facts H3 O tfs tm k (h.size + 3) (by omega)
  rw [s3] at t4o t4e s4
  obtain ⟨H4, eH4⟩ : ∃ y, y = treePut H3 O tfs tm k (h.size + 3) := ⟨_, rfl⟩
  rw [← eH4] at hpt t4o t4e s4 u4
  -- (5) tempList.clear()
  have hT4 : H4.get? T = some (.obj 3417 (listOf (tmc + 1#32) (h.size + 1) 1)) := by
    rw [u4.objs T (by omega) (by simpa using nTO), u23.objs T (by omega) (by simp), a2b]
  have hA4 : H4.get? (h.size + 1) = some (.rarr (.cls 0) ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr vs))) := by
    rw [u4.objs _ (by omega) (by simp; omega), u23.objs _ (by omega) (by simp), a2a]
  have hcl := clear_one env hT4 hA4 (by simp) (by simp) (by omega)
  obtain ⟨H5, eH5⟩ : ∃ y, y = (H4.put T (.obj 3417 (((listOf (tmc + 1#32) (h.size + 1) 1).setIfInBounds 0
      (.int (tmc + 1#32 + 1#32))).setIfInBounds 2 (.int 0#32)))).put (h.size + 1)
      (.rarr (.cls 0) (((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr vs)).setIfInBounds 0 .null)) := ⟨_, rfl⟩
  rw [← eH5] at hcl
  have u45 : Upd H4 H5 ([T] ++ [h.size + 1]) := by rw [eH5]; exact (Upd.put _ _ _).trans (Upd.put _ _ _)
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
    have s5 : H5.size = h.size + 5 := by rw [eH5, size_put, size_put, s4]
    refine ⟨u05.restrict (fun y hy hl => by simp at hy ⊢; omega), s5, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u45.objs O (by omega) (by simp; omega), t4o]
    · rw [u45.objs _ (by omega) (by simp; omega), t4e]
    · rw [u45.objs _ (by omega) (by simp; omega), u4.objs _ (by omega) (by simp; omega), l3]
    · rw [eH5, get?_put_ne (by omega), get?_put_self (by rw [s4]; omega)]; rfl
    · rw [eH5, get?_put_self (by rw [size_put, s4]; omega)]

/-! ### The outer lambda's object, and `HashMap.forEach` over one entry -/

/-- **`HttpHeaders$$Indy$1.make(filter, tempList, other, notAdded)`**: the lambda's object, a new
    `HttpHeaders$$Indy$1` holding the four. -/
theorem indy1Made_runs (env : Env) {h : Heap} (hI : h.started 11885 = true) (l1 l2 l3 l4 : Ref) :
    ∃ h', Calls (GenHttp.Prog env) 11885 GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«make».id
        [.ref l1, .ref l2, .ref l3, .ref l4] h (.returned (some (.ref (.addr h.size))) h') ∧
      Upd h h' [] ∧ h'.size = h.size + 1 ∧ h'.get? h.size = some (.obj 11885 #[.ref l1, .ref l2, .ref l3, .ref l4]) := by
  have hfl : (GenHttp.Prog env).fieldsOf 11885 = #[.ref .null, .ref .null, .ref .null, .ref .null] := by kernel_rfl
  obtain ⟨h', r, -, s'⟩ := indy1Make_runs env hI l1 l2 l3 l4
  -- the same run, with what its object holds
  obtain ⟨H0, eH0⟩ : ∃ x, x = h.alloc (.obj 11885 #[.ref .null, .ref .null, .ref .null, .ref .null]) := ⟨_, rfl⟩
  have s0 : h.size < H0.size := by rw [eH0, size_alloc]; omega
  have g0 : H0.get? h.size = some (.obj 11885 #[.ref .null, .ref .null, .ref .null, .ref .null]) := by
    rw [eH0]; exact get?_alloc_self _ _
  have hinit : Runs (GenHttp.Prog env) (.invoke (.special 66831) [.ref (.addr h.size), .ref l1, .ref l2, .ref l3, .ref l4] H0)
      (.returned none (H0.put h.size (.obj 11885 #[.ref l1, .ref l2, .ref l3, .ref l4]))) := by
    refine runs_special (GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«new».at_prog env) rfl ((GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«new».correct _ _ _ _ _ _ H0 _).2 ?_)
    simp only [AReaches, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«new».step, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«new».step_b0]
    refine ARun.callRet (objectInit_runs env H0 h.size) rfl ?_
    simp only [Heap.withObj, g0, get?_put_self, size_put, s0, put_put]
    exact ARun.halt
  refine ⟨H0.put h.size (.obj 11885 #[.ref l1, .ref l2, .ref l3, .ref l4]), ?_, ?_, ?_, ?_⟩
  · rw [GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«make».calls_iff env _ _ _ _ h]
    simp only [AReaches, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«make».step, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«make».step_b0, hfl]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hI) ?_
    rw [← eH0]
    exact ARun.callRet hinit rfl ARun.halt
  · rw [eH0]; exact ((Upd.alloc h _).trans (Upd.put _ _ _)).restrict (fun y hy hl => by simp at hy; omega)
  · rw [size_put, eH0, size_alloc]
  · exact get?_put_self s0

/-- **`action.accept(key, value)`** on the outer lambda's object: `lambda$headersOf$0`. -/
theorem indy1Accept_runs (env : Env) {h : Heap} {act k VL : Nat} {l1 l2 l3 l4 : Ref} {kfs vfs : Array Value} {o : Outcome}
    (ha : h.get? act = some (.obj 11885 #[.ref l1, .ref l2, .ref l3, .ref l4])) (hk : h.get? k = some (.obj 1 kfs))
    (hv : h.get? VL = some (.obj 3417 vfs))
    (hl : Calls (GenHttp.Prog env) 11884 66851 [.ref l1, .ref l2, .ref l3, .ref l4, .ref (.addr k), .ref (.addr VL)] h o)
    (ho : ∃ h', o = .returned none h') :
    Runs (GenHttp.Prog env) (.invoke (.interface 3935 21478) [.ref (.addr act), .ref (.addr k), .ref (.addr VL)] h) o := by
  obtain ⟨h', rfl⟩ := ho
  refine runs_interface_of_select ha rfl rfl (GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«accept».at_prog env) rfl ((GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«accept».correct _ _ _ _ h _).2 ?_)
  have e0 : (#[Value.ref l1, .ref l2, .ref l3, .ref l4] : Array Value)[0]? = some (.ref l1) := rfl
  have e1 : (#[Value.ref l1, .ref l2, .ref l3, .ref l4] : Array Value)[1]? = some (.ref l2) := rfl
  have e2 : (#[Value.ref l1, .ref l2, .ref l3, .ref l4] : Array Value)[2]? = some (.ref l3) := rfl
  have e3 : (#[Value.ref l1, .ref l2, .ref l3, .ref l4] : Array Value)[3]? = some (.ref l4) := rfl
  simp only [AReaches, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«accept».step, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«accept».step_b0, Heap.withField, Heap.withObj, ha, e0, e1, e2, e3,
    RetTy.proj, Heap.withAssignable, Heap.tyOf?, hk, hv, show (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true from rfl,
    show (GenHttp.Prog env).subTy (.cls 3417) (.cls 3622) = true by kernel_rfl, Bool.cond_true]
  exact ARun.callRet hl rfl ARun.halt

/-- `HashMap.forEach` past empty buckets. -/
theorem fe_skip (env : Env) {X : Heap} {mref act : Ref} {tb : Nat} {t : Ty} {d : Array Ref} {mc : I32}
    (htab : X.get? tb = some (.rarr t d)) (hd : d.size = 16) (o : Outcome) :
    ∀ n i, i + n ≤ 16 → (∀ j, i ≤ j → j < i + n → d[j]? = some .null) →
      (∀ l7, AReaches (GenHttp.Prog env) (GenHttp.java_util_HashMap.«forEach».step (GenHttp.Prog env))
        (.b24 mref act (.addr tb) mc (.addr tb) (BitVec.ofNat 32 16) (BitVec.ofNat 32 (i + n)) l7) X o) →
      ∀ l7, AReaches (GenHttp.Prog env) (GenHttp.java_util_HashMap.«forEach».step (GenHttp.Prog env))
        (.b24 mref act (.addr tb) mc (.addr tb) (BitVec.ofNat 32 16) (BitVec.ofNat 32 i) l7) X o := by
  intro n
  induction n with
  | zero => intro i _ _ hk l7; exact hk l7
  | succ n ih =>
    intro i hi hnull hk l7
    have hdi := hnull i (Nat.le_refl _) (by omega)
    have hg : d.getD i .null = .null := by
      have hil : i < d.size := by omega
      simp only [Array.getD, hil, dite_true]; simpa [hil] using hdi
    simp only [AReaches, GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b24, Specs.JDKBuffer.sle_ofNat' 16 i (by omega) (by omega),
      show decide (16 ≤ i) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b27, Heap.withRArr, htab, inBounds_ofNat i d.size (by omega) (by omega), Bool.cond_true,
      show (BitVec.ofNat 32 i : I32).toNat = i by simp [BitVec.toNat_ofNat]; omega, hg]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b31, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b43]
    refine ARun.jump ?_
    rw [Specs.JDKBuffer.ofNat_add]
    exact ih (i + 1) (by omega) (fun j hj1 hj2 => hnull j (by omega) (by omega))
      (by rw [show i + 1 + n = i + (n + 1) by omega]; exact hk) _

theorem mapAfter_2 (mfs : Array Value) (tab : Nat) (mc : I32) (h7 : 7 ≤ mfs.size) :
    (mapAfter mfs tab mc)[2]? = some (.ref (.addr tab)) := by
  simp only [mapAfter]; rw [setIf_other (by decide), setIf_other (by decide), setIf_self (by simp; omega)]
theorem mapAfter_4 (mfs : Array Value) (tab : Nat) (mc : I32) (h7 : 7 ≤ mfs.size) :
    (mapAfter mfs tab mc)[4]? = some (.int (0#32 + 1#32)) := by
  simp only [mapAfter]; rw [setIf_self (by simp; omega)]
theorem mapAfter_5 (mfs : Array Value) (tab : Nat) (mc : I32) (h7 : 7 ≤ mfs.size) :
    (mapAfter mfs tab mc)[5]? = some (.int (mc + 1#32)) := by
  simp only [mapAfter]; rw [setIf_other (by decide), setIf_self (by simp; omega)]

/-- **`map.forEach(action)`** (through `Map`) on a `HashMap` with one entry, in a table of 16, for
    an action whose run on the entry leaves the map, its table and the entry as they were. -/
theorem forEach_map (env : Env) {h h1 : Heap} {m tb node act k VL idx : Nat} {mfs : Array Value} {mc hash : I32}
    (hm : h.get? m = some (.obj 3539 (mapAfter mfs tb mc))) (h7 : 7 ≤ mfs.size)
    (htb : h.get? tb = some (.rarr (.cls 3548) ((Array.replicate 16 Ref.null).setIfInBounds idx (.addr node))))
    (hidx : idx < 16) (hn : h.get? node = some (.obj 3548 (nodeFields hash (.addr k) (.addr VL) .null)))
    (hrun : Runs (GenHttp.Prog env) (.invoke (.interface 3935 21478) [.ref (.addr act), .ref (.addr k), .ref (.addr VL)] h)
      (.returned none h1))
    (hm1 : h1.get? m = h.get? m) (htb1 : h1.get? tb = h.get? tb) (hn1 : h1.get? node = h.get? node) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3636 19120) [.ref (.addr m), .ref (.addr act)] h) (.returned none h1) := by
  have hd : ((Array.replicate 16 Ref.null).setIfInBounds idx (.addr node)).size = 16 := by simp
  have hnull : ∀ j, j ≠ idx → j < 16 → ((Array.replicate 16 Ref.null).setIfInBounds idx (.addr node))[j]? = some .null := by
    intro j hj hj16; simp [Array.getElem?_setIfInBounds, Ne.symm hj, hj16]
  have hat : ((Array.replicate 16 Ref.null).setIfInBounds idx (.addr node)).getD idx .null = .addr node := by
    simp [Array.getD, hidx]
  -- the end: past the last bucket, the map unchanged
  have hend : ∀ l7, AReaches (GenHttp.Prog env) (GenHttp.java_util_HashMap.«forEach».step (GenHttp.Prog env))
      (.b24 (.addr m) (.addr act) (.addr tb) (mc + 1#32) (.addr tb) (BitVec.ofNat 32 16) (BitVec.ofNat 32 (idx + 1 + (15 - idx))) l7)
      h1 (.returned none h1) := by
    intro l7
    rw [show idx + 1 + (15 - idx) = 16 by omega]
    simp only [AReaches, GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b24, show BitVec.sle (BitVec.ofNat 32 16 : I32) (BitVec.ofNat 32 16) = true by decide,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b45, Heap.withField, Heap.withObj, hm1, hm, mapAfter_5 mfs tb mc h7, RetTy.proj,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b53]
    exact ARun.halt
  have hrest := fe_skip env (X := h1) (mref := .addr m) (act := .addr act) (mc := mc + 1#32) (by rw [htb1]; exact htb) hd
    (.returned none h1) (15 - idx) (idx + 1) (by omega) (fun j hj1 hj2 => hnull j (by omega) (by omega)) hend
  -- the entry's bucket
  have hmid : ∀ l7, AReaches (GenHttp.Prog env) (GenHttp.java_util_HashMap.«forEach».step (GenHttp.Prog env))
      (.b24 (.addr m) (.addr act) (.addr tb) (mc + 1#32) (.addr tb) (BitVec.ofNat 32 16) (BitVec.ofNat 32 (0 + idx)) l7)
      h (.returned none h1) := by
    intro l7
    rw [Nat.zero_add]
    simp only [AReaches, GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b24, Specs.JDKBuffer.sle_ofNat' 16 idx (by omega) (by omega),
      show decide (16 ≤ idx) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b27, Heap.withRArr, htb, hd, inBounds_ofNat idx 16 hidx (by omega),
      Bool.cond_true, show (BitVec.ofNat 32 idx : I32).toNat = idx by simp [BitVec.toNat_ofNat]; omega, hat]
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
    exact hrest _
  have hstart := fe_skip env (X := h) (mref := .addr m) (act := .addr act) (mc := mc + 1#32) htb hd (.returned none h1)
    idx 0 (by omega) (fun j hj1 hj2 => hnull j (by omega) (by omega)) hmid
  refine runs_interface_of_select hm rfl rfl (GenHttp.java_util_HashMap.«forEach».at_prog env) rfl ((GenHttp.java_util_HashMap.«forEach».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b0, show decide (Ref.addr act = Ref.null) = false by simp, Bool.not_false,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b6, Heap.withField, Heap.withObj, hm, mapAfter_4 mfs tb mc h7, RetTy.proj,
    show BitVec.sle (0#32 + 1#32 : I32) 0#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b9, Heap.withField, Heap.withObj, hm, mapAfter_2 mfs tb mc h7, RetTy.proj,
    show decide (Ref.addr tb = Ref.null) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b14, Heap.withField, Heap.withObj, hm, mapAfter_5 mfs tb mc h7, RetTy.proj,
    Heap.withArrLen, htb, hd]
  refine ARun.jump ?_
  exact hstart _

/-! ### `HttpHeaders.of(map, ACCEPT_ALL)` of a map with one entry -/

theorem Frame.toUpd {h h' : Heap} (f : Frame h h' h.size) : Upd h h' [] :=
  ⟨f.statics, f.done, f.strings, f.mirrors, f.grows, fun a ha _ => f.below a ha⟩

/-- What `headersOf` makes of a map with one entry: an `HttpHeaders` at `hh` whose `headers` is an
    `UnmodifiableMap` of a `TreeMap` with one entry, the name `k` with a `List12` of the value `v`. -/
def OneHeader (h : Heap) (hh k v : Nat) (x : Ref) : Prop :=
  ∃ um t en l : Nat, ∃ tfs ufs : Array Value,
    h.get? hh = some (.obj 11884 #[.ref (.addr um)]) ∧ h.get? um = some (.obj 3467 ufs) ∧
    ufs[0]? = some (.ref (.addr t)) ∧ h.get? t = some (.obj 3742 tfs) ∧ tfs[3]? = some (.ref (.addr en)) ∧
    tfs[4]? = some (.int 1#32) ∧ h.get? en = some (.obj 3745 (entryOf k l)) ∧
    h.get? l = some (.obj 3588 #[.ref (.addr v), .ref x])

/-- **`headersOf(map, ACCEPT_ALL)`** of a `HashMap` with one entry (as `addHeaderFromString` leaves
    it): a name `k` and a list of one value `v`, neither changed by `trim`. -/
theorem headersOf_one (env : Env) {h : Heap} {m e0 cmp noh filt tb node k ka VL va vs vva mo mt mu idx : Nat}
    {mfs ffs cfs : Array Value} {kd vd : Array I32} {varr : Array Ref} {mc hash vmc : I32} {x : Ref}
    (hR : OfReady h e0 cmp noh) (hU : h.started 12763 = true) (hM : h.started 2251 = true)
    (hI2 : h.started 11886 = true) (hA : h.started 3417 = true) (hIC : h.started 3582 = true)
    (h12 : h.started 3588 = true) (hAr : h.started 3424 = true) (hS : h.started 2322 = true) (hE : h.started 3745 = true)
    (hCo : h.started 3440 = true) (hUM : h.started 3467 = true)
    (hr : StringReady h) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hm : h.get? m = some (.obj 3539 (mapAfter mfs tb mc))) (h7 : 7 ≤ mfs.size)
    (htb : h.get? tb = some (.rarr (.cls 3548) ((Array.replicate 16 Ref.null).setIfInBounds idx (.addr node))))
    (hidx : idx < 16) (hn : h.get? node = some (.obj 3548 (nodeFields hash (.addr k) (.addr VL) .null)))
    (hk : StrFields h k ka 0#32 kd) (hk0 : 0 < kd.size) (hk1 : 32 < ubyte kd 0) (hk2 : 32 < ubyte kd (kd.size - 1))
    (hVL : h.get? VL = some (.obj 3417 (listOf vmc va 1))) (hva : h.get? va = some (.rarr (.cls 0) varr))
    (hv0 : varr[0]? = some (.addr vs)) (hv2 : 2 ≤ varr.size) (hvs : varr.size < 2 ^ 31)
    (hv : StrFields h vs vva 0#32 vd) (hvd0 : 0 < vd.size) (hvd1 : 32 < ubyte vd 0) (hvd2 : 32 < ubyte vd (vd.size - 1))
    (hX : EmptyIs h x) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo) (hmt : h.mirrors.lookup (.cls 3742) = some mt)
    (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    ∃ h' hh, Calls (GenHttp.Prog env) 11884 GenHttp.java_net_http_HttpHeaders.«headersOf».id [.ref (.addr m), .ref (.addr filt)] h
        (.returned (some (.ref (.addr hh))) h') ∧ Upd h h' [] ∧ OneHeader h' hh k vs x := by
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
  obtain ⟨H29, rl0, u29, s29, o29, e29, l29, -, -⟩ := lambda0_runs env (h := h28) (f := filt) (T := h18.size) (O := h.size)
    (NA := .addr h8.size) (k := k) (VL := VL) (tmc := 0#32) (tm := 0#32) (tfs := TF) (cmp := cmp)
    (by rw [u0_28.started]; simp [Heap.started, hhvs]) (by rw [u0_28.started]; exact hU) (by rw [u0_28.started]; exact hM)
    (by rw [u0_28.started]; exact hI2) (by rw [u0_28.started]; exact hA) (by rw [u0_28.started]; exact hIC)
    (by rw [u0_28.started]; exact h12) (by rw [u0_28.started]; exact hAr) (by rw [u0_28.started]; exact hS)
    (by rw [u0_28.started]; exact hE) hr28 (by rw [k28 filt (get?_lt hf)]; exact hf)
    (hk.upd u0_28 (by simp) (by simp)) hk0 hk1 hk2 (by rw [k28 VL (get?_lt hVL)]; exact hVL)
    (by rw [k28 va (get?_lt hva)]; exact hva) hv0 hv2 hvs (hv.upd u0_28 (by simp) (by simp)) hvd0 hvd1 hvd2
    hT28 hL28 (by have := get?_lt hVL; omega) ht28 (by rw [eTF]; rfl) (by rw [eTF]; rfl) (by rw [eTF]; rfl)
    (by rw [k28 cmp (get?_lt hc)]; exact hc)
    (by obtain ⟨ws, a1, a2⟩ := hX; exact ⟨ws, by rw [u0_28.staticsOf]; exact a1, a2⟩) (by rw [u0_28.mirrors]; exact hmo)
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

/-- **`HttpHeaders.of(map, ACCEPT_ALL)`** of a `HashMap` with one entry, a name with one value,
    neither changed by `trim`: an `HttpHeaders` with that one field. -/
theorem of_one (env : Env) {h : Heap} {m e0 cmp noh filt tb node k ka VL va vs vva mo mt mu idx : Nat}
    {mfs ffs cfs : Array Value} {kd vd : Array I32} {varr : Array Ref} {mc hash vmc : I32} {x : Ref}
    (hR : OfReady h e0 cmp noh) (hU : h.started 12763 = true) (hM : h.started 2251 = true)
    (hI2 : h.started 11886 = true) (hA : h.started 3417 = true) (hIC : h.started 3582 = true)
    (h12 : h.started 3588 = true) (hAr : h.started 3424 = true) (hS : h.started 2322 = true) (hE : h.started 3745 = true)
    (hCo : h.started 3440 = true) (hUM : h.started 3467 = true)
    (hr : StringReady h) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hm : h.get? m = some (.obj 3539 (mapAfter mfs tb mc))) (h7 : 7 ≤ mfs.size)
    (htb : h.get? tb = some (.rarr (.cls 3548) ((Array.replicate 16 Ref.null).setIfInBounds idx (.addr node))))
    (hidx : idx < 16) (hn : h.get? node = some (.obj 3548 (nodeFields hash (.addr k) (.addr VL) .null)))
    (hk : StrFields h k ka 0#32 kd) (hk0 : 0 < kd.size) (hk1 : 32 < ubyte kd 0) (hk2 : 32 < ubyte kd (kd.size - 1))
    (hVL : h.get? VL = some (.obj 3417 (listOf vmc va 1))) (hva : h.get? va = some (.rarr (.cls 0) varr))
    (hv0 : varr[0]? = some (.addr vs)) (hv2 : 2 ≤ varr.size) (hvs : varr.size < 2 ^ 31)
    (hv : StrFields h vs vva 0#32 vd) (hvd0 : 0 < vd.size) (hvd1 : 32 < ubyte vd 0) (hvd2 : 32 < ubyte vd (vd.size - 1))
    (hX : EmptyIs h x) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo) (hmt : h.mirrors.lookup (.cls 3742) = some mt)
    (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    ∃ h' hh, Calls (GenHttp.Prog env) 11884 GenHttp.java_net_http_HttpHeaders.«of».id [.ref (.addr m), .ref (.addr filt)] h
        (.returned (some (.ref (.addr hh))) h') ∧ Upd h h' [] ∧ OneHeader h' hh k vs x := by
  obtain ⟨h', hh, hrun, hu, ho⟩ := headersOf_one env hR hU hM hI2 hA hIC h12 hAr hS hE hCo hUM hr hf hc hm h7 htb hidx hn
    hk hk0 hk1 hk2 hVL hva hv0 hv2 hvs hv hvd0 hvd1 hvd2 hX hmo hmt hmu hne
  refine ⟨h', hh, ?_, hu, ho⟩
  obtain ⟨hvs', hhvs, _⟩ := hR.headers
  rw [GenHttp.java_net_http_HttpHeaders.«of».calls_iff env _ _ h (by simp [Heap.started, hhvs])]
  simp only [AReaches, GenHttp.java_net_http_HttpHeaders.«of».step, GenHttp.java_net_http_HttpHeaders.«of».step_b0]
  refine ARun.callRet (requireNonNull_runs env h m) rfl ?_
  refine ARun.callRet (requireNonNull_runs env h filt) rfl ?_
  exact ARun.callRet hrun rfl ARun.halt

end Specs.HttpHeadersOf
