/-
  Specs/HttpHeadEnd.lean — the end of a head without header fields (issue #16, stage 3c).

  NOT trusted.  After the status line, a CR LF (or an LF) ends the head: `maybeEndHeaders` makes
  the parser's headers `HttpHeaders.of(privateMap, ACCEPT_ALL)` of its map — here empty: the
  result is `HttpHeaders`' shared empty headers (`NO_HEADERS`) — drops the map and sets the
  state `FINISHED`.  From GenHttp's lifted bytecode of `maybeEndHeaders`, `HttpHeaders.of`,
  `headersOf` (a `TreeMap`, a `TreeSet` and an `ArrayList` it would fill, the lambda for
  `forEach`), `HashMap.forEach` on an empty map, `AbstractMap.isEmpty`, `TreeMap.size` and the
  constructors on the way.
-/
import Specs.HttpHeaderAdd
import GenHttp.Facts.java_net_http_HttpHeaders
import GenHttp.Facts.java_net_http_HttpHeaders_S__S_Indy_S_1
import GenHttp.Facts.java_util_TreeMap
import GenHttp.Facts.java_util_TreeSet
import GenHttp.Facts.java_util_AbstractMap
import GenHttp.Facts.java_util_AbstractSet
import GenHttp.Facts.java_util_Objects

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpHeadEnd

/-! ### Constructors: they write only the new object -/

theorem _root_.Specs.JDKString.Frame.mono {h h' : Heap} {n n' : Nat} (f : Frame h h' n) (hn : n' ≤ n) : Frame h h' n' :=
  ⟨f.statics, f.done, fun a ha => f.below a (by omega), f.grows, f.strings, f.mirrors⟩

theorem absCollInit_runs (env : Env) (h : Heap) (b : Nat) :
    Runs (GenHttp.Prog env) (.invoke (.special 16809) [.ref (.addr b)] h) (.returned none h) := by
  refine runs_special (GenHttp.java_util_AbstractCollection.«new».at_prog env) rfl
    ((GenHttp.java_util_AbstractCollection.«new».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_AbstractCollection.«new».step, GenHttp.java_util_AbstractCollection.«new».step_b0]
  exact ARun.callRet (objectInit_runs env h b) rfl ARun.halt

theorem absMapInit_runs (env : Env) (h : Heap) (b : Nat) :
    Runs (GenHttp.Prog env) (.invoke (.special 16931) [.ref (.addr b)] h) (.returned none h) := by
  refine runs_special (GenHttp.java_util_AbstractMap.«new».at_prog env) rfl
    ((GenHttp.java_util_AbstractMap.«new».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_AbstractMap.«new».step, GenHttp.java_util_AbstractMap.«new».step_b0]
  exact ARun.callRet (objectInit_runs env h b) rfl ARun.halt

theorem absSetInit_runs (env : Env) (h : Heap) (b : Nat) :
    Runs (GenHttp.Prog env) (.invoke (.special 16955) [.ref (.addr b)] h) (.returned none h) := by
  refine runs_special (GenHttp.java_util_AbstractSet.«new».at_prog env) rfl
    ((GenHttp.java_util_AbstractSet.«new».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_AbstractSet.«new».step, GenHttp.java_util_AbstractSet.«new».step_b0]
  exact ARun.callRet (absCollInit_runs env h b) rfl ARun.halt

/-- **`new TreeMap<>(comparator)`**'s constructor on the object `b`: `size` 0 (field 4),
    `modCount` 0 (5), the comparator (2). -/
theorem treeMapInit_runs (env : Env) {h : Heap} {b n : Nat} {fs : Array Value} (cmp : Ref)
    (hb : h.get? b = some (.obj 3742 fs)) (hn : n ≤ b) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special 19986) [.ref (.addr b), .ref cmp] h) (.returned none h') ∧
      Frame h h' n ∧ h'.size = h.size ∧
      h'.get? b = some (.obj 3742 (((fs.setIfInBounds 4 (.int 0#32)).setIfInBounds 5 (.int 0#32)).setIfInBounds 2 (.ref cmp))) := by
  have hbs := get?_lt hb
  refine ⟨((h.put b (.obj 3742 (fs.setIfInBounds 4 (.int 0#32)))).put b
      (.obj 3742 ((fs.setIfInBounds 4 (.int 0#32)).setIfInBounds 5 (.int 0#32)))).put b
      (.obj 3742 (((fs.setIfInBounds 4 (.int 0#32)).setIfInBounds 5 (.int 0#32)).setIfInBounds 2 (.ref cmp))),
    runs_special (GenHttp.java_util_TreeMap.«new_Ljava_util_Comparator_V».at_prog env) rfl
    ((GenHttp.java_util_TreeMap.«new_Ljava_util_Comparator_V».correct _ _ _ h _).2 ?_), ?_, ?_, ?_⟩
  · simp only [AReaches, GenHttp.java_util_TreeMap.«new_Ljava_util_Comparator_V».step,
      GenHttp.java_util_TreeMap.«new_Ljava_util_Comparator_V».step_b0]
    refine ARun.callRet (absMapInit_runs env h b) rfl ?_
    simp only [Heap.withObj, hb]
    rw [get?_put_self hbs]
    simp only []
    rw [get?_put_self (by rw [size_put]; exact hbs)]
    exact ARun.halt
  · exact ((Frame.put _ _ _ hn).trans (Frame.put _ _ _ hn)).trans (Frame.put _ _ _ hn)
  · simp [size_put]
  · exact get?_put_self (by simp only [size_put]; omega)

/-- `TreeSet(NavigableMap m)` on the object `b`: the map (field 0). -/
theorem treeSetInitNM_runs (env : Env) {h : Heap} {b n : Nat} {fs : Array Value} (m : Ref)
    (hb : h.get? b = some (.obj 3759 fs)) (hn : n ≤ b) :
    Runs (GenHttp.Prog env) (.invoke (.special 20051) [.ref (.addr b), .ref m] h)
      (.returned none (h.put b (.obj 3759 (fs.setIfInBounds 0 (.ref m))))) := by
  refine runs_special (GenHttp.java_util_TreeSet.«new_Ljava_util_NavigableMap_V».at_prog env) rfl
    ((GenHttp.java_util_TreeSet.«new_Ljava_util_NavigableMap_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_TreeSet.«new_Ljava_util_NavigableMap_V».step,
    GenHttp.java_util_TreeSet.«new_Ljava_util_NavigableMap_V».step_b0]
  refine ARun.callRet (absSetInit_runs env h b) rfl ?_
  simp only [Heap.withObj, hb]
  exact ARun.halt

/-- **`new TreeSet<>(comparator)`**'s constructor on the object `b`: a new `TreeMap` with the
    comparator under it.  Only `b` and the new map change. -/
theorem treeSetInitCmp_runs (env : Env) {h : Heap} {b n : Nat} {fs : Array Value} (cmp : Ref)
    (hb : h.get? b = some (.obj 3759 fs)) (hn : n ≤ b) (hT : h.started 3742 = true) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special 20050) [.ref (.addr b), .ref cmp] h) (.returned none h') ∧
      Frame h h' n ∧ h'.size = h.size + 1 := by
  have hbs := get?_lt hb
  obtain ⟨h1, hrun1, fr1, hs1, -⟩ := treeMapInit_runs env (h := h.alloc (.obj 3742 ((GenHttp.Prog env).fieldsOf 3742)))
    (n := h.size) cmp (get?_alloc_self _ _) (Nat.le_refl _)
  have hb1 : h1.get? b = some (.obj 3759 fs) := by
    rw [fr1.below b (by omega), get?_alloc_lt hbs]; exact hb
  refine ⟨h1.put b (.obj 3759 (fs.setIfInBounds 0 (.ref (.addr h.size)))),
    runs_special (GenHttp.java_util_TreeSet.«new_Ljava_util_Comparator_V».at_prog env) rfl
    ((GenHttp.java_util_TreeSet.«new_Ljava_util_Comparator_V».correct _ _ _ h _).2 ?_), ?_, ?_⟩
  · simp only [AReaches, GenHttp.java_util_TreeSet.«new_Ljava_util_Comparator_V».step,
      GenHttp.java_util_TreeSet.«new_Ljava_util_Comparator_V».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hT) ?_
    refine ARun.callRet hrun1 rfl ?_
    exact ARun.callRet (treeSetInitNM_runs env (n := n) _ hb1 hn) rfl ARun.halt
  · exact ((Frame.alloc h _ (by omega)).trans (fr1.mono (by omega))).trans (Frame.put _ _ _ hn)
  · rw [size_put, hs1, size_alloc]

/-- The lambda's object of `headersOf`'s `forEach` (class 11885, its four captured values). -/
theorem indy1Init_runs (env : Env) {h : Heap} {b n : Nat} {fs : Array Value} (l1 l2 l3 l4 : Ref)
    (hb : h.get? b = some (.obj 11885 fs)) (hn : n ≤ b) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special 66831) [.ref (.addr b), .ref l1, .ref l2, .ref l3, .ref l4] h)
      (.returned none h') ∧ Frame h h' n ∧ h'.size = h.size := by
  have hbs := get?_lt hb
  refine ⟨(((h.put b (.obj 11885 (fs.setIfInBounds 0 (.ref l1)))).put b
      (.obj 11885 ((fs.setIfInBounds 0 (.ref l1)).setIfInBounds 1 (.ref l2)))).put b
      (.obj 11885 (((fs.setIfInBounds 0 (.ref l1)).setIfInBounds 1 (.ref l2)).setIfInBounds 2 (.ref l3)))).put b
      (.obj 11885 ((((fs.setIfInBounds 0 (.ref l1)).setIfInBounds 1 (.ref l2)).setIfInBounds 2 (.ref l3)).setIfInBounds 3
        (.ref l4))),
    runs_special (GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«new».at_prog env) rfl
    ((GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«new».correct _ _ _ _ _ _ h _).2 ?_), ?_, ?_⟩
  · simp only [AReaches, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«new».step,
      GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«new».step_b0]
    refine ARun.callRet (objectInit_runs env h b) rfl ?_
    simp only [Heap.withObj, hb]
    rw [get?_put_self hbs]; simp only []
    rw [get?_put_self (by rw [size_put]; exact hbs)]; simp only []
    rw [get?_put_self (by rw [size_put, size_put]; exact hbs)]
    exact ARun.halt
  · exact (((Frame.put _ _ _ hn).trans (Frame.put _ _ _ hn)).trans (Frame.put _ _ _ hn)).trans (Frame.put _ _ _ hn)
  · simp [size_put]

theorem indy1Make_runs (env : Env) {h : Heap} (hI : h.started 11885 = true) (l1 l2 l3 l4 : Ref) :
    ∃ h', Calls (GenHttp.Prog env) 11885 GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«make».id
        [.ref l1, .ref l2, .ref l3, .ref l4] h (.returned (some (.ref (.addr h.size))) h') ∧
      Frame h h' h.size ∧ h'.size = h.size + 1 := by
  obtain ⟨h1, hr1, fr1, hs1⟩ := indy1Init_runs env (h := h.alloc (.obj 11885 ((GenHttp.Prog env).fieldsOf 11885)))
    (n := h.size) l1 l2 l3 l4 (get?_alloc_self _ _) (Nat.le_refl _)
  refine ⟨h1, ?_, (Frame.alloc h _ (Nat.le_refl _)).trans fr1, by rw [hs1, size_alloc]⟩
  rw [GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«make».calls_iff env _ _ _ _ h]
  simp only [AReaches, GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«make».step,
    GenHttp.java_net_http_HttpHeaders_S__S_Indy_S_1.«make».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hI) ?_
  exact ARun.callRet hr1 rfl ARun.halt

/-! ### `forEach` of an empty map, `isEmpty` of a new `TreeMap`, `requireNonNull` -/

/-- **`map.forEach(action)`** through the interface `Map`, on a `HashMap` of size 0: nothing. -/
theorem forEach_empty (env : Env) {h : Heap} {m a : Nat} {mfs : Array Value}
    (hm : h.get? m = some (.obj 3539 mfs)) (hm4 : mfs[4]? = some (.int 0#32)) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3636 19120) [.ref (.addr m), .ref (.addr a)] h) (.returned none h) := by
  refine runs_interface_of_select hm rfl rfl (GenHttp.java_util_HashMap.«forEach».at_prog env) rfl
    ((GenHttp.java_util_HashMap.«forEach».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b0,
    show decide (Ref.addr a = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b6, Heap.withField,
    Heap.withObj, hm, hm4, RetTy.proj, show BitVec.sle (0#32 : I32) 0#32 = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«forEach».step, GenHttp.java_util_HashMap.«forEach».step_b53]
  exact ARun.halt

/-- **`isEmpty()`** of a `TreeMap` of size 0 (field 4): true. -/
theorem isEmpty_tree (env : Env) {h : Heap} {t : Nat} {tfs : Array Value}
    (ht : h.get? t = some (.obj 3742 tfs)) (ht4 : tfs[4]? = some (.int 0#32)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 16941) [.ref (.addr t)] h) (.returned (some (.int (1#32 &&& 1#32))) h) := by
  refine runs_virtual_of_select ht rfl (GenHttp.java_util_AbstractMap.«isEmpty».at_prog env) rfl
    ((GenHttp.java_util_AbstractMap.«isEmpty».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_AbstractMap.«isEmpty».step, GenHttp.java_util_AbstractMap.«isEmpty».step_b0]
  have hsize : Runs (GenHttp.Prog env) (.invoke (.virtual 16946) [.ref (.addr t)] h) (.returned (some (.int 0#32)) h) := by
    refine runs_virtual_of_select ht rfl (GenHttp.java_util_TreeMap.«size».at_prog env) rfl
      ((GenHttp.java_util_TreeMap.«size».correct _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_TreeMap.«size».step, GenHttp.java_util_TreeMap.«size».step_b0, Heap.withField,
      Heap.withObj, ht, ht4, RetTy.proj]
    exact ARun.halt
  refine ARun.callRet hsize rfl ?_
  simp only [decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_AbstractMap.«isEmpty».step, GenHttp.java_util_AbstractMap.«isEmpty».step_b3]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_AbstractMap.«isEmpty».step, GenHttp.java_util_AbstractMap.«isEmpty».step_b6]
  exact ARun.halt

/-- **`Objects.requireNonNull(x)`** of an object: the object. -/
theorem requireNonNull_runs (env : Env) (h : Heap) (x : Nat) :
    Calls (GenHttp.Prog env) 3646 GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_Object_Ljava_lang_Object».id
      [.ref (.addr x)] h (.returned (some (.ref (.addr x))) h) := by
  rw [GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_Object_Ljava_lang_Object».calls_iff env _ h]
  simp only [AReaches, GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_Object_Ljava_lang_Object».step,
    GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_Object_Ljava_lang_Object».step_b0,
    show decide (Ref.addr x = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_Object_Ljava_lang_Object».step,
    GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_Object_Ljava_lang_Object».step_b6]
  exact ARun.halt

/-! ### `HttpHeaders.of` of an empty map -/

/-- What `headersOf` needs of the classes: `TreeMap`, `TreeSet`, `ArrayList` (its empty array),
    the lambda's class and `HttpHeaders` initialised; `String.CASE_INSENSITIVE_ORDER` (static 4
    of `String`) and `HttpHeaders.NO_HEADERS` (static 0) objects. -/
structure OfReady (h : Heap) (e0 cmp noh : Nat) : Prop where
  treeMap : h.started 3742 = true
  treeSet : h.started 3759 = true
  string : ∃ vs, h.staticsOf? 1 = some vs ∧ vs[4]? = some (.ref (.addr cmp))
  list : ListReady h e0
  lam : h.started 11885 = true
  headers : ∃ vs, h.staticsOf? 11884 = some vs ∧ vs[0]? = some (.ref (.addr noh))

theorem staticsOf_frame {h h' : Heap} {n : Nat} (f : Frame h h' n) (c : Nat) : h'.staticsOf? c = h.staticsOf? c := by
  simp [Heap.staticsOf?, f.statics]

theorem started_frame {h h' : Heap} {n : Nat} (f : Frame h h' n) (c : Nat) : h'.started c = h.started c :=
  started_of f.statics f.done c

theorem _root_.Specs.HttpHeaderMap.ListReady.frame {h h' : Heap} {e0 n : Nat} (hL : ListReady h e0) (f : Frame h h' n)
    (he : e0 < n) : ListReady h' e0 := by
  obtain ⟨ws, hw, hw3, he0⟩ := hL
  exact ⟨ws, by rw [staticsOf_frame f]; exact hw, hw3, by rw [f.below _ he]; exact he0⟩

/-- **`HttpHeaders.headersOf(map, filter)`** of an empty `HashMap`: `NO_HEADERS`; only new
    objects are written. -/
theorem headersOf_empty (env : Env) {h : Heap} {m e0 cmp noh : Nat} {mfs : Array Value} (filter : Ref)
    (hR : OfReady h e0 cmp noh) (hm : h.get? m = some (.obj 3539 mfs)) (hm4 : mfs[4]? = some (.int 0#32)) :
    ∃ h', Calls (GenHttp.Prog env) 11884 GenHttp.java_net_http_HttpHeaders.«headersOf».id [.ref (.addr m), .ref filter] h
        (.returned (some (.ref (.addr noh))) h') ∧ Frame h h' h.size := by
  obtain ⟨hTM, hTS, ⟨svs, hsvs, hcmp⟩, hL, hLam, ⟨hvs, hhvs, hnoh⟩⟩ := hR
  have hms := get?_lt hm
  -- the TreeMap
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
  -- the ArrayList
  have he0s : e0 < h.size := by obtain ⟨_, _, _, he0⟩ := hL; exact get?_lt he0
  have hL18 : ListReady h18 e0 := (hL.frame f8' he0s).frame f18' (by rw [s8']; omega)
  have r24 := arrayListInit_runs env (h := h18.alloc (.obj 3417 ((GenHttp.Prog env).fieldsOf 3417))) (b := h18.size)
    (hL18.frame (Frame.alloc h18 _ (Nat.le_refl _)) (by rw [s18']; omega)) (get?_alloc_self _ _)
  obtain ⟨h24, e24⟩ : ∃ x, x = ((h18.alloc (.obj 3417 ((GenHttp.Prog env).fieldsOf 3417))).put h18.size
      (.obj 3417 (((GenHttp.Prog env).fieldsOf 3417).setIfInBounds 0 (.int 0#32)))).put h18.size
      (.obj 3417 ((((GenHttp.Prog env).fieldsOf 3417).setIfInBounds 0 (.int 0#32)).setIfInBounds 1 (.ref (.addr e0)))) :=
    ⟨_, rfl⟩
  rw [← e24] at r24
  have f24 : Frame h18 h24 h18.size := by
    rw [e24]; exact ((Frame.alloc h18 _ (Nat.le_refl _)).trans (Frame.put _ _ _ (Nat.le_refl _))).trans
      (Frame.put _ _ _ (Nat.le_refl _))
  have s24 : h24.size = h.size + 4 := by rw [e24, size_put, size_put, size_alloc, s18']
  -- the lambda's object
  have hLam24 : h24.started 11885 = true := by
    rw [started_frame f24, started_frame f18', started_frame f8']; exact hLam
  obtain ⟨h28, r28, f28, s28⟩ := indy1Make_runs env hLam24 filter (.addr h18.size) (.addr h.size) (.addr h8.size)
  -- what has not changed below the new objects
  have k28 : ∀ x, x < h8.size → h28.get? x = h8.get? x := by
    intro x hx
    rw [f28.below x (by rw [s24]; rw [s8'] at hx; omega), f24.below x (by rw [s18']; rw [s8'] at hx; omega),
      f18'.below x hx]
  have hm28 : h28.get? m = some (.obj 3539 mfs) := by
    rw [k28 m (by rw [s8']; omega), f8'.below m hms]; exact hm
  obtain ⟨TF, eTF⟩ : ∃ x : Array Value, x = ((((GenHttp.Prog env).fieldsOf 3742).setIfInBounds 4 (.int 0#32)).setIfInBounds 5
      (.int 0#32)).setIfInBounds 2 (.ref (.addr cmp)) := ⟨_, rfl⟩
  rw [← eTF] at t8
  have ht28 : h28.get? h.size = some (.obj 3742 TF) := by
    rw [k28 h.size (by rw [s8']; omega)]; exact t8
  have ht4 : TF[4]? = some (.int 0#32) := by rw [eTF]; rfl
  have hst28 : h28.staticsOf? 11884 = some hvs := by
    rw [staticsOf_frame f28, staticsOf_frame f24, staticsOf_frame f18', staticsOf_frame f8']; exact hhvs
  refine ⟨h28, ?_, ?_⟩
  · rw [GenHttp.java_net_http_HttpHeaders.«headersOf».calls_iff env _ _ h (by simp [Heap.started, hhvs])]
    simp only [AReaches, GenHttp.java_net_http_HttpHeaders.«headersOf».step, GenHttp.java_net_http_HttpHeaders.«headersOf».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hTM) ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [started_frame (Frame.alloc h _ (Nat.le_refl _))]; simp [Heap.started, hsvs])) ?_
    simp only [Heap.withStatic, Heap.withStatics, show (h.alloc (.obj 3742 ((GenHttp.Prog env).fieldsOf 3742))).staticsOf? 1
      = some svs from hsvs, hcmp, RetTy.proj]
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
    refine ARun.callRet (show Calls _ _ _ [.ref filter, .ref (.addr h18.size), .ref (.addr h.size), .ref (.addr (h.size + 1))] h24 _
      by rw [← s8']; exact r28) rfl ?_
    refine ARun.callRet (forEach_empty env (a := h24.size) hm28 hm4) rfl ?_
    refine ARun.callRet (isEmpty_tree env ht28 ht4) rfl ?_
    simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_net_http_HttpHeaders.«headersOf».step, GenHttp.java_net_http_HttpHeaders.«headersOf».step_b24]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst28])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst28, hnoh, RetTy.proj]
    refine ARun.jump ?_
    simp only [GenHttp.java_net_http_HttpHeaders.«headersOf».step, GenHttp.java_net_http_HttpHeaders.«headersOf».step_b31]
    exact ARun.halt
  · exact ((f8'.trans (f18'.mono (by rw [s8']; omega))).trans (f24.mono (by rw [s18']; omega))).trans
      (f28.mono (by rw [s24]; omega))

/-- **`HttpHeaders.of(map, filter)`** of an empty `HashMap`: `NO_HEADERS`. -/
theorem of_empty (env : Env) {h : Heap} {m e0 cmp noh filt : Nat} {mfs : Array Value}
    (hR : OfReady h e0 cmp noh) (hm : h.get? m = some (.obj 3539 mfs)) (hm4 : mfs[4]? = some (.int 0#32)) :
    ∃ h', Calls (GenHttp.Prog env) 11884 GenHttp.java_net_http_HttpHeaders.«of».id [.ref (.addr m), .ref (.addr filt)] h
        (.returned (some (.ref (.addr noh))) h') ∧ Frame h h' h.size := by
  obtain ⟨h', hrun, hfr⟩ := headersOf_empty env (.addr filt) hR hm hm4
  refine ⟨h', ?_, hfr⟩
  obtain ⟨hvs, hhvs, _⟩ := hR.headers
  rw [GenHttp.java_net_http_HttpHeaders.«of».calls_iff env _ _ h (by simp [Heap.started, hhvs])]
  simp only [AReaches, GenHttp.java_net_http_HttpHeaders.«of».step, GenHttp.java_net_http_HttpHeaders.«of».step_b0]
  refine ARun.callRet (requireNonNull_runs env h m) rfl ?_
  refine ARun.callRet (requireNonNull_runs env h filt) rfl ?_
  exact ARun.callRet hrun rfl ARun.halt

/-! ### `maybeEndHeaders(input)`: the end of a head without header fields -/

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`maybeEndHeaders(input)`** in state `STATUS_LINE_END_CR` (static 5 of `State`, not
    `STATUS_LINE_END_LF`, static 6), on an LF, with the parser's map empty: the parser's
    headers (field 3) are `NO_HEADERS` (`HttpHeaders.of(privateMap, ACCEPT_ALL)`), its map (4)
    null, its state (6) `FINISHED` (static 12); the buffer moves past the LF. -/
theorem maybeEndHeaders_crlf (env : Env) {h : Heap} {p sbA m b hb e0 cmp noh filt : Nat} {pfs vs mfs fs us : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {x y fin : Ref}
    (hP : Parser h p sbA pfs S MAX vs) (hp4 : pfs[4]? = some (.ref (.addr m))) (hp6 : pfs[6]? = some (.ref x))
    (hx : vs[5]? = some (.ref x)) (hy : vs[6]? = some (.ref y)) (hxy : x ≠ y) (hfin : vs[12]? = some (.ref fin))
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hR : OfReady h e0 cmp noh) (hm : h.get? m = some (.obj 3539 mfs)) (hm4 : mfs[4]? = some (.int 0#32))
    (hB : Specs.JDKBuffer.BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 10)
    (hne : p ≠ b ∧ m ≠ b) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special «maybeEndHeaders».id) [.ref (.addr p), .ref (.addr b)] h)
        (.returned none h') ∧
      h'.get? p = some (.obj 12176 (((pfs.setIfInBounds 3 (.ref (.addr noh))).setIfInBounds 4 (.ref .null)).setIfInBounds 6
        (.ref fin))) ∧ (∃ fs', Specs.JDKBuffer.BufAt h' b hb fs' (pos + 1) lim off data) ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → h'.get? a = h.get? a) ∧ h'.statics = h.statics ∧ h'.done = h.done := by
  obtain ⟨n1, n2⟩ := hne
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  -- (1) the LF
  obtain ⟨h1, e1⟩ : ∃ x, x = Specs.JDKBuffer.advanced h b fs pos := ⟨_, rfl⟩
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [e1, Specs.JDKBuffer.advanced, get?_put_ne n1]; exact hP.obj
  have h1m : h1.get? m = some (.obj 3539 mfs) := by rw [e1, Specs.JDKBuffer.advanced, get?_put_ne n2]; exact hm
  have f1 : Frame h h1 b := by rw [e1]; exact Frame.put _ _ _ (Nat.le_refl _)
  have hR1 : OfReady h1 e0 cmp noh := by
    obtain ⟨a1, a2, ⟨svs, hsvs, hcmp⟩, hL, a5, ⟨hvs, hhvs, hnoh⟩⟩ := hR
    obtain ⟨lws, hlw, hlw3, he0⟩ := hL
    have ne0b : e0 ≠ b := by intro e; rw [e, hB.obj] at he0; cases he0
    refine ⟨by rw [e1]; exact a1, by rw [e1]; exact a2, ⟨svs, by rw [e1]; exact hsvs, hcmp⟩,
      ⟨lws, by rw [e1]; exact hlw, hlw3, by rw [e1, Specs.JDKBuffer.advanced, get?_put_ne ne0b]; exact he0⟩,
      by rw [e1]; exact a5, ⟨hvs, by rw [e1]; exact hhvs, hnoh⟩⟩
  -- (2) the headers
  obtain ⟨h9, rof, f9⟩ := of_empty env (filt := filt) hR1 h1m hm4
  have h9p : h9.get? p = some (.obj 12176 pfs) := by rw [f9.below p (by rw [e1, size_put]; exact get?_lt hP.obj)]; exact h1p
  have hps9 : p < h9.size := get?_lt h9p
  have h9st : h9.staticsOf? 12181 = some vs := by rw [staticsOf_frame f9, e1]; exact hP.st
  have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
  refine ⟨((h9.put p (.obj 12176 (pfs.setIfInBounds 3 (.ref (.addr noh))))).put p
      (.obj 12176 ((pfs.setIfInBounds 3 (.ref (.addr noh))).setIfInBounds 4 (.ref .null)))).put p
      (.obj 12176 (((pfs.setIfInBounds 3 (.ref (.addr noh))).setIfInBounds 4 (.ref .null)).setIfInBounds 6 (.ref fin))),
    ?_, get?_put_self (by rw [size_put, size_put]; exact hps9), ?_, ?_, ?_, ?_⟩
  · refine runs_special («maybeEndHeaders».at_prog env) rfl ((«maybeEndHeaders».correct _ _ _ h _).2 ?_)
    simp only [AReaches, «maybeEndHeaders».step, «maybeEndHeaders».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeEndHeaders».step, «maybeEndHeaders».step_b14]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeEndHeaders».step, «maybeEndHeaders».step_b24, Heap.withField, Heap.withObj, hP.obj, hp6, RetTy.proj]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hP.st])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hP.st, hy, RetTy.proj, show decide (x = y) = false by simp [hxy],
      Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«maybeEndHeaders».step, «maybeEndHeaders».step_b30]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    rw [hc, ← e1]
    refine ARun.jump ?_
    simp only [«maybeEndHeaders».step, «maybeEndHeaders».step_b33,
      show decide (BitVec.ofNat 32 10 = 10#32) = true by decide, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    have hU1 : h1.staticsOf? 12763 = some us := by rw [e1]; exact hU
    simp only [«maybeEndHeaders».step, «maybeEndHeaders».step_b37, Heap.withField, Heap.withObj, h1p, hp4, RetTy.proj]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hU1])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hU1, hU10, RetTy.proj]
    refine ARun.callRet rof rfl ?_
    simp only [Heap.withObj, h9p]
    rw [get?_put_self hps9]
    simp only []
    have hst11 : ((h9.put p (.obj 12176 (pfs.setIfInBounds 3 (.ref (.addr noh))))).put p
        (.obj 12176 ((pfs.setIfInBounds 3 (.ref (.addr noh))).setIfInBounds 4 (.ref .null)))).staticsOf? 12181 = some vs :=
      h9st
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst11])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst11, hfin, RetTy.proj, Heap.withObj]
    rw [get?_put_self (by rw [size_put]; exact hps9)]
    refine ARun.jump ?_
    simp only [«maybeEndHeaders».step, «maybeEndHeaders».step_b61]
    exact ARun.halt
  · refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [get?_put_ne (Ne.symm n1), get?_put_ne (Ne.symm n1), get?_put_ne (Ne.symm n1),
        f9.below b (by rw [e1, size_put]; exact get?_lt hB.obj), e1]
    · rw [get?_put_ne (Ne.symm nphb), get?_put_ne (Ne.symm nphb), get?_put_ne (Ne.symm nphb),
        f9.below hb (by rw [e1, size_put]; exact get?_lt hB.fdata), e1]
  · intro a ha hap hab
    rw [get?_put_ne hap, get?_put_ne hap, get?_put_ne hap, f9.below a (by rw [e1, size_put]; exact ha), e1,
      Specs.JDKBuffer.advanced, get?_put_ne hab]
  · simp only [Heap.put]; rw [f9.statics, e1]; rfl
  · simp only [Heap.put]; rw [f9.done, e1]; rfl

end Specs.HttpHeadEnd
