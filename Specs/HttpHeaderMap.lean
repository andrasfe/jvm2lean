/-
  Specs/HttpHeaderMap.lean — a header field goes into the parser's map (issue #16, stage 3b).

  NOT trusted.  `addHeaderFromString` puts the value under the name, in lower case, into a
  `HashMap<String, List<String>>` (`computeIfAbsent(name, k -> new ArrayList<>()).add(value)`).
  The map files the name by its hash code: here `String.hashCode` of a `LATIN1` string, from the
  lifted bytecode of GenHttp (`String.hashCode`, `StringLatin1.hashCode`,
  `ArraysSupport.hashCodeOfUnsigned`, `vectorizedHashCode`, `unsignedHashCode`,
  `Byte.toUnsignedInt`): `s[0]*31^(n-1) + ... + s[n-1]`, in 32-bit arithmetic (`hashFrom`), as
  the javadoc of `String.hashCode` says.
-/
import Specs.HttpHeaderField
import GenHttp.Facts.jdk_internal_util_ArraysSupport
import GenHttp.Facts.java_lang_Byte
import GenHttp.Facts.java_util_AbstractCollection
import GenHttp.Facts.java_util_AbstractList
import GenHttp.Facts.java_util_ArrayList
import GenHttp.Facts.java_lang_Math
import GenHttp.Facts.java_util_HashMap
import GenHttp.Facts.java_util_HashMap_S_Node
import GenHttp.Facts.jdk_internal_net_http_Http1HeaderParser_S__S_Indy_S_4

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderField

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpHeaderMap

/-- The hash code of the characters `u`, from `r` on: `31 * r + c` for each. -/
def hashFrom (r : I32) (u : List Nat) : I32 := u.foldl (fun r c => 31#32 * r + BitVec.ofNat 32 c) r

theorem lineFrom_cons (data : Array I32) (i k : Nat) :
    lineFrom data i (k + 1) = ubyte data i :: lineFrom data (i + 1) k := by
  simp only [lineFrom, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left; intro j _; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]

/-- **`Byte.toUnsignedInt(b)`**: the unsigned value of the byte. -/
theorem toUnsignedInt_runs (env : Env) {h : Heap} (hB : h.started 2180 = true) (x : I32) :
    Calls (GenHttp.Prog env) 2180 GenHttp.java_lang_Byte.«toUnsignedInt».id [.int x] h
      (.returned (some (.int (BitVec.ofNat 32 (x.toNat % 256)))) h) := by
  rw [GenHttp.java_lang_Byte.«toUnsignedInt».calls_iff env _ h hB]
  simp only [AReaches, GenHttp.java_lang_Byte.«toUnsignedInt».step, GenHttp.java_lang_Byte.«toUnsignedInt».step_b0, and255]
  exact ARun.halt

open GenHttp.jdk_internal_util_ArraysSupport in
/-- The loop of `unsignedHashCode` (blocks `b6` to `b9`): from index `i`, with `k` bytes left,
    the hash code goes on over them. -/
theorem unsigned_loop (env : Env) {h : Heap} {va : Nat} {data : Array I32} (hB : h.started 2180 = true)
    (harr : h.get? va = some (.iarr .byte data)) (hs : data.size < 2 ^ 31) (fr len : I32) :
    ∀ k i (r : I32), i + k = data.size →
      AReaches (GenHttp.Prog env) («unsignedHashCode».step (GenHttp.Prog env))
        (.b6 r (.addr va) fr len (BitVec.ofNat 32 data.size) (BitVec.ofNat 32 i)) h
        (.returned (some (.int (hashFrom r (lineFrom data i k)))) h) := by
  intro k
  induction k with
  | zero =>
    intro i r hi
    simp only [Nat.add_zero] at hi
    rw [hi]
    simp only [AReaches, «unsignedHashCode».step, «unsignedHashCode».step_b6, Specs.JDKBuffer.sle_ofNat' _ _ hs hs,
      Nat.le_refl, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«unsignedHashCode».step, «unsignedHashCode».step_b20, lineFrom, List.range_zero, List.map_nil, hashFrom,
      List.foldl_nil]
    exact ARun.halt
  | succ k ih =>
    intro i r hi
    simp only [AReaches, «unsignedHashCode».step, «unsignedHashCode».step_b6,
      Specs.JDKBuffer.sle_ofNat' data.size i hs (by omega), show decide (data.size ≤ i) = false by simp; omega,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«unsignedHashCode».step, «unsignedHashCode».step_b9, Heap.withIArr, harr, isByteKind, Bool.cond_true,
      inBounds_ofNat i data.size (by omega) hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega)]
    refine ARun.callRet (toUnsignedInt_runs env hB _) rfl ?_
    rw [lineFrom_cons, show hashFrom r (ubyte data i :: lineFrom data (i + 1) k) =
      hashFrom (31#32 * r + BitVec.ofNat 32 (ubyte data i)) (lineFrom data (i + 1) k) from rfl,
      Specs.JDKBuffer.ofNat_add]
    exact ARun.jump (ih (i + 1) _ (by omega))

open GenHttp.jdk_internal_util_ArraysSupport in
/-- **`ArraysSupport.hashCodeOfUnsigned(value, 0, n, 0)`** of a whole byte array: the hash code of
    its bytes, unsigned. -/
theorem hashCodeOfUnsigned_runs (env : Env) {h : Heap} {va : Nat} {data : Array I32} (hA : h.started 5452 = true)
    (hB : h.started 2180 = true) (harr : h.get? va = some (.iarr .byte data)) (hs : data.size < 2 ^ 31) :
    Calls (GenHttp.Prog env) 5452 «hashCodeOfUnsigned».id
      [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 data.size), .int 0#32] h
      (.returned (some (.int (hashFrom 0#32 (lineFrom data 0 data.size)))) h) := by
  rw [«hashCodeOfUnsigned».calls_iff env _ _ _ _ h hA]
  simp only [AReaches, «hashCodeOfUnsigned».step, «hashCodeOfUnsigned».step_b0]
  by_cases h0 : data.size = 0
  · rw [h0]
    simp only [show decide (BitVec.ofNat 32 0 = 0#32) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«hashCodeOfUnsigned».step, «hashCodeOfUnsigned».step_b2]
    refine ARun.jump ?_
    simp only [«hashCodeOfUnsigned».step, «hashCodeOfUnsigned».step_b19, lineFrom, List.range_zero, List.map_nil,
      hashFrom, List.foldl_nil]
    exact ARun.halt
  have hn0 : decide (BitVec.ofNat 32 data.size = 0#32) = false := by
    apply decide_eq_false; intro e; have := ofNat32_inj (by omega) (by omega) e; omega
  simp only [hn0, Bool.cond_false]
  by_cases h1 : data.size = 1
  · have hl : lineFrom data 0 data.size = [ubyte data 0] := by rw [h1]; rfl
    rw [hl]
    simp only [h1, show decide (BitVec.ofNat 32 1 = 1#32) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«hashCodeOfUnsigned».step, «hashCodeOfUnsigned».step_b4, Heap.withIArr, harr, isByteKind, Bool.cond_true,
      inBounds_ofNat 0 data.size (by omega) hs, show (0#32 : I32).toNat = 0 from rfl]
    refine ARun.callRet (toUnsignedInt_runs env hB _) rfl ?_
    refine ARun.jump ?_
    simp only [«hashCodeOfUnsigned».step, «hashCodeOfUnsigned».step_b19]
    exact ARun.halt
  have hn1 : decide (BitVec.ofNat 32 data.size = 1#32) = false := by
    apply decide_eq_false; intro e; have := ofNat32_inj (by omega) (by omega) e; omega
  simp only [hn1, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«hashCodeOfUnsigned».step, «hashCodeOfUnsigned».step_b13]
  have hu : Calls (GenHttp.Prog env) 5452 «unsignedHashCode».id
      [.int 0#32, .ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 data.size)] h
      (.returned (some (.int (hashFrom 0#32 (lineFrom data 0 data.size)))) h) := by
    rw [«unsignedHashCode».calls_iff env _ _ _ _ h hA]
    simp only [AReaches, «unsignedHashCode».step, «unsignedHashCode».step_b0, show (0#32 : I32) = BitVec.ofNat 32 0 from rfl,
      Specs.JDKBuffer.ofNat_add, Nat.zero_add]
    exact ARun.jump (unsigned_loop env hB harr hs _ _ data.size 0 _ (by omega))
  have hv : Calls (GenHttp.Prog env) 5452 «vectorizedHashCode».id
      [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 data.size), .int 0#32, .int 4#32] h
      (.returned (some (.int (hashFrom 0#32 (lineFrom data 0 data.size)))) h) := by
    rw [«vectorizedHashCode».calls_iff env _ _ _ _ _ h hA]
    simp only [AReaches, «vectorizedHashCode».step, «vectorizedHashCode».step_b0, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«vectorizedHashCode».step, «vectorizedHashCode».step_b2, Heap.withAssignable, Heap.tyOf?, harr]
    simp only [show (GenHttp.Prog env).subTy (.arr (.prim .byte)) (.arr (.prim .byte)) = true from rfl, Bool.cond_true]
    refine ARun.callRet hu rfl ?_
    refine ARun.jump ?_
    simp only [«vectorizedHashCode».step, «vectorizedHashCode».step_b59]
    exact ARun.halt
  refine ARun.callRet hv rfl ?_
  refine ARun.jump ?_
  simp only [«hashCodeOfUnsigned».step, «hashCodeOfUnsigned».step_b19]
  exact ARun.halt

/-- **`StringLatin1.hashCode(value)`**: the hash code of the bytes, unsigned. -/
theorem latin1Hash_runs (env : Env) {h : Heap} {va : Nat} {data : Array I32} (hr : StringReady h)
    (hA : h.started 5452 = true) (hB : h.started 2180 = true) (harr : h.get? va = some (.iarr .byte data))
    (hs : data.size < 2 ^ 31) :
    Calls (GenHttp.Prog env) 2318 GenHttp.java_lang_StringLatin1.«hashCode».id [.ref (.addr va)] h
      (.returned (some (.int (hashFrom 0#32 (lineFrom data 0 data.size)))) h) := by
  rw [GenHttp.java_lang_StringLatin1.«hashCode».calls_iff env _ h hr.latin1]
  simp only [AReaches, GenHttp.java_lang_StringLatin1.«hashCode».step, GenHttp.java_lang_StringLatin1.«hashCode».step_b0,
    Heap.withArrLen, harr]
  exact ARun.callRet (hashCodeOfUnsigned_runs env hA hB harr hs) rfl ARun.halt

/-- The string object once `hashCode` has kept its hash code `H` (field 2), or that it is zero
    (field 3). -/
def hashed (fs : Array Value) (H : I32) : Array Value :=
  bif decide (H = 0#32) then fs.setIfInBounds 3 (.int (1#32 &&& 1#32)) else fs.setIfInBounds 2 (.int H)

/-- **`String.hashCode()`** of a `LATIN1` string that has not computed it yet (`hash` 0,
    `hashIsZero` false): the hash code of its bytes, which the string then keeps. -/
theorem hashCode_fresh (env : Env) {h : Heap} {a va : Nat} {data : Array I32} {fs : Array Value}
    (hr : StringReady h) (hA : h.started 5452 = true) (hB : h.started 2180 = true)
    (hf : StrFields h a va 0#32 data) (hobj : h.get? a = some (.obj 1 fs))
    (h2 : fs[2]? = some (.int 0#32)) (h3 : fs[3]? = some (.int 0#32))
    (g : Nat) (hg : (GenHttp.Prog env).select 1 g = some GenHttp.java_lang_String.«hashCode».id) :
    Runs (GenHttp.Prog env) (.invoke (.virtual g) [.ref (.addr a)] h)
      (.returned (some (.int (hashFrom 0#32 (lineFrom data 0 data.size))))
        (h.put a (.obj 1 (hashed fs (hashFrom 0#32 (lineFrom data 0 data.size)))))) := by
  obtain ⟨fs', hobj', h0, _⟩ := hf.obj
  rw [hobj] at hobj'; cases hobj'
  refine runs_virtual_of_select hobj hg (GenHttp.java_lang_String.«hashCode».at_prog env) rfl
    ((GenHttp.java_lang_String.«hashCode».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_String.«hashCode».step, GenHttp.java_lang_String.«hashCode».step_b0,
    Heap.withField, Heap.withObj, hobj, h2, RetTy.proj, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«hashCode».step, GenHttp.java_lang_String.«hashCode».step_b5,
    Heap.withField, Heap.withObj, hobj, h3, RetTy.proj, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«hashCode».step, GenHttp.java_lang_String.«hashCode».step_b8]
  refine ARun.callRet (isLatin1_runs (strProg_http env) hr hf) rfl ?_
  simp only [decide_true, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«hashCode».step, GenHttp.java_lang_String.«hashCode».step_b11,
    Heap.withField, Heap.withObj, hobj, h0, RetTy.proj]
  refine ARun.callRet (latin1Hash_runs env hr hA hB hf.arr hf.small) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«hashCode».step, GenHttp.java_lang_String.«hashCode».step_b18]
  generalize hashFrom 0#32 (lineFrom data 0 data.size) = H
  by_cases hH : H = 0#32
  · subst hH
    simp only [decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_String.«hashCode».step, GenHttp.java_lang_String.«hashCode».step_b21,
      Heap.withObj, hobj]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_String.«hashCode».step, GenHttp.java_lang_String.«hashCode».step_b28, hashed,
      decide_true, Bool.cond_true]
    exact ARun.halt
  · simp only [hH, decide_false, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_String.«hashCode».step, GenHttp.java_lang_String.«hashCode».step_b25,
      Heap.withObj, hobj]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_String.«hashCode».step, GenHttp.java_lang_String.«hashCode».step_b28, hashed, hH,
      decide_false, Bool.cond_false]
    exact ARun.halt

/-! ### `new ArrayList<>()` -/

/-- `Object()`: GenHttp's `Object.<init>` is `return`. -/
theorem objectInit_runs (env : Env) (h : Heap) (b : Nat) :
    Runs (GenHttp.Prog env) (.invoke (.special 9330) [.ref (.addr b)] h) (.returned none h) :=
  runs_special (m := GenHttp.java_lang_Object.«new».method) rfl rfl ⟨1, rfl⟩

/-- `ArrayList`'s shared empty array (`DEFAULTCAPACITY_EMPTY_ELEMENTDATA`, static 3), an `Object[0]`. -/
def ListReady (h : Heap) (e0 : Nat) : Prop :=
  ∃ ws, h.staticsOf? 3417 = some ws ∧ ws[3]? = some (.ref (.addr e0)) ∧ h.get? e0 = some (.rarr (.cls 0) #[])

/-- **`new ArrayList<>()`**'s constructor on a fresh object `b` (fields `modCount`, `elementData`,
    `size`): the list is empty, on the shared empty array. -/
theorem arrayListInit_runs (env : Env) {h : Heap} {b e0 : Nat} {fs : Array Value} (hL : ListReady h e0)
    (hb : h.get? b = some (.obj 3417 fs)) :
    Runs (GenHttp.Prog env) (.invoke (.special 17102) [.ref (.addr b)] h)
      (.returned none ((h.put b (.obj 3417 (fs.setIfInBounds 0 (.int 0#32)))).put b
        (.obj 3417 ((fs.setIfInBounds 0 (.int 0#32)).setIfInBounds 1 (.ref (.addr e0)))))) := by
  obtain ⟨ws, hsw, hw3, _⟩ := hL
  have hcoll : Runs (GenHttp.Prog env) (.invoke (.special 16809) [.ref (.addr b)] h) (.returned none h) := by
    refine runs_special (GenHttp.java_util_AbstractCollection.«new».at_prog env) rfl
      ((GenHttp.java_util_AbstractCollection.«new».correct _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_AbstractCollection.«new».step, GenHttp.java_util_AbstractCollection.«new».step_b0]
    exact ARun.callRet (objectInit_runs env h b) rfl ARun.halt
  have hlist : Runs (GenHttp.Prog env) (.invoke (.special 16877) [.ref (.addr b)] h)
      (.returned none (h.put b (.obj 3417 (fs.setIfInBounds 0 (.int 0#32))))) := by
    refine runs_special (GenHttp.java_util_AbstractList.«new».at_prog env) rfl
      ((GenHttp.java_util_AbstractList.«new».correct _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_AbstractList.«new».step, GenHttp.java_util_AbstractList.«new».step_b0]
    refine ARun.callRet hcoll rfl ?_
    simp only [Heap.withObj, hb]
    exact ARun.halt
  refine runs_special (GenHttp.java_util_ArrayList.«new__V».at_prog env) rfl
    ((GenHttp.java_util_ArrayList.«new__V».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«new__V».step, GenHttp.java_util_ArrayList.«new__V».step_b0]
  refine ARun.callRet hlist rfl ?_
  have hsw1 : (h.put b (.obj 3417 (fs.setIfInBounds 0 (.int 0#32)))).staticsOf? 3417 = some ws := hsw
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsw1])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsw1, hw3, RetTy.proj, Heap.withObj,
    get?_put_self (get?_lt hb)]
  exact ARun.halt

/-- The heap with a new empty `ArrayList` at its end. -/
def withNewList (h : Heap) (e0 : Nat) : Heap :=
  ((h.alloc (.obj 3417 #[.int 0#32, .ref .null, .int 0#32])).put h.size
    (.obj 3417 (#[Value.int 0#32, .ref .null, .int 0#32].setIfInBounds 0 (.int 0#32)))).put h.size
    (.obj 3417 ((#[Value.int 0#32, .ref .null, .int 0#32].setIfInBounds 0 (.int 0#32)).setIfInBounds 1 (.ref (.addr e0))))

theorem withNewList_get (h : Heap) (e0 : Nat) :
    (withNewList h e0).get? h.size = some (.obj 3417 #[.int 0#32, .ref (.addr e0), .int 0#32]) := by
  simp only [withNewList]
  rw [get?_put_self (by rw [size_put, size_alloc]; omega)]
  rfl

theorem withNewList_frame (h : Heap) (e0 : Nat) : Frame h (withNewList h e0) h.size ∧ (withNewList h e0).size = h.size + 1 := by
  refine ⟨((Frame.alloc h _ (Nat.le_refl _)).trans (Frame.put _ _ _ (Nat.le_refl _))).trans (Frame.put _ _ _ (Nat.le_refl _)), ?_⟩
  simp only [withNewList, size_put, size_alloc]

/-- **The lambda `k -> new ArrayList<>()`** of `addHeaderFromString`: a new empty list. -/
theorem newList_runs (env : Env) {h : Heap} {e0 : Nat} (hP : h.started 12176 = true) (hL : ListReady h e0) (k : Ref) :
    Calls (GenHttp.Prog env) 12176 GenHttp.jdk_internal_net_http_Http1HeaderParser.«lambda_S_addHeaderFromString_S_0».id
      [.ref k] h (.returned (some (.ref (.addr h.size))) (withNewList h e0)) := by
  obtain ⟨ws, hsw, hw3, he0⟩ := hL
  rw [GenHttp.jdk_internal_net_http_Http1HeaderParser.«lambda_S_addHeaderFromString_S_0».calls_iff env _ h hP]
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«lambda_S_addHeaderFromString_S_0».step,
    GenHttp.jdk_internal_net_http_Http1HeaderParser.«lambda_S_addHeaderFromString_S_0».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsw])) ?_
  have hL1 : ListReady (h.alloc (.obj 3417 ((GenHttp.Prog env).fieldsOf 3417))) e0 :=
    ⟨ws, hsw, hw3, by rw [get?_alloc_lt (get?_lt he0)]; exact he0⟩
  refine ARun.callRet (arrayListInit_runs env hL1 (get?_alloc_self _ _)) rfl ?_
  exact ARun.halt

/-! ### `list.add(value)` on an empty `ArrayList` -/

/-- An interface call, given what the class table selects (as `runs_virtual_of_select`), when the
    receiver's class implements the interface. -/
theorem runs_interface_of_select {Q : Program} {i g g' c a : Nat} {fs : Array Value} {m' : Method}
    {rest : List Value} {h : Heap} {o : Outcome}
    (hobj : h.get? a = some (.obj c fs)) (hsub : Q.isSub c i = true) (hsel : Q.select c g = some g')
    (hm : Q.methods g' = some m') (hn : m'.native = false)
    (ht : Terminates Q m' (entryFrame m' (.ref (.addr a) :: rest)) h o) :
    Runs Q (.invoke (.interface i g) (.ref (.addr a) :: rest) h) o := by
  obtain ⟨n, hrun⟩ := ht
  refine ⟨n + 1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve, Heap.dispatchClass, hobj, hsub, Bool.cond_true, selectFor, hsel, thenOk, hm, hn,
    Bool.cond_false]
  exact hrun

theorem max_runs (env : Env) {h : Heap} (hM : h.started 2251 = true) :
    Calls (GenHttp.Prog env) 2251 GenHttp.java_lang_Math.«max_II_I».id [.int 10#32, .int 1#32] h
      (.returned (some (.int 10#32)) h) := by
  rw [GenHttp.java_lang_Math.«max_II_I».calls_iff env _ _ h hM]
  simp only [AReaches, GenHttp.java_lang_Math.«max_II_I».step, GenHttp.java_lang_Math.«max_II_I».step_b0,
    show BitVec.slt (10#32 : I32) 1#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Math.«max_II_I».step, GenHttp.java_lang_Math.«max_II_I».step_b3]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Math.«max_II_I».step, GenHttp.java_lang_Math.«max_II_I».step_b6]
  exact ARun.halt

/-- The fields of an empty list on the shared empty array. -/
def emptyList (mc : I32) (e0 : Nat) : Array Value := #[.int mc, .ref (.addr e0), .int 0#32]

@[simp] theorem emptyList_0 (mc : I32) (e0 : Nat) : (emptyList mc e0)[0]? = some (.int mc) := rfl
@[simp] theorem emptyList_1 (mc : I32) (e0 : Nat) : (emptyList mc e0)[1]? = some (.ref (.addr e0)) := rfl
@[simp] theorem emptyList_2 (mc : I32) (e0 : Nat) : (emptyList mc e0)[2]? = some (.int 0#32) := rfl

/-- **`grow()`** of an empty list on the shared empty array: a new `Object[10]`, which the list
    now holds. -/
theorem grow_empty (env : Env) {h : Heap} {b e0 : Nat} {mc : I32} (hL : ListReady h e0) (hM : h.started 2251 = true)
    (hb : h.get? b = some (.obj 3417 (emptyList mc e0))) :
    Runs (GenHttp.Prog env) (.invoke (.special 17126) [.ref (.addr b)] h)
      (.returned (some (.ref (.addr h.size)))
        ((h.alloc (.rarr (.cls 0) (Array.replicate 10 .null))).put b
          (.obj 3417 ((emptyList mc e0).setIfInBounds 1 (.ref (.addr h.size)))))) := by
  obtain ⟨ws, hsw, hw3, he0⟩ := hL
  have hg : Runs (GenHttp.Prog env) (.invoke (.special 17127) [.ref (.addr b), .int 1#32] h)
      (.returned (some (.ref (.addr h.size)))
        ((h.alloc (.rarr (.cls 0) (Array.replicate 10 .null))).put b
          (.obj 3417 ((emptyList mc e0).setIfInBounds 1 (.ref (.addr h.size)))))) := by
    refine runs_special (GenHttp.java_util_ArrayList.«grow_I_ALjava_lang_Object».at_prog env) rfl
      ((GenHttp.java_util_ArrayList.«grow_I_ALjava_lang_Object».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_ArrayList.«grow_I_ALjava_lang_Object».step,
      GenHttp.java_util_ArrayList.«grow_I_ALjava_lang_Object».step_b0, Heap.withField, Heap.withObj, hb, emptyList_0, emptyList_1, emptyList_2,
      RetTy.proj, Heap.withArrLen, he0]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_ArrayList.«grow_I_ALjava_lang_Object».step,
      GenHttp.java_util_ArrayList.«grow_I_ALjava_lang_Object».step_b6, Heap.withField, Heap.withObj, hb, emptyList_0, emptyList_1, emptyList_2,
      RetTy.proj]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsw])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsw, hw3, RetTy.proj, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_ArrayList.«grow_I_ALjava_lang_Object».step,
      GenHttp.java_util_ArrayList.«grow_I_ALjava_lang_Object».step_b27]
    refine ARun.callRet (max_runs env hM) rfl ?_
    simp only [show BitVec.slt (10#32 : I32) 0#32 = false by decide, Bool.cond_false, Heap.withObj,
      get?_alloc_lt (get?_lt hb), hb, show (10#32 : I32).toNat = 10 from rfl]
    exact ARun.halt
  refine runs_special (GenHttp.java_util_ArrayList.«grow__ALjava_lang_Object».at_prog env) rfl
    ((GenHttp.java_util_ArrayList.«grow__ALjava_lang_Object».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«grow__ALjava_lang_Object».step,
    GenHttp.java_util_ArrayList.«grow__ALjava_lang_Object».step_b0, Heap.withField, Heap.withObj, hb, emptyList_0, emptyList_1, emptyList_2,
    RetTy.proj, show (0#32 : I32) + 1#32 = 1#32 by decide]
  exact ARun.callRet hg rfl ARun.halt

/-- The heap after `add(e)` on the empty list `b`: a new `Object[10]` at the end, holding `e` first;
    the list holds it, with one element. -/
def addedHeap (h : Heap) (b e e0 : Nat) (mc : I32) : Heap :=
  (((h.alloc (.rarr (.cls 0) (Array.replicate 10 .null))).put b
      (.obj 3417 ((emptyList mc e0).setIfInBounds 1 (.ref (.addr h.size))))).put h.size
      (.rarr (.cls 0) ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr e)))).put b
    (.obj 3417 (((emptyList mc e0).setIfInBounds 1 (.ref (.addr h.size))).setIfInBounds 2 (.int (0#32 + 1#32))))

/-- **`add(e, elementData, 0)`** (the private one) on the empty list on the shared empty array. -/
theorem add3_empty (env : Env) {h : Heap} {b e e0 c : Nat} {mc : I32} {efs : Array Value} (hL : ListReady h e0)
    (hM : h.started 2251 = true) (hb : h.get? b = some (.obj 3417 (emptyList mc e0)))
    (he : h.get? e = some (.obj c efs))
    (hsub : (GenHttp.Prog env).subTy (.cls c) (.cls 0) = true := by rfl) (hc : c ≠ 3417 := by decide) :
    Runs (GenHttp.Prog env)
      (.invoke (.special 17107) [.ref (.addr b), .ref (.addr e), .ref (.addr e0), .int 0#32] h)
      (.returned none (addedHeap h b e e0 mc)) := by
  have he0 : h.get? e0 = some (.rarr (.cls 0) #[]) := by obtain ⟨_, _, _, x⟩ := hL; exact x
  have hbs := get?_lt hb
  have hes := get?_lt he
  have hne : b ≠ h.size := by omega
  have h1a : ((h.alloc (.rarr (.cls 0) (Array.replicate 10 .null))).put b
      (.obj 3417 ((emptyList mc e0).setIfInBounds 1 (.ref (.addr h.size))))).get? h.size =
      some (.rarr (.cls 0) (Array.replicate 10 .null)) := by
    rw [get?_put_ne (Ne.symm hne), get?_alloc_self]
  have h1e : ((h.alloc (.rarr (.cls 0) (Array.replicate 10 .null))).put b
      (.obj 3417 ((emptyList mc e0).setIfInBounds 1 (.ref (.addr h.size))))).get? e = some (.obj c efs) := by
    by_cases hbe : e = b
    · subst hbe; rw [hb] at he; simp at he; exact absurd he.1.symm hc
    · rw [get?_put_ne hbe, get?_alloc_lt hes]; exact he
  refine runs_special (GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».at_prog env) rfl
    ((GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».step,
    GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».step_b0, Heap.withArrLen, he0]
  simp only [show decide ((0#32 : I32) = BitVec.ofNat 32 (#[] : Array Ref).size) = true by decide, Bool.not_true,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».step,
    GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».step_b4]
  refine ARun.callRet (grow_empty env hL hM hb) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».step,
    GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».step_b7]
  simp only [Heap.withRArr, h1a, inBounds_ofNat 0 10 (by omega) (by omega), show (BitVec.ofNat 32 0 : I32) = 0#32 from rfl,
    Bool.cond_true, Heap.withAssignable, Heap.tyOf?, h1e, hsub, Heap.withObj, Array.size_replicate,
    show inBounds 0#32 10 = true by decide, show (0#32 : I32).toNat = 0 from rfl, get?_put_ne hne]
  rw [get?_put_self (by rw [size_alloc]; omega)]
  simp only [addedHeap]
  exact ARun.halt

/-- **`list.add(e)`** through the interface `List` on an empty `ArrayList` on the shared empty
    array: true; the list has `e`, in a new `Object[10]`. -/
theorem add_empty (env : Env) {h : Heap} {b e e0 c : Nat} {mc : I32} {efs : Array Value} (hL : ListReady h e0)
    (hM : h.started 2251 = true) (hb : h.get? b = some (.obj 3417 (emptyList mc e0)))
    (he : h.get? e = some (.obj c efs))
    (hsub : (GenHttp.Prog env).subTy (.cls c) (.cls 0) = true := by rfl) (hc : c ≠ 3417 := by decide) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3622 18969) [.ref (.addr b), .ref (.addr e)] h)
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
  refine runs_interface_of_select hb rfl rfl (GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».at_prog env) rfl
    ((GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step,
    GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step_b0, Heap.withField, Heap.withObj, hb, emptyList_0,
    RetTy.proj]
  rw [show (emptyList mc e0).setIfInBounds 0 (.int (mc + 1#32)) = emptyList (mc + 1#32) e0 from rfl]
  simp only [hb0, emptyList_1, emptyList_2, RetTy.proj]
  exact ARun.callRet (add3_empty env hL0 hM hb0 he' hsub hc) rfl ARun.halt

/-! ### The map: `HashMap.hash`, `resize` of a new map -/

/-- What `HashMap.hash` makes of a hash code: its high half mixed into the low one. -/
def spread (H : I32) : I32 := H ^^^ (H >>> (16#32 &&& 31#32))

/-- **`HashMap.hash(key)`** of a `LATIN1` string that has not computed its hash code: the spread
    hash code; the string keeps its hash code. -/
theorem hash_runs (env : Env) {h : Heap} {a va : Nat} {data : Array I32} {fs : Array Value}
    (hr : StringReady h) (hA : h.started 5452 = true) (hB : h.started 2180 = true) (hM : h.started 3539 = true)
    (hf : StrFields h a va 0#32 data) (hobj : h.get? a = some (.obj 1 fs))
    (h2 : fs[2]? = some (.int 0#32)) (h3 : fs[3]? = some (.int 0#32)) :
    Calls (GenHttp.Prog env) 3539 GenHttp.java_util_HashMap.«hash».id [.ref (.addr a)] h
      (.returned (some (.int (spread (hashFrom 0#32 (lineFrom data 0 data.size)))))
        (h.put a (.obj 1 (hashed fs (hashFrom 0#32 (lineFrom data 0 data.size)))))) := by
  rw [GenHttp.java_util_HashMap.«hash».calls_iff env _ h hM]
  simp only [AReaches, GenHttp.java_util_HashMap.«hash».step, GenHttp.java_util_HashMap.«hash».step_b0,
    show decide (Ref.addr a = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«hash».step, GenHttp.java_util_HashMap.«hash».step_b4]
  refine ARun.callRet (hashCode_fresh env hr hA hB hf hobj h2 h3 9334 rfl) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«hash».step, GenHttp.java_util_HashMap.«hash».step_b12, spread]
  exact ARun.halt

/-- The heap after `resize()` of the new map `m`: its threshold 12, a new `Node[16]` at the end
    for its table. -/
def resized (h : Heap) (m : Nat) (mfs : Array Value) : Heap :=
  ((h.put m (.obj 3539 (mfs.setIfInBounds 6 (.int 12#32)))).alloc (.rarr (.cls 3548) (Array.replicate 16 .null))).put m
    (.obj 3539 ((mfs.setIfInBounds 6 (.int 12#32)).setIfInBounds 2 (.ref (.addr h.size))))

/-- **`resize()`** of a `HashMap` without a table (`table` null, `threshold` 0): a table of 16
    (`DEFAULT_INITIAL_CAPACITY`) and the threshold 12 (`0.75` of it). -/
theorem resize_new (env : Env) {h : Heap} {m : Nat} {mfs : Array Value}
    (hm : h.get? m = some (.obj 3539 mfs)) (h2 : mfs[2]? = some (.ref .null)) (h6 : mfs[6]? = some (.int 0#32)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_util_HashMap.«resize».id) [.ref (.addr m)] h)
      (.returned (some (.ref (.addr h.size))) (resized h m mfs)) := by
  refine runs_virtual_of_select hm rfl (GenHttp.java_util_HashMap.«resize».at_prog env) rfl
    ((GenHttp.java_util_HashMap.«resize».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_HashMap.«resize».step, GenHttp.java_util_HashMap.«resize».step_b0,
    Heap.withField, Heap.withObj, hm, h2, RetTy.proj, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«resize».step, GenHttp.java_util_HashMap.«resize».step_b5]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«resize».step, GenHttp.java_util_HashMap.«resize».step_b9,
    Heap.withField, Heap.withObj, hm, h6, RetTy.proj, show BitVec.sle (0#32 : I32) 0#32 = true by decide,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«resize».step, GenHttp.java_util_HashMap.«resize».step_b40,
    show BitVec.sle (0#32 : I32) 0#32 = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«resize».step, GenHttp.java_util_HashMap.«resize».step_b45]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«resize».step, GenHttp.java_util_HashMap.«resize».step_b49,
    show decide ((12#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«resize».step, GenHttp.java_util_HashMap.«resize».step_b69, Heap.withObj, hm,
    show BitVec.slt (16#32 : I32) 0#32 = false by decide, Bool.cond_false, show (16#32 : I32).toNat = 16 from rfl,
    get?_alloc_lt (show m < (h.put m (.obj 3539 (mfs.setIfInBounds 6 (.int 12#32)))).size by rw [size_put]; exact get?_lt hm),
    get?_put_self (get?_lt hm), decide_true, Bool.cond_true, size_put]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_HashMap.«resize».step, GenHttp.java_util_HashMap.«resize».step_b182, resized]
  exact ARun.halt

/-! ### `newNode` -/

/-- The fields of a node: hash, key, value, next. -/
def nodeFields (hash : I32) (key value next : Ref) : Array Value := #[.int hash, .ref key, .ref value, .ref next]

/-- The heap with a new node at its end (as `Node`'s constructor writes its fields). -/
def withNode (h : Heap) (hash : I32) (key value next : Ref) : Heap :=
  let F : Array Value := #[.int 0#32, .ref .null, .ref .null, .ref .null]
  ((((h.alloc (.obj 3548 F)).put h.size (.obj 3548 (F.setIfInBounds 0 (.int hash)))).put h.size
    (.obj 3548 ((F.setIfInBounds 0 (.int hash)).setIfInBounds 1 (.ref key)))).put h.size
    (.obj 3548 (((F.setIfInBounds 0 (.int hash)).setIfInBounds 1 (.ref key)).setIfInBounds 2 (.ref value)))).put h.size
    (.obj 3548 ((((F.setIfInBounds 0 (.int hash)).setIfInBounds 1 (.ref key)).setIfInBounds 2 (.ref value)).setIfInBounds 3
      (.ref next)))

theorem withNode_get (h : Heap) (hash : I32) (key value next : Ref) :
    (withNode h hash key value next).get? h.size = some (.obj 3548 (nodeFields hash key value next)) := by
  simp only [withNode]
  rw [get?_put_self (by simp only [size_put, size_alloc]; omega)]
  rfl

theorem withNode_frame (h : Heap) (hash : I32) (key value next : Ref) :
    Frame h (withNode h hash key value next) h.size ∧ (withNode h hash key value next).size = h.size + 1 := by
  refine ⟨(((((Frame.alloc h _ (Nat.le_refl _)).trans (Frame.put _ _ _ (Nat.le_refl _))).trans
    (Frame.put _ _ _ (Nat.le_refl _))).trans (Frame.put _ _ _ (Nat.le_refl _))).trans (Frame.put _ _ _ (Nat.le_refl _))), ?_⟩
  simp only [withNode, size_put, size_alloc]

/-- **`newNode(hash, key, value, next)`** of a `HashMap`: a new node with these fields. -/
theorem newNode_runs (env : Env) {h : Heap} {m : Nat} {mfs : Array Value} (hm : h.get? m = some (.obj 3539 mfs))
    (hN : h.started 3548 = true) (hash : I32) (key value next : Ref) :
    Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_util_HashMap.«newNode».id)
      [.ref (.addr m), .int hash, .ref key, .ref value, .ref next] h)
      (.returned (some (.ref (.addr h.size))) (withNode h hash key value next)) := by
  refine runs_virtual_of_select hm rfl (GenHttp.java_util_HashMap.«newNode».at_prog env) rfl
    ((GenHttp.java_util_HashMap.«newNode».correct _ _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_HashMap.«newNode».step, GenHttp.java_util_HashMap.«newNode».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hN) ?_
  have hinit : Runs (GenHttp.Prog env) (.invoke (.special 18295)
      [.ref (.addr h.size), .int hash, .ref key, .ref value, .ref next] (h.alloc (.obj 3548 ((GenHttp.Prog env).fieldsOf 3548))))
      (.returned none (withNode h hash key value next)) := by
    refine runs_special (GenHttp.java_util_HashMap_S_Node.«new».at_prog env) rfl
      ((GenHttp.java_util_HashMap_S_Node.«new».correct _ _ _ _ _ _ _ _).2 ?_)
    simp only [AReaches, GenHttp.java_util_HashMap_S_Node.«new».step, GenHttp.java_util_HashMap_S_Node.«new».step_b0]
    refine ARun.callRet (objectInit_runs env _ _) rfl ?_
    simp (disch := (simp only [size_put, size_alloc]; omega)) only [Heap.withObj, get?_alloc_self, get?_put_self]
    exact ARun.halt
  exact ARun.callRet hinit rfl ARun.halt

/-! ### The lambda's object: `make()` and `apply(key)` -/

open GenHttp.jdk_internal_net_http_Http1HeaderParser_S__S_Indy_S_4 in
/-- **`make()`** of the lambda's class, once its object is made (static 0): that object. -/
theorem make_cached (env : Env) {h : Heap} {f : Nat} {vs : Array Value}
    (hs : h.staticsOf? 12180 = some vs) (h0 : vs[0]? = some (.ref (.addr f))) :
    Calls (GenHttp.Prog env) 12180 «make».id [] h (.returned (some (.ref (.addr f))) h) := by
  rw [«make».calls_iff env h (by simp [Heap.started, hs])]
  simp only [AReaches, «make».step, «make».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hs, h0, RetTy.proj, show decide (Ref.addr f = Ref.null) = false by simp,
    Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«make».step, «make».step_b6]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hs, h0, RetTy.proj]
  exact ARun.halt

open GenHttp.jdk_internal_net_http_Http1HeaderParser_S__S_Indy_S_4 in
/-- **`make()`** the first time (static 0 null): a new object of the class, which static 0 then holds. -/
theorem make_new (env : Env) {h : Heap} {vs : Array Value}
    (hs : h.staticsOf? 12180 = some vs) (h0 : vs[0]? = some (.ref .null)) (hsz : 1 ≤ vs.size) :
    Calls (GenHttp.Prog env) 12180 «make».id [] h
      (.returned (some (.ref (.addr h.size)))
        ((h.alloc (.obj 12180 #[])).setStatics 12180 (vs.setIfInBounds 0 (.ref (.addr h.size))))) := by
  rw [«make».calls_iff env h (by simp [Heap.started, hs])]
  simp only [AReaches, «make».step, «make».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hs, h0, RetTy.proj, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«make».step, «make».step_b2]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hs])) ?_
  have hinit : Runs (GenHttp.Prog env) (.invoke (.special 68766) [.ref (.addr h.size)]
      (h.alloc (.obj 12180 ((GenHttp.Prog env).fieldsOf 12180)))) (.returned none (h.alloc (.obj 12180 #[]))) := by
    refine runs_special («new».at_prog env) rfl ((«new».correct _ _ _ _).2 ?_)
    simp only [AReaches, «new».step, «new».step_b0]
    exact ARun.callRet (objectInit_runs env _ _) rfl ARun.halt
  refine ARun.callRet hinit rfl ?_
  have hs1 : (h.alloc (.obj 12180 #[])).staticsOf? 12180 = some vs := hs
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hs1])) ?_
  simp only [Heap.withStatics, hs1]
  refine ARun.jump ?_
  simp only [«make».step, «make».step_b6]
  have hs2 : ((h.alloc (.obj 12180 #[])).setStatics 12180 (vs.setIfInBounds 0 (.ref (.addr h.size)))).staticsOf? 12180 =
      some (vs.setIfInBounds 0 (.ref (.addr h.size))) := by
    simp [Heap.setStatics, Heap.staticsOf?]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hs2])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hs2, RetTy.proj, Array.getElem?_setIfInBounds, hsz, ite_true,
    show 0 < vs.size by omega]
  exact ARun.halt

open GenHttp.jdk_internal_net_http_Http1HeaderParser_S__S_Indy_S_4 in
/-- **`mappingFunction.apply(key)`** through the interface `Function`, on the lambda's object,
    for a string key: a new empty list. -/
theorem apply_runs (env : Env) {h : Heap} {f a e0 : Nat} {ffs afs : Array Value}
    (hf : h.get? f = some (.obj 12180 ffs)) (ha : h.get? a = some (.obj 1 afs)) (hP : h.started 12176 = true)
    (hL : ListReady h e0) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3945 21498) [.ref (.addr f), .ref (.addr a)] h)
      (.returned (some (.ref (.addr h.size))) (withNewList h e0)) := by
  refine runs_interface_of_select hf rfl rfl («apply».at_prog env) rfl ((«apply».correct _ _ _ h _).2 ?_)
  simp only [AReaches, «apply».step, «apply».step_b0, Heap.withAssignable, Heap.tyOf?, ha,
    show (GenHttp.Prog env).subTy (.cls 1) (.cls 1) = true from rfl, Bool.cond_true]
  exact ARun.callRet (newList_runs env hP hL _) rfl ARun.halt

/-! ### `computeIfAbsent` on a new map -/

theorem statics_put (h : Heap) (x : Nat) (o : HeapObj) : (h.put x o).statics = h.statics := rfl

theorem started_of {h h' : Heap} (hs : h'.statics = h.statics) (hd : h'.done = h.done) (c : Nat) :
    h'.started c = h.started c := by
  simp only [Heap.started, Heap.staticsOf?, hs, hd]

theorem inBounds_and15 (H : I32) : inBounds ((BitVec.ofNat 32 16 - 1#32) &&& H) 16 = true := by
  have hlt : ((BitVec.ofNat 32 16 - 1#32) &&& H).toNat < 16 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide)
  simp only [inBounds, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨?_, hlt⟩
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_of_lt (by omega)]
  simp
theorem done_put (h : Heap) (x : Nat) (o : HeapObj) : (h.put x o).done = h.done := rfl

theorem resized_size (h : Heap) (m : Nat) (mfs : Array Value) : (resized h m mfs).size = h.size + 1 := by
  simp [resized, size_put, size_alloc]

theorem resized_get_ne {h : Heap} {m x : Nat} (mfs : Array Value) (hx : x ≠ m) (hlt : x < h.size) :
    (resized h m mfs).get? x = h.get? x := by
  simp only [resized]
  rw [get?_put_ne hx, get?_alloc_lt (by rw [size_put]; exact hlt), get?_put_ne hx]

theorem resized_get_m {h : Heap} {m : Nat} {mfs : Array Value} (hm : m < h.size) :
    (resized h m mfs).get? m = some (.obj 3539 ((mfs.setIfInBounds 6 (.int 12#32)).setIfInBounds 2 (.ref (.addr h.size)))) := by
  simp only [resized]
  rw [get?_put_self (by rw [size_alloc, size_put]; omega)]

theorem resized_get_tab (h : Heap) (m : Nat) (mfs : Array Value) (hm : m < h.size) :
    (resized h m mfs).get? h.size = some (.rarr (.cls 3548) (Array.replicate 16 .null)) := by
  simp only [resized]
  rw [get?_put_ne (by omega)]
  have := get?_alloc_self (h.put m (.obj 3539 (mfs.setIfInBounds 6 (.int 12#32)))) (.rarr (.cls 3548) (Array.replicate 16 .null))
  rw [size_put] at this; exact this

theorem resized_statics (h : Heap) (m : Nat) (mfs : Array Value) : (resized h m mfs).statics = h.statics := rfl
theorem resized_done (h : Heap) (m : Nat) (mfs : Array Value) : (resized h m mfs).done = h.done := rfl

theorem withNewList_lt {h : Heap} {e0 x : Nat} (hx : x < h.size) : (withNewList h e0).get? x = h.get? x :=
  (withNewList_frame h e0).1.below x hx

theorem withNode_lt {h : Heap} {hash : I32} {key value next : Ref} {x : Nat} (hx : x < h.size) :
    (withNode h hash key value next).get? x = h.get? x :=
  (withNode_frame h hash key value next).1.below x hx

theorem and15_lt (H : I32) : ((16#32 - 1#32) &&& H).toNat < 16 := by
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide)

/-- The map's fields once the first key is in: the table, threshold 12, `modCount` one more,
    size 1. -/
def mapAfter (mfs : Array Value) (tab : Nat) (mc : I32) : Array Value :=
  ((((mfs.setIfInBounds 6 (.int 12#32)).setIfInBounds 2 (.ref (.addr tab))).setIfInBounds 5 (.int (mc + 1#32))).setIfInBounds 4
    (.int (0#32 + 1#32)))

open GenHttp.java_util_HashMap in
/-- **`map.computeIfAbsent(key, k -> new ArrayList<>())`** through the interface `Map`, on a
    `HashMap` without a table (new: `table` null, `size` 0, `threshold` 0), for a `LATIN1` string
    key that has not computed its hash code (`hk`, spread by `HashMap.hash`): the map makes its
    table of 16, files a new node for the key at `(16 - 1) & spread hk` with a new empty list, and
    returns that list.  The table, the list and the node are new (at `h.size`, `h.size + 1`,
    `h.size + 2`); the key keeps its hash code; nothing else changes. -/
theorem computeIfAbsent_new (env : Env) {h : Heap} {m a va f e0 : Nat} {data : Array I32}
    {fs mfs ffs : Array Value} {mc : I32}
    (hr : StringReady h) (hA : h.started 5452 = true) (hB : h.started 2180 = true) (hM : h.started 3539 = true)
    (hN : h.started 3548 = true) (hP : h.started 12176 = true) (hL : ListReady h e0)
    (hf : StrFields h a va 0#32 data) (hobj : h.get? a = some (.obj 1 fs))
    (hf2 : fs[2]? = some (.int 0#32)) (hf3 : fs[3]? = some (.int 0#32))
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null)) (hm4 : mfs[4]? = some (.int 0#32))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32)) (hmsz : 8 ≤ mfs.size)
    (hfl : h.get? f = some (.obj 12180 ffs)) (hk : I32) (hkd : hashFrom 0#32 (lineFrom data 0 data.size) = hk) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.interface 3636 19112) [.ref (.addr m), .ref (.addr a), .ref (.addr f)] h)
        (.returned (some (.ref (.addr (h.size + 1)))) h') ∧
      h'.get? m = some (.obj 3539 (mapAfter mfs h.size mc)) ∧
      h'.get? h.size = some (.rarr (.cls 3548)
        ((Array.replicate 16 .null).setIfInBounds ((16#32 - 1#32) &&& spread hk).toNat (.addr (h.size + 2)))) ∧
      h'.get? (h.size + 1) = some (.obj 3417 #[.int 0#32, .ref (.addr e0), .int 0#32]) ∧
      h'.get? (h.size + 2) = some (.obj 3548 (nodeFields (spread hk) (.addr a) (.addr (h.size + 1)) .null)) ∧
      h'.get? a = some (.obj 1 (hashed fs hk)) ∧
      (∀ x < h.size, x ≠ m → x ≠ a → h'.get? x = h.get? x) ∧
      h'.size = h.size + 3 ∧ h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧
      h'.strings = h.strings := by
  have hms := get?_lt hm
  have has := get?_lt hobj
  have hfs := get?_lt hfl
  have nma : m ≠ a := by intro e; rw [e, hobj] at hm; cases hm
  have nfa : f ≠ a := by intro e; rw [e, hobj] at hfl; cases hfl
  have nfm : f ≠ m := by intro e; rw [e, hm] at hfl; cases hfl
  -- (1) the hash; the key keeps its hash code
  obtain ⟨h1, e1⟩ : ∃ x, x = h.put a (.obj 1 (hashed fs hk)) := ⟨_, rfl⟩
  have h1m : h1.get? m = some (.obj 3539 mfs) := by rw [e1, get?_put_ne nma]; exact hm
  have h1f : h1.get? f = some (.obj 12180 ffs) := by rw [e1, get?_put_ne nfa]; exact hfl
  have h1a : h1.get? a = some (.obj 1 (hashed fs hk)) := by rw [e1]; exact get?_put_self has
  have h1s : h1.size = h.size := by rw [e1, size_put]
  have h1st : h1.statics = h.statics := by rw [e1]; rfl
  have h1d : h1.done = h.done := by rw [e1]; rfl
  -- (2) resize
  obtain ⟨h2, e2⟩ : ∃ x, x = resized h1 m mfs := ⟨_, rfl⟩
  have h2m : h2.get? m = some (.obj 3539 ((mfs.setIfInBounds 6 (.int 12#32)).setIfInBounds 2 (.ref (.addr h.size)))) := by
    rw [e2, resized_get_m (by rw [h1s]; exact hms), h1s]
  have h2tab : h2.get? h.size = some (.rarr (.cls 3548) (Array.replicate 16 .null)) := by
    rw [e2, ← h1s]; exact resized_get_tab h1 m mfs (by rw [h1s]; exact hms)
  have h2f : h2.get? f = some (.obj 12180 ffs) := by rw [e2, resized_get_ne mfs nfm (by rw [h1s]; exact hfs)]; exact h1f
  have h2a : h2.get? a = some (.obj 1 (hashed fs hk)) := by
    rw [e2, resized_get_ne mfs (Ne.symm nma) (by rw [h1s]; exact has)]; exact h1a
  have h2s : h2.size = h.size + 1 := by rw [e2, resized_size, h1s]
  have h2st : h2.statics = h.statics := by rw [e2, resized_statics, h1st]
  have h2d : h2.done = h.done := by rw [e2, resized_done, h1d]
  have hL2 : ListReady h2 e0 := by
    obtain ⟨ws, hsw, hw3, he0⟩ := hL
    have ne0m : e0 ≠ m := by intro e; rw [e, hm] at he0; cases he0
    have ne0a : e0 ≠ a := by intro e; rw [e, hobj] at he0; cases he0
    refine ⟨ws, by simp only [Heap.staticsOf?, h2st]; exact hsw, hw3, ?_⟩
    rw [e2, resized_get_ne mfs ne0m (by rw [h1s]; exact get?_lt he0), e1, get?_put_ne ne0a]; exact he0
  -- (3) the new list
  obtain ⟨h3, e3⟩ : ∃ x, x = withNewList h2 e0 := ⟨_, rfl⟩
  have h3m : h3.get? m = h2.get? m := by rw [e3]; exact withNewList_lt (by rw [h2s]; omega)
  have h3tab : h3.get? h.size = h2.get? h.size := by rw [e3]; exact withNewList_lt (by rw [h2s]; omega)
  have h3s : h3.size = h.size + 2 := by rw [e3, (withNewList_frame h2 e0).2, h2s]
  have h3L : h3.get? (h.size + 1) = some (.obj 3417 #[.int 0#32, .ref (.addr e0), .int 0#32]) := by
    rw [e3, ← h2s]; exact withNewList_get h2 e0
  have h3a : h3.get? a = some (.obj 1 (hashed fs hk)) := by rw [e3, withNewList_lt (by rw [h2s]; omega)]; exact h2a
  have h3st : h3.statics = h.statics := by rw [e3, (withNewList_frame h2 e0).1.statics, h2st]
  have h3d : h3.done = h.done := by rw [e3, (withNewList_frame h2 e0).1.done, h2d]
  -- (4) the node
  obtain ⟨h4, e4⟩ : ∃ x, x = withNode h3 (spread hk) (.addr a) (.addr (h.size + 1)) .null := ⟨_, rfl⟩
  have h4m : h4.get? m = h3.get? m := by rw [e4]; exact withNode_lt (by rw [h3s]; omega)
  have h4tab : h4.get? h.size = h3.get? h.size := by rw [e4]; exact withNode_lt (by rw [h3s]; omega)
  have h4L : h4.get? (h.size + 1) = h3.get? (h.size + 1) := by rw [e4]; exact withNode_lt (by rw [h3s]; omega)
  have h4a : h4.get? a = h3.get? a := by rw [e4]; exact withNode_lt (by rw [h3s]; omega)
  have h4N : h4.get? (h.size + 2) = some (.obj 3548 (nodeFields (spread hk) (.addr a) (.addr (h.size + 1)) .null)) := by
    rw [e4, ← h3s]; exact withNode_get h3 _ _ _ _
  have h4s : h4.size = h.size + 3 := by
    rw [e4, (withNode_frame h3 (spread hk) (.addr a) (.addr (h.size + 1)) .null).2, h3s]
  have h4st : h4.statics = h.statics := by
    rw [e4, (withNode_frame h3 (spread hk) (.addr a) (.addr (h.size + 1)) .null).1.statics, h3st]
  have h4d : h4.done = h.done := by
    rw [e4, (withNode_frame h3 (spread hk) (.addr a) (.addr (h.size + 1)) .null).1.done, h3d]
  -- (5) the node into the table, (6) modCount, (7) size
  have nmt : m ≠ h.size := by omega
  obtain ⟨M2, eM2⟩ : ∃ x, x = (mfs.setIfInBounds 6 (.int 12#32)).setIfInBounds 2 (.ref (.addr h.size)) := ⟨_, rfl⟩
  obtain ⟨tabv, etv⟩ : ∃ x : Array Ref,
      x = (Array.replicate 16 .null).setIfInBounds ((16#32 - 1#32) &&& spread hk).toNat (.addr (h.size + 2)) := ⟨_, rfl⟩
  obtain ⟨h5, e5⟩ : ∃ x, x = h4.put h.size (.rarr (.cls 3548) tabv) := ⟨_, rfl⟩
  obtain ⟨h6, e6⟩ : ∃ x, x = h5.put m (.obj 3539 (M2.setIfInBounds 5 (.int (mc + 1#32)))) := ⟨_, rfl⟩
  obtain ⟨h7, e7⟩ : ∃ x, x = h6.put m (.obj 3539 ((M2.setIfInBounds 5 (.int (mc + 1#32))).setIfInBounds 4
      (.int (0#32 + 1#32)))) := ⟨_, rfl⟩
  have h4m' : h4.get? m = some (.obj 3539 M2) := by rw [h4m, h3m, h2m, eM2]
  have h5m : h5.get? m = some (.obj 3539 M2) := by rw [e5, get?_put_ne nmt]; exact h4m'
  have h5s : h5.size = h.size + 3 := by rw [e5, size_put, h4s]
  have h6m : h6.get? m = some (.obj 3539 (M2.setIfInBounds 5 (.int (mc + 1#32)))) := by
    rw [e6]; exact get?_put_self (by rw [h5s]; omega)
  have h6s : h6.size = h.size + 3 := by rw [e6, size_put, h5s]
  refine ⟨h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_interface_of_select hm rfl rfl («computeIfAbsent».at_prog env) rfl
      ((«computeIfAbsent».correct _ _ _ _ h _).2 ?_)
    simp only [AReaches, «computeIfAbsent».step, «computeIfAbsent».step_b0,
      show decide (Ref.addr f = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b6]
    refine ARun.callRet (hash_runs env hr hA hB hM hf hobj hf2 hf3) rfl ?_
    rw [hkd, ← e1]
    simp only [Heap.withField, Heap.withObj, h1m, hm4, hm6, RetTy.proj,
      show BitVec.slt (0#32 : I32) 0#32 = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b20, Heap.withField, Heap.withObj, h1m, hm2, RetTy.proj,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b30]
    refine ARun.callRet (resize_new env h1m hm2 hm6) rfl ?_
    rw [← e2, h1s]
    simp only [Heap.withArrLen, h2tab, Array.size_replicate]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b36, Heap.withRArr, h2tab, Array.size_replicate,
      inBounds_and15, Bool.cond_true, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, and15_lt, ite_true,
      Option.getD_some, decide_true]
    refine ARun.jump ?_
    have hm5' : ((mfs.setIfInBounds 6 (.int 12#32)).setIfInBounds 2 (.ref (.addr h.size)))[5]? = some (.int mc) := by
      simp only [Array.getElem?_setIfInBounds]; simp [hm5]
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b99, Heap.withField, Heap.withObj, h2m, hm5', RetTy.proj]
    have hP2 : h2.started 12176 = true := by rw [started_of h2st h2d]; exact hP
    refine ARun.callRet (apply_runs env h2f h2a hP2 hL2) rfl ?_
    rw [← e3, h2s]
    simp only [Heap.withField, Heap.withObj, h3m, h2m, hm5', RetTy.proj, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b114,
      show decide (Ref.addr (h.size + 1) = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b118, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b128, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b139]
    have h3m' : h3.get? m = some (.obj 3539 ((mfs.setIfInBounds 6 (.int 12#32)).setIfInBounds 2 (.ref (.addr h.size)))) := by
      rw [h3m, h2m]
    have hN3 : h3.started 3548 = true := by rw [started_of h3st h3d]; exact hN
    refine ARun.callRet (newNode_runs env h3m' hN3 (spread hk) (.addr a) (.addr (h.size + 1)) .null) rfl ?_
    rw [← e4, h3s]
    have h4tab' : h4.get? h.size = some (.rarr (.cls 3548) (Array.replicate 16 .null)) := by rw [h4tab, h3tab, h2tab]
    simp only [Heap.withRArr, h4tab', Array.size_replicate, inBounds_and15, Bool.cond_true, Heap.withAssignable, Heap.tyOf?,
      h4N, show (GenHttp.Prog env).subTy (.cls 3548) (.cls 3548) = true from rfl,
      show BitVec.slt (0#32 : I32) 7#32 = true by decide]
    rw [← etv, ← e5]
    refine ARun.jump ?_
    have hM4 : (M2.setIfInBounds 5 (.int (mc + 1#32)))[4]? = some (.int 0#32) := by
      rw [eM2]; simp only [Array.getElem?_setIfInBounds]; simp [hm4]
    simp only [«computeIfAbsent».step, «computeIfAbsent».step_b155, Heap.withObj, h5m]
    rw [← e6]
    simp only [Heap.withField, Heap.withObj, h6m, hM4, RetTy.proj]
    rw [← e7]
    have h7m : h7.get? m = some (.obj 3539 ((M2.setIfInBounds 5 (.int (mc + 1#32))).setIfInBounds 4 (.int (0#32 + 1#32)))) := by
      rw [e7]; exact get?_put_self (by rw [h6s]; omega)
    have hani : Runs (GenHttp.Prog env) (.invoke (.virtual 18341) [.ref (.addr m), .int 1#32] h7) (.returned none h7) := by
      refine runs_virtual_of_select h7m rfl («afterNodeInsertion».at_prog env) rfl
        ((«afterNodeInsertion».correct _ _ _ h7 _).2 ?_)
      simp only [AReaches, «afterNodeInsertion».step, «afterNodeInsertion».step_b0]
      exact ARun.halt
    exact ARun.callRet hani rfl ARun.halt
  · rw [e7, get?_put_self (by rw [h6s]; omega), mapAfter, ← eM2]
  · rw [e7, e6, get?_put_ne (Ne.symm nmt), get?_put_ne (Ne.symm nmt), e5, get?_put_self (by rw [h4s]; omega), etv]
  · rw [e7, e6, e5, get?_put_ne (by omega), get?_put_ne (by omega), get?_put_ne (by omega), h4L]; exact h3L
  · rw [e7, e6, e5, get?_put_ne (by omega), get?_put_ne (by omega), get?_put_ne (by omega)]; exact h4N
  · rw [e7, e6, e5, get?_put_ne (Ne.symm nma), get?_put_ne (Ne.symm nma), get?_put_ne (by omega), h4a]; exact h3a
  · intro x hx hxm hxa
    rw [e7, e6, e5, get?_put_ne hxm, get?_put_ne hxm, get?_put_ne (by omega), e4, withNode_lt (by rw [h3s]; omega),
      e3, withNewList_lt (by rw [h2s]; omega), e2, resized_get_ne mfs hxm (by rw [h1s]; exact hx), e1, get?_put_ne hxa]
  · rw [e7, size_put, h6s]
  · rw [e7, statics_put, e6, statics_put, e5, statics_put, h4st]
  · rw [e7, done_put, e6, done_put, e5, done_put, h4d]
  · rw [e7, e6, e5]
    show h4.mirrors = h.mirrors
    rw [e4, (withNode_frame h3 (spread hk) (.addr a) (.addr (h.size + 1)) .null).1.mirrors, e3,
      (withNewList_frame h2 e0).1.mirrors, e2, e1]; rfl
  · rw [e7, e6, e5]
    show h4.strings = h.strings
    rw [e4, (withNode_frame h3 (spread hk) (.addr a) (.addr (h.size + 1)) .null).1.strings, e3,
      (withNewList_frame h2 e0).1.strings, e2, e1]; rfl

end Specs.HttpHeaderMap
