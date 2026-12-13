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
    (h2 : fs[2]? = some (.int 0#32)) (h3 : fs[3]? = some (.int 0#32)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_lang_String.«hashCode».id) [.ref (.addr a)] h)
      (.returned (some (.int (hashFrom 0#32 (lineFrom data 0 data.size))))
        (h.put a (.obj 1 (hashed fs (hashFrom 0#32 (lineFrom data 0 data.size)))))) := by
  obtain ⟨fs', hobj', h0, _⟩ := hf.obj
  rw [hobj] at hobj'; cases hobj'
  refine runs_virtual_of_select hobj rfl (GenHttp.java_lang_String.«hashCode».at_prog env) rfl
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
theorem add3_empty (env : Env) {h : Heap} {b e e0 : Nat} {mc : I32} {efs : Array Value} (hL : ListReady h e0)
    (hM : h.started 2251 = true) (hb : h.get? b = some (.obj 3417 (emptyList mc e0)))
    (he : h.get? e = some (.obj 1 efs)) :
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
      (.obj 3417 ((emptyList mc e0).setIfInBounds 1 (.ref (.addr h.size))))).get? e = some (.obj 1 efs) := by
    by_cases hbe : e = b
    · subst hbe; rw [hb] at he; cases he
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
  have hsub : (GenHttp.Prog env).subTy (.cls 1) (.cls 0) = true := rfl
  simp only [Heap.withRArr, h1a, inBounds_ofNat 0 10 (by omega) (by omega), show (BitVec.ofNat 32 0 : I32) = 0#32 from rfl,
    Bool.cond_true, Heap.withAssignable, Heap.tyOf?, h1e, hsub, Heap.withObj, Array.size_replicate,
    show inBounds 0#32 10 = true by decide, show (0#32 : I32).toNat = 0 from rfl, get?_put_ne hne]
  rw [get?_put_self (by rw [size_alloc]; omega)]
  simp only [addedHeap]
  exact ARun.halt

/-- **`list.add(e)`** through the interface `List` on an empty `ArrayList` on the shared empty
    array: true; the list has `e`, in a new `Object[10]`. -/
theorem add_empty (env : Env) {h : Heap} {b e e0 : Nat} {mc : I32} {efs : Array Value} (hL : ListReady h e0)
    (hM : h.started 2251 = true) (hb : h.get? b = some (.obj 3417 (emptyList mc e0)))
    (he : h.get? e = some (.obj 1 efs)) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3622 18969) [.ref (.addr b), .ref (.addr e)] h)
      (.returned (some (.int (1#32 &&& 1#32)))
        (addedHeap (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))) b e e0 (mc + 1#32))) := by
  obtain ⟨ws, hsw, hw3, he0⟩ := hL
  have hne0 : e0 ≠ b := by intro x; rw [x, hb] at he0; cases he0
  have hneE : e ≠ b := by intro x; rw [x, hb] at he; cases he
  have hL0 : ListReady (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))) e0 :=
    ⟨ws, hsw, hw3, by rw [get?_put_ne hne0]; exact he0⟩
  have hb0 : (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))).get? b = some (.obj 3417 (emptyList (mc + 1#32) e0)) :=
    get?_put_self (get?_lt hb)
  have he' : (h.put b (.obj 3417 (emptyList (mc + 1#32) e0))).get? e = some (.obj 1 efs) := by
    rw [get?_put_ne hneE]; exact he
  refine runs_interface_of_select hb rfl rfl (GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».at_prog env) rfl
    ((GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step,
    GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step_b0, Heap.withField, Heap.withObj, hb, emptyList_0,
    RetTy.proj]
  rw [show (emptyList mc e0).setIfInBounds 0 (.int (mc + 1#32)) = emptyList (mc + 1#32) e0 from rfl]
  simp only [hb0, emptyList_1, emptyList_2, RetTy.proj]
  exact ARun.callRet (add3_empty env hL0 hM hb0 he') rfl ARun.halt

end Specs.HttpHeaderMap
