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

end Specs.HttpHeaderMap
