/-
  Specs/JDKBuffer.lean — reading a heap `ByteBuffer` (issue #16, stage 2).

  NOT trusted.  The JDK's HTTP/1.1 parser (`jdk.internal.net.http.Http1HeaderParser`) reads the
  bytes of a message one at a time from a `ByteBuffer`: `hasRemaining()`, then `get()`.  Here,
  from the lifted bytecode of the pinned JDK (`Buffer.hasRemaining`, `Buffer.nextGetIndex`,
  `HeapByteBuffer.get`, `HeapByteBuffer.ix` — `LIFT_LIB` in scripts/subject.lock): for a buffer
  on the Java heap (`BufAt`: a `HeapByteBuffer` with its position, limit, array and offset),
  `hasRemaining()` says whether the position is below the limit (`hasRemaining_runs`), and
  `get()` below the limit returns the byte at the position (in the array, past the offset) and
  moves the position on by one, changing nothing else (`get_runs`).  In any program with the
  JDK's bytecode at these ids (`BufProg`).
-/
import Specs.JDKStringBuilder
import Gen.Facts.java_nio_Buffer
import Gen.Facts.java_nio_HeapByteBuffer

open JVM Gen SpecLib

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.JDKBuffer
open Specs.JDKString

/-- The program has the JDK's `Buffer` and `HeapByteBuffer` (class 2935) methods at their ids,
    and selects them for a `HeapByteBuffer`. -/
structure BufProg (Q : Program) : Prop where
  hasRemaining : Q.methods java_nio_Buffer.«hasRemaining».id = some java_nio_Buffer.«hasRemaining».method
  hasRemainingSel : Q.select 2935 java_nio_Buffer.«hasRemaining».id = some java_nio_Buffer.«hasRemaining».id
  nextGetIndex : Q.methods java_nio_Buffer.«nextGetIndex__I».id = some java_nio_Buffer.«nextGetIndex__I».method
  nextGetIndexSel : Q.select 2935 java_nio_Buffer.«nextGetIndex__I».id = some java_nio_Buffer.«nextGetIndex__I».id
  ix : Q.methods java_nio_HeapByteBuffer.«ix».id = some java_nio_HeapByteBuffer.«ix».method
  ixSel : Q.select 2935 java_nio_HeapByteBuffer.«ix».id = some java_nio_HeapByteBuffer.«ix».id
  get : Q.methods java_nio_HeapByteBuffer.«get__B».id = some java_nio_HeapByteBuffer.«get__B».method
  /-- `ByteBuffer.get()` (13344) is `HeapByteBuffer.get()` for a heap buffer. -/
  getSel : Q.select 2935 13344 = some java_nio_HeapByteBuffer.«get__B».id

theorem bufProg_gen (env : Env) : BufProg (Prog env) := by
  constructor <;> rfl

/-- **A heap buffer** at `b`, with fields `fs`: position `pos`, limit `lim`, its array at `hb`
    (bytes `data`), offset `off` into it. -/
structure BufAt (h : Heap) (b hb : Nat) (fs : Array Value) (pos lim off : Nat) (data : Array I32) : Prop where
  obj : h.get? b = some (.obj 2935 fs)
  fpos : fs[1]? = some (.int (BitVec.ofNat 32 pos))
  flim : fs[2]? = some (.int (BitVec.ofNat 32 lim))
  farr : fs[6]? = some (.ref (.addr hb))
  foff : fs[7]? = some (.int (BitVec.ofNat 32 off))
  fdata : h.get? hb = some (.iarr .byte data)
  bounds : pos ≤ lim ∧ off + lim ≤ data.size ∧ data.size < 2 ^ 31
  ne : b ≠ hb

theorem sle_ofNat' (m n : Nat) (hm : m < 2 ^ 31) (hn : n < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 m) (BitVec.ofNat 32 n) = decide (m ≤ n) := by
  rw [BitVec.sle_eq_decide, toInt_ofNat_small hm, toInt_ofNat_small hn]; simp

theorem slt_ofNat (m n : Nat) (hm : m < 2 ^ 31) (hn : n < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 m) (BitVec.ofNat 32 n) = decide (m < n) := by
  rw [BitVec.slt_eq_decide, toInt_ofNat_small hm, toInt_ofNat_small hn]; simp

theorem ofNat_add (m n : Nat) : BitVec.ofNat 32 m + BitVec.ofNat 32 n = BitVec.ofNat 32 (m + n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]

/-- **`hasRemaining()`**: whether the position is below the limit. -/
theorem hasRemaining_runs {Q : Program} (hQ : BufProg Q) {h : Heap} {b hb : Nat} {fs : Array Value}
    {pos lim off : Nat} {data : Array I32} (hB : BufAt h b hb fs pos lim off data) :
    Runs Q (.invoke (.virtual java_nio_Buffer.«hasRemaining».id) [.ref (.addr b)] h)
      (.returned (some (.int (bif decide (pos < lim) then 1#32 else 0#32))) h) := by
  obtain ⟨hp, hl, hs⟩ := hB.bounds
  refine runs_virtual_of_select hB.obj hQ.hasRemainingSel hQ.hasRemaining rfl
    ((java_nio_Buffer.«hasRemaining».correct Q _ h _).2 ?_)
  simp only [AReaches, java_nio_Buffer.«hasRemaining».step, java_nio_Buffer.«hasRemaining».step_b0, Heap.withField,
    Heap.withObj, hB.obj, hB.fpos, hB.flim, RetTy.proj, sle_ofNat' lim pos (by omega) (by omega)]
  by_cases hlt : pos < lim
  · simp only [show decide (lim ≤ pos) = false by simp; omega, Bool.cond_false, hlt, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_nio_Buffer.«hasRemaining».step, java_nio_Buffer.«hasRemaining».step_b5]
    refine ARun.jump ?_
    simp only [java_nio_Buffer.«hasRemaining».step, java_nio_Buffer.«hasRemaining».step_b8]
    exact ARun.halt
  · simp only [show decide (lim ≤ pos) = true by simp; omega, Bool.cond_true, hlt, decide_false, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_nio_Buffer.«hasRemaining».step, java_nio_Buffer.«hasRemaining».step_b7]
    refine ARun.jump ?_
    simp only [java_nio_Buffer.«hasRemaining».step, java_nio_Buffer.«hasRemaining».step_b8]
    exact ARun.halt

/-- The buffer after a `get()`: the position one further. -/
abbrev advanced (h : Heap) (b : Nat) (fs : Array Value) (pos : Nat) : Heap :=
  h.put b (.obj 2935 (fs.setIfInBounds 1 (.int (BitVec.ofNat 32 (pos + 1)))))

/-- `nextGetIndex()` below the limit: the position, which moves on by one. -/
theorem nextGetIndex_runs {Q : Program} (hQ : BufProg Q) {h : Heap} {b hb : Nat} {fs : Array Value}
    {pos lim off : Nat} {data : Array I32} (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) :
    Runs Q (.invoke (.virtual java_nio_Buffer.«nextGetIndex__I».id) [.ref (.addr b)] h)
      (.returned (some (.int (BitVec.ofNat 32 pos))) (advanced h b fs pos)) := by
  obtain ⟨hp, hl, hs⟩ := hB.bounds
  refine runs_virtual_of_select hB.obj hQ.nextGetIndexSel hQ.nextGetIndex rfl
    ((java_nio_Buffer.«nextGetIndex__I».correct Q _ h _).2 ?_)
  simp only [AReaches, java_nio_Buffer.«nextGetIndex__I».step, java_nio_Buffer.«nextGetIndex__I».step_b0, Heap.withField,
    Heap.withObj, hB.obj, hB.fpos, hB.flim, RetTy.proj, slt_ofNat pos lim (by omega) (by omega), hlt, decide_true,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_nio_Buffer.«nextGetIndex__I».step, java_nio_Buffer.«nextGetIndex__I».step_b11, Heap.withObj, hB.obj,
    ofNat_add, advanced]
  exact ARun.halt

/-- `ix(i)`: the index in the array, past the offset. -/
theorem ix_runs {Q : Program} (hQ : BufProg Q) {h : Heap} {b : Nat} {fs : Array Value} {off : Nat}
    (hobj : h.get? b = some (.obj 2935 fs)) (hoff : fs[7]? = some (.int (BitVec.ofNat 32 off))) (i : Nat) :
    Runs Q (.invoke (.virtual java_nio_HeapByteBuffer.«ix».id) [.ref (.addr b), .int (BitVec.ofNat 32 i)] h)
      (.returned (some (.int (BitVec.ofNat 32 (i + off)))) h) := by
  refine runs_virtual_of_select hobj hQ.ixSel hQ.ix rfl ((java_nio_HeapByteBuffer.«ix».correct Q _ _ h _).2 ?_)
  simp only [AReaches, java_nio_HeapByteBuffer.«ix».step, java_nio_HeapByteBuffer.«ix».step_b0, Heap.withField,
    Heap.withObj, hobj, hoff, RetTy.proj, ofNat_add]
  exact ARun.halt

/-- **`get()`** below the limit: the byte at the position (sign-extended, as `byte` is), and the
    position moves on by one; nothing else changes. -/
theorem get_runs {Q : Program} (hQ : BufProg Q) {h : Heap} {b hb : Nat} {fs : Array Value}
    {pos lim off : Nat} {data : Array I32} (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) :
    Runs Q (.invoke (.virtual 13344) [.ref (.addr b)] h)
      (.returned (some (.int (BitVec.signExtend 32 (BitVec.setWidth 8 (data.getD (pos + off) 0#32))))) (advanced h b fs pos)) := by
  obtain ⟨hp, hl, hs⟩ := hB.bounds
  refine runs_virtual_of_select hB.obj hQ.getSel hQ.get rfl ((java_nio_HeapByteBuffer.«get__B».correct Q _ h _).2 ?_)
  simp only [AReaches, java_nio_HeapByteBuffer.«get__B».step, java_nio_HeapByteBuffer.«get__B».step_b0, Heap.withField,
    Heap.withObj, hB.obj, hB.farr, RetTy.proj]
  refine ARun.callRet (nextGetIndex_runs hQ hB hlt) rfl ?_
  have hobj' : (advanced h b fs pos).get? b = some (.obj 2935 (fs.setIfInBounds 1 (.int (BitVec.ofNat 32 (pos + 1))))) :=
    get?_put_self (get?_lt hB.obj)
  have hoff' : (fs.setIfInBounds 1 (.int (BitVec.ofNat 32 (pos + 1))))[7]? = some (.int (BitVec.ofNat 32 off)) := by
    rw [Array.getElem?_setIfInBounds]; simp [hB.foff]
  refine ARun.callRet (ix_runs hQ hobj' hoff' pos) rfl ?_
  have hdata' : (advanced h b fs pos).get? hb = some (.iarr .byte data) := by
    simp only [advanced]; rw [get?_put_ne (Ne.symm hB.ne)]; exact hB.fdata
  have hib : inBounds (BitVec.ofNat 32 (pos + off)) data.size = true := by
    simp only [inBounds, BitVec.slt_eq_decide, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    have hz : (0#32 : I32).toInt = 0 := by decide
    constructor
    · rw [toInt_ofNat_small (by omega)]; omega
    · simp [BitVec.toNat_ofNat]; omega
  have hn : (BitVec.ofNat 32 (pos + off)).toNat = pos + off := by simp [BitVec.toNat_ofNat]; omega
  simp only [Heap.withIArr, hdata', isByteKind, Bool.cond_true, hib, hn]
  exact ARun.halt

end Specs.JDKBuffer
