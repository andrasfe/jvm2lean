import Specs.HttpHeaderMap
import GenHttp.Facts.java_io_FileDescriptor
import GenHttp.Facts.java_io_FileDescriptor_S_1
import GenHttp.Facts.java_io_FileInputStream
import GenHttp.Facts.java_io_FileOutputStream
import GenHttp.Facts.demo_PipeClient
import GenHttp.Facts.demo_PipeServer

/-! # Standard input and output, as GenHttp's programs use them (issue #17)

Facts about the model's natives `FileOutputStream.write(int, boolean)` and
`FileInputStream.read0()` for streams on descriptors 1 and 0. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.PipeIO

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderField Specs.HttpHeaderMap

theorem fos_fd (env : Env) : ClassTable.fieldIdx? (GenHttp.Prog env).classes 2127 "fd" = some 0 := by kernel_rfl
theorem fis_fd (env : Env) : ClassTable.fieldIdx? (GenHttp.Prog env).classes 2124 "fd" = some 0 := by kernel_rfl
theorem fdo_fd (env : Env) : ClassTable.fieldIdx? (GenHttp.Prog env).classes 2122 "fd" = some 0 := by kernel_rfl

theorem nativeCall_write (env : Env) (R : Meta) (P : ClassTable) (h : Heap) (s : Ref) (b a : I32) :
    nativeCall env R P "java/io/FileOutputStream.write:(IZ)V" [.ref s, .int b, .int a] h =
    NativeResult.keepDone (match writeOut P h s [b.toNat % 256] with
          | .ok r => r
          | .error msg => throwNamed R "ioException" (utf16 msg) h) h := by kernel_rfl

theorem nativeCall_read0 (env : Env) (R : Meta) (P : ClassTable) (h : Heap) (s : Nat) :
    nativeCall env R P "java/io/FileInputStream.read0:()I" [.ref (.addr s)] h =
    NativeResult.keepDone (readOne env R P h s) h := by kernel_rfl

/-- The heap after a byte is written on descriptor 1 (standard output). -/
def wrote (h : Heap) (b : I32) : Heap := { h with out := (1, [b.toNat % 256]) :: h.out }

/-- **`write(b, append)`** (the native) on a `FileOutputStream` whose descriptor is 1: the byte
    `b mod 256` goes to standard output. -/
theorem write_runs (env : Env) {h : Heap} {s d : Nat} {fs dfs : Array Value} (b a : I32)
    (hs : h.get? s = some (.obj 2127 fs)) (hf : fs[0]? = some (.ref (.addr d)))
    (hd : h.get? d = some (.obj 2122 dfs)) (hd0 : dfs[0]? = some (.int 1#32)) :
    Runs (GenHttp.Prog env) (.invoke (.special 7934) [.ref (.addr s), .int b, .int a] h)
      (.returned none (wrote h b)) := by
  refine ⟨1, ?_⟩
  simp only [run, invokeStep, resolve, thenOk]
  rw [show (GenHttp.Prog env).methods 7934 = some GenHttp.java_io_FileOutputStream.«write_IZ_V».method by kernel_rfl]
  simp only [GenHttp.java_io_FileOutputStream.«write_IZ_V».method, Bool.cond_true]
  rw [show (GenHttp.Prog env).native = nativeCall env GenHttp.refl from rfl, nativeCall_write]
  simp only [writeOut, fdOf, hs, hf, hd, hd0, fos_fd, fdo_fd, Option.bind]
  rfl

/-- What `read()` returns for standard input `R`: its first byte, or -1 if it is empty. -/
def firstByte : List Nat → I32
  | b :: _ => BitVec.ofNat 32 (b % 256)
  | [] => -1#32

/-- The heap once the record of descriptor 0 is made (its position cell, then its bytes). -/
def recorded (env : Env) (h : Heap) : Heap :=
  let h1 := h.alloc (.larr false #[0#64])
  let h2 := h1.alloc (.iarr .byte (env.stdin.map byteOf).toArray)
  { h2 with named := ("descriptor 0", h.size) :: ("descriptor 0 data", h1.size) :: h2.named }

/-- ... and after `read()`: the position is past the byte read, if there was one. -/
def readHeap (env : Env) (h : Heap) : Heap :=
  match env.stdin with
  | _ :: _ => (recorded env h).setPosition h.size 1
  | [] => recorded env h

theorem key0 : ("descriptor " ++ toString (0#32 : I32).toNat) = "descriptor 0" := rfl
theorem key0dev : ("descriptor 0" ++ " device") = "descriptor 0 device" := rfl
theorem key0data : ("descriptor 0" ++ " data") = "descriptor 0 data" := rfl

/-- **`read0()`** (the native) on a `FileInputStream` whose descriptor is 0, when standard
    input has not been read before: its first byte, or -1. -/
theorem read0_runs (env : Env) {h : Heap} {s d : Nat} {fs dfs : Array Value}
    (hs : h.get? s = some (.obj 2124 fs)) (hf : fs[0]? = some (.ref (.addr d)))
    (hd : h.get? d = some (.obj 2122 dfs)) (hd0 : dfs[0]? = some (.int 0#32))
    (hdev : h.named.lookup "descriptor 0 device" = none) (hrec : h.named.lookup "descriptor 0" = none) :
    Runs (GenHttp.Prog env) (.invoke (.special 7909) [.ref (.addr s)] h)
      (.returned (some (.int (firstByte env.stdin))) (readHeap env h)) := by
  refine ⟨1, ?_⟩
  simp only [run, invokeStep, resolve, thenOk]
  rw [show (GenHttp.Prog env).methods 7909 = some GenHttp.java_io_FileInputStream.«read0».method by kernel_rfl]
  simp only [GenHttp.java_io_FileInputStream.«read0».method, Bool.cond_true]
  rw [show (GenHttp.Prog env).native = nativeCall env GenHttp.refl from rfl, nativeCall_read0]
  simp only [readOne, streamFd, Heap.field?, hs, hf, hd, hd0, fis_fd, fdo_fd, Option.bind]
  have hne : decide ((0#32 : I32) = -1#32) = false := by decide
  simp only [hne, Bool.cond_false, Heap.refill, unread, key0, key0dev, key0data, hdev, hrec, Option.isSome, Bool.cond_false]
  have h0 : decide ((0#32 : I32).toNat = 0) = true := rfl
  simp only [h0, Bool.cond_true]
  unfold readHeap firstByte recorded
  rcases hst : env.stdin with _ | ⟨b, t⟩
  · simp only [List.map_nil, NativeResult.keepDone]; rfl
  · simp only [List.map_cons, NativeResult.keepDone]; rfl

/-! ### `ArrayList.add` on a list with room -/

theorem ofNat_ne {n m : Nat} (hn : n < m) (hm : m < 2 ^ 32) : (BitVec.ofNat 32 n : I32) ≠ BitVec.ofNat 32 m := by
  intro e; have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; omega

/-- **`add(e, elementData, n)`** (the private one) when the array has room: `e` is stored at `n`,
    the size becomes `n + 1`. -/
theorem add3_room (env : Env) {h : Heap} {b a e c n : Nat} {fs : Array Value} {arr : Array Ref} {efs : Array Value}
    (hb : h.get? b = some (.obj 3417 fs)) (ha : h.get? a = some (.rarr (.cls 0) arr)) (hn : n < arr.size)
    (hsz : arr.size < 2 ^ 31) (he : h.get? e = some (.obj c efs)) (hab : a ≠ b)
    (hsub : (GenHttp.Prog env).subTy (.cls c) (.cls 0) = true := by rfl) :
    Runs (GenHttp.Prog env)
      (.invoke (.special 17107) [.ref (.addr b), .ref (.addr e), .ref (.addr a), .int (BitVec.ofNat 32 n)] h)
      (.returned none ((h.put a (.rarr (.cls 0) (arr.setIfInBounds n (.addr e)))).put b
        (.obj 3417 (fs.setIfInBounds 2 (.int (BitVec.ofNat 32 n + 1#32)))))) := by
  have hea : e ≠ a := by intro x; rw [x, ha] at he; cases he
  refine runs_special (GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».at_prog env) rfl
    ((GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».step,
    GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».step_b0, Heap.withArrLen, ha]
  simp only [decide_eq_false (ofNat_ne hn (by omega)), Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».step,
    GenHttp.java_util_ArrayList.«add_Ljava_lang_ObjectALjava_lang_ObjectI_V».step_b7]
  simp only [Heap.withRArr, ha, inBounds_ofNat n arr.size (by omega) (by omega), Bool.cond_true,
    Heap.withAssignable, Heap.tyOf?, he, hsub, Heap.withObj, get?_put_ne (Ne.symm hab), hb,
    show (BitVec.ofNat 32 n : I32).toNat = n by simp [BitVec.toNat_ofNat]; omega]
  exact ARun.halt

/-- The fields of a list with modification count `mc`, on the array `a`, of size `n`. -/
def listOf (mc : I32) (a n : Nat) : Array Value := #[.int mc, .ref (.addr a), .int (BitVec.ofNat 32 n)]

@[simp] theorem listOf_0 (mc : I32) (a n : Nat) : (listOf mc a n)[0]? = some (.int mc) := rfl
@[simp] theorem listOf_1 (mc : I32) (a n : Nat) : (listOf mc a n)[1]? = some (.ref (.addr a)) := rfl
@[simp] theorem listOf_2 (mc : I32) (a n : Nat) : (listOf mc a n)[2]? = some (.int (BitVec.ofNat 32 n)) := rfl

/-- **`list.add(e)`** through `List` on an `ArrayList` whose array has room. -/
theorem add_room (env : Env) {h : Heap} {b a e c n : Nat} {mc : I32} {arr : Array Ref} {efs : Array Value}
    (hb : h.get? b = some (.obj 3417 (listOf mc a n))) (ha : h.get? a = some (.rarr (.cls 0) arr)) (hn : n < arr.size)
    (hsz : arr.size < 2 ^ 31) (he : h.get? e = some (.obj c efs)) (hab : a ≠ b)
    (hsub : (GenHttp.Prog env).subTy (.cls c) (.cls 0) = true := by rfl) (hc : c ≠ 3417 := by decide) :
    Runs (GenHttp.Prog env) (.invoke (.interface 3622 18969) [.ref (.addr b), .ref (.addr e)] h)
      (.returned (some (.int (1#32 &&& 1#32)))
        (((h.put b (.obj 3417 (listOf (mc + 1#32) a n))).put a (.rarr (.cls 0) (arr.setIfInBounds n (.addr e)))).put b
          (.obj 3417 ((listOf (mc + 1#32) a n).setIfInBounds 2 (.int (BitVec.ofNat 32 n + 1#32)))))) := by
  have hb0 : (h.put b (.obj 3417 (listOf (mc + 1#32) a n))).get? b = some (.obj 3417 (listOf (mc + 1#32) a n)) :=
    get?_put_self (get?_lt hb)
  have ha0 : (h.put b (.obj 3417 (listOf (mc + 1#32) a n))).get? a = some (.rarr (.cls 0) arr) := by
    rw [get?_put_ne hab]; exact ha
  have heb : e ≠ b := by intro x; rw [x, hb] at he; simp at he; exact absurd he.1.symm hc
  have he0 : (h.put b (.obj 3417 (listOf (mc + 1#32) a n))).get? e = some (.obj c efs) := by
    rw [get?_put_ne heb]; exact he
  refine runs_interface_of_select hb rfl rfl (GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».at_prog env) rfl
    ((GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step,
    GenHttp.java_util_ArrayList.«add_Ljava_lang_Object_Z».step_b0, Heap.withField, Heap.withObj, hb,
    RetTy.proj, listOf_0]
  rw [show (listOf mc a n).setIfInBounds 0 (.int (mc + 1#32)) = listOf (mc + 1#32) a n from rfl]
  simp only [hb0, listOf_1, listOf_2, RetTy.proj]
  exact ARun.callRet (add3_room env hb0 ha0 hn hsz he0 hab hsub) rfl ARun.halt

/-! ### The streams' constructors -/

/-- `OutputStream()`: `Object()`, which is nothing. -/
theorem outputStreamInit_runs (env : Env) (h : Heap) (b : Nat) :
    Runs (GenHttp.Prog env) (.invoke (.special 8007) [.ref (.addr b)] h) (.returned none h) :=
  runs_special (m := GenHttp.java_io_OutputStream.«new».method) rfl rfl ⟨10, by kernel_rfl⟩

/-- `InputStream()`: `Object()`, which is nothing. -/
theorem inputStreamInit_runs (env : Env) (h : Heap) (b : Nat) :
    Runs (GenHttp.Prog env) (.invoke (.special 7979) [.ref (.addr b)] h) (.returned none h) :=
  runs_special (m := GenHttp.java_io_InputStream.«new».method) rfl rfl ⟨10, by kernel_rfl⟩

/-! ### `FileDescriptor.attach` -/

@[simp] theorem get?_lock (h : Heap) (a x : Nat) : (h.lock a).get? x = h.get? x := rfl
@[simp] theorem size_lock (h : Heap) (a : Nat) : (h.lock a).size = h.size := rfl
@[simp] theorem started_lock (h : Heap) (a c : Nat) : (h.lock a).started c = h.started c := rfl
@[simp] theorem staticsOf_lock (h : Heap) (a c : Nat) : (h.lock a).staticsOf? c = h.staticsOf? c := rfl

section
variable (h : Heap) (a : Nat) (o : HeapObj)
@[simp] theorem statics_put : (h.put a o).statics = h.statics := rfl
@[simp] theorem done_put' : (h.put a o).done = h.done := rfl
@[simp] theorem named_put : (h.put a o).named = h.named := rfl
@[simp] theorem out_put : (h.put a o).out = h.out := rfl
@[simp] theorem locks_put : (h.put a o).locks = h.locks := rfl
@[simp] theorem statics_alloc : (h.alloc o).statics = h.statics := rfl
@[simp] theorem done_alloc' : (h.alloc o).done = h.done := rfl
@[simp] theorem named_alloc : (h.alloc o).named = h.named := rfl
@[simp] theorem out_alloc : (h.alloc o).out = h.out := rfl
@[simp] theorem locks_alloc : (h.alloc o).locks = h.locks := rfl
@[simp] theorem statics_lock : (h.lock a).statics = h.statics := rfl
@[simp] theorem done_lock' : (h.lock a).done = h.done := rfl
@[simp] theorem named_lock : (h.lock a).named = h.named := rfl
@[simp] theorem out_lock : (h.lock a).out = h.out := rfl
@[simp] theorem statics_unlock : (h.unlock a).statics = h.statics := rfl
@[simp] theorem named_unlock : (h.unlock a).named = h.named := rfl
@[simp] theorem out_unlock : (h.unlock a).out = h.out := rfl
@[simp] theorem done_unlock' : (h.unlock a).done = h.done := rfl
@[simp] theorem get?_unlock (x : Nat) : (h.unlock a).get? x = h.get? x := rfl
@[simp] theorem size_unlock : (h.unlock a).size = h.size := rfl
end

theorem filter_of_lookup {l : List (Nat × Nat)} {a : Nat} (hl : l.lookup a = none) :
    l.filter (fun p => !decide (p.1 = a)) = l := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : a = k
    · subst hk; simp [List.lookup] at hl
    · have hk' : (a == k) = false := by simpa using hk
      simp only [List.lookup, hk'] at hl
      simp [List.filter, ih hl, Ne.symm hk]

/-- What `attach` leaves as it was, and what it changes: the descriptor's `otherParents`. -/
structure Attached (h h' : Heap) (fd : Nat) (dfs : Array Value) : Prop where
  statics : h'.statics = h.statics
  done : h'.done = h.done
  named : h'.named = h.named
  out : h'.out = h.out
  locks : h'.locks = h.locks
  size : h.size ≤ h'.size
  objs : ∀ a, a < h.size → a ≠ fd → h'.get? a = h.get? a
  fd : ∃ l, h'.get? fd = some (.obj 2122 (dfs.setIfInBounds 3 (.ref (.addr l))))

/-- **`fd.attach(c)`** on a descriptor that has a parent stream (`parent`, field 2) and no other
    (`otherParents`, field 3, null) — as the standard descriptors are once `System` has made its
    streams: the two go into a new `ArrayList`, the descriptor's `otherParents`. -/
theorem attach_runs (env : Env) {h : Heap} {fd p c e0 pc cc : Nat} {dfs pfs cfs : Array Value}
    (hd : h.get? fd = some (.obj 2122 dfs)) (hd2 : dfs[2]? = some (.ref (.addr p))) (hd3 : dfs[3]? = some (.ref .null))
    (hp : h.get? p = some (.obj pc pfs)) (hc : h.get? c = some (.obj cc cfs))
    (hL : ListReady h e0) (hA : h.started 3417 = true) (hM : h.started 2251 = true) (hlk : h.locks.lookup fd = none)
    (hpsub : (GenHttp.Prog env).subTy (.cls pc) (.cls 0) = true) (hcsub : (GenHttp.Prog env).subTy (.cls cc) (.cls 0) = true)
    (hpc : pc ≠ 3417) (hcc : cc ≠ 3417) (hpf : pc ≠ 2122) (hcf : cc ≠ 2122) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.virtual 7880) [.ref (.addr fd), .ref (.addr c)] h) (.returned none h') ∧
      Attached h h' fd dfs := by
  have hfl : (GenHttp.Prog env).fieldsOf 3417 = #[.int 0#32, .ref .null, .int 0#32] := by kernel_rfl
  have hfd := get?_lt hd
  have hpl := get?_lt hp
  have hcl := get?_lt hc
  obtain ⟨ws, hsw, hw3, he0⟩ := hL
  have he0l := get?_lt he0
  -- the new list, at N = h.size
  obtain ⟨H1, eH1⟩ : ∃ x, x = (h.lock fd).alloc (.obj 3417 #[.int 0#32, .ref .null, .int 0#32]) := ⟨_, rfl⟩
  have s1 : H1.size = h.size + 1 := by rw [eH1, size_alloc]; rfl
  have g1 : ∀ a, a < h.size → H1.get? a = h.get? a := fun a ha => by rw [eH1, get?_alloc_lt (by simpa using ha)]; rfl
  have n1 : H1.get? h.size = some (.obj 3417 #[.int 0#32, .ref .null, .int 0#32]) := by
    rw [eH1]; exact get?_alloc_self (h.lock fd) _
  have hL1 : ListReady H1 e0 := ⟨ws, by rw [eH1]; exact hsw, hw3, by rw [g1 e0 he0l]; exact he0⟩
  have hinit := arrayListInit_runs env hL1 n1
  obtain ⟨H2, eH2⟩ : ∃ x, x = (H1.put h.size (.obj 3417 (#[.int 0#32, .ref .null, .int 0#32].setIfInBounds 0 (.int 0#32)))).put
      h.size (.obj 3417 ((#[.int 0#32, .ref .null, .int 0#32].setIfInBounds 0 (.int 0#32)).setIfInBounds 1 (.ref (.addr e0)))) :=
    ⟨_, rfl⟩
  rw [← eH2] at hinit
  have s2 : H2.size = h.size + 1 := by rw [eH2, size_put, size_put, s1]
  have g2 : ∀ a, a < h.size → H2.get? a = h.get? a := fun a ha => by
    rw [eH2, get?_put_ne (by omega), get?_put_ne (by omega), g1 a ha]
  have n2 : H2.get? h.size = some (.obj 3417 (emptyList 0#32 e0)) := by
    rw [eH2, get?_put_self (by rw [size_put, s1]; omega)]; rfl
  -- the descriptor holds it
  obtain ⟨H3, eH3⟩ : ∃ x, x = H2.put fd (.obj 2122 (dfs.setIfInBounds 3 (.ref (.addr h.size)))) := ⟨_, rfl⟩
  have s3 : H3.size = h.size + 1 := by rw [eH3, size_put, s2]
  have g3 : ∀ a, a < h.size → a ≠ fd → H3.get? a = h.get? a := fun a ha hne => by
    rw [eH3, get?_put_ne hne, g2 a ha]
  have n3 : H3.get? h.size = some (.obj 3417 (emptyList 0#32 e0)) := by rw [eH3, get?_put_ne (by omega), n2]
  have f3 : H3.get? fd = some (.obj 2122 (dfs.setIfInBounds 3 (.ref (.addr h.size)))) := by
    rw [eH3, get?_put_self (by rw [s2]; omega)]
  have npf : p ≠ fd := by intro e; rw [e, hd] at hp; simp at hp; exact hpf hp.1.symm
  have ncf : c ≠ fd := by intro e; rw [e, hd] at hc; simp at hc; exact hcf hc.1.symm
  -- the parent goes in
  have hL3 : ListReady H3 e0 := ⟨ws, by rw [eH3, eH2, eH1]; exact hsw, hw3, by
    rw [g3 e0 he0l (by intro e; rw [e, hd] at he0; cases he0)]; exact he0⟩
  have hM3 : H3.started 2251 = true := by rw [eH3, eH2, eH1]; exact hM
  have hadd1 := add_empty env hL3 hM3 n3 (by rw [g3 p hpl npf]; exact hp) hpsub hpc
  obtain ⟨H4, eH4⟩ : ∃ x, x = addedHeap (H3.put h.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) h.size p e0 (0#32 + 1#32) :=
    ⟨_, rfl⟩
  rw [← eH4] at hadd1
  have s4 : H4.size = h.size + 2 := by
    rw [eH4]; simp only [addedHeap, size_put, size_alloc, s3]
  have g4 : ∀ a, a < h.size → a ≠ fd → H4.get? a = h.get? a := fun a ha hne => by
    rw [eH4]; simp only [addedHeap]
    rw [get?_put_ne (by omega), get?_put_ne (by rw [size_put]; omega), get?_put_ne (by omega), get?_alloc_lt (by rw [size_put]; omega),
      get?_put_ne (by omega), g3 a ha hne]
  have f4 : H4.get? fd = some (.obj 2122 (dfs.setIfInBounds 3 (.ref (.addr h.size)))) := by
    rw [eH4]; simp only [addedHeap]
    rw [get?_put_ne (by omega), get?_put_ne (by rw [size_put]; omega), get?_put_ne (by omega), get?_alloc_lt (by rw [size_put]; omega),
      get?_put_ne (by omega), f3]
  have n4 : H4.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32) (h.size + 1) 1)) := by
    rw [eH4]; simp only [addedHeap, size_put, s3]
    rw [get?_put_self (by simp only [size_put, size_alloc, s3]; omega)]
    rfl
  have a4 : H4.get? (h.size + 1) = some (.rarr (.cls 0) ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr p))) := by
    rw [eH4]; simp only [addedHeap, size_put, s3]
    rw [get?_put_ne (by omega), get?_put_self (by simp only [size_put, size_alloc, s3]; omega)]
  have c4 : H4.get? c = some (.obj cc cfs) := by rw [g4 c hcl ncf]; exact hc
  have hadd2 := add_room env n4 a4 (by simp) (by simp) c4 (by omega) hcsub hcc
  obtain ⟨H5, eH5⟩ : ∃ x, x = ((H4.put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32) (h.size + 1) 1))).put (h.size + 1)
      (.rarr (.cls 0) (((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr p)).setIfInBounds 1 (.addr c)))).put h.size
      (.obj 3417 ((listOf (0#32 + 1#32 + 1#32) (h.size + 1) 1).setIfInBounds 2 (.int (BitVec.ofNat 32 1 + 1#32)))) := ⟨_, rfl⟩
  rw [← eH5] at hadd2
  have hl5 : H5.locks = (h.lock fd).locks := by
    rw [eH5, eH4, eH3, eH2, eH1]; simp only [addedHeap, locks_put, locks_alloc]
  have h0 : h.lockCount fd = 0 := by simp [Heap.lockCount, hlk]
  have hc5' : H5.lockCount fd = 1 := by
    simp only [Heap.lockCount, hl5, Heap.lock, List.lookup, beq_self_eq_true, Option.getD_some]; rw [← Heap.lockCount, h0]
  have hc5 : (H5.lockCount fd = 0) = False := by rw [hc5']; simp
  have s5 : H5.size = h.size + 2 := by rw [eH5]; simp only [size_put, s4]
  refine ⟨H5.unlock fd, runs_virtual_of_select hd rfl (GenHttp.java_io_FileDescriptor.«attach».at_prog env) rfl
    ((GenHttp.java_io_FileDescriptor.«attach».correct _ _ _ h _).2 ?_), ?_⟩
  · simp only [AReaches, GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b0,
      Ref.withAddr, Heap.withField, Heap.withObj, get?_lock, hd, hd2, RetTy.proj]
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b6]
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b11, Heap.withField, Heap.withObj, get?_lock, hd, hd3, RetTy.proj]
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b13]
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b14, hfl]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simpa using hA)) ?_
    rw [← eH1]
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b16, size_lock]
    refine ARun.callRet hinit rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b18, Heap.withObj, g2 fd hfd, hd]
    rw [← eH3]
    refine ARun.jump ?_
    have d3 : 3 < dfs.size := by
      rcases Nat.lt_or_ge 3 dfs.size with x | x
      · exact x
      · rw [Array.getElem?_eq_none x] at hd3; cases hd3
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b19, Heap.withField, Heap.withObj, f3, RetTy.proj, setIf_self d3]
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b21, Heap.withField, Heap.withObj, f3, RetTy.proj, setIf_other (show 3 ≠ 2 by decide), hd2]
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b23]
    refine ARun.callRet hadd1 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b24, Heap.withField, Heap.withObj, f4, RetTy.proj, setIf_self d3]
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b27]
    refine ARun.callRet hadd2 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b29]
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b36, Ref.withAddr, hc5, decide_false, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_io_FileDescriptor.«attach».step, GenHttp.java_io_FileDescriptor.«attach».step_b38]
    exact ARun.halt
  · have st : H5.statics = h.statics ∧ H5.done = h.done ∧ H5.named = h.named ∧ H5.out = h.out := by
      rw [eH5, eH4, eH3, eH2, eH1]; simp only [addedHeap, statics_put, statics_alloc, statics_lock, done_put', done_alloc',
        done_lock', named_put, named_alloc, named_lock, out_put, out_alloc, out_lock, and_self]
    refine ⟨by rw [statics_unlock, st.1], by rw [done_unlock', st.2.1], by rw [named_unlock, st.2.2.1],
      by rw [out_unlock, st.2.2.2], ?_, ?_, ?_, ⟨h.size, ?_⟩⟩
    · simp only [Heap.unlock, hc5', hl5]
      simp only [Heap.lock, List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [filter_of_lookup hlk, filter_of_lookup hlk]
      rfl
    · rw [size_unlock, s5]; omega
    · intro a ha hne
      rw [get?_unlock, eH5, get?_put_ne (by omega), get?_put_ne (by omega), get?_put_ne (by omega), g4 a ha hne]
    · rw [get?_unlock, eH5, get?_put_ne (by omega), get?_put_ne (by omega), get?_put_ne (by omega), f4]

/-! ### `new FileOutputStream(fd)`, `new FileInputStream(fd)` -/

/-- What a stream's constructor leaves as it was, and what it makes: the stream `s` (of class `c`)
    on the descriptor `fd`, which now has it among its streams. -/
structure Opened (h h' : Heap) (c s fd : Nat) (dfs : Array Value) : Prop where
  statics : h'.statics = h.statics
  done : h'.done = h.done
  named : h'.named = h.named
  out : h'.out = h.out
  locks : h'.locks = h.locks
  size : h.size ≤ h'.size
  objs : ∀ a, a < h.size → a ≠ fd → a ≠ s → h'.get? a = h.get? a
  onFd : ∃ l, h'.get? fd = some (.obj 2122 (dfs.setIfInBounds 3 (.ref (.addr l))))
  made : ∃ sfs, h'.get? s = some (.obj c sfs) ∧ sfs[0]? = some (.ref (.addr fd))

/-- **`new FileOutputStream(fd)`**'s constructor on the stream `s`, for a descriptor as in
    `attach_runs`. -/
theorem fosInit_runs (env : Env) {h : Heap} {s fd p e0 pc : Nat} {fs dfs pfs : Array Value}
    (hs : h.get? s = some (.obj 2127 fs)) (hfs : fs.size = 5)
    (hd : h.get? fd = some (.obj 2122 dfs)) (hd2 : dfs[2]? = some (.ref (.addr p))) (hd3 : dfs[3]? = some (.ref .null))
    (hp : h.get? p = some (.obj pc pfs)) (hps : p ≠ s)
    (hL : ListReady h e0) (hO : h.started 0 = true) (hA : h.started 3417 = true) (hM : h.started 2251 = true)
    (hlk : h.locks.lookup fd = none)
    (hpsub : (GenHttp.Prog env).subTy (.cls pc) (.cls 0) = true) (hpc : pc ≠ 3417) (hpf : pc ≠ 2122) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special 35492) [.ref (.addr s), .ref (.addr fd)] h) (.returned none h') ∧
      Opened h h' 2127 s fd dfs := by
  have hsl := get?_lt hs
  have hfd := get?_lt hd
  have hpl := get?_lt hp
  have nsf : s ≠ fd := by intro e; rw [e, hd] at hs; simp at hs
  obtain ⟨ws, hsw, hw3, he0⟩ := hL
  have he0l := get?_lt he0
  have nes : e0 ≠ s := by intro e; rw [e, hs] at he0; cases he0
  obtain ⟨H1, eH1⟩ : ∃ x, x = h.alloc (.obj 0 ((GenHttp.Prog env).fieldsOf 0)) := ⟨_, rfl⟩
  have g1 : ∀ a, a < h.size → H1.get? a = h.get? a := fun a ha => by rw [eH1, get?_alloc_lt ha]
  have s1 : H1.size = h.size + 1 := by rw [eH1, size_alloc]
  obtain ⟨H3, eH3⟩ : ∃ x, x = ((H1.put s (.obj 2127 (fs.setIfInBounds 3 (.ref (.addr h.size))))).put s
      (.obj 2127 ((fs.setIfInBounds 3 (.ref (.addr h.size))).setIfInBounds 0 (.ref (.addr fd))))).put s
      (.obj 2127 (((fs.setIfInBounds 3 (.ref (.addr h.size))).setIfInBounds 0 (.ref (.addr fd))).setIfInBounds 2 (.ref .null))) :=
    ⟨_, rfl⟩
  have s3 : H3.size = h.size + 1 := by rw [eH3, size_put, size_put, size_put, s1]
  have g3 : ∀ a, a < h.size → a ≠ s → H3.get? a = h.get? a := fun a ha hne => by
    rw [eH3, get?_put_ne hne, get?_put_ne hne, get?_put_ne hne, g1 a ha]
  have f3 : H3.get? s = some (.obj 2127
      (((fs.setIfInBounds 3 (.ref (.addr h.size))).setIfInBounds 0 (.ref (.addr fd))).setIfInBounds 2 (.ref .null))) := by
    rw [eH3, get?_put_self (by simp only [size_put, s1]; omega)]
  have st3 : H3.statics = h.statics ∧ H3.done = h.done ∧ H3.named = h.named ∧ H3.out = h.out ∧ H3.locks = h.locks := by
    rw [eH3, eH1]; simp only [statics_put, statics_alloc, done_put', done_alloc', named_put, named_alloc, out_put, out_alloc,
      locks_put, locks_alloc, and_self]
  have sted : ∀ c, H3.started c = h.started c := fun c => by
    simp only [Heap.started, Heap.staticsOf?, st3.1, st3.2.1]
  obtain ⟨Hf, hrun, hat⟩ := attach_runs env (h := H3) (c := s) (by rw [g3 fd hfd (Ne.symm nsf)]; exact hd) hd2 hd3
    (by rw [g3 p hpl hps]; exact hp) f3
    ⟨ws, by simp only [Heap.staticsOf?, st3.1] at hsw ⊢; exact hsw, hw3, by rw [g3 e0 he0l nes]; exact he0⟩
    (by rw [sted]; exact hA) (by rw [sted]; exact hM) (by rw [st3.2.2.2.2]; exact hlk) hpsub rfl hpc (by decide) hpf (by decide)
  refine ⟨Hf, runs_special (GenHttp.java_io_FileOutputStream.«new_Ljava_io_FileDescriptor_V».at_prog env) rfl ((GenHttp.java_io_FileOutputStream.«new_Ljava_io_FileDescriptor_V».correct _ _ _ h _).2 ?_), ?_⟩
  · simp only [AReaches, GenHttp.java_io_FileOutputStream.«new_Ljava_io_FileDescriptor_V».step, GenHttp.java_io_FileOutputStream.«new_Ljava_io_FileDescriptor_V».step_b0]
    refine ARun.callRet (outputStreamInit_runs env h s) rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ hO) ?_
    rw [← eH1]
    refine ARun.callRet (objectInit_runs env H1 h.size) rfl ?_
    simp only [Heap.withObj, g1 s hsl, hs]
    refine ARun.jump ?_
    have hsl1 : s < H1.size := by rw [s1]; omega
    simp only [GenHttp.java_io_FileOutputStream.«new_Ljava_io_FileDescriptor_V».step, GenHttp.java_io_FileOutputStream.«new_Ljava_io_FileDescriptor_V».step_b13, Heap.withObj, Heap.withField, get?_put_self, size_put, hsl1, RetTy.proj, setIf_other (show 2 ≠ 0 by decide),
      setIf_self (show 0 < ((fs.setIfInBounds 3 (Value.ref (Ref.addr h.size))).setIfInBounds 0 (.ref (.addr fd))).size by simp; omega)]
    rw [← eH3, setIf_self (by simp; omega)]
    simp only [RetTy.proj]
    exact ARun.callRet hrun rfl ARun.halt
  · have hsl3 : s < H3.size := by rw [s3]; omega
    refine ⟨by rw [hat.statics, st3.1], by rw [hat.done, st3.2.1], by rw [hat.named, st3.2.2.1], by rw [hat.out, st3.2.2.2.1],
      by rw [hat.locks, st3.2.2.2.2], by have := hat.size; omega, ?_, ?_, ?_⟩
    · intro a ha hfa hsa; rw [hat.objs a (by omega) hfa, g3 a ha hsa]
    · obtain ⟨l, hl⟩ := hat.fd; exact ⟨l, hl⟩
    · refine ⟨_, by rw [hat.objs s hsl3 nsf, f3], ?_⟩
      rw [setIf_other (show 2 ≠ 0 by decide)]; exact setIf_self (by simp; omega)

/-- **`new FileInputStream(fd)`**'s constructor on the stream `s`, for a descriptor as in
    `attach_runs`. -/
theorem fisInit_runs (env : Env) {h : Heap} {s fd p e0 pc : Nat} {fs dfs pfs : Array Value}
    (hs : h.get? s = some (.obj 2124 fs)) (hfs : fs.size = 6)
    (hd : h.get? fd = some (.obj 2122 dfs)) (hd2 : dfs[2]? = some (.ref (.addr p))) (hd3 : dfs[3]? = some (.ref .null))
    (hp : h.get? p = some (.obj pc pfs)) (hps : p ≠ s)
    (hL : ListReady h e0) (hO : h.started 0 = true) (hA : h.started 3417 = true) (hM : h.started 2251 = true)
    (hlk : h.locks.lookup fd = none)
    (hpsub : (GenHttp.Prog env).subTy (.cls pc) (.cls 0) = true) (hpc : pc ≠ 3417) (hpf : pc ≠ 2122) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.special 35491) [.ref (.addr s), .ref (.addr fd)] h) (.returned none h') ∧
      Opened h h' 2124 s fd dfs := by
  have hsl := get?_lt hs
  have hfd := get?_lt hd
  have hpl := get?_lt hp
  have nsf : s ≠ fd := by intro e; rw [e, hd] at hs; simp at hs
  obtain ⟨ws, hsw, hw3, he0⟩ := hL
  have he0l := get?_lt he0
  have nes : e0 ≠ s := by intro e; rw [e, hs] at he0; cases he0
  obtain ⟨H1, eH1⟩ : ∃ x, x = h.alloc (.obj 0 ((GenHttp.Prog env).fieldsOf 0)) := ⟨_, rfl⟩
  have g1 : ∀ a, a < h.size → H1.get? a = h.get? a := fun a ha => by rw [eH1, get?_alloc_lt ha]
  have s1 : H1.size = h.size + 1 := by rw [eH1, size_alloc]
  obtain ⟨H3, eH3⟩ : ∃ x, x = ((H1.put s (.obj 2124 (fs.setIfInBounds 3 (.ref (.addr h.size))))).put s
      (.obj 2124 ((fs.setIfInBounds 3 (.ref (.addr h.size))).setIfInBounds 0 (.ref (.addr fd))))).put s
      (.obj 2124 (((fs.setIfInBounds 3 (.ref (.addr h.size))).setIfInBounds 0 (.ref (.addr fd))).setIfInBounds 1 (.ref .null))) :=
    ⟨_, rfl⟩
  have s3 : H3.size = h.size + 1 := by rw [eH3, size_put, size_put, size_put, s1]
  have g3 : ∀ a, a < h.size → a ≠ s → H3.get? a = h.get? a := fun a ha hne => by
    rw [eH3, get?_put_ne hne, get?_put_ne hne, get?_put_ne hne, g1 a ha]
  have f3 : H3.get? s = some (.obj 2124
      (((fs.setIfInBounds 3 (.ref (.addr h.size))).setIfInBounds 0 (.ref (.addr fd))).setIfInBounds 1 (.ref .null))) := by
    rw [eH3, get?_put_self (by simp only [size_put, s1]; omega)]
  have st3 : H3.statics = h.statics ∧ H3.done = h.done ∧ H3.named = h.named ∧ H3.out = h.out ∧ H3.locks = h.locks := by
    rw [eH3, eH1]; simp only [statics_put, statics_alloc, done_put', done_alloc', named_put, named_alloc, out_put, out_alloc,
      locks_put, locks_alloc, and_self]
  have sted : ∀ c, H3.started c = h.started c := fun c => by
    simp only [Heap.started, Heap.staticsOf?, st3.1, st3.2.1]
  obtain ⟨Hf, hrun, hat⟩ := attach_runs env (h := H3) (c := s) (by rw [g3 fd hfd (Ne.symm nsf)]; exact hd) hd2 hd3
    (by rw [g3 p hpl hps]; exact hp) f3
    ⟨ws, by simp only [Heap.staticsOf?, st3.1] at hsw ⊢; exact hsw, hw3, by rw [g3 e0 he0l nes]; exact he0⟩
    (by rw [sted]; exact hA) (by rw [sted]; exact hM) (by rw [st3.2.2.2.2]; exact hlk) hpsub rfl hpc (by decide) hpf (by decide)
  refine ⟨Hf, runs_special (GenHttp.java_io_FileInputStream.«new_Ljava_io_FileDescriptor_V».at_prog env) rfl ((GenHttp.java_io_FileInputStream.«new_Ljava_io_FileDescriptor_V».correct _ _ _ h _).2 ?_), ?_⟩
  · simp only [AReaches, GenHttp.java_io_FileInputStream.«new_Ljava_io_FileDescriptor_V».step, GenHttp.java_io_FileInputStream.«new_Ljava_io_FileDescriptor_V».step_b0]
    refine ARun.callRet (inputStreamInit_runs env h s) rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ hO) ?_
    rw [← eH1]
    refine ARun.callRet (objectInit_runs env H1 h.size) rfl ?_
    simp only [Heap.withObj, g1 s hsl, hs]
    refine ARun.jump ?_
    have hsl1 : s < H1.size := by rw [s1]; omega
    simp only [GenHttp.java_io_FileInputStream.«new_Ljava_io_FileDescriptor_V».step, GenHttp.java_io_FileInputStream.«new_Ljava_io_FileDescriptor_V».step_b13, Heap.withObj, Heap.withField, get?_put_self, size_put, hsl1, RetTy.proj, setIf_other (show 1 ≠ 0 by decide),
      setIf_self (show 0 < ((fs.setIfInBounds 3 (Value.ref (Ref.addr h.size))).setIfInBounds 0 (.ref (.addr fd))).size by simp; omega)]
    rw [← eH3, setIf_self (by simp; omega)]
    simp only [RetTy.proj]
    exact ARun.callRet hrun rfl ARun.halt
  · have hsl3 : s < H3.size := by rw [s3]; omega
    refine ⟨by rw [hat.statics, st3.1], by rw [hat.done, st3.2.1], by rw [hat.named, st3.2.2.1], by rw [hat.out, st3.2.2.2.1],
      by rw [hat.locks, st3.2.2.2.2], by have := hat.size; omega, ?_, ?_, ?_⟩
    · intro a ha hfa hsa; rw [hat.objs a (by omega) hfa, g3 a ha hsa]
    · obtain ⟨l, hl⟩ := hat.fd; exact ⟨l, hl⟩
    · refine ⟨_, by rw [hat.objs s hsl3 nsf, f3], ?_⟩
      rw [setIf_other (show 1 ≠ 0 by decide)]; exact setIf_self (by simp; omega)

/-! ### `write(int)`, `read()` -/

/-- **`out.write(b)`** on a `FileOutputStream` on descriptor 1, with JFR's tracing off: the byte
    goes to standard output. -/
theorem writeI_runs (env : Env) {h : Heap} {s fd ja : Nat} {sfs dfs ws jfs : Array Value} {ap : I32} (b : I32)
    (hs : h.get? s = some (.obj 2127 sfs)) (hs0 : sfs[0]? = some (.ref (.addr fd)))
    (hd : h.get? fd = some (.obj 2122 dfs)) (hd0 : dfs[0]? = some (.int 1#32)) (hd5 : dfs[5]? = some (.int ap))
    (hF : h.started 2127 = true) (hW : h.staticsOf? 2127 = some ws) (hw0 : ws[0]? = some (.ref (.addr ja)))
    (hw1 : ws[1]? = some (.int 0#32)) (hja : h.get? ja = some (.obj 2123 jfs)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 7933) [.ref (.addr s), .int b] h) (.returned none (wrote h b)) := by
  have hga : Runs (GenHttp.Prog env) (.invoke (.interface 4765 25042) [.ref (.addr ja), .ref (.addr fd)] h)
      (.returned (some (.int (ap &&& 1#32))) h) := by
    refine runs_interface_of_select hja rfl rfl (GenHttp.java_io_FileDescriptor_S_1.«getAppend».at_prog env) rfl ((GenHttp.java_io_FileDescriptor_S_1.«getAppend».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_io_FileDescriptor_S_1.«getAppend».step, GenHttp.java_io_FileDescriptor_S_1.«getAppend».step_b0, Heap.withField, Heap.withObj, hd, hd5, RetTy.proj]
    exact ARun.halt
  refine runs_virtual_of_select hs rfl (GenHttp.java_io_FileOutputStream.«write_I_V».at_prog env) rfl ((GenHttp.java_io_FileOutputStream.«write_I_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_io_FileOutputStream.«write_I_V».step, GenHttp.java_io_FileOutputStream.«write_I_V».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hF) ?_
  simp only [Heap.withStatic, Heap.withStatics, hW, hw0, RetTy.proj, Heap.withField, Heap.withObj, hs, hs0]
  refine ARun.callRet hga rfl ?_
  refine ARun.initOk (init_of ⟨_, rfl⟩ hF) ?_
  simp only [Heap.withStatic, Heap.withStatics, hW, hw1, RetTy.proj, decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_io_FileOutputStream.«write_I_V».step, GenHttp.java_io_FileOutputStream.«write_I_V».step_b14]
  exact ARun.callRet (write_runs env b _ hs hs0 hd hd0) rfl ARun.halt

/-- **`in.read()`** on a `FileInputStream` on descriptor 0, with JFR's tracing off, when standard
    input has not been read before: its first byte, or -1. -/
theorem readI_runs (env : Env) {h : Heap} {s fd : Nat} {sfs dfs ws : Array Value}
    (hs : h.get? s = some (.obj 2124 sfs)) (hs0 : sfs[0]? = some (.ref (.addr fd)))
    (hd : h.get? fd = some (.obj 2122 dfs)) (hd0 : dfs[0]? = some (.int 0#32))
    (hF : h.started 2124 = true) (hW : h.staticsOf? 2124 = some ws) (hw1 : ws[1]? = some (.int 0#32))
    (hdev : h.named.lookup "descriptor 0 device" = none) (hrec : h.named.lookup "descriptor 0" = none) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 7910) [.ref (.addr s)] h)
      (.returned (some (.int (firstByte env.stdin))) (readHeap env h)) := by
  refine runs_virtual_of_select hs rfl (GenHttp.java_io_FileInputStream.«read__I».at_prog env) rfl ((GenHttp.java_io_FileInputStream.«read__I».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_io_FileInputStream.«read__I».step, GenHttp.java_io_FileInputStream.«read__I».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hF) ?_
  simp only [Heap.withStatic, Heap.withStatics, hW, hw1, RetTy.proj, decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_io_FileInputStream.«read__I».step, GenHttp.java_io_FileInputStream.«read__I».step_b7]
  exact ARun.callRet (read0_runs env hs hs0 hd hd0 hdev hrec) rfl ARun.halt

/-! ### The two programs -/

theorem runs_static {Q : Program} {c g : Nat} {m : Method} {args : List Value} {h : Heap} {o : Outcome}
    (hc : ∃ C, Q.classes c = some C) (hs : h.started c = true) (hm : Q.methods g = some m) (hn : m.native = false)
    (ht : Terminates Q m (entryFrame m args) h o) : Runs Q (.invoke (.static c g) args h) o := by
  obtain ⟨k, hk⟩ := init_of hc hs
  obtain ⟨n, hrun⟩ := ht
  refine ⟨max k n + 1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve]
  rw [run_mono_le Q hk (Nat.le_max_left k n)]
  simp only [thenOk, hm, hn, Bool.cond_false]
  exact run_mono_le Q hrun (Nat.le_max_right k n)

section
variable (h : Heap) (b : I32)
@[simp] theorem get?_wrote (x : Nat) : (wrote h b).get? x = h.get? x := rfl
@[simp] theorem size_wrote : (wrote h b).size = h.size := rfl
@[simp] theorem statics_wrote : (wrote h b).statics = h.statics := rfl
@[simp] theorem done_wrote : (wrote h b).done = h.done := rfl
@[simp] theorem named_wrote : (wrote h b).named = h.named := rfl
@[simp] theorem locks_wrote : (wrote h b).locks = h.locks := rfl
@[simp] theorem out_wrote : (wrote h b).out = (1, [b.toNat % 256]) :: h.out := rfl
end

/-- A heap in which the standard streams are as `System` makes them (`initPhase1`): the
    descriptors `FileDescriptor.in` (0) and `.out` (1) each have one stream (`System.in`'s
    `FileInputStream`, `System.out`'s `FileOutputStream`); the classes the programs use are
    initialised, JFR's tracing is off; standard input has not been read, and is not a device. -/
structure Std (h : Heap) (fdIn fdOut pin pout e0 ja : Nat) (ifs ofs : Array Value) : Prop where
  o0 : h.started 0 = true
  fdCls : h.started 2122 = true
  fisCls : h.started 2124 = true
  fosCls : h.started 2127 = true
  listCls : h.started 3417 = true
  mathCls : h.started 2251 = true
  fdStatics : ∃ ws, h.staticsOf? 2122 = some ws ∧ ws[0]? = some (.ref (.addr fdIn)) ∧ ws[1]? = some (.ref (.addr fdOut))
  inObj : h.get? fdIn = some (.obj 2122 ifs)
  in0 : ifs[0]? = some (.int 0#32)
  in2 : ifs[2]? = some (.ref (.addr pin))
  in3 : ifs[3]? = some (.ref .null)
  pinObj : ∃ f, h.get? pin = some (.obj 2124 f)
  outObj : h.get? fdOut = some (.obj 2122 ofs)
  out0 : ofs[0]? = some (.int 1#32)
  out2 : ofs[2]? = some (.ref (.addr pout))
  out3 : ofs[3]? = some (.ref .null)
  out5 : ∃ ap, ofs[5]? = some (.int ap)
  poutObj : ∃ f, h.get? pout = some (.obj 2127 f)
  fosStatics : ∃ ws, h.staticsOf? 2127 = some ws ∧ ws[0]? = some (.ref (.addr ja)) ∧ ws[1]? = some (.int 0#32)
  jaObj : ∃ f, h.get? ja = some (.obj 2123 f)
  fisStatics : ∃ ws, h.staticsOf? 2124 = some ws ∧ ws[1]? = some (.int 0#32)
  list : ListReady h e0
  lockIn : h.locks.lookup fdIn = none
  lockOut : h.locks.lookup fdOut = none
  dev : h.named.lookup "descriptor 0 device" = none
  fresh : h.named.lookup "descriptor 0" = none

theorem out_readHeap (env : Env) (h : Heap) : (readHeap env h).out = h.out := by
  unfold readHeap recorded; split <;> rfl

theorem started_eq {h h' : Heap} (hs : h'.statics = h.statics) (hd : h'.done = h.done) (c : Nat) :
    h'.started c = h.started c := by simp only [Heap.started, Heap.staticsOf?, hs, hd]

theorem staticsOf_eq {h h' : Heap} (hs : h'.statics = h.statics) (c : Nat) : h'.staticsOf? c = h.staticsOf? c := by
  simp only [Heap.staticsOf?, hs]

/-- **`PipeClient.run()`**: it writes `'?'` (63) to standard output, and returns the first byte
    of standard input (-1 if it is empty). -/
theorem client_runs (env : Env) {h : Heap} {fdIn fdOut pin pout e0 ja : Nat} {ifs ofs : Array Value}
    (hS : Std h fdIn fdOut pin pout e0 ja ifs ofs) (hC : h.started 13672 = true) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.static 13672 75057) [] h)
        (.returned (some (.int (firstByte env.stdin))) h') ∧ h'.out = (1, [63]) :: h.out := by
  obtain ⟨fws, hfw, hfw0, hfw1⟩ := hS.fdStatics
  obtain ⟨pof, hpo⟩ := hS.poutObj
  obtain ⟨pif, hpi⟩ := hS.pinObj
  obtain ⟨ap, hap⟩ := hS.out5
  obtain ⟨jf, hja⟩ := hS.jaObj
  obtain ⟨ows, how, how0, how1⟩ := hS.fosStatics
  obtain ⟨iws, hiw, hiw1⟩ := hS.fisStatics
  obtain ⟨lws, hlw, hlw3, he0⟩ := hS.list
  have lIn := get?_lt hS.inObj
  have lOut := get?_lt hS.outObj
  have lpo := get?_lt hpo
  have lpi := get?_lt hpi
  have lja := get?_lt hja
  have le0 := get?_lt he0
  have nio : fdIn ≠ fdOut := by
    intro e; have := hS.inObj; rw [e, hS.outObj] at this; simp at this; subst this
    have := hS.out0; rw [hS.in0] at this; cases this
  have njo : ja ≠ fdOut := by intro e; rw [e, hS.outObj] at hja; simp at hja
  have nji : ja ≠ fdIn := by intro e; rw [e, hS.inObj] at hja; simp at hja
  have neo : e0 ≠ fdOut := by intro e; rw [e, hS.outObj] at he0; cases he0
  have nei : e0 ≠ fdIn := by intro e; rw [e, hS.inObj] at he0; cases he0
  have npo : pin ≠ fdOut := by intro e; rw [e, hS.outObj] at hpi; simp at hpi
  have hf7 : (GenHttp.Prog env).fieldsOf 2127 = #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32] := by kernel_rfl
  have hf4 : (GenHttp.Prog env).fieldsOf 2124 =
      #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null] := by kernel_rfl
  -- new FileOutputStream(FileDescriptor.out), at h.size
  obtain ⟨H1, eH1⟩ : ∃ x, x = h.alloc (.obj 2127 #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32]) := ⟨_, rfl⟩
  have g1 : ∀ a, a < h.size → H1.get? a = h.get? a := fun a ha => by rw [eH1, get?_alloc_lt ha]
  have st1 : H1.statics = h.statics ∧ H1.done = h.done := by rw [eH1]; exact ⟨rfl, rfl⟩
  obtain ⟨H2, r2, o2⟩ := fosInit_runs env (h := H1) (s := h.size) (by rw [eH1]; exact get?_alloc_self _ _) rfl
    (by rw [g1 _ lOut]; exact hS.outObj) hS.out2 hS.out3 (by rw [g1 _ lpo]; exact hpo) (by omega)
    ⟨lws, by rw [staticsOf_eq st1.1]; exact hlw, hlw3, by rw [g1 _ le0]; exact he0⟩
    (by rw [started_eq st1.1 st1.2]; exact hS.o0) (by rw [started_eq st1.1 st1.2]; exact hS.listCls)
    (by rw [started_eq st1.1 st1.2]; exact hS.mathCls) (by rw [eH1, locks_alloc]; exact hS.lockOut) rfl (by decide) (by decide)
  have st2 : H2.statics = h.statics ∧ H2.done = h.done := ⟨o2.statics.trans st1.1, o2.done.trans st1.2⟩
  have g2 : ∀ a, a < h.size → a ≠ fdOut → H2.get? a = h.get? a := fun a ha hne => by
    rw [o2.objs a (by rw [eH1, size_alloc]; omega) hne (by omega), g1 a ha]
  obtain ⟨l2, hfd2⟩ := o2.onFd
  obtain ⟨sf2, hs2, hs20⟩ := o2.made
  have r3 := writeI_runs env 63#32 hs2 hs20 hfd2 (by rw [setIf_other (by decide)]; exact hS.out0)
    (by rw [setIf_other (by decide)]; exact hap) (by rw [started_eq st2.1 st2.2]; exact hS.fosCls)
    (by rw [staticsOf_eq st2.1]; exact how) how0 how1 (by rw [g2 ja lja njo]; exact hja)
  -- new FileInputStream(FileDescriptor.in), at H2.size
  have sz2 : h.size + 1 ≤ H2.size := by have := o2.size; rw [eH1, size_alloc] at this; exact this
  obtain ⟨H4, eH4⟩ : ∃ x, x = (wrote H2 63#32).alloc (.obj 2124 #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null]) :=
    ⟨_, rfl⟩
  have g4 : ∀ a, a < h.size → a ≠ fdOut → H4.get? a = h.get? a := fun a ha hne => by
    rw [eH4, get?_alloc_lt (by rw [size_wrote]; omega), get?_wrote, g2 a ha hne]
  have st4 : H4.statics = h.statics ∧ H4.done = h.done := by rw [eH4]; exact st2
  obtain ⟨H5, r5, o5⟩ := fisInit_runs env (h := H4) (s := H2.size)
    (by rw [eH4]; exact get?_alloc_self (wrote H2 63#32) _) rfl
    (by rw [g4 _ lIn nio]; exact hS.inObj) hS.in2 hS.in3 (by rw [g4 _ lpi npo]; exact hpi) (by omega)
    ⟨lws, by rw [staticsOf_eq st4.1]; exact hlw, hlw3, by rw [g4 _ le0 neo]; exact he0⟩
    (by rw [started_eq st4.1 st4.2]; exact hS.o0) (by rw [started_eq st4.1 st4.2]; exact hS.listCls)
    (by rw [started_eq st4.1 st4.2]; exact hS.mathCls)
    (by rw [eH4, locks_alloc, locks_wrote, o2.locks, eH1, locks_alloc]; exact hS.lockIn) rfl (by decide) (by decide)
  have st5 : H5.statics = h.statics ∧ H5.done = h.done := ⟨o5.statics.trans st4.1, o5.done.trans st4.2⟩
  obtain ⟨l5, hfd5⟩ := o5.onFd
  obtain ⟨sf5, hs5, hs50⟩ := o5.made
  have r6 := readI_runs env hs5 hs50 hfd5 (by rw [setIf_other (by decide)]; exact hS.in0)
    (by rw [started_eq st5.1 st5.2]; exact hS.fisCls) (by rw [staticsOf_eq st5.1]; exact hiw) hiw1
    (by rw [o5.named, eH4, named_alloc, named_wrote, o2.named, eH1, named_alloc]; exact hS.dev)
    (by rw [o5.named, eH4, named_alloc, named_wrote, o2.named, eH1, named_alloc]; exact hS.fresh)
  refine ⟨readHeap env H5, runs_static ⟨_, rfl⟩ hC (GenHttp.demo_PipeClient.«m_run».at_prog env) rfl ((GenHttp.demo_PipeClient.«m_run».correct _ h _).2 ?_), ?_⟩
  · simp only [AReaches, GenHttp.demo_PipeClient.«m_run».step, GenHttp.demo_PipeClient.«m_run».step_b0, hf7]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hS.fosCls) ?_
    rw [← eH1]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [started_eq st1.1 st1.2]; exact hS.fdCls)) ?_
    simp only [Heap.withStatic, Heap.withStatics, staticsOf_eq st1.1, hfw, hfw1, RetTy.proj]
    refine ARun.callRet r2 rfl ?_
    refine ARun.callRet r3 rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [started_eq (h' := wrote H2 63#32) st2.1 st2.2]; exact hS.fisCls)) ?_
    simp only [hf4, ← size_wrote H2 63#32]
    rw [← eH4]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [started_eq st4.1 st4.2]; exact hS.fdCls)) ?_
    simp only [Heap.withStatic, Heap.withStatics, staticsOf_eq st4.1, hfw, hfw0, RetTy.proj]
    refine ARun.callRet r5 rfl ?_
    exact ARun.callRet r6 rfl ARun.halt
  · rw [out_readHeap, o5.out, eH4, out_alloc, out_wrote, o2.out, eH1, out_alloc]; rfl

theorem readHeap_facts (env : Env) (h : Heap) :
    (readHeap env h).statics = h.statics ∧ (readHeap env h).done = h.done ∧ (readHeap env h).locks = h.locks ∧
    (readHeap env h).out = h.out ∧ h.size ≤ (readHeap env h).size ∧
    ∀ a, a < h.size → (readHeap env h).get? a = h.get? a := by
  have hr : (recorded env h).statics = h.statics ∧ (recorded env h).done = h.done ∧ (recorded env h).locks = h.locks ∧
      (recorded env h).out = h.out ∧ (recorded env h).size = h.size + 2 ∧
      ∀ a, a < h.size → (recorded env h).get? a = h.get? a := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · show ((h.alloc _).alloc _).size = _; rw [size_alloc, size_alloc]
    · intro a ha; show ((h.alloc _).alloc _).get? a = _
      rw [get?_alloc_lt (by rw [size_alloc]; omega), get?_alloc_lt ha]
  unfold readHeap; split
  · refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ?_, ?_⟩
    · show h.size ≤ ((recorded env h).put _ _).size; rw [size_put, hr.2.2.2.2.1]; omega
    · intro a ha; show ((recorded env h).put _ _).get? a = _; rw [get?_put_ne (by omega), hr.2.2.2.2.2 a ha]
  · exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, by rw [hr.2.2.2.2.1]; omega, hr.2.2.2.2.2⟩

/-- What the server answers to standard input `R`: the byte after its first, if it has one. -/
def replyTo : List Nat → List Nat
  | b :: _ => [(b + 1) % 256]
  | [] => []

/-- What it returns: 1 if it answered, 0 if standard input was empty. -/
def served : List Nat → I32
  | _ :: _ => 1#32
  | [] => 0#32

theorem reply_byte (b : Nat) : (BitVec.ofNat 32 (b % 256) + 1#32 : I32).toNat % 256 = (b + 1) % 256 := by
  have : (BitVec.ofNat 32 (b % 256) + 1#32 : I32).toNat = b % 256 + 1 := by
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [this]; omega

/-- **`PipeServer.run()`**: it reads a byte from standard input and, if there was one, writes the
    next byte value to standard output and returns 1; otherwise it returns 0. -/
theorem server_runs (env : Env) {h : Heap} {fdIn fdOut pin pout e0 ja : Nat} {ifs ofs : Array Value}
    (hS : Std h fdIn fdOut pin pout e0 ja ifs ofs) (hC : h.started 13673 = true) :
    ∃ h', Runs (GenHttp.Prog env) (.invoke (.static 13673 75060) [] h)
        (.returned (some (.int (served env.stdin))) h') ∧
      h'.out = (match replyTo env.stdin with | [] => [] | r => [(1, r)]) ++ h.out := by
  obtain ⟨fws, hfw, hfw0, hfw1⟩ := hS.fdStatics
  obtain ⟨pof, hpo⟩ := hS.poutObj
  obtain ⟨pif, hpi⟩ := hS.pinObj
  obtain ⟨ap, hap⟩ := hS.out5
  obtain ⟨jf, hja⟩ := hS.jaObj
  obtain ⟨ows, how, how0, how1⟩ := hS.fosStatics
  obtain ⟨iws, hiw, hiw1⟩ := hS.fisStatics
  obtain ⟨lws, hlw, hlw3, he0⟩ := hS.list
  have lIn := get?_lt hS.inObj
  have lOut := get?_lt hS.outObj
  have lpo := get?_lt hpo
  have lpi := get?_lt hpi
  have lja := get?_lt hja
  have le0 := get?_lt he0
  have noi : fdOut ≠ fdIn := by
    intro e; have := hS.inObj; rw [← e, hS.outObj] at this; simp at this; subst this
    have := hS.out0; rw [hS.in0] at this; cases this
  have nji : ja ≠ fdIn := by intro e; rw [e, hS.inObj] at hja; simp at hja
  have njo : ja ≠ fdOut := by intro e; rw [e, hS.outObj] at hja; simp at hja
  have neo : e0 ≠ fdOut := by intro e; rw [e, hS.outObj] at he0; cases he0
  have nei : e0 ≠ fdIn := by intro e; rw [e, hS.inObj] at he0; cases he0
  have npi : pout ≠ fdIn := by intro e; rw [e, hS.inObj] at hpo; simp at hpo
  have hf7 : (GenHttp.Prog env).fieldsOf 2127 = #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32] := by kernel_rfl
  have hf4 : (GenHttp.Prog env).fieldsOf 2124 =
      #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null] := by kernel_rfl
  -- new FileInputStream(FileDescriptor.in), at h.size
  obtain ⟨H1, eH1⟩ : ∃ x, x = h.alloc (.obj 2124 #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null]) :=
    ⟨_, rfl⟩
  have g1 : ∀ a, a < h.size → H1.get? a = h.get? a := fun a ha => by rw [eH1, get?_alloc_lt ha]
  have st1 : H1.statics = h.statics ∧ H1.done = h.done := by rw [eH1]; exact ⟨rfl, rfl⟩
  obtain ⟨H2, r2, o2⟩ := fisInit_runs env (h := H1) (s := h.size) (by rw [eH1]; exact get?_alloc_self _ _) rfl
    (by rw [g1 _ lIn]; exact hS.inObj) hS.in2 hS.in3 (by rw [g1 _ lpi]; exact hpi) (by omega)
    ⟨lws, by rw [staticsOf_eq st1.1]; exact hlw, hlw3, by rw [g1 _ le0]; exact he0⟩
    (by rw [started_eq st1.1 st1.2]; exact hS.o0) (by rw [started_eq st1.1 st1.2]; exact hS.listCls)
    (by rw [started_eq st1.1 st1.2]; exact hS.mathCls) (by rw [eH1, locks_alloc]; exact hS.lockIn) rfl (by decide) (by decide)
  have st2 : H2.statics = h.statics ∧ H2.done = h.done := ⟨o2.statics.trans st1.1, o2.done.trans st1.2⟩
  have g2 : ∀ a, a < h.size → a ≠ fdIn → H2.get? a = h.get? a := fun a ha hne => by
    rw [o2.objs a (by rw [eH1, size_alloc]; omega) hne (by omega), g1 a ha]
  have sz2 : h.size + 1 ≤ H2.size := by have := o2.size; rw [eH1, size_alloc] at this; exact this
  obtain ⟨l2, hfd2⟩ := o2.onFd
  obtain ⟨sf2, hs2, hs20⟩ := o2.made
  have r3 := readI_runs env hs2 hs20 hfd2 (by rw [setIf_other (by decide)]; exact hS.in0)
    (by rw [started_eq st2.1 st2.2]; exact hS.fisCls) (by rw [staticsOf_eq st2.1]; exact hiw) hiw1
    (by rw [o2.named, eH1, named_alloc]; exact hS.dev) (by rw [o2.named, eH1, named_alloc]; exact hS.fresh)
  obtain ⟨rs, rd, rl, ro, rsz, rg⟩ := readHeap_facts env H2
  have st3 : (readHeap env H2).statics = h.statics ∧ (readHeap env H2).done = h.done := ⟨rs.trans st2.1, rd.trans st2.2⟩
  rcases hst : env.stdin with _ | ⟨b, t⟩
  · -- nothing came: it returns 0
    rw [hst] at r3
    refine ⟨readHeap env H2, runs_static ⟨_, rfl⟩ hC (GenHttp.demo_PipeServer.«m_run».at_prog env) rfl ((GenHttp.demo_PipeServer.«m_run».correct _ h _).2 ?_), ?_⟩
    · simp only [AReaches, GenHttp.demo_PipeServer.«m_run».step, GenHttp.demo_PipeServer.«m_run».step_b0, hf4]
      refine ARun.initOk (init_of ⟨_, rfl⟩ hS.fisCls) ?_
      rw [← eH1]
      refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [started_eq st1.1 st1.2]; exact hS.fdCls)) ?_
      simp only [Heap.withStatic, Heap.withStatics, staticsOf_eq st1.1, hfw, hfw0, RetTy.proj]
      refine ARun.callRet r2 rfl ?_
      refine ARun.callRet r3 rfl ?_
      simp only [firstByte, show BitVec.sle 0#32 (-1#32 : I32) = false by decide, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.demo_PipeServer.«m_run».step, GenHttp.demo_PipeServer.«m_run».step_b8, served]
      exact ARun.halt
    · rw [ro, o2.out, eH1, out_alloc]; rfl
  · -- the byte b came: it writes b + 1 and returns 1
    rw [hst] at r3
    obtain ⟨H4, eH4⟩ : ∃ x, x = (readHeap env H2).alloc (.obj 2127 #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32]) :=
      ⟨_, rfl⟩
    have g4 : ∀ a, a < h.size → a ≠ fdIn → H4.get? a = h.get? a := fun a ha hne => by
      rw [eH4, get?_alloc_lt (by omega), rg a (by omega), g2 a ha hne]
    have st4 : H4.statics = h.statics ∧ H4.done = h.done := by rw [eH4]; exact st3
    obtain ⟨H5, r5, o5⟩ := fosInit_runs env (h := H4) (s := (readHeap env H2).size)
      (by rw [eH4]; exact get?_alloc_self _ _) rfl
      (by rw [g4 _ lOut noi]; exact hS.outObj) hS.out2 hS.out3 (by rw [g4 _ lpo npi]; exact hpo) (by omega)
      ⟨lws, by rw [staticsOf_eq st4.1]; exact hlw, hlw3, by rw [g4 _ le0 nei]; exact he0⟩
      (by rw [started_eq st4.1 st4.2]; exact hS.o0) (by rw [started_eq st4.1 st4.2]; exact hS.listCls)
      (by rw [started_eq st4.1 st4.2]; exact hS.mathCls)
      (by rw [eH4, locks_alloc, rl, o2.locks, eH1, locks_alloc]; exact hS.lockOut) rfl (by decide) (by decide)
    have st5 : H5.statics = h.statics ∧ H5.done = h.done := ⟨o5.statics.trans st4.1, o5.done.trans st4.2⟩
    obtain ⟨l5, hfd5⟩ := o5.onFd
    obtain ⟨sf5, hs5, hs50⟩ := o5.made
    have sz4 : h.size + 1 ≤ (readHeap env H2).size := by omega
    have r6 := writeI_runs env (BitVec.ofNat 32 (b % 256) + 1#32) hs5 hs50 hfd5
      (by rw [setIf_other (by decide)]; exact hS.out0)
      (by rw [setIf_other (by decide)]; exact hap) (by rw [started_eq st5.1 st5.2]; exact hS.fosCls)
      (by rw [staticsOf_eq st5.1]; exact how) how0 how1
      (by rw [o5.objs ja (by rw [eH4, size_alloc]; omega) njo (by omega), g4 ja lja nji]; exact hja)
    refine ⟨wrote H5 (BitVec.ofNat 32 (b % 256) + 1#32),
      runs_static ⟨_, rfl⟩ hC (GenHttp.demo_PipeServer.«m_run».at_prog env) rfl ((GenHttp.demo_PipeServer.«m_run».correct _ h _).2 ?_), ?_⟩
    · simp only [AReaches, GenHttp.demo_PipeServer.«m_run».step, GenHttp.demo_PipeServer.«m_run».step_b0, hf4]
      refine ARun.initOk (init_of ⟨_, rfl⟩ hS.fisCls) ?_
      rw [← eH1]
      refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [started_eq st1.1 st1.2]; exact hS.fdCls)) ?_
      simp only [Heap.withStatic, Heap.withStatics, staticsOf_eq st1.1, hfw, hfw0, RetTy.proj]
      refine ARun.callRet r2 rfl ?_
      refine ARun.callRet r3 rfl ?_
      have hle : BitVec.sle 0#32 (BitVec.ofNat 32 (b % 256) : I32) = true := by
        simp only [BitVec.sle_eq_decide, decide_eq_true_eq]
        rw [toInt_ofNat_small (n := b % 256) (by omega)]; simp; omega
      simp only [firstByte, hle, Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.demo_PipeServer.«m_run».step, GenHttp.demo_PipeServer.«m_run».step_b10, hf7]
      refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [started_eq st3.1 st3.2]; exact hS.fosCls)) ?_
      rw [← eH4]
      refine ARun.initOk (init_of ⟨_, rfl⟩ (by rw [started_eq st4.1 st4.2]; exact hS.fdCls)) ?_
      simp only [Heap.withStatic, Heap.withStatics, staticsOf_eq st4.1, hfw, hfw1, RetTy.proj]
      refine ARun.callRet r5 rfl ?_
      refine ARun.callRet r6 rfl ?_
      simp only [served]
      exact ARun.halt
    · rw [out_wrote, o5.out, eH4, out_alloc, ro, o2.out, eH1, out_alloc, reply_byte]; rfl

/-! ### The two programs connected by pipes -/

/-- **Two programs, two pipes** (issue #17): the client's standard output is carried to the
    server's standard input, and the server's standard output to the client's standard input.
    With pipes that deliver what was written, the server is asked `'?'` (63), answers 64 and
    returns 1, and the client returns 64. Each runs in its own JVM (its own environment and heap),
    with the standard streams as `System` makes them. -/
theorem pipe_pair (envC envS : Env) {hC hS : Heap}
    {fiC foC piC poC eC jC fiS foS piS poS eS jS : Nat} {iC oC iS oS : Array Value}
    (sC : Std hC fiC foC piC poC eC jC iC oC) (sS : Std hS fiS foS piS poS eS jS iS oS)
    (cC : hC.started 13672 = true) (cS : hS.started 13673 = true)
    (toS : envS.stdin = [63]) (toC : envC.stdin = replyTo envS.stdin) :
    (∃ h', Runs (GenHttp.Prog envC) (.invoke (.static 13672 75057) [] hC) (.returned (some (.int 64#32)) h') ∧
        h'.out = (1, [63]) :: hC.out) ∧
    (∃ h', Runs (GenHttp.Prog envS) (.invoke (.static 13673 75060) [] hS) (.returned (some (.int 1#32)) h') ∧
        h'.out = (1, [64]) :: hS.out) := by
  obtain ⟨h1, r1, o1⟩ := client_runs envC sC cC
  obtain ⟨h2, r2, o2⟩ := server_runs envS sS cS
  rw [toC, toS] at r1
  rw [toS] at r2 o2
  exact ⟨⟨h1, r1, o1⟩, ⟨h2, r2, o2⟩⟩

theorem prefix_single {l : List Nat} {a : Nat} (hp : l <+: [a]) : l = [] ∨ l = [a] := by
  obtain ⟨t, ht⟩ := hp
  rcases l with _ | ⟨x, u⟩
  · exact Or.inl rfl
  · right
    injection ht with h1 h2
    rw [h1, (List.append_eq_nil_iff.mp h2).1]

/-- **... with pipes that may close early**: each program gets a prefix of what the other wrote.
    The client then returns 64 or -1 (if its pipe closed before the answer came), and the server
    answers 64 and returns 1, or returns 0 (if its pipe closed before the question came). -/
theorem pipe_pair_cut (envC envS : Env) {hC hS : Heap}
    {fiC foC piC poC eC jC fiS foS piS poS eS jS : Nat} {iC oC iS oS : Array Value}
    (sC : Std hC fiC foC piC poC eC jC iC oC) (sS : Std hS fiS foS piS poS eS jS iS oS)
    (cC : hC.started 13672 = true) (cS : hS.started 13673 = true)
    (toS : envS.stdin <+: [63]) (toC : envC.stdin <+: replyTo envS.stdin) :
    (∃ r h', Runs (GenHttp.Prog envC) (.invoke (.static 13672 75057) [] hC) (.returned (some (.int r)) h') ∧
        (r = 64#32 ∨ r = -1#32)) ∧
    (∃ r h', Runs (GenHttp.Prog envS) (.invoke (.static 13673 75060) [] hS) (.returned (some (.int r)) h') ∧
        (r = 1#32 ∨ r = 0#32)) := by
  obtain ⟨h1, r1, -⟩ := client_runs envC sC cC
  obtain ⟨h2, r2, -⟩ := server_runs envS sS cS
  refine ⟨⟨_, h1, r1, ?_⟩, ⟨_, h2, r2, ?_⟩⟩
  · rcases prefix_single toS with e | e <;> rw [e] at toC
    · rw [List.prefix_nil.mp toC]; exact Or.inr rfl
    · rcases prefix_single toC with e' | e' <;> rw [e']
      · exact Or.inr rfl
      · exact Or.inl rfl
  · rcases prefix_single toS with e | e <;> rw [e]
    · exact Or.inr rfl
    · exact Or.inl rfl

end Specs.PipeIO
