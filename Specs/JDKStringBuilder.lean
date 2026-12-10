/-
  Lemmas about `java.lang.StringBuilder` of `LATIN1` characters, by the lifted bytecode of the
  JDK (`StringBuilder`, `AbstractStringBuilder`, `Arrays.copyOfRange`, `String(AbstractStringBuilder,
  Void)`) and the model's native `System.arraycopy` and `Object.<init>`: `new StringBuilder()`
  (`sb_new`), `append(char)` with room in the array (`sb_append`), `toString()` (`sb_toString`).
  A builder (`SB`) is its object, its array of 16 bytes (the capacity of `new StringBuilder()`) and
  the characters it holds; `Frame` says which objects a call left as they were.  Ids of classes
  and methods are those of the generated program (`Gen/ids.tsv`); a change of them shows as a
  failure of the `rfl` steps here.  Issue #10.
-/
import Specs.JDKString
import Gen.Facts.java_lang_StringBuilder
import Gen.Facts.java_lang_AbstractStringBuilder
import Gen.Facts.java_util_Arrays
import Gen.Facts.java_lang_Math

open JVM Gen SpecLib

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.JDKString

/-! ### The heap: what allocating and storing leave as it was -/

theorem get?_lt {h : Heap} {a : Nat} {o : HeapObj} (hg : h.get? a = some o) : a < h.size := by
  unfold Heap.get? at hg; unfold Heap.size
  rcases Nat.lt_or_ge a h.objs.size with hl | hl
  · exact hl
  · rw [Array.getElem?_eq_none hl] at hg; cases hg

theorem get?_alloc_lt {h : Heap} {o : HeapObj} {a : Nat} (ha : a < h.size) : (h.alloc o).get? a = h.get? a := by
  unfold Heap.get? Heap.alloc; unfold Heap.size at ha; simp [Array.getElem?_push, show a ≠ h.objs.size by omega]

theorem get?_alloc_self (h : Heap) (o : HeapObj) : (h.alloc o).get? h.size = some o := by
  unfold Heap.get? Heap.alloc Heap.size; simp

theorem size_alloc (h : Heap) (o : HeapObj) : (h.alloc o).size = h.size + 1 := by
  unfold Heap.alloc Heap.size; simp

theorem get?_put_ne {h : Heap} {x a : Nat} {o : HeapObj} (hne : a ≠ x) : (h.put x o).get? a = h.get? a := by
  unfold Heap.get? Heap.put; simp [Array.getElem?_setIfInBounds, show x ≠ a from fun e => hne e.symm]

theorem get?_put_self {h : Heap} {x : Nat} {o : HeapObj} (hx : x < h.size) : (h.put x o).get? x = some o := by
  unfold Heap.get? Heap.put; unfold Heap.size at hx; simp [Array.getElem?_setIfInBounds, hx]

theorem size_put (h : Heap) (x : Nat) (o : HeapObj) : (h.put x o).size = h.size := by
  unfold Heap.put Heap.size; simp

theorem StringReady.put {h : Heap} (hr : StringReady h) (x : Nat) (o : HeapObj) : StringReady (h.put x o) :=
  ⟨hr.string, hr.latin1, hr.utf16, hr.pre⟩
theorem StringReady.alloc {h : Heap} (hr : StringReady h) (o : HeapObj) : StringReady (h.alloc o) :=
  ⟨hr.string, hr.latin1, hr.utf16, hr.pre⟩

theorem StrFields.put {h : Heap} {a va : Nat} {coder : I32} {data : Array I32} (hf : StrFields h a va coder data)
    {x : Nat} (o : HeapObj) (h1 : a ≠ x) (h2 : va ≠ x) : StrFields (h.put x o) a va coder data := by
  obtain ⟨fs, hobj, h0, h1'⟩ := hf.obj
  exact ⟨⟨fs, by rw [get?_put_ne h1]; exact hobj, h0, h1'⟩, by rw [get?_put_ne h2]; exact hf.arr, hf.coder01, hf.small, hf.even⟩

theorem StrFields.alloc {h : Heap} {a va : Nat} {coder : I32} {data : Array I32} (hf : StrFields h a va coder data)
    (o : HeapObj) : StrFields (h.alloc o) a va coder data := by
  obtain ⟨fs, hobj, h0, h1'⟩ := hf.obj
  exact ⟨⟨fs, by rw [get?_alloc_lt (get?_lt hobj)]; exact hobj, h0, h1'⟩,
    by rw [get?_alloc_lt (get?_lt hf.arr)]; exact hf.arr, hf.coder01, hf.small, hf.even⟩

theorem StrFields.lt {h : Heap} {a va : Nat} {coder : I32} {data : Array I32} (hf : StrFields h a va coder data) :
    a < h.size ∧ va < h.size := by
  obtain ⟨fs, hobj, _, _⟩ := hf.obj
  exact ⟨get?_lt hobj, get?_lt hf.arr⟩

/-! ### Native methods the builder uses -/

/-- `Object`'s constructor for an object of a class without a finalizer: nothing. -/
theorem object_init (env : Env) (h : Heap) (b c : Nat) (fs : Array Value) (hb : h.get? b = some (.obj c fs))
    (hf : refl.finalizes c = false) :
    Runs (Prog env) (.invoke (.special 9330) [.ref (.addr b)] h) (.returned none h) := by
  refine ⟨1, ?_⟩
  have hn : (Prog env).native (Prog env).classes "java/lang/Object.<init>:()V" [.ref (.addr b)] h = .ret none h := by
    rw [show (Prog env).native = nativeCall env refl from rfl]
    unfold nativeCall nativeBody
    have : ("java/lang/Object.<init>:()V" == objectInit) = true := by decide
    rw [this, Bool.cond_true]
    simp only [created, hb, hf, Bool.cond_false, NativeResult.keepDone]
  simp only [run, invokeStep, resolve, thenOk]
  rw [show (Prog env).methods 9330 = some java_lang_Object.«new».method from rfl]
  simp only [java_lang_Object.«new».method, Bool.cond_true]
  rw [hn]

set_option maxHeartbeats 0 in
/-- The model's `System.arraycopy`, by kernel evaluation: the branch of `nativeCall` it takes
    (`keepDone`: with the record of completed initialisations it was called with). -/
theorem nativeCall_arraycopy (env : Env) (P : ClassTable) (h : Heap) (src dst : Ref) (srcPos dstPos len : I32) :
    nativeCall env refl P "java/lang/System.arraycopy:(Ljava/lang/Object;ILjava/lang/Object;II)V"
      [.ref src, .int srcPos, .ref dst, .int dstPos, .int len] h =
    NativeResult.keepDone (match src, dst with
     | .null, _ => .sys .nullPointer .none h
     | _, .null => .sys .nullPointer .none h
     | .addr s, .addr d =>
       match h.get? s, h.get? d with
       | some (.iarr k1 a1), some (.iarr k2 a2) =>
         bif !decide (k1 = k2) then .sys .arrayStore (arraycopyKindMsg P h s d) h
         else bif copyInRange srcPos dstPos len a1.size a2.size then
           .ret none (h.put d (.iarr k2 (copyWithin a1 srcPos.toNat a2 dstPos.toNat len.toNat)))
         else .sys .arrayIndex (arraycopyRangeMsg srcPos dstPos len a1.size a2.size
                ((primArrayName? (.iarr k1 a1)).getD "") ((primArrayName? (.iarr k2 a2)).getD "")) h
       | some (.larr b1 a1), some (.larr b2 a2) =>
         bif !decide (b1 = b2) then .sys .arrayStore (arraycopyKindMsg P h s d) h
         else bif copyInRange srcPos dstPos len a1.size a2.size then
           .ret none (h.put d (.larr b2 (copyWithin a1 srcPos.toNat a2 dstPos.toNat len.toNat)))
         else .sys .arrayIndex (arraycopyRangeMsg srcPos dstPos len a1.size a2.size
                ((primArrayName? (.larr b1 a1)).getD "") ((primArrayName? (.larr b2 a2)).getD "")) h
       | some (.rarr e1 a1), some (.rarr e2 a2) =>
         -- only the case that needs no check per element: every element of the source is
         -- assignable to the destination's component type
         bif copyInRange srcPos dstPos len a1.size a2.size then
           bif P.subTy e1 e2 then
             .ret none (h.put d (.rarr e2 (copyWithin a1 srcPos.toNat a2 dstPos.toNat len.toNat)))
           else
             (match copyChecked P h e2 a1 srcPos.toNat a2 dstPos.toNat len.toNat with
              | some (a2', true) => .ret none (h.put d (.rarr e2 a2'))
              | some (a2', false) => .sys .arrayStore (arraycopyElemMsg P e1 e2) (h.put d (.rarr e2 a2'))
              | none => .fail .stuck)
         else .sys .arrayIndex (arraycopyRangeMsg srcPos dstPos len a1.size a2.size "object array" "object array") h
       | some (.opaque w), _ => .fail (.unsupported ("use of " ++ w))
       | _, some (.opaque w) => .fail (.unsupported ("use of " ++ w))
       | some _, some _ => .sys .arrayStore (arraycopyKindMsg P h s d) h
       | _, _ => .fail .stuck : NativeResult) h
    := by kernel_rfl

/-- `System.arraycopy` of the first `n` bytes of one byte array into another. -/
theorem arraycopy_runs (env : Env) {h : Heap} (hsys : h.started 2322 = true) {s d : Nat} {a1 a2 : Array I32}
    (hs : h.get? s = some (.iarr .byte a1)) (hd : h.get? d = some (.iarr .byte a2)) (n : Nat)
    (hn1 : n ≤ a1.size) (hn2 : n ≤ a2.size) (hsmall : a1.size < 2 ^ 31) :
    Runs (Prog env) (.invoke (.static 2322 9952) [.ref (.addr s), .int 0#32, .ref (.addr d), .int 0#32, .int (BitVec.ofNat 32 n)] h)
      (.returned none (h.put d (.iarr .byte (copyWithin a1 0 a2 0 n)))) := by
  have hi := JVM.init_started (P := Prog env) (c := 2322) rfl hsys
  obtain ⟨k, hk⟩ := hi
  refine ⟨k + 1 + 1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve]
  rw [run_mono_le (Prog env) hk (by omega)]
  simp only [thenOk]
  rw [show (Prog env).methods 9952 = some java_lang_System.«arraycopy».method from rfl]
  simp only [java_lang_System.«arraycopy».method, Bool.cond_true]
  rw [show (Prog env).native = nativeCall env refl from rfl, nativeCall_arraycopy]
  have hnn : (BitVec.ofNat 32 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
  have hr : copyInRange 0#32 0#32 (BitVec.ofNat 32 n) a1.size a2.size = true := by
    simp only [copyInRange, hnn]
    have : (BitVec.ofNat 32 n).slt 0#32 = false := by
      simp [BitVec.slt_eq_decide, toInt_ofNat_small (show n < 2 ^ 31 by omega)]
    simp [this]; omega
  simp [hs, hd, hr, hnn, NativeResult.keepDone]
  rfl

/-- `Math.min(int, int)` once `Math` is initialised. -/
theorem min_int (env : Env) (a b : I32) {h : Heap} (hs : h.started 2251 = true) :
    Calls (Prog env) 2251 java_lang_Math.«min_II_I».id [.int a, .int b] h
      (.returned (some (.int (bif BitVec.slt b a then b else a))) h) := by
  rw [java_lang_Math.«min_II_I».calls_iff env a b h hs]
  cases hc : BitVec.slt b a
  · simp only [AReaches, java_lang_Math.«min_II_I».step, java_lang_Math.«min_II_I».step_b0, hc, Bool.cond_false]
    arun
  · simp only [AReaches, java_lang_Math.«min_II_I».step, java_lang_Math.«min_II_I».step_b0, hc, Bool.cond_true]
    arun

/-- The classes a `StringBuilder` of `LATIN1` characters uses are initialised: those of the
    strings (`StringReady`), `StringBuilder`, `AbstractStringBuilder`, `Arrays`, `System`, `Math`. -/
structure SBReady (h : Heap) : Prop where
  str : StringReady h
  sb : h.started 2314 = true
  asb : h.started 2169 = true
  arrays : h.started 3424 = true
  system : h.started 2322 = true
  math : h.started 2251 = true

theorem SBReady.of_statics {h h' : Heap} (hr : SBReady h) (e : h'.statics = h.statics) (ed : h'.done = h.done) :
    SBReady h' := by
  have hs : ∀ c, h'.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, e]
  have hst : ∀ c, h'.started c = h.started c := fun c => by simp [Heap.started, hs, ed]
  obtain ⟨⟨⟨vs, hv, hv1⟩, hl, ⟨ws, hw, hw0, hw1, x, hx⟩, ⟨us, f, hu, hu0⟩⟩, h1, h2, h3, h4, h5⟩ := hr
  exact ⟨⟨⟨vs, by rw [hs]; exact hv, hv1⟩, by rw [hst]; exact hl, ⟨ws, by rw [hs]; exact hw, hw0, hw1, x, hx⟩,
    ⟨us, f, by rw [hs]; exact hu, hu0⟩⟩, by rw [hst]; exact h1, by rw [hst]; exact h2, by rw [hst]; exact h3,
    by rw [hst]; exact h4, by rw [hst]; exact h5⟩

/-- `h'` comes from `h` by allocating and by storing into objects at `n` or above: the statics
    are the same (and so are the completed initialisations), every object below `n` is as it
    was, and nothing was taken away. -/
structure Frame (h h' : Heap) (n : Nat) : Prop where
  statics : h'.statics = h.statics
  done : h'.done = h.done
  below : ∀ a, a < n → h'.get? a = h.get? a
  grows : h.size ≤ h'.size

theorem Frame.refl (h : Heap) (n : Nat) : Frame h h n := ⟨rfl, rfl, fun _ _ => rfl, Nat.le_refl _⟩

theorem Frame.trans {h1 h2 h3 : Heap} {n : Nat} (f1 : Frame h1 h2 n) (f2 : Frame h2 h3 n) : Frame h1 h3 n :=
  ⟨f2.statics.trans f1.statics, f2.done.trans f1.done, fun a ha => (f2.below a ha).trans (f1.below a ha), Nat.le_trans f1.grows f2.grows⟩

theorem Frame.alloc (h : Heap) (o : HeapObj) {n : Nat} (hn : n ≤ h.size) : Frame h (h.alloc o) n :=
  ⟨rfl, rfl, fun a ha => get?_alloc_lt (by omega), by rw [size_alloc]; omega⟩

theorem Frame.put (h : Heap) (x : Nat) (o : HeapObj) {n : Nat} (hx : n ≤ x) : Frame h (h.put x o) n :=
  ⟨rfl, rfl, fun a ha => get?_put_ne (by omega), by rw [size_put]; exact Nat.le_refl _⟩

/-- A call by `invokespecial` (a constructor, a private method) runs the method's bytecode. -/
theorem runs_special {Q : Program} {g a : Nat} {m : Method} {rest : List Value} {h : Heap} {o : Outcome}
    (hm : Q.methods g = some m) (hn : m.native = false)
    (ht : Terminates Q m (entryFrame m (.ref (.addr a) :: rest)) h o) :
    Runs Q (.invoke (.special g) (.ref (.addr a) :: rest) h) o := by
  obtain ⟨n, hrun⟩ := ht
  refine ⟨n + 1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve, thenOk, hm, hn, Bool.cond_false]
  exact hrun

theorem StrFields.frame {h h' : Heap} {n a va : Nat} {coder : I32} {data : Array I32} (hf : StrFields h a va coder data)
    (fr : Frame h h' n) (ha : a < n) (hva : va < n) : StrFields h' a va coder data := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  exact ⟨⟨fs, by rw [fr.below a ha]; exact hobj, h0, h1⟩, by rw [fr.below va hva]; exact hf.arr, hf.coder01, hf.small, hf.even⟩

/-- A `StringBuilder` at `b` holding the `LATIN1` characters `cs`, in its byte array at `va` of
    16 bytes (the capacity of `new StringBuilder()`). -/
structure SB (h : Heap) (b va : Nat) (cs : List Nat) : Prop where
  obj : ∃ fs : Array Value, h.get? b = some (.obj 2314 fs) ∧ fs.size = 4 ∧ fs[0]? = some (.ref (.addr va)) ∧
    fs[1]? = some (.int 0#32) ∧ fs[3]? = some (.int (BitVec.ofNat 32 cs.length))
  arr : ∃ data : Array I32, h.get? va = some (.iarr .byte data) ∧ data.size = 16 ∧
    ∀ (i : Nat) (hi : i < cs.length), data[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i])))
  short : cs.length < 16
  chars : ∀ c ∈ cs, c < 256
  ne : b ≠ va

/-- The heap after `new StringBuilder()` on the zero object at `h.size`. -/
def sbMade (h : Heap) : Heap :=
  (((h.alloc (.obj 2314 #[.ref .null, .int 0#32, .int 0#32, .int 0#32])).alloc (.iarr .byte (Array.replicate 16 0#32))).put h.size
    (.obj 2314 (#[.ref .null, .int 0#32, .int 0#32, .int 0#32].setIfInBounds 0 (.ref (.addr (h.size + 1)))))).put h.size
    (.obj 2314 ((#[.ref .null, .int 0#32, .int 0#32, .int 0#32].setIfInBounds 0 (.ref (.addr (h.size + 1)))).setIfInBounds 1
      (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)))))

/-- `new StringBuilder()` on the object the program allocated at `h.size` (with the class's zero
    fields): an empty builder, in a new array of 16 bytes; the rest of the heap as it was. -/
theorem sb_new (env : Env) {h : Heap} (hr : SBReady h) :
    Runs (Prog env) (.invoke (.special 9724) [.ref (.addr h.size)] (h.alloc (.obj 2314 ((Prog env).fieldsOf 2314))))
      (.returned none (sbMade h)) := by
  have hfs : (Prog env).fieldsOf 2314 = #[.ref .null, .int 0#32, .int 0#32, .int 0#32] := rfl
  rw [hfs]
  have hb0 : (h.alloc (.obj 2314 #[.ref .null, .int 0#32, .int 0#32, .int 0#32])).get? h.size =
      some (.obj 2314 #[.ref .null, .int 0#32, .int 0#32, .int 0#32]) := get?_alloc_self _ _
  have hs0 : (h.alloc (.obj 2314 #[.ref .null, .int 0#32, .int 0#32, .int 0#32])).size = h.size + 1 := size_alloc _ _
  refine runs_special (java_lang_StringBuilder.«new__V».at_prog env) rfl
    ((java_lang_StringBuilder.«new__V».correct (Prog env) _ _ _).2 ?_)
  simp only [AReaches, java_lang_StringBuilder.«new__V».step, java_lang_StringBuilder.«new__V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (java_lang_AbstractStringBuilder.«new_I_V».at_prog env) rfl
    ((java_lang_AbstractStringBuilder.«new_I_V».correct (Prog env) _ _ _ _).2 ?_)
  simp only [AReaches, java_lang_AbstractStringBuilder.«new_I_V».step, java_lang_AbstractStringBuilder.«new_I_V».step_b0]
  refine ARun.callRet (object_init env _ h.size 2314 _ hb0 rfl) rfl ?_
  have hr0 := hr.of_statics (h' := h.alloc (.obj 2314 #[.ref .null, .int 0#32, .int 0#32, .int 0#32])) rfl rfl
  refine ARun.initOk (JVM.init_started (P := Prog env) (c := 1) rfl hr0.str.started1) ?_
  obtain ⟨vs, hvs, hcs⟩ := hr0.str.string
  simp only [Heap.withStatic, Heap.withStatics, hvs, hcs, RetTy.proj]
  have hne : decide ((1#32 : I32) = 0#32) = false := by decide
  simp only [hne, Bool.cond_false]
  refine ARun.jump ?_
  have h16 : BitVec.slt (16#32 : I32) 0#32 = false := by decide
  have g1 : ((h.alloc (.obj 2314 #[.ref .null, .int 0#32, .int 0#32, .int 0#32])).alloc
      (.iarr .byte (Array.replicate (BitVec.toNat (16#32 : I32)) 0#32))).get? h.size =
      some (.obj 2314 #[.ref .null, .int 0#32, .int 0#32, .int 0#32]) := by
    rw [get?_alloc_lt (by omega)]; exact hb0
  simp only [java_lang_AbstractStringBuilder.«new_I_V».step, java_lang_AbstractStringBuilder.«new_I_V».step_b4, h16,
    Bool.cond_false, Heap.withObj, g1, hs0]
  rw [get?_put_self (by rw [size_alloc]; omega)]
  simp only []
  refine ARun.jump ?_
  simp only [java_lang_AbstractStringBuilder.«new_I_V».step, java_lang_AbstractStringBuilder.«new_I_V».step_b19, sbMade]
  exact ARun.halt


/-- `StringLatin1.coderFromChar(c)`: 0 (`LATIN1`) for a character below 256. -/
theorem coderFromChar_calls (env : Env) {h : Heap} (hr : SBReady h) (c : Nat) (hc : c < 256) :
    Calls (Prog env) 2318 java_lang_StringLatin1.«coderFromChar».id [.int (BitVec.ofNat 32 c)] h
      (.returned (some (.int 0#32)) h) := by
  rw [java_lang_StringLatin1.«coderFromChar».calls_iff env _ h hr.str.latin1]
  simp only [AReaches, java_lang_StringLatin1.«coderFromChar».step, java_lang_StringLatin1.«coderFromChar».step_b0]
  have : BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.signExtend 32 (BitVec.setWidth 8
      ((255#32 - BitVec.ofNat 32 c) >>> ((31#32 : I32) &&& 31#32))))) = 0#32 := by
    have h31 : ((31#32 : I32) &&& 31#32) = 31#32 := by decide
    rw [h31]
    have : (255#32 - BitVec.ofNat 32 c) >>> (31#32 : I32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_sub]
      simp [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    rw [this]; decide
  rw [this]
  exact ARun.halt

/-- `needsNewBuffer(value, LATIN1, n, LATIN1)` with room for `n` in an array of 16 bytes: no. -/
theorem needsNewBuffer_calls (env : Env) {h : Heap} (hr : SBReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (h16 : data.size = 16) (n : Nat) (hn : n ≤ 16) :
    Calls (Prog env) 2169 java_lang_AbstractStringBuilder.«needsNewBuffer».id
      [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 n), .int 0#32] h (.returned (some (.int 0#32)) h) := by
  rw [java_lang_AbstractStringBuilder.«needsNewBuffer».calls_iff env _ _ _ _ h hr.asb]
  simp only [AReaches, java_lang_AbstractStringBuilder.«needsNewBuffer».step,
    java_lang_AbstractStringBuilder.«needsNewBuffer».step_b0, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  have hz : ((0#32 : I32) &&& 63#32) = 0#32 := by decide
  have hnl : BitVec.signExtend 64 (BitVec.ofNat 32 n) <<< ((0#32 : I32) &&& 63#32) = BitVec.ofNat 64 n := by
    rw [hz, BitVec.shiftLeft_eq', show (0#32 : I32).toNat = 0 from rfl, BitVec.shiftLeft_zero]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide), toInt_ofNat_small (by omega)]
    rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
  have h16v : BitVec.signExtend 64 (BitVec.ofNat 32 16) = BitVec.ofNat 64 16 := by decide
  have h64 : (BitVec.ofNat 64 n).toInt = n := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
  have hlc : BitVec.slt 0#32 (lcmpVal (BitVec.ofNat 64 n) (BitVec.ofNat 64 16)) = false := by
    unfold lcmpVal
    by_cases hl : n < 16
    · have : (BitVec.ofNat 64 n).slt (BitVec.ofNat 64 16) = true := by
        have h16i : (BitVec.ofNat 64 16).toInt = 16 := by decide
        simp only [BitVec.slt_eq_decide, h64, h16i]; simp; omega
      simp [this]
    · have hn16 : n = 16 := by omega
      subst hn16; decide
  simp only [java_lang_AbstractStringBuilder.«needsNewBuffer».step, java_lang_AbstractStringBuilder.«needsNewBuffer».step_b8,
    Heap.withArrLen, harr, h16, hnl, h16v, hlc, Bool.cond_false]
  refine ARun.jump ?_
  have hl0 : BitVec.sle (lcmpVal 0#64 (BitVec.ofNat 64 n)) 0#32 = true := by
    unfold lcmpVal
    by_cases h0 : n = 0
    · subst h0; decide
    · have : (0#64 : I64).slt (BitVec.ofNat 64 n) = true := by
        have h0i : (0#64 : I64).toInt = 0 := by decide
        simp only [BitVec.slt_eq_decide, h64, h0i]; simp; omega
      simp [this]
  simp only [java_lang_AbstractStringBuilder.«needsNewBuffer».step, java_lang_AbstractStringBuilder.«needsNewBuffer».step_b14,
    hl0, Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_AbstractStringBuilder.«needsNewBuffer».step, java_lang_AbstractStringBuilder.«needsNewBuffer».step_b20]
  refine ARun.jump ?_
  simp only [java_lang_AbstractStringBuilder.«needsNewBuffer».step, java_lang_AbstractStringBuilder.«needsNewBuffer».step_b21]
  exact ARun.halt

/-- `isLatin1(coder)` of `LATIN1`: true. -/
theorem isLatin1B_calls (env : Env) {h : Heap} (hr : SBReady h) :
    Calls (Prog env) 2169 java_lang_AbstractStringBuilder.«isLatin1_B_Z».id [.int 0#32] h (.returned (some (.int 1#32)) h) := by
  rw [java_lang_AbstractStringBuilder.«isLatin1_B_Z».calls_iff env _ h hr.asb]
  obtain ⟨vs, hvs, hcs⟩ := hr.str.string
  simp only [AReaches, java_lang_AbstractStringBuilder.«isLatin1_B_Z».step, java_lang_AbstractStringBuilder.«isLatin1_B_Z».step_b0]
  refine ARun.initOk (JVM.init_started (P := Prog env) (c := 1) rfl hr.str.started1) ?_
  have hne : decide ((1#32 : I32) = 0#32) = false := by decide
  simp only [Heap.withStatic, Heap.withStatics, hvs, hcs, RetTy.proj, hne, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_AbstractStringBuilder.«isLatin1_B_Z».step, java_lang_AbstractStringBuilder.«isLatin1_B_Z».step_b2,
    decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_AbstractStringBuilder.«isLatin1_B_Z».step, java_lang_AbstractStringBuilder.«isLatin1_B_Z».step_b4]
  refine ARun.jump ?_
  simp only [java_lang_AbstractStringBuilder.«isLatin1_B_Z».step, java_lang_AbstractStringBuilder.«isLatin1_B_Z».step_b7]
  exact ARun.halt


/-- The value `bastore` stores for the character `c`. -/
abbrev byteOfChar (c : Nat) : I32 := storeNorm .byte (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 c)))

/-- The heap after `append(c)` on the builder at `b` (fields `fs`) with its array at `va` (bytes `data`). -/
abbrev appended (h : Heap) (b va : Nat) (fs : Array Value) (data : Array I32) (n c : Nat) : Heap :=
  (h.put va (.iarr .byte (data.setIfInBounds (BitVec.toNat (BitVec.ofNat 32 n)) (byteOfChar c)))).put b
    (.obj 2314 (fs.setIfInBounds 3 (.int (BitVec.ofNat 32 n + 1#32))))

/-- **`append(c)`** of a `LATIN1` character to a builder with room: the builder holds one
    character more; only the builder and its array changed. -/
theorem sb_append (env : Env) {h : Heap} (hr : SBReady h) {b va : Nat} {cs : List Nat} (hsb : SB h b va cs)
    (c : Nat) (hc : c < 256) (hroom : cs.length + 1 < 16) :
    ∃ h', Runs (Prog env) (.invoke (.virtual 9730) [.ref (.addr b), .int (BitVec.ofNat 32 c)] h)
        (.returned (some (.ref (.addr b))) h') ∧ SB h' b va (cs ++ [c]) ∧ Frame h h' (min b va) ∧ h'.size = h.size := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  obtain ⟨data, harr, h16, hdata⟩ := hsb.arr
  have hbs := get?_lt hobj
  have hvs := get?_lt harr
  have hn : (BitVec.ofNat 32 cs.length).toNat = cs.length := by simp [BitVec.toNat_ofNat]; omega
  have g1 : (h.put va (.iarr .byte (data.setIfInBounds (BitVec.toNat (BitVec.ofNat 32 cs.length)) (byteOfChar c)))).get? b =
      some (.obj 2314 fs) := by rw [get?_put_ne hsb.ne]; exact hobj
  refine ⟨appended h b va fs data cs.length c, ?_, ?_, ?_, ?_⟩
  · refine runs_virtual_of_select hobj rfl (java_lang_StringBuilder.«append_C_Ljava_lang_StringBuilder».at_prog env) rfl
      ((java_lang_StringBuilder.«append_C_Ljava_lang_StringBuilder».correct (Prog env) _ _ _ _).2 ?_)
    simp only [AReaches, java_lang_StringBuilder.«append_C_Ljava_lang_StringBuilder».step,
      java_lang_StringBuilder.«append_C_Ljava_lang_StringBuilder».step_b0]
    refine ARun.callRet (rv := some (.ref (.addr b))) ?_ rfl ARun.halt
    refine runs_special (java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».at_prog env) rfl
      ((java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».correct (Prog env) _ _ _ _).2 ?_)
    simp only [AReaches, java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
      java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b0, Heap.withField, Heap.withObj,
      hobj, hf0, hf1, hf3, RetTy.proj]
    refine ARun.callRet (coderFromChar_calls env hr c hc) rfl ?_
    have e1 : BitVec.ofNat 32 cs.length + 1#32 = BitVec.ofNat 32 (cs.length + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
    have e2 : BitVec.signExtend 32 (BitVec.setWidth 8 ((0#32 : I32) ||| 0#32)) = 0#32 := by decide
    rw [e1, e2]
    refine ARun.callRet (needsNewBuffer_calls env hr harr h16 (cs.length + 1) (by omega)) rfl ?_
    simp only [decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
      java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b40]
    refine ARun.callRet (isLatin1B_calls env hr) rfl ?_
    have hne : decide ((1#32 : I32) = 0#32) = false := by decide
    simp only [hne, Bool.cond_false]
    refine ARun.jump ?_
    have hb : inBounds (BitVec.ofNat 32 cs.length) data.size = true := by
      simp only [inBounds, BitVec.slt_eq_decide, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      have hz : (0#32 : I32).toInt = 0 := by decide
      constructor
      · rw [toInt_ofNat_small (by omega)]; omega
      · rw [hn]; omega
    simp only [java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
      java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b43, Heap.withIArr, harr,
      isByteKind, Bool.cond_true, hb]
    refine ARun.jump ?_
    simp only [java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step,
      java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».step_b55, Heap.withObj]
    rw [g1]
    exact ARun.halt
  · -- the builder afterwards
    refine ⟨⟨fs.setIfInBounds 3 (.int (BitVec.ofNat 32 cs.length + 1#32)), ?_, ?_, ?_, ?_, ?_⟩,
      ⟨data.setIfInBounds cs.length (byteOfChar c), ?_, ?_, ?_⟩, ?_, ?_, hsb.ne⟩
    · exact get?_put_self (by rw [size_put]; exact hbs)
    · simp [hfs4]
    · rw [Array.getElem?_setIfInBounds]; simp [hf0]
    · rw [Array.getElem?_setIfInBounds]; simp [hf1]
    · rw [Array.getElem?_setIfInBounds]; simp [hfs4]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
    · simp only [appended]; rw [get?_put_ne (Ne.symm hsb.ne), hn]; exact get?_put_self hvs
    · simp [h16]
    · intro i hi
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      rw [Array.getElem?_setIfInBounds]
      by_cases hin : i = cs.length
      · subst hin
        have hlt : cs.length < data.size := by omega
        simp [hlt, byteOfChar, storeNorm, setWidth_signExtend8]
      · have hi' : i < cs.length := by omega
        simp only [show cs.length ≠ i from fun e => hin e.symm, ite_false]
        rw [hdata i hi', List.getElem_append_left hi']
    · simp; omega
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl
      · exact hsb.chars x hx
      · exact hc
  · exact (Frame.put h va _ (Nat.min_le_right b va)).trans (Frame.put _ b _ (Nat.min_le_left b va))
  · simp [appended, size_put]

theorem foldl_size {α β : Type} (f : Array α → β → Array α) (hf : ∀ acc j, (f acc j).size = acc.size)
    (l : List β) (dst : Array α) : (l.foldl f dst).size = dst.size := by
  induction l generalizing dst with
  | nil => rfl
  | cons j l ih => simp only [List.foldl_cons]; rw [ih, hf]

theorem copyStep_size {α : Type} (src dst : Array α) (l : List Nat) :
    (l.foldl (fun acc i => match src[0 + i]? with
      | some x => acc.setIfInBounds (0 + i) x
      | none => acc) dst).size = dst.size := by
  induction l generalizing dst with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split <;> simp

theorem copyStep_size' {α : Type} (src dst : Array α) (l : List Nat) :
    (l.foldl (fun acc i => match src[i]? with
      | some x => acc.setIfInBounds i x
      | none => acc) dst).size = dst.size := by
  have := copyStep_size src dst l
  simp only [Nat.zero_add] at this
  exact this

/-- A copy of the first `len` elements into an array of at least `len` elements: those elements. -/
theorem copyWithin_getElem? {α : Type} (src dst : Array α) (len i : Nat) (hl : len ≤ src.size) (hd : len ≤ dst.size) :
    (copyWithin src 0 dst 0 len)[i]? = if i < len then src[i]? else dst[i]? := by
  induction len with
  | zero => simp [copyWithin]
  | succ k ih =>
    have ih := ih (by omega) (by omega)
    have hsz := copyStep_size src dst (List.range k)
    unfold copyWithin at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Array.getElem?_eq_getElem (show 0 + k < src.size by omega)]
    simp only []
    rw [Array.getElem?_setIfInBounds]
    by_cases hik : i = k
    · subst hik
      simp only [Nat.zero_add] at hsz ⊢
      simp [show i < dst.size by omega, Array.getElem?_eq_getElem (show i < src.size by omega)]
      rw [foldl_size _ (fun acc j => by split <;> simp)]; omega
    · simp only [Nat.zero_add, show k ≠ i from fun e => hik e.symm, ite_false]
      simp only [Nat.zero_add] at ih
      rw [ih]
      by_cases hi : i < k
      · simp [hi, show i < k + 1 by omega]
      · simp [hi, show ¬ i < k + 1 by omega]

/-- `length()` of a builder, called virtually (as `StringBuilder.length` or `AbstractStringBuilder.length`). -/
theorem sb_length (env : Env) {h : Heap} {b va : Nat} {cs : List Nat} (hsb : SB h b va cs) (g : Nat)
    (hg : (Prog env).select 2314 g = some 9767) :
    Runs (Prog env) (.invoke (.virtual g) [.ref (.addr b)] h) (.returned (some (.int (BitVec.ofNat 32 cs.length))) h) := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  refine runs_virtual_of_select hobj hg (java_lang_StringBuilder.«length».at_prog env) rfl
    ((java_lang_StringBuilder.«length».correct (Prog env) _ _ _).2 ?_)
  simp only [AReaches, java_lang_StringBuilder.«length».step, java_lang_StringBuilder.«length».step_b0]
  refine ARun.callRet (rv := some (.int (BitVec.ofNat 32 cs.length))) ?_ rfl ARun.halt
  refine runs_special (java_lang_AbstractStringBuilder.«length».at_prog env) rfl
    ((java_lang_AbstractStringBuilder.«length».correct (Prog env) _ _ _).2 ?_)
  simp only [AReaches, java_lang_AbstractStringBuilder.«length».step, java_lang_AbstractStringBuilder.«length».step_b0,
    Heap.withField, Heap.withObj, hobj, hf3, RetTy.proj]
  exact ARun.halt

/-- `Arrays.copyOfRange(value, 0, n)` of the array of a builder, `0 < n < 16`: a new array with the first `n` bytes. -/
theorem copyOfRange_calls (env : Env) {h : Heap} (hr : SBReady h) {va : Nat} {data : Array I32}
    (harr : h.get? va = some (.iarr .byte data)) (h16 : data.size = 16) (n : Nat) (hn : n < 16) :
    Calls (Prog env) 3424 java_util_Arrays.«copyOfRange_ABII_AB».id [.ref (.addr va), .int 0#32, .int (BitVec.ofNat 32 n)] h
      (.returned (some (.ref (.addr h.size)))
        ((h.alloc (.iarr .byte (Array.replicate n 0#32))).put h.size
          (.iarr .byte (copyWithin data 0 (Array.replicate n 0#32) 0 n)))) := by
  rw [java_util_Arrays.«copyOfRange_ABII_AB».calls_iff env _ _ _ h hr.arrays]
  have hnn : (BitVec.ofNat 32 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
  simp only [AReaches, java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b0,
    decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  have hne : decide (BitVec.ofNat 32 n = BitVec.ofNat 32 16) = false := by
    apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
  simp only [java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b2,
    Heap.withArrLen, harr, h16, hne, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  have hsle : BitVec.sle 0#32 (BitVec.ofNat 32 n - 0#32) = true := by
    simp [BitVec.sle_eq_decide, toInt_ofNat_small (show n < 2 ^ 31 by omega)]
  simp only [java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b10, hsle,
    Bool.cond_true]
  refine ARun.jump ?_
  have hslt : BitVec.slt (BitVec.ofNat 32 n - 0#32) 0#32 = false := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show n < 2 ^ 31 by omega)]
  have g1 : (h.alloc (.iarr .byte (Array.replicate (BitVec.toNat (BitVec.ofNat 32 n - 0#32)) 0#32))).get? va =
      some (.iarr .byte data) := by rw [get?_alloc_lt (get?_lt harr)]; exact harr
  simp only [java_util_Arrays.«copyOfRange_ABII_AB».step, java_util_Arrays.«copyOfRange_ABII_AB».step_b30, hslt,
    Bool.cond_false, Heap.withArrLen, g1, h16]
  have hm := min_int env (BitVec.ofNat 32 16 - 0#32) (BitVec.ofNat 32 n - 0#32)
    (h := h.alloc (.iarr .byte (Array.replicate (BitVec.toNat (BitVec.ofNat 32 n - 0#32)) 0#32))) hr.math
  have hmin : BitVec.slt (BitVec.ofNat 32 n - 0#32) (BitVec.ofNat 32 16 - 0#32) = true := by
    simp [BitVec.slt_eq_decide, toInt_ofNat_small (show n < 2 ^ 31 by omega)]; omega
  simp only [hmin, Bool.cond_true] at hm
  refine ARun.callRet hm rfl ?_
  simp only [BitVec.sub_zero, hnn] at *
  have hsys : (h.alloc (.iarr .byte (Array.replicate n 0#32))).started 2322 = true := hr.system
  have hc := arraycopy_runs env hsys g1 (get?_alloc_self h _) n (by omega) (by simp) (by omega)
  refine ARun.callRet (rv := none) hc rfl ?_
  exact ARun.halt


/-- The `LATIN1` byte of a character below 256 gives the character back. -/
theorem byte_char (c : Nat) (hc : c < 256) :
    (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 c))).toNat % 256 = c := by
  have e := congrArg BitVec.toNat (setWidth_signExtend8 (BitVec.setWidth 8 (BitVec.ofNat 32 c)))
  rw [BitVec.toNat_setWidth] at e
  rw [show (2 : Nat) ^ 8 = 256 from rfl] at e
  rw [e]; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- A getter of a builder (`getValue`, `isLatin1()`) called virtually: the inherited method's body. -/
theorem sb_getValue (env : Env) {h : Heap} {b va : Nat} {cs : List Nat} (hsb : SB h b va cs) :
    Runs (Prog env) (.invoke (.virtual 8276) [.ref (.addr b)] h) (.returned (some (.ref (.addr va))) h) := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  refine runs_virtual_of_select hobj rfl (java_lang_AbstractStringBuilder.«getValue».at_prog env) rfl
    ((java_lang_AbstractStringBuilder.«getValue».correct (Prog env) _ _ _).2 ?_)
  simp only [AReaches, java_lang_AbstractStringBuilder.«getValue».step, java_lang_AbstractStringBuilder.«getValue».step_b0,
    Heap.withField, Heap.withObj, hobj, hf0, RetTy.proj]
  exact ARun.halt

theorem sb_isLatin1 (env : Env) {h : Heap} (hr : SBReady h) {b va : Nat} {cs : List Nat} (hsb : SB h b va cs) :
    Runs (Prog env) (.invoke (.virtual 8285) [.ref (.addr b)] h) (.returned (some (.int 1#32)) h) := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  refine runs_virtual_of_select hobj rfl (java_lang_AbstractStringBuilder.«isLatin1__Z».at_prog env) rfl
    ((java_lang_AbstractStringBuilder.«isLatin1__Z».correct (Prog env) _ _ _).2 ?_)
  simp only [AReaches, java_lang_AbstractStringBuilder.«isLatin1__Z».step, java_lang_AbstractStringBuilder.«isLatin1__Z».step_b0,
    Heap.withField, Heap.withObj, hobj, hf1, RetTy.proj]
  refine ARun.callRet (isLatin1B_calls env hr) rfl ?_
  exact ARun.halt

/-- The fields of a new `String`. -/
abbrev strZero : Array Value := #[.ref .null, .int 0#32, .int 0#32, .int 0#32]

/-- The heap after `toString()` of a builder with `n` characters in `data`, at the heap `h`. -/
abbrev sbString (h : Heap) (data : Array I32) (n : Nat) : Heap :=
  let h1 := (h.alloc (.obj 1 strZero)).put h.size
    (.obj 1 (strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)))))
  let h2 := (h1.alloc (.iarr .byte (Array.replicate n 0#32))).put (h.size + 1)
    (.iarr .byte (copyWithin data 0 (Array.replicate n 0#32) 0 n))
  h2.put h.size (.obj 1 ((strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)))).setIfInBounds 0
    (.ref (.addr (h.size + 1)))))

/-- **`toString()`** of a builder of 1 to 15 `LATIN1` characters: a new string, at `h.size`, with
    those characters, in a new array at `h.size + 1`; the rest of the heap as it was. -/
theorem sb_toString (env : Env) {h : Heap} (hr : SBReady h) {b va : Nat} {cs : List Nat} (hsb : SB h b va cs)
    (hne : cs ≠ []) :
    ∃ h' data', Runs (Prog env) (.invoke (.virtual 9779) [.ref (.addr b)] h) (.returned (some (.ref (.addr h.size))) h') ∧
      StrFields h' h.size (h.size + 1) 0#32 data' ∧ fieldUnits 0#32 data' = cs ∧ Frame h h' h.size ∧
      h'.size = h.size + 2 := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  obtain ⟨data, harr, h16, hdata⟩ := hsb.arr
  have hbs := get?_lt hobj
  have hvs := get?_lt harr
  have hlen : 0 < cs.length := List.length_pos_iff.mpr hne
  have hshort := hsb.short
  let n := cs.length
  have hsbA : SB (h.alloc (.obj 1 strZero)) b va cs := by
    refine ⟨⟨fs, by rw [get?_alloc_lt hbs]; exact hobj, hfs4, hf0, hf1, hf3⟩,
      ⟨data, by rw [get?_alloc_lt hvs]; exact harr, h16, hdata⟩, hsb.short, hsb.chars, hsb.ne⟩
  have hrA : SBReady (h.alloc (.obj 1 strZero)) := hr.of_statics rfl rfl
  have hs0 : (h.alloc (.obj 1 strZero)).get? h.size = some (.obj 1 strZero) := get?_alloc_self _ _
  -- the heap after the store of the coder
  let h1 := (h.alloc (.obj 1 strZero)).put h.size
    (.obj 1 (strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)))))
  have hs1 : h1.size = h.size + 1 := by simp [h1, size_put, size_alloc]
  have harr1 : h1.get? va = some (.iarr .byte data) := by
    rw [get?_put_ne (by omega), get?_alloc_lt hvs]; exact harr
  have hr1 : SBReady h1 := hr.of_statics rfl rfl
  have hc := copyOfRange_calls env hr1 harr1 h16 n (by omega)
  rw [hs1] at hc
  refine ⟨sbString h data n, copyWithin data 0 (Array.replicate n 0#32) 0 n, ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_virtual_of_select hobj rfl (java_lang_StringBuilder.«toString».at_prog env) rfl
      ((java_lang_StringBuilder.«toString».correct (Prog env) _ _ _).2 ?_)
    simp only [AReaches, java_lang_StringBuilder.«toString».step, java_lang_StringBuilder.«toString».step_b0]
    refine ARun.callRet (sb_length env hsb 9767 rfl) rfl ?_
    have hn0 : decide (BitVec.ofNat 32 cs.length = 0#32) = false := by
      apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
    simp only [hn0, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_StringBuilder.«toString».step, java_lang_StringBuilder.«toString».step_b5]
    refine ARun.initOk (JVM.init_started (P := Prog env) (c := 1) rfl hr.str.started1) ?_
    rw [show (Prog env).fieldsOf 1 = strZero from rfl]
    refine ARun.callRet (rv := none) ?_ rfl ARun.halt
    refine runs_special (java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».at_prog env) rfl
      ((java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».correct (Prog env) _ _ _ _ _).2 ?_)
    simp only [AReaches, java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step,
      java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step_b0]
    refine ARun.callRet (object_init env _ h.size 1 _ hs0 rfl) rfl ?_
    refine ARun.callRet (sb_getValue env hsbA) rfl ?_
    refine ARun.callRet (sb_length env hsbA 8287 rfl) rfl ?_
    refine ARun.callRet (sb_isLatin1 env hrA hsbA) rfl ?_
    have hne1 : decide ((1#32 : I32) = 0#32) = false := by decide
    simp only [hne1, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step,
      java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step_b11, Heap.withObj, hs0]
    refine ARun.callRet hc rfl ?_
    have hs2 : ((h1.alloc (.iarr .byte (Array.replicate n 0#32))).put (h.size + 1)
        (.iarr .byte (copyWithin data 0 (Array.replicate n 0#32) 0 n))).get? h.size =
        some (.obj 1 (strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32))))) := by
      rw [get?_put_ne (by omega), get?_alloc_lt (by omega)]
      exact get?_put_self (by rw [size_alloc]; omega)
    simp only [hs2]
    refine ARun.jump ?_
    simp only [java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step,
      java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».step_b50, sbString, hs1]
    exact ARun.halt
  · have hcs : (copyWithin data 0 (Array.replicate n 0#32) 0 n).size = n := by
      unfold copyWithin; rw [foldl_size _ (fun acc j => by split <;> simp)]; simp
    refine ⟨⟨(strZero.setIfInBounds 1 (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)))).setIfInBounds 0
      (.ref (.addr (h.size + 1))), ?_, ?_, ?_⟩, ?_, Or.inl rfl, by rw [hcs]; omega, fun e => absurd e (by decide)⟩
    · exact get?_put_self (by simp [size_put, size_alloc]; omega)
    · simp
    · simp
    · simp only [sbString]
      rw [get?_put_ne (by omega)]
      exact get?_put_self (by simp [size_put, size_alloc])
  · simp only [fieldUnits, decide_true, Bool.cond_true]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, Array.getElem?_toList, copyWithin_getElem? _ _ _ _ (by omega) (by simp)]
    by_cases hi : i < n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), hdata i hi, List.getElem?_eq_getElem hi]
      simp only [Option.map_some]
      rw [byte_char _ (hsb.chars _ (List.getElem_mem hi))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi), List.getElem?_eq_none (by omega)]
      simp; omega
  · have hb0 : h.size ≤ (h.alloc (.obj 1 strZero)).size := by rw [size_alloc]; omega
    have hb1 : h.size ≤ h1.size := by omega
    exact (((Frame.alloc h _ (Nat.le_refl _)).trans (Frame.put _ h.size _ (Nat.le_refl _))).trans
      ((Frame.alloc h1 _ hb1).trans (Frame.put _ (h.size + 1) _ (by omega)))).trans (Frame.put _ h.size _ (Nat.le_refl _))
  · simp [sbString, size_put, size_alloc]

end Specs.JDKString
