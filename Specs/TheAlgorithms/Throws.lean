/-
  `throw new X()` and `throw new X(message)` in the subject's program, for every input: the
  constructors of the exception (`ArithmeticException()`, `IllegalArgumentException(String)`,
  through `RuntimeException`, `Exception` and `Throwable`), whose `Throwable` constructor calls
  `fillInStackTrace()` — `Throwable`'s (neither class overrides it), synchronized, and the
  model's native `fillInStackTrace(int)`, a record of the stack of which only the identity is
  known.  As `Specs/HttpProto.lean` has it for `ProtocolException` in the HTTP client's program.
-/
import Specs.Lib
import Specs.JDKStringBuilder
import Gen.Facts.java_lang_Throwable
import Gen.Facts.java_lang_Exception
import Gen.Facts.java_lang_RuntimeException
import Gen.Facts.java_lang_ArithmeticException
import Gen.Facts.java_lang_IllegalArgumentException

set_option maxRecDepth 100000

namespace Specs.Throws

open JVM Gen SpecLib Specs.JDKString

/-! ### The heap: monitors and statics (what `Specs/HttpNull.lean` and `Specs/PipeIO.lean` have
for the HTTP client's program) -/

@[simp] theorem get?_lock' (h : Heap) (a x : Nat) : (h.lock a).get? x = h.get? x := rfl
@[simp] theorem get?_unlock' (h : Heap) (a x : Nat) : (h.unlock a).get? x = h.get? x := rfl
@[simp] theorem size_lock' (h : Heap) (a : Nat) : (h.lock a).size = h.size := rfl
@[simp] theorem size_unlock' (h : Heap) (a : Nat) : (h.unlock a).size = h.size := rfl
@[simp] theorem statics_put' (h : Heap) (a : Nat) (o : HeapObj) : (h.put a o).statics = h.statics := rfl
@[simp] theorem statics_alloc' (h : Heap) (o : HeapObj) : (h.alloc o).statics = h.statics := rfl
@[simp] theorem statics_lock' (h : Heap) (a : Nat) : (h.lock a).statics = h.statics := rfl
@[simp] theorem statics_unlock' (h : Heap) (a : Nat) : (h.unlock a).statics = h.statics := rfl
@[simp] theorem done_put'' (h : Heap) (a : Nat) (o : HeapObj) : (h.put a o).done = h.done := rfl
@[simp] theorem done_alloc'' (h : Heap) (o : HeapObj) : (h.alloc o).done = h.done := rfl
@[simp] theorem done_lock'' (h : Heap) (a : Nat) : (h.lock a).done = h.done := rfl
@[simp] theorem done_unlock'' (h : Heap) (a : Nat) : (h.unlock a).done = h.done := rfl
@[simp] theorem locks_put' (h : Heap) (a : Nat) (o : HeapObj) : (h.put a o).locks = h.locks := rfl
@[simp] theorem locks_alloc' (h : Heap) (o : HeapObj) : (h.alloc o).locks = h.locks := rfl
@[simp] theorem put_put' (h : Heap) (a : Nat) (o1 o2 : HeapObj) : (h.put a o1).put a o2 = h.put a o2 := by
  simp [Heap.put]

theorem lockCount_lock' (h : Heap) (a : Nat) : (h.lock a).lockCount a = h.lockCount a + 1 := by
  simp [Heap.lock, Heap.lockCount]

theorem lookup_filter_ne' (l : List (Nat × Nat)) (a b : Nat) (hb : b ≠ a) :
    (l.filter fun p => !decide (p.1 = a)).lookup b = l.lookup b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x.1 = a
    · simp [List.filter, hx, ih, List.lookup, show (b == a) = false by simp [hb]]
    · simp only [List.filter, hx, decide_false, Bool.not_false, List.lookup]
      split <;> simp_all

theorem lockCount_unlock' (h : Heap) (a : Nat) : (h.unlock a).lockCount a = h.lockCount a - 1 := by
  unfold Heap.unlock Heap.lockCount
  cases hc : decide ((h.locks.lookup a).getD 0 ≤ 1)
  · simp at hc; simp
  · simp at hc
    have : ∀ l : List (Nat × Nat), (l.filter fun p => !decide (p.1 = a)).lookup a = none := by
      intro l; induction l with
      | nil => rfl
      | cons x l ih =>
        by_cases hx : x.1 = a
        · simp [List.filter, hx, ih]
        · simp [List.filter, hx, List.lookup, ih, show (a == x.1) = false by simp; exact Ne.symm hx]
    simp [this]; omega

theorem lockCount_lock_ne' (h : Heap) (a b : Nat) (hb : b ≠ a) : (h.lock a).lockCount b = h.lockCount b := by
  simp only [Heap.lock, Heap.lockCount, List.lookup, show (b == a) = false by simp [hb], lookup_filter_ne' _ _ _ hb]

theorem lockCount_unlock_ne' (h : Heap) (a b : Nat) (hb : b ≠ a) : (h.unlock a).lockCount b = h.lockCount b := by
  unfold Heap.unlock Heap.lockCount
  cases decide ((h.locks.lookup a).getD 0 ≤ 1) <;>
    simp [List.lookup, show (b == a) = false by simp [hb], lookup_filter_ne' _ _ _ hb]

/-- The model's `Throwable.fillInStackTrace(int)`, by kernel evaluation. -/
theorem nativeCall_fill' (env : Env) (R : Meta) (P : ClassTable) (h : Heap) (a : Nat) (d : I32) :
    nativeCall env R P "java/lang/Throwable.fillInStackTrace:(I)Ljava/lang/Throwable;" [.ref (.addr a), .int d] h =
    NativeResult.keepDone (match h.get? a with
     | some (.obj c fs) =>
       (match P.fieldIdx? c "backtrace" with
        | some i =>
          .ret (some (.ref (.addr a)))
            ((h.alloc (.opaque "the JVM's record of a stack trace")).put a (.obj c (fs.setIfInBounds i (.ref (.addr h.size)))))
        | none => .fail .stuck)
     | o => .fail (badObj o) : NativeResult) h := by
  kernel_rfl

/-- The model's `Object()` (`JVM.created`), by kernel evaluation. -/
theorem nativeCall_objectInit (env : Env) (R : Meta) (P : ClassTable) (h : Heap) (a : Nat) :
    nativeCall env R P "java/lang/Object.<init>:()V" [.ref (.addr a)] h =
    NativeResult.keepDone (created R h [.ref (.addr a)]) h := by
  kernel_rfl

/-- `Object()`, a native method of the model in this program: for an object of a class
    without a finalizer, nothing. -/
theorem objectInit_runs (env : Env) {h : Heap} {a c : Nat} {fs : Array Value} (ha : h.get? a = some (.obj c fs))
    (hf : refl.finalizes c = false) :
    Runs (Prog env) (.invoke (.special 9330) [.ref (.addr a)] h) (.returned none h) := by
  refine ⟨1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve, thenOk]
  rw [show (Prog env).methods 9330 = some java_lang_Object.«new».method from rfl]
  simp only [java_lang_Object.«new».method, Bool.cond_true]
  rw [show (Prog env).native = nativeCall env refl from rfl, nativeCall_objectInit]
  simp [created, ha, hf, NativeResult.keepDone]

/-! ### `fillInStackTrace()` of an exception of class `c` that does not override it -/

/-- An exception class of the program whose objects have `Throwable`'s fields first
    (`backtrace` the first) and whose `fillInStackTrace()` is `Throwable`'s. -/
structure ExnClass (env : Env) (c : Nat) : Prop where
  backtrace : (Prog env).classes.fieldIdx? c "backtrace" = some 0
  fill : (Prog env).select c 10113 = some 10113

/-- The heap after the native `fillInStackTrace(int)` on the exception at `a`. -/
abbrev recorded (h : Heap) (c a : Nat) (fs : Array Value) : Heap :=
  (h.alloc (.opaque "the JVM's record of a stack trace")).put a (.obj c (fs.setIfInBounds 0 (.ref (.addr h.size))))

theorem fill_runs (env : Env) {c : Nat} (hc : ExnClass env c) {h : Heap} {a : Nat} {fs : Array Value}
    (ha : h.get? a = some (.obj c fs)) :
    Runs (Prog env) (.invoke (.special 10114) [.ref (.addr a), .int 0#32] h)
      (.returned (some (.ref (.addr a))) (recorded h c a fs)) := by
  refine ⟨1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve, thenOk]
  rw [show (Prog env).methods 10114 = some java_lang_Throwable.«fillInStackTrace_I_Ljava_lang_Throwable».method
    from rfl]
  simp only [java_lang_Throwable.«fillInStackTrace_I_Ljava_lang_Throwable».method, Bool.cond_true]
  rw [show (Prog env).native = nativeCall env refl from rfl, nativeCall_fill']
  simp [ha, NativeResult.keepDone, hc.backtrace]
  rfl

/-- The heap after `Throwable.fillInStackTrace()` on the exception at `a` (fields `fs`, its
    `stackTrace` `UNASSIGNED_STACK` at `u`): the monitor entered, the stack recorded,
    `stackTrace` set to `UNASSIGNED_STACK`, the monitor left. -/
abbrev filled (h : Heap) (c a u : Nat) (fs : Array Value) : Heap :=
  ((recorded (h.lock a) c a fs).put a
    (.obj c ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 3 (.ref (.addr u))))).unlock a

theorem tfill_runs (env : Env) {c : Nat} (hc : ExnClass env c) {h : Heap} {a u : Nat} {fs tw : Array Value}
    (ha : h.get? a = some (.obj c fs)) (hf3 : fs[3]? = some (.ref (.addr u)))
    (hst : h.staticsOf? 2339 = some tw) (ht2 : tw[2]? = some (.ref (.addr u))) :
    Runs (Prog env) (.invoke (.virtual 10113) [.ref (.addr a)] h)
      (.returned (some (.ref (.addr a))) (filled h c a u fs)) := by
  refine runs_virtual_of_select ha hc.fill
    (java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».at_prog env) rfl
    ((java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».correct _ _ h _).2 ?_)
  simp only [AReaches, java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b0, Ref.withAddr, Heap.withField, Heap.withObj, get?_lock', ha, hf3, RetTy.proj]
  refine ARun.jump ?_
  simp only [java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b6, show decide (Ref.addr u = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b10]
  refine ARun.callRet (fill_runs env hc (h := h.lock a) (by rw [get?_lock']; exact ha)) rfl ?_
  refine ARun.jump ?_
  simp only [java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b13]
  have hsR : (recorded (h.lock a) c a fs).staticsOf? 2339 = some tw := by
    simp only [recorded, Heap.staticsOf?, statics_put', statics_alloc', statics_lock']; exact hst
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsR])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsR, ht2, RetTy.proj]
  refine ARun.jump ?_
  have hR : (recorded (h.lock a) c a fs).get? a = some (.obj c (fs.setIfInBounds 0 (.ref (.addr h.size)))) := by
    simp only [recorded]; exact get?_put_self (by simp [size_alloc]; exact Nat.lt_succ_of_lt (get?_lt ha))
  simp only [java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b16, Heap.withObj, hR]
  refine ARun.jump ?_
  have hlc : ((recorded (h.lock a) c a fs).put a
      (.obj c ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 3 (.ref (.addr u))))).lockCount a = h.lockCount a + 1 := by
    simp only [recorded, Heap.lockCount, locks_put', locks_alloc']; exact lockCount_lock' h a
  simp only [java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b17, Ref.withAddr, hlc, show decide (h.lockCount a + 1 = 0) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b20]
  exact ARun.halt

section filled
variable (X : Heap) (c a u : Nat) (fs : Array Value)

theorem filled_self (ha : a < X.size) : (filled X c a u fs).get? a =
    some (.obj c ((fs.setIfInBounds 0 (.ref (.addr X.size))).setIfInBounds 3 (.ref (.addr u)))) := by
  simp only [filled, recorded, get?_unlock']
  rw [get?_put_self (by simp [size_put, size_alloc]; omega)]

theorem filled_other (x : Nat) (hx : x < X.size) (hxa : x ≠ a) : (filled X c a u fs).get? x = X.get? x := by
  simp only [filled, recorded, get?_unlock']
  rw [get?_put_ne hxa, get?_put_ne hxa, get?_alloc_lt (by simp; omega), get?_lock']

theorem filled_size : (filled X c a u fs).size = X.size + 1 := by
  simp [filled, recorded, size_put, size_alloc]

theorem filled_statics : (filled X c a u fs).statics = X.statics := by
  simp [filled, recorded]

theorem filled_done : (filled X c a u fs).done = X.done := by
  simp [filled, recorded]

theorem filled_locks (b : Nat) : (filled X c a u fs).lockCount b = X.lockCount b := by
  simp only [filled, recorded]
  by_cases hb : b = a
  · subst hb
    rw [lockCount_unlock', show ∀ (Y : Heap) (x : Nat) (o : HeapObj), (Y.put x o).lockCount b = Y.lockCount b from fun _ _ _ => rfl,
      show ∀ (Y : Heap) (x : Nat) (o : HeapObj), (Y.put x o).lockCount b = Y.lockCount b from fun _ _ _ => rfl,
      show ∀ (Y : Heap) (o : HeapObj), (Y.alloc o).lockCount b = Y.lockCount b from fun _ _ => rfl, lockCount_lock']; omega
  · rw [lockCount_unlock_ne' _ _ _ hb, show ∀ (Y : Heap) (x : Nat) (o : HeapObj), (Y.put x o).lockCount b = Y.lockCount b from fun _ _ _ => rfl,
      show ∀ (Y : Heap) (x : Nat) (o : HeapObj), (Y.put x o).lockCount b = Y.lockCount b from fun _ _ _ => rfl,
      show ∀ (Y : Heap) (o : HeapObj), (Y.alloc o).lockCount b = Y.lockCount b from fun _ _ => rfl, lockCount_lock_ne' _ _ _ hb]
end filled

/-! ### `Throwable()` and `Throwable(message)` -/

/-- The fields of a new exception of these classes (`Throwable`'s six). -/
abbrev fresh : Array Value := #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null]

/-- What `Throwable`'s constructors need: the class initialised, its statics as its initialiser
    leaves them (no JFR tracing; `UNASSIGNED_STACK` an object). -/
structure ThrowableReady (h : Heap) : Prop where
  started : h.started 2339 = true
  statics : ∃ tw u s3, h.staticsOf? 2339 = some tw ∧ tw[1]? = some (.int 0#32) ∧ tw[2]? = some (.ref (.addr u)) ∧
    tw[3]? = some (.ref s3)

/-- What a constructor leaves: the new exception's object, with `detailMessage` `msg`; every
    other object of the heap as it was, one more object (the record of the stack), the same
    statics, initialisations and monitors. -/
def Made (h Y : Heap) (c a : Nat) (msg : Ref) : Prop :=
  ∃ fs', Y.get? a = some (.obj c fs') ∧ fs'[1]? = some (.ref msg) ∧
    (∀ x, x < h.size → x ≠ a → Y.get? x = h.get? x) ∧ Y.size = h.size + 1 ∧
    Y.statics = h.statics ∧ Y.done = h.done ∧ (∀ b, Y.lockCount b = h.lockCount b)

theorem throwableInit_runs (env : Env) {c : Nat} (hc : ExnClass env c) {h : Heap} {a : Nat} (hT : ThrowableReady h)
    (ha : h.get? a = some (.obj c fresh)) (hfin : refl.finalizes c = false) :
    ∃ Y, Runs (Prog env) (.invoke (.special 10107) [.ref (.addr a)] h) (.returned none Y) ∧ Made h Y c a .null := by
  obtain ⟨tw, u, s3, hst, ht1, ht2, ht3⟩ := hT.statics
  have hs := hT.started
  have has := get?_lt ha
  apply Exists.intro
  refine ⟨?run, ?fs, ?obj, ?msg, ?others, ?size, ?st, ?dn, ?locks⟩
  case run =>
    refine runs_special (java_lang_Throwable.«new__V».at_prog env) rfl ((java_lang_Throwable.«new__V».correct _ _ h _).2 ?_)
    simp only [AReaches, java_lang_Throwable.«new__V».step, java_lang_Throwable.«new__V».step_b0]
    refine ARun.callRet (objectInit_runs env ha hfin) rfl ?_
    simp only [Heap.withObj, ha]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simpa [Heap.started, Heap.staticsOf?] using hs)) ?_
    have hst1 : ∀ (o : HeapObj), (h.put a o).staticsOf? 2339 = some tw := fun _ => by
      simp only [Heap.staticsOf?, statics_put']; exact hst
    simp only [Heap.withStatic, Heap.withStatics, hst1, ht2, RetTy.proj, Heap.withObj, get?_put_self has, put_put']
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst1])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst1, ht3, RetTy.proj, Heap.withObj, get?_put_self has, put_put']
    refine ARun.callRet (tfill_runs env hc (get?_put_self has) (by simp) (hst1 _) ht2) rfl ?_
    have hst' : h.statics.lookup 2339 = some tw := hst
    have hs' : h.started 2339 = true := hs
    simp only [Heap.started, Heap.staticsOf?, hst'] at hs'
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by
      simp only [Heap.started, Heap.staticsOf?, filled_statics, statics_put', done_put'', filled_done, hst']; exact hs')) ?_
    simp only [Heap.withStatic, Heap.withStatics, Heap.staticsOf?, filled_statics, statics_put', hst', ht1, RetTy.proj,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_Throwable.«new__V».step, java_lang_Throwable.«new__V».step_b20]
    exact ARun.halt
  case obj => refine filled_self _ _ _ _ _ ?_; rw [size_put]; exact has
  case msg => simp
  case others =>
    intro x hx hxa
    rw [filled_other _ _ _ _ _ _ (by simp [size_put]; exact hx) hxa, get?_put_ne hxa]
  case size => rw [filled_size, size_put]
  case st => simp [filled_statics]
  case dn => simp [filled_done]
  case locks => intro b; rw [filled_locks]; rfl

theorem throwableInitMsg_runs (env : Env) {c : Nat} (hc : ExnClass env c) {h : Heap} {a : Nat} (hT : ThrowableReady h)
    (ha : h.get? a = some (.obj c fresh)) (hfin : refl.finalizes c = false) (msg : Ref) :
    ∃ Y, Runs (Prog env) (.invoke (.special 10108) [.ref (.addr a), .ref msg] h) (.returned none Y) ∧ Made h Y c a msg := by
  obtain ⟨tw, u, s3, hst, ht1, ht2, ht3⟩ := hT.statics
  have hs := hT.started
  have has := get?_lt ha
  apply Exists.intro
  refine ⟨?run, ?fs, ?obj, ?msg, ?others, ?size, ?st, ?dn, ?locks⟩
  case run =>
    refine runs_special (java_lang_Throwable.«new_Ljava_lang_String_V».at_prog env) rfl ((java_lang_Throwable.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
    simp only [AReaches, java_lang_Throwable.«new_Ljava_lang_String_V».step, java_lang_Throwable.«new_Ljava_lang_String_V».step_b0]
    refine ARun.callRet (objectInit_runs env ha hfin) rfl ?_
    simp only [Heap.withObj, ha]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simpa [Heap.started, Heap.staticsOf?] using hs)) ?_
    have hst1 : ∀ (o : HeapObj), (h.put a o).staticsOf? 2339 = some tw := fun _ => by
      simp only [Heap.staticsOf?, statics_put']; exact hst
    simp only [Heap.withStatic, Heap.withStatics, hst1, ht2, RetTy.proj, Heap.withObj, get?_put_self has, put_put']
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst1])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst1, ht3, RetTy.proj, Heap.withObj, get?_put_self has, put_put']
    refine ARun.callRet (tfill_runs env hc (get?_put_self has) (by simp) (hst1 _) ht2) rfl ?_
    have hpa : a < (h.put a (HeapObj.obj c (((fresh.setIfInBounds 2
        (Value.ref (Ref.addr a))).setIfInBounds 3 (Value.ref (Ref.addr u))).setIfInBounds 5 (Value.ref s3)))).size := by
      simp [size_put]; exact has
    simp only [Heap.withObj, filled_self _ _ _ _ _ hpa]
    have hst' : h.statics.lookup 2339 = some tw := hst
    have hs' : h.started 2339 = true := hs
    simp only [Heap.started, Heap.staticsOf?, hst'] at hs'
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by
      simp only [Heap.started, Heap.staticsOf?, statics_put', filled_statics, done_put'', filled_done, hst']; exact hs')) ?_
    simp only [Heap.withStatic, Heap.withStatics, Heap.staticsOf?, statics_put', filled_statics, hst', ht1, RetTy.proj,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_Throwable.«new_Ljava_lang_String_V».step, java_lang_Throwable.«new_Ljava_lang_String_V».step_b23]
    exact ARun.halt
  case obj => refine get?_put_self ?_; rw [filled_size, size_put]; omega
  case msg => simp
  case others =>
    intro x hx hxa
    rw [get?_put_ne hxa, filled_other _ _ _ _ _ _ (by simp [size_put]; exact hx) hxa, get?_put_ne hxa]
  case size => rw [size_put, filled_size, size_put]
  case st => simp [filled_statics]
  case dn => simp [filled_done]
  case locks => intro b; rw [show ∀ (Y : Heap) (x : Nat) (o : HeapObj), (Y.put x o).lockCount b = Y.lockCount b from fun _ _ _ => rfl,
    filled_locks]; rfl

theorem ThrowableReady.of_statics {h h' : Heap} (hr : ThrowableReady h) (e : h'.statics = h.statics) (ed : h'.done = h.done) :
    ThrowableReady h' := by
  obtain ⟨tw, u, s3, hst, h1, h2, h3⟩ := hr.statics
  refine ⟨?_, tw, u, s3, by simp only [Heap.staticsOf?, e]; exact hst, h1, h2, h3⟩
  have := hr.started; simp only [Heap.started, Heap.staticsOf?, e, ed] at this ⊢; exact this

/-! ### The two exceptions of the subject's methods -/

theorem arith_class (env : Env) : ExnClass env 2173 := ⟨by kernel_rfl, by kernel_rfl⟩
theorem illegalArg_class (env : Env) : ExnClass env 2232 := ⟨by kernel_rfl, by kernel_rfl⟩
theorem arith_fields (env : Env) : (Prog env).fieldsOf 2173 = fresh := by kernel_rfl
theorem illegalArg_fields (env : Env) : (Prog env).fieldsOf 2232 = fresh := by kernel_rfl
theorem arith_final : refl.finalizes 2173 = false := by kernel_rfl
theorem illegalArg_final : refl.finalizes 2232 = false := by kernel_rfl

/-- **`new ArithmeticException()`**'s constructor, through `RuntimeException()`, `Exception()`
    and `Throwable()`. -/
theorem arithInit_runs (env : Env) {h : Heap} {a : Nat} (hT : ThrowableReady h) (ha : h.get? a = some (.obj 2173 fresh)) :
    ∃ Y, Runs (Prog env) (.invoke (.special 8311) [.ref (.addr a)] h) (.returned none Y) ∧ Made h Y 2173 a .null := by
  obtain ⟨Y, hrun, hY⟩ := throwableInit_runs env (arith_class env) hT ha arith_final
  refine ⟨Y, ?_, hY⟩
  refine runs_special (java_lang_ArithmeticException.«new__V».at_prog env) rfl ((java_lang_ArithmeticException.«new__V».correct _ _ h _).2 ?_)
  simp only [AReaches, java_lang_ArithmeticException.«new__V».step, java_lang_ArithmeticException.«new__V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (java_lang_RuntimeException.«new__V».at_prog env) rfl ((java_lang_RuntimeException.«new__V».correct _ _ h _).2 ?_)
  simp only [AReaches, java_lang_RuntimeException.«new__V».step, java_lang_RuntimeException.«new__V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (java_lang_Exception.«new__V».at_prog env) rfl ((java_lang_Exception.«new__V».correct _ _ h _).2 ?_)
  simp only [AReaches, java_lang_Exception.«new__V».step, java_lang_Exception.«new__V».step_b0]
  exact ARun.callRet (rv := none) hrun rfl ARun.halt

/-- **`new IllegalArgumentException(message)`**'s constructor, through
    `RuntimeException(message)`, `Exception(message)` and `Throwable(message)`. -/
theorem illegalArgInit_runs (env : Env) {h : Heap} {a : Nat} (hT : ThrowableReady h) (ha : h.get? a = some (.obj 2232 fresh))
    (msg : Ref) :
    ∃ Y, Runs (Prog env) (.invoke (.special 9059) [.ref (.addr a), .ref msg] h) (.returned none Y) ∧ Made h Y 2232 a msg := by
  obtain ⟨Y, hrun, hY⟩ := throwableInitMsg_runs env (illegalArg_class env) hT ha illegalArg_final msg
  refine ⟨Y, ?_, hY⟩
  refine runs_special (java_lang_IllegalArgumentException.«new_Ljava_lang_String_V».at_prog env) rfl ((java_lang_IllegalArgumentException.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, java_lang_IllegalArgumentException.«new_Ljava_lang_String_V».step, java_lang_IllegalArgumentException.«new_Ljava_lang_String_V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (java_lang_RuntimeException.«new_Ljava_lang_String_V».at_prog env) rfl ((java_lang_RuntimeException.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, java_lang_RuntimeException.«new_Ljava_lang_String_V».step, java_lang_RuntimeException.«new_Ljava_lang_String_V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (java_lang_Exception.«new_Ljava_lang_String_V».at_prog env) rfl ((java_lang_Exception.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, java_lang_Exception.«new_Ljava_lang_String_V».step, java_lang_Exception.«new_Ljava_lang_String_V».step_b0]
  exact ARun.callRet (rv := none) hrun rfl ARun.halt

/-- What a method that throws a new exception of class `c` with message `msg` leaves: the
    exception at `e`, a new object, with `detailMessage` `msg`; the objects of the heap it was
    called in as they were. -/
def ThrewNew (h Y : Heap) (c e : Nat) (msg : Ref) : Prop :=
  ∃ fs, Y.get? e = some (.obj c fs) ∧ fs[1]? = some (.ref msg) ∧ h.size ≤ e ∧ ∀ x, x < h.size → Y.get? x = h.get? x

/-- Interning a string (`ldc`): the objects there were, the statics and initialisations as they
    were (`Specs/HttpHeadOne.lean`'s `intern_facts`, for this program's specifications). -/
theorem intern_facts' (h : Heap) (s : String) :
    (h.intern s).2.statics = h.statics ∧ (h.intern s).2.done = h.done ∧
    h.size ≤ (h.intern s).2.size ∧ ∀ a, a < h.size → (h.intern s).2.get? a = h.get? a := by
  unfold Heap.intern Heap.internUnits
  split
  · exact ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩
  · simp only [Heap.newStringUnits]
    refine ⟨rfl, rfl, ?_, fun a ha => ?_⟩
    · show h.size ≤ ((h.alloc _).alloc _).size; rw [size_alloc, size_alloc]; omega
    · show ((h.alloc _).alloc _).get? a = _; rw [get?_alloc_lt (by rw [size_alloc]; omega), get?_alloc_lt ha]

end Specs.Throws
