import Specs.HttpSplit
import GenHttp.Facts.java_lang_Throwable
import GenHttp.Facts.java_lang_NullPointerException
import GenHttp.Facts.java_lang_RuntimeException
import GenHttp.Facts.java_lang_Exception
import GenHttp.Facts.java_util_Objects

/-!
# The JDK's HTTP/1.1 parser: `parse(null)`

`parse(input)` begins with `Objects.requireNonNull(input, "null input")`, which on `null` makes
a `NullPointerException("null input")` and throws it: through the exception's constructors
(`NullPointerException`, `RuntimeException`, `Exception`, `Throwable`), whose `Throwable(String)`
calls `fillInStackTrace()` — `NullPointerException`'s, synchronized, then `Throwable`'s,
synchronized, and the model's native `fillInStackTrace(int)` (a record of the stack, of which
only the identity is known).
-/

set_option maxRecDepth 100000

namespace Specs.HttpNull

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeadOne Specs.JDKBuffer Specs.PipeIO Specs.HttpHeadersOf

/-- The model's `Throwable.fillInStackTrace(int)`, by kernel evaluation. -/
theorem nativeCall_fill (env : Env) (R : Meta) (P : ClassTable) (h : Heap) (a : Nat) (d : I32) :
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

/-- The heap after the native `fillInStackTrace(int)` on the exception at `a` (fields `fs`). -/
abbrev recorded (h : Heap) (a : Nat) (fs : Array Value) : Heap :=
  (h.alloc (.opaque "the JVM's record of a stack trace")).put a (.obj 2271 (fs.setIfInBounds 0 (.ref (.addr h.size))))

theorem fill_runs (env : Env) {h : Heap} {a : Nat} {fs : Array Value} (ha : h.get? a = some (.obj 2271 fs)) :
    Runs (GenHttp.Prog env) (.invoke (.special 10114) [.ref (.addr a), .int 0#32] h)
      (.returned (some (.ref (.addr a))) (recorded h a fs)) := by
  refine ⟨1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve, thenOk]
  rw [show (GenHttp.Prog env).methods 10114 = some GenHttp.java_lang_Throwable.«fillInStackTrace_I_Ljava_lang_Throwable».method
    from rfl]
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace_I_Ljava_lang_Throwable».method, Bool.cond_true]
  rw [show (GenHttp.Prog env).native = nativeCall env GenHttp.refl from rfl, nativeCall_fill]
  simp [ha, NativeResult.keepDone, show (GenHttp.Prog env).classes.fieldIdx? 2271 "backtrace" = some 0 by kernel_rfl]
  rfl

theorem lockCount_lock (h : Heap) (a : Nat) : (h.lock a).lockCount a = h.lockCount a + 1 := by
  simp [Heap.lock, Heap.lockCount, List.lookup]

/-- The heap after `Throwable.fillInStackTrace()` on the exception at `a` (fields `fs`, its
    `stackTrace` `UNASSIGNED_STACK` at `u`): the monitor entered, the stack recorded,
    `stackTrace` set to `UNASSIGNED_STACK`, the monitor left. -/
abbrev tFilled (h : Heap) (a u : Nat) (fs : Array Value) : Heap :=
  ((recorded (h.lock a) a fs).put a
    (.obj 2271 ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 3 (.ref (.addr u))))).unlock a

/-- **`Throwable.fillInStackTrace()`** (synchronized) on an exception whose `stackTrace` is
    `UNASSIGNED_STACK` (not null): the native records the stack, `stackTrace` is
    `UNASSIGNED_STACK` again, and it returns the exception. -/
theorem tfill_runs (env : Env) {h : Heap} {a u : Nat} {fs tw : Array Value}
    (ha : h.get? a = some (.obj 2271 fs)) (hf3 : fs[3]? = some (.ref (.addr u)))
    (hs : h.started 2339 = true) (hst : h.staticsOf? 2339 = some tw) (ht2 : tw[2]? = some (.ref (.addr u))) :
    Runs (GenHttp.Prog env) (.invoke (.special 10113) [.ref (.addr a)] h)
      (.returned (some (.ref (.addr a))) (tFilled h a u fs)) := by
  refine runs_special (GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».at_prog env) rfl ((GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b0, Ref.withAddr, Heap.withField, Heap.withObj, get?_lock, ha, hf3, RetTy.proj]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b6, show decide (Ref.addr u = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b10]
  refine ARun.callRet (fill_runs env (h := h.lock a) (by rw [get?_lock]; exact ha)) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b13]
  have hsR : (recorded (h.lock a) a fs).staticsOf? 2339 = some tw := by
    simp only [recorded, Heap.staticsOf?, statics_put, statics_alloc, statics_lock]; exact hst
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsR])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsR, ht2, RetTy.proj]
  refine ARun.jump ?_
  have hR : (recorded (h.lock a) a fs).get? a = some (.obj 2271 (fs.setIfInBounds 0 (.ref (.addr h.size)))) := by
    simp only [recorded]; exact get?_put_self (by simp [size_alloc]; exact Nat.lt_succ_of_lt (get?_lt ha))
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b16, Heap.withObj, hR]
  refine ARun.jump ?_
  have hc : ((recorded (h.lock a) a fs).put a
      (.obj 2271 ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 3 (.ref (.addr u))))).lockCount a = h.lockCount a + 1 := by
    simp only [recorded, Heap.lockCount, locks_put, locks_alloc]; exact lockCount_lock h a
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b17, Ref.withAddr, hc, show decide (h.lockCount a + 1 = 0) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b20]
  exact ARun.halt

theorem lockCount_put (h : Heap) (a x : Nat) (o : HeapObj) : (h.put x o).lockCount a = h.lockCount a := rfl
theorem lockCount_alloc (h : Heap) (a : Nat) (o : HeapObj) : (h.alloc o).lockCount a = h.lockCount a := rfl

theorem lockCount_unlock (h : Heap) (a : Nat) : (h.unlock a).lockCount a = h.lockCount a - 1 := by
  unfold Heap.unlock Heap.lockCount
  cases hc : decide ((h.locks.lookup a).getD 0 ≤ 1)
  · simp at hc; simp [List.lookup]
  · simp at hc
    have : ∀ l : List (Nat × Nat), (l.filter fun p => !decide (p.1 = a)).lookup a = none := by
      intro l; induction l with
      | nil => rfl
      | cons x l ih =>
        by_cases hx : x.1 = a
        · simp [List.filter, hx, ih]
        · simp [List.filter, hx, List.lookup, ih, show (a == x.1) = false by simp; exact Ne.symm hx]
    simp [this]; omega

/-- The heap after `NullPointerException.fillInStackTrace()` on the exception at `a`. -/
abbrev nFilled (h : Heap) (a u : Nat) (fs : Array Value) : Heap :=
  (tFilled ((h.lock a).put a (.obj 2271 (fs.setIfInBounds 6 (.int 1#32)))) a u (fs.setIfInBounds 6 (.int 1#32))).unlock a

/-- **`fillInStackTrace()` of a new `NullPointerException`** (virtual: `NullPointerException`'s,
    synchronized): `extendedMessageState` goes from 0 to 1, then `Throwable`'s. -/
theorem nfill_runs (env : Env) {h : Heap} {a u : Nat} {fs tw : Array Value}
    (ha : h.get? a = some (.obj 2271 fs)) (hf3 : fs[3]? = some (.ref (.addr u))) (hf6 : fs[6]? = some (.int 0#32))
    (hsz : 7 ≤ fs.size)
    (hs : h.started 2339 = true) (hst : h.staticsOf? 2339 = some tw) (ht2 : tw[2]? = some (.ref (.addr u))) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 10113) [.ref (.addr a)] h)
      (.returned (some (.ref (.addr a))) (nFilled h a u fs)) := by
  refine runs_virtual_of_select ha (show (GenHttp.Prog env).select 2271 10113 = some 9317 by kernel_rfl)
    (GenHttp.java_lang_NullPointerException.«fillInStackTrace».at_prog env) rfl ((GenHttp.java_lang_NullPointerException.«fillInStackTrace».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_NullPointerException.«fillInStackTrace».step, GenHttp.java_lang_NullPointerException.«fillInStackTrace».step_b0, Ref.withAddr, Heap.withField, Heap.withObj, get?_lock, ha, hf6, RetTy.proj]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_NullPointerException.«fillInStackTrace».step, GenHttp.java_lang_NullPointerException.«fillInStackTrace».step_b6, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_NullPointerException.«fillInStackTrace».step, GenHttp.java_lang_NullPointerException.«fillInStackTrace».step_b7, Heap.withObj, get?_lock, ha]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_NullPointerException.«fillInStackTrace».step, GenHttp.java_lang_NullPointerException.«fillInStackTrace».step_b10]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_NullPointerException.«fillInStackTrace».step, GenHttp.java_lang_NullPointerException.«fillInStackTrace».step_b22]
  have hL2 : ((h.lock a).put a (.obj 2271 (fs.setIfInBounds 6 (.int 1#32)))).get? a = some (.obj 2271 (fs.setIfInBounds 6 (.int 1#32))) :=
    get?_put_self (by simp; exact get?_lt ha)
  refine ARun.callRet (tfill_runs env hL2 (by rw [setIf_other (by decide)]; exact hf3)
    (by simp [Heap.started] at hs ⊢; exact hs) (by simp only [Heap.staticsOf?, statics_put, statics_lock] at hst ⊢; exact hst) ht2) rfl ?_
  refine ARun.jump ?_
  have hc : (tFilled ((h.lock a).put a (.obj 2271 (fs.setIfInBounds 6 (.int 1#32)))) a u (fs.setIfInBounds 6 (.int 1#32))).lockCount a
      = h.lockCount a + 1 := by
    simp only [tFilled, recorded]
    rw [lockCount_unlock, lockCount_put, lockCount_put, lockCount_alloc, lockCount_lock, lockCount_put, lockCount_lock]
    omega
  simp only [GenHttp.java_lang_NullPointerException.«fillInStackTrace».step, GenHttp.java_lang_NullPointerException.«fillInStackTrace».step_b24, Ref.withAddr, hc, show decide (h.lockCount a + 1 = 0) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_NullPointerException.«fillInStackTrace».step, GenHttp.java_lang_NullPointerException.«fillInStackTrace».step_b26]
  exact ARun.halt


section filled
variable (X : Heap) (a u : Nat) (fs : Array Value)

theorem nFilled_self (ha : a < X.size) : (nFilled X a u fs).get? a =
    some (.obj 2271 (((fs.setIfInBounds 6 (.int 1#32)).setIfInBounds 0 (.ref (.addr X.size))).setIfInBounds 3 (.ref (.addr u)))) := by
  simp only [nFilled, tFilled, recorded, get?_unlock]
  rw [get?_put_self (by simp [size_put, size_alloc]; omega)]; simp [size_put]

theorem nFilled_other (x : Nat) (hx : x < X.size) (hxa : x ≠ a) : (nFilled X a u fs).get? x = X.get? x := by
  simp only [nFilled, tFilled, recorded, get?_unlock]
  rw [get?_put_ne hxa, get?_put_ne hxa, get?_alloc_lt (by simp [size_put]; omega), get?_lock, get?_put_ne hxa, get?_lock]

theorem nFilled_size : (nFilled X a u fs).size = X.size + 1 := by
  simp [nFilled, tFilled, recorded, size_put, size_alloc]

theorem nFilled_statics : (nFilled X a u fs).statics = X.statics := by
  simp [nFilled, tFilled, recorded]

theorem nFilled_done : (nFilled X a u fs).done = X.done := by
  simp [nFilled, tFilled, recorded]
end filled

theorem lookup_filter_ne (l : List (Nat × Nat)) (a b : Nat) (hb : b ≠ a) :
    (l.filter fun p => !decide (p.1 = a)).lookup b = l.lookup b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x.1 = a
    · simp [List.filter, hx, ih, List.lookup, show (b == a) = false by simp [hb]]
    · simp only [List.filter, hx, decide_false, Bool.not_false, List.lookup]
      split <;> simp_all

theorem lockCount_lock_ne (h : Heap) (a b : Nat) (hb : b ≠ a) : (h.lock a).lockCount b = h.lockCount b := by
  simp only [Heap.lock, Heap.lockCount, List.lookup, show (b == a) = false by simp [hb], lookup_filter_ne _ _ _ hb]

theorem lockCount_unlock_ne (h : Heap) (a b : Nat) (hb : b ≠ a) : (h.unlock a).lockCount b = h.lockCount b := by
  unfold Heap.unlock Heap.lockCount
  cases decide ((h.locks.lookup a).getD 0 ≤ 1) <;>
    simp [List.lookup, show (b == a) = false by simp [hb], lookup_filter_ne _ _ _ hb]

theorem nFilled_locks (X : Heap) (a u : Nat) (fs : Array Value) (b : Nat) : (nFilled X a u fs).lockCount b = X.lockCount b := by
  simp only [nFilled, tFilled, recorded]
  by_cases hb : b = a
  · subst hb
    rw [lockCount_unlock, lockCount_unlock, lockCount_put, lockCount_put, lockCount_alloc, lockCount_lock, lockCount_put,
      lockCount_lock]; omega
  · rw [lockCount_unlock_ne _ _ _ hb, lockCount_unlock_ne _ _ _ hb, lockCount_put, lockCount_put, lockCount_alloc,
      lockCount_lock_ne _ _ _ hb, lockCount_put, lockCount_lock_ne _ _ _ hb]

/-- **`Throwable(message)`** on a new `NullPointerException` (its fields zero): `cause` is the
    exception itself, `stackTrace` `UNASSIGNED_STACK`, `suppressedExceptions` the sentinel,
    `fillInStackTrace()` records the stack (one object at the heap's end), `detailMessage` is
    `message`; no JFR tracing (`jfrTracing` false). Nothing else below the heap's end changes,
    and every monitor is as it was. -/
theorem throwableInit_runs (env : Env) {h : Heap} {a u : Nat} {tw : Array Value} {msg s3 : Ref}
    (ha : h.get? a = some (.obj 2271 #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null, .int 0#32, .ref .null]))
    (hs : h.started 2339 = true) (hst : h.staticsOf? 2339 = some tw) (ht1 : tw[1]? = some (.int 0#32))
    (ht2 : tw[2]? = some (.ref (.addr u))) (ht3 : tw[3]? = some (.ref s3)) :
    ∃ Y fs', Runs (GenHttp.Prog env) (.invoke (.special 10108) [.ref (.addr a), .ref msg] h) (.returned none Y) ∧
      Y.get? a = some (.obj 2271 fs') ∧ fs'[1]? = some (.ref msg) ∧
      (∀ x, x < h.size → x ≠ a → Y.get? x = h.get? x) ∧ Y.size = h.size + 1 ∧
      Y.statics = h.statics ∧ Y.done = h.done ∧ (∀ b, Y.lockCount b = h.lockCount b) := by
  have has := get?_lt ha
  apply Exists.intro; apply Exists.intro
  refine ⟨?run, ?obj, ?msg, ?others, ?size, ?st, ?dn, ?locks⟩
  case run =>
    refine runs_special (GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».step, GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».step_b0]
    refine ARun.callRet (runs_special (m := GenHttp.java_lang_Object.«new».method) rfl rfl ⟨1, rfl⟩) rfl ?_
    simp only [Heap.withObj, ha]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simpa [Heap.started, Heap.staticsOf?] using hs)) ?_
    have hst1 : ∀ (X : Heap) (o : HeapObj), (h.put a o).staticsOf? 2339 = some tw := fun _ _ => by
      simp only [Heap.staticsOf?, statics_put]; exact hst
    simp only [Heap.withStatic, Heap.withStatics, hst1 h, ht2, RetTy.proj, Heap.withObj, get?_put_self has, put_put]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst1 h])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst1 h, ht3, RetTy.proj, Heap.withObj, get?_put_self has, put_put]
    refine ARun.callRet (nfill_runs env (get?_put_self has) (by simp) (by simp) (by simp)
      (by simpa [Heap.started, Heap.staticsOf?] using hs) (hst1 h _) ht2) rfl ?_
    have hpa : a < (h.put a (HeapObj.obj 2271 (((#[Value.ref Ref.null, Value.ref Ref.null, Value.ref Ref.null,
        Value.ref Ref.null, Value.int 0#32, Value.ref Ref.null, Value.int 0#32, Value.ref Ref.null].setIfInBounds 2
        (Value.ref (Ref.addr a))).setIfInBounds 3 (Value.ref (Ref.addr u))).setIfInBounds 5 (Value.ref s3)))).size := by
      simp [size_put]; exact has
    simp only [Heap.withObj, nFilled_self _ _ _ _ hpa]
    have hst' : h.statics.lookup 2339 = some tw := hst
    have hs' : h.started 2339 = true := hs
    simp only [Heap.started, Heap.staticsOf?, hst'] at hs'
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by
      simp only [Heap.started, Heap.staticsOf?, statics_put, nFilled_statics, done_put', nFilled_done, hst']; exact hs')) ?_
    simp only [Heap.withStatic, Heap.withStatics, Heap.staticsOf?, statics_put, nFilled_statics, hst', ht1, RetTy.proj,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».step, GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».step_b23]
    exact ARun.halt
  case obj => exact get?_put_self (by rw [nFilled_size]; simp [size_put]; omega)
  case msg => simp
  case others =>
    intro x hx hxa
    rw [get?_put_ne hxa, nFilled_other _ _ _ _ _ (by simp [size_put]; exact hx) hxa, get?_put_ne hxa]
  case size => rw [size_put, nFilled_size, size_put]
  case st => simp [nFilled_statics]
  case dn => simp [nFilled_done]
  case locks => intro b; rw [lockCount_put, nFilled_locks, lockCount_put]

/-- What a constructor of the exception leaves (as `throwableInit_runs` states it). -/
def Made (h Y : Heap) (a : Nat) (msg : Ref) : Prop :=
  ∃ fs', Y.get? a = some (.obj 2271 fs') ∧ fs'[1]? = some (.ref msg) ∧
    (∀ x, x < h.size → x ≠ a → Y.get? x = h.get? x) ∧ Y.size = h.size + 1 ∧
    Y.statics = h.statics ∧ Y.done = h.done ∧ (∀ b, Y.lockCount b = h.lockCount b)

/-- **`new NullPointerException(message)`**'s constructor, through `RuntimeException(message)`,
    `Exception(message)` and `Throwable(message)`. -/
theorem npeInit_runs (env : Env) {h : Heap} {a u : Nat} {tw : Array Value} {msg s3 : Ref}
    (ha : h.get? a = some (.obj 2271 #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null, .int 0#32, .ref .null]))
    (hs : h.started 2339 = true) (hst : h.staticsOf? 2339 = some tw) (ht1 : tw[1]? = some (.int 0#32))
    (ht2 : tw[2]? = some (.ref (.addr u))) (ht3 : tw[3]? = some (.ref s3)) :
    ∃ Y, Runs (GenHttp.Prog env) (.invoke (.special 9316) [.ref (.addr a), .ref msg] h) (.returned none Y) ∧ Made h Y a msg := by
  obtain ⟨Y, fs', hrun, hY⟩ := throwableInit_runs env (msg := msg) ha hs hst ht1 ht2 ht3
  refine ⟨Y, ?_, fs', hY⟩
  refine runs_special (GenHttp.java_lang_NullPointerException.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_lang_NullPointerException.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_NullPointerException.«new_Ljava_lang_String_V».step, GenHttp.java_lang_NullPointerException.«new_Ljava_lang_String_V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (GenHttp.java_lang_RuntimeException.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_lang_RuntimeException.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_RuntimeException.«new_Ljava_lang_String_V».step, GenHttp.java_lang_RuntimeException.«new_Ljava_lang_String_V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».step, GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».step_b0]
  exact ARun.callRet (rv := none) hrun rfl ARun.halt

/-- What `parse(null)` needs: the classes of the exception initialised, `Throwable`'s statics as
    its initialiser leaves them (no JFR tracing; `UNASSIGNED_STACK` an object). -/
structure NullReady (h : Heap) : Prop where
  npe : h.started 2271 = true
  thr : ∃ tw u s3, h.staticsOf? 2339 = some tw ∧ tw[1]? = some (.int 0#32) ∧ tw[2]? = some (.ref (.addr u)) ∧
    tw[3]? = some (.ref s3)

/-- **`Objects.requireNonNull(null, message)`**: a new `NullPointerException(message)` (at the
    heap's end) is thrown. -/
theorem requireNonNull_null (env : Env) {h : Heap} (hr : NullReady h) (msg : Ref) :
    ∃ Y, Calls (GenHttp.Prog env) 3646 19166 [.ref .null, .ref msg] h (.threw h.size Y) ∧
      Made (h.alloc (.obj 2271 #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null, .int 0#32, .ref .null]))
        Y h.size msg := by
  obtain ⟨tw, u, s3, hst, ht1, ht2, ht3⟩ := hr.thr
  have hs : h.started 2339 = true := by simp [Heap.started, hst]
  have hA : (h.alloc (.obj 2271 #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null, .int 0#32, .ref .null])).get? h.size
      = some (.obj 2271 #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null, .int 0#32, .ref .null]) :=
    get?_alloc_self _ _
  obtain ⟨Y, hrun, hY⟩ := npeInit_runs env (msg := msg) hA (by simpa [Heap.started, Heap.staticsOf?, statics_alloc] using hs)
    (by simpa [Heap.staticsOf?] using hst) ht1 ht2 ht3
  refine ⟨Y, ?_, hY⟩
  rw [GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_ObjectLjava_lang_String_Ljava_lang_Object».calls_iff env _ _ h]
  simp only [AReaches, GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_ObjectLjava_lang_String_Ljava_lang_Object».step, GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_ObjectLjava_lang_String_Ljava_lang_Object».step_b0, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_ObjectLjava_lang_String_Ljava_lang_Object».step, GenHttp.java_util_Objects.«requireNonNull_Ljava_lang_ObjectLjava_lang_String_Ljava_lang_Object».step_b2]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hr.npe) ?_
  rw [show (GenHttp.Prog env).fieldsOf 2271 =
    #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null, .int 0#32, .ref .null] by kernel_rfl]
  refine ARun.callRet (rv := none) hrun rfl ?_
  obtain ⟨fs', hYa, -⟩ := hY
  simp only [Heap.withObj, hYa]
  exact ARun.halt

theorem NullReady.of_statics {h h' : Heap} (hr : NullReady h) (e : h'.statics = h.statics) (ed : h'.done = h.done) :
    NullReady h' := by
  obtain ⟨tw, u, s3, hst, h1, h2, h3⟩ := hr.thr
  refine ⟨?_, tw, u, s3, by simp only [Heap.staticsOf?, e]; exact hst, h1, h2, h3⟩
  have := hr.npe; simp only [Heap.started, Heap.staticsOf?, e, ed] at this ⊢; exact this

/-- **`parse(null)`** throws a new `NullPointerException` whose message is the interned string
    `"null input"` (`Objects.requireNonNull(input, "null input")`); nothing that was there before
    changes, the monitors are as they were. -/
theorem parse_null (env : Env) {h : Heap} {p : Nat} {pf : Array Value} (hp : h.get? p = some (.obj 12176 pf))
    (hr : NullReady h) :
    ∃ Y, Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref .null] h)
        (.threw (h.intern "null input").2.size Y) ∧
      Made ((h.intern "null input").2.alloc
          (.obj 2271 #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null, .int 0#32, .ref .null]))
        Y (h.intern "null input").2.size (.addr (h.intern "null input").1) := by
  obtain ⟨jS, jD, -, -, -⟩ := intern_facts h "null input"
  obtain ⟨Y, hcall, hY⟩ := requireNonNull_null env (hr.of_statics jS jD) (.addr (h.intern "null input").1)
  refine ⟨Y, ?_, hY⟩
  refine runs_virtual_of_select hp rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
  exact ARun.callThrew hcall ARun.halt

end Specs.HttpNull
