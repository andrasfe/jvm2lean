import Specs.HttpFormat
import GenHttp.Facts.java_net_ProtocolException
import GenHttp.Facts.java_io_IOException
import GenHttp.Facts.jdk_internal_net_http_Http1HeaderParser

/-!
# The JDK's HTTP/1.1 parser: its `ProtocolException`s

The parser's checks throw `protocolException(format, args)`, that is
`new ProtocolException(String.format(format, args))`. Here: the exception's constructors
(`ProtocolException`, `IOException`, `Exception`, `Throwable`), whose `Throwable(String)` calls
`fillInStackTrace()` — `Throwable`'s (a `ProtocolException` does not override it), synchronized,
and the model's native `fillInStackTrace(int)`.
-/

set_option maxRecDepth 100000

namespace Specs.HttpProto

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeadOne Specs.JDKBuffer Specs.PipeIO
  Specs.HttpHeadersOf Specs.HttpNull Specs.HttpFormat Specs.JDKStartsWith

/-- The heap after the native `fillInStackTrace(int)` on the `ProtocolException` at `a`. -/
abbrev pRecorded (h : Heap) (a : Nat) (fs : Array Value) : Heap :=
  (h.alloc (.opaque "the JVM's record of a stack trace")).put a (.obj 11404 (fs.setIfInBounds 0 (.ref (.addr h.size))))

theorem pfill_runs (env : Env) {h : Heap} {a : Nat} {fs : Array Value} (ha : h.get? a = some (.obj 11404 fs)) :
    Runs (GenHttp.Prog env) (.invoke (.special 10114) [.ref (.addr a), .int 0#32] h)
      (.returned (some (.ref (.addr a))) (pRecorded h a fs)) := by
  refine ⟨1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve, thenOk]
  rw [show (GenHttp.Prog env).methods 10114 = some GenHttp.java_lang_Throwable.«fillInStackTrace_I_Ljava_lang_Throwable».method
    from rfl]
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace_I_Ljava_lang_Throwable».method, Bool.cond_true]
  rw [show (GenHttp.Prog env).native = nativeCall env GenHttp.refl from rfl, nativeCall_fill]
  simp [ha, NativeResult.keepDone, show (GenHttp.Prog env).classes.fieldIdx? 11404 "backtrace" = some 0 by kernel_rfl]
  rfl

/-- The heap after `Throwable.fillInStackTrace()` on the `ProtocolException` at `a` (fields
    `fs`, its `stackTrace` `UNASSIGNED_STACK` at `u`). -/
abbrev pFilled (h : Heap) (a u : Nat) (fs : Array Value) : Heap :=
  ((pRecorded (h.lock a) a fs).put a
    (.obj 11404 ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 3 (.ref (.addr u))))).unlock a

/-- **`fillInStackTrace()` of a `ProtocolException`** (virtual: `Throwable`'s, synchronized): the
    native records the stack, `stackTrace` is `UNASSIGNED_STACK` again. -/
theorem pTfill_runs (env : Env) {h : Heap} {a u : Nat} {fs tw : Array Value}
    (ha : h.get? a = some (.obj 11404 fs)) (hf3 : fs[3]? = some (.ref (.addr u)))
    (hs : h.started 2339 = true) (hst : h.staticsOf? 2339 = some tw) (ht2 : tw[2]? = some (.ref (.addr u))) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 10113) [.ref (.addr a)] h)
      (.returned (some (.ref (.addr a))) (pFilled h a u fs)) := by
  refine runs_virtual_of_select ha (show (GenHttp.Prog env).select 11404 10113 = some 10113 by kernel_rfl)
    (GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».at_prog env) rfl
    ((GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b0, Ref.withAddr, Heap.withField, Heap.withObj, get?_lock, ha, hf3, RetTy.proj]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b6, show decide (Ref.addr u = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b10]
  refine ARun.callRet (pfill_runs env (h := h.lock a) (by rw [get?_lock]; exact ha)) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b13]
  have hsR : (pRecorded (h.lock a) a fs).staticsOf? 2339 = some tw := by
    simp only [pRecorded, Heap.staticsOf?, statics_put, statics_alloc, statics_lock]; exact hst
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsR])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsR, ht2, RetTy.proj]
  refine ARun.jump ?_
  have hR : (pRecorded (h.lock a) a fs).get? a = some (.obj 11404 (fs.setIfInBounds 0 (.ref (.addr h.size)))) := by
    simp only [pRecorded]; exact get?_put_self (by simp [size_alloc]; exact Nat.lt_succ_of_lt (get?_lt ha))
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b16, Heap.withObj, hR]
  refine ARun.jump ?_
  have hc : ((pRecorded (h.lock a) a fs).put a
      (.obj 11404 ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 3 (.ref (.addr u))))).lockCount a = h.lockCount a + 1 := by
    simp only [pRecorded, Heap.lockCount, locks_put, locks_alloc]; exact lockCount_lock h a
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b17, Ref.withAddr, hc, show decide (h.lockCount a + 1 = 0) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b20]
  exact ARun.halt

section filled
variable (X : Heap) (a u : Nat) (fs : Array Value)

theorem pFilled_self (ha : a < X.size) : (pFilled X a u fs).get? a =
    some (.obj 11404 ((fs.setIfInBounds 0 (.ref (.addr X.size))).setIfInBounds 3 (.ref (.addr u)))) := by
  simp only [pFilled, pRecorded, get?_unlock]
  rw [get?_put_self (by simp [size_put, size_alloc]; omega)]

theorem pFilled_other (x : Nat) (hx : x < X.size) (hxa : x ≠ a) : (pFilled X a u fs).get? x = X.get? x := by
  simp only [pFilled, pRecorded, get?_unlock]
  rw [get?_put_ne hxa, get?_put_ne hxa, get?_alloc_lt (by simp; omega), get?_lock]

theorem pFilled_size : (pFilled X a u fs).size = X.size + 1 := by
  simp [pFilled, pRecorded, size_put, size_alloc]

theorem pFilled_statics : (pFilled X a u fs).statics = X.statics := by
  simp [pFilled, pRecorded]

theorem pFilled_done : (pFilled X a u fs).done = X.done := by
  simp [pFilled, pRecorded]

theorem pFilled_locks (b : Nat) : (pFilled X a u fs).lockCount b = X.lockCount b := by
  simp only [pFilled, pRecorded]
  by_cases hb : b = a
  · subst hb
    rw [lockCount_unlock, lockCount_put, lockCount_put, lockCount_alloc, lockCount_lock]; omega
  · rw [lockCount_unlock_ne _ _ _ hb, lockCount_put, lockCount_put, lockCount_alloc, lockCount_lock_ne _ _ _ hb]
end filled

/-- The fields of a new `ProtocolException`. -/
abbrev pNew : Array Value := #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null]

/-- **`Throwable(message)`** on a new `ProtocolException`: as `throwableInit_runs`. -/
theorem pThrowableInit_runs (env : Env) {h : Heap} {a u : Nat} {tw : Array Value} {msg s3 : Ref}
    (ha : h.get? a = some (.obj 11404 pNew))
    (hs : h.started 2339 = true) (hst : h.staticsOf? 2339 = some tw) (ht1 : tw[1]? = some (.int 0#32))
    (ht2 : tw[2]? = some (.ref (.addr u))) (ht3 : tw[3]? = some (.ref s3)) :
    ∃ Y fs', Runs (GenHttp.Prog env) (.invoke (.special 10108) [.ref (.addr a), .ref msg] h) (.returned none Y) ∧
      Y.get? a = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref msg) ∧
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
    refine ARun.callRet (pTfill_runs env (get?_put_self has) (by simp)
      (by simpa [Heap.started, Heap.staticsOf?] using hs) (hst1 h _) ht2) rfl ?_
    have hpa : a < (h.put a (HeapObj.obj 11404 (((pNew.setIfInBounds 2
        (Value.ref (Ref.addr a))).setIfInBounds 3 (Value.ref (Ref.addr u))).setIfInBounds 5 (Value.ref s3)))).size := by
      simp [size_put]; exact has
    simp only [Heap.withObj, pFilled_self _ _ _ _ hpa]
    have hst' : h.statics.lookup 2339 = some tw := hst
    have hs' : h.started 2339 = true := hs
    simp only [Heap.started, Heap.staticsOf?, hst'] at hs'
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by
      simp only [Heap.started, Heap.staticsOf?, statics_put, pFilled_statics, done_put', pFilled_done, hst']; exact hs')) ?_
    simp only [Heap.withStatic, Heap.withStatics, Heap.staticsOf?, statics_put, pFilled_statics, hst', ht1, RetTy.proj,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».step, GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».step_b23]
    exact ARun.halt
  case obj => exact get?_put_self (by rw [pFilled_size]; simp [size_put]; omega)
  case msg => simp
  case others =>
    intro x hx hxa
    rw [get?_put_ne hxa, pFilled_other _ _ _ _ _ (by simp [size_put]; exact hx) hxa, get?_put_ne hxa]
  case size => rw [size_put, pFilled_size, size_put]
  case st => simp [pFilled_statics]
  case dn => simp [pFilled_done]
  case locks => intro b; rw [lockCount_put, pFilled_locks, lockCount_put]

/-- What `new ProtocolException(message)`'s constructor leaves (as `pThrowableInit_runs` states it). -/
def PMade (h Y : Heap) (a : Nat) (msg : Ref) : Prop :=
  ∃ fs', Y.get? a = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref msg) ∧
    (∀ x, x < h.size → x ≠ a → Y.get? x = h.get? x) ∧ Y.size = h.size + 1 ∧
    Y.statics = h.statics ∧ Y.done = h.done ∧ (∀ b, Y.lockCount b = h.lockCount b)

/-- **`new ProtocolException(message)`**'s constructor, through `IOException(message)`,
    `Exception(message)` and `Throwable(message)`. -/
theorem protoInit_runs (env : Env) {h : Heap} {a u : Nat} {tw : Array Value} {msg s3 : Ref}
    (ha : h.get? a = some (.obj 11404 pNew))
    (hs : h.started 2339 = true) (hst : h.staticsOf? 2339 = some tw) (ht1 : tw[1]? = some (.int 0#32))
    (ht2 : tw[2]? = some (.ref (.addr u))) (ht3 : tw[3]? = some (.ref s3)) :
    ∃ Y, Runs (GenHttp.Prog env) (.invoke (.special 64175) [.ref (.addr a), .ref msg] h) (.returned none Y) ∧ PMade h Y a msg := by
  obtain ⟨Y, fs', hrun, hY⟩ := pThrowableInit_runs env (msg := msg) ha hs hst ht1 ht2 ht3
  refine ⟨Y, ?_, fs', hY⟩
  refine runs_special (GenHttp.java_net_ProtocolException.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_net_ProtocolException.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_net_ProtocolException.«new_Ljava_lang_String_V».step, GenHttp.java_net_ProtocolException.«new_Ljava_lang_String_V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (GenHttp.java_io_IOException.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_io_IOException.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_io_IOException.«new_Ljava_lang_String_V».step, GenHttp.java_io_IOException.«new_Ljava_lang_String_V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».step, GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».step_b0]
  exact ARun.callRet (rv := none) hrun rfl ARun.halt

/-- What a new `ProtocolException` needs: its class initialised, `Throwable`'s statics as its
    initialiser leaves them (no JFR tracing; `UNASSIGNED_STACK` an object). -/
structure ProtoReady (h : Heap) : Prop where
  pe : h.started 11404 = true
  thr : ∃ tw u s3, h.staticsOf? 2339 = some tw ∧ tw[1]? = some (.int 0#32) ∧ tw[2]? = some (.ref (.addr u)) ∧
    tw[3]? = some (.ref s3)

theorem ProtoReady.of_statics {h h' : Heap} (hr : ProtoReady h) (e : h'.statics = h.statics) (ed : h'.done = h.done) :
    ProtoReady h' := by
  obtain ⟨tw, u, s3, hst, h1, h2, h3⟩ := hr.thr
  refine ⟨?_, tw, u, s3, by simp only [Heap.staticsOf?, e]; exact hst, h1, h2, h3⟩
  have := hr.pe; simp only [Heap.started, Heap.staticsOf?, e, ed] at this ⊢; exact this

/-- **`protocolException("P%sQ", args)`** with a `LATIN1` string `args[0]`: a new
    `ProtocolException` (at the heap's end) whose `detailMessage` is a new string of `P`, the
    argument and `Q` (`String.format`). -/
theorem protocolException_oneSpec (env : Env) {h : Heap} {p s sva a asv ar e0 ia n loc f : Nat}
    {fdata data : Array I32} {argv : Array Ref}
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hf : StrFields h s sva 0#32 fdata) (hfb : ByteVals fdata)
    (hpct : scanFrom fdata 37#32 0 fdata.size = some n) (hn0 : 0 < n) (hsl : latin1At fdata (n + 1) = 115)
    (hn2 : n + 2 < fdata.size) (hrest : scanFrom fdata 37#32 (n + 2) (fdata.size - (n + 2)) = none)
    (ha : StrFields h a asv 0#32 data) (hab : ByteVals data)
    (har : h.get? ar = some (.rarr (.cls 0) argv)) (ha0 : argv[0]? = some (.addr a)) (hargs : argv.size < 2 ^ 31)
    (hL : 8 * (16 + fdata.size + data.size) + 16 ≤ softMax) :
    ∃ Y r data' fs', Runs (GenHttp.Prog env) (.invoke (.special 68786) [.ref (.addr p), .ref (.addr s), .ref (.addr ar)] h)
        (.returned (some (.ref (.addr h.size))) Y) ∧
      Y.get? h.size = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧
      StrFields Y r (r + 1) 0#32 data' ∧
      fieldUnits 0#32 data' = lineFrom fdata 0 n ++ lineFrom data 0 data.size ++ lineFrom fdata (n + 2) (fdata.size - (n + 2)) ∧
      h.size < Y.size ∧ (∀ x, x < h.size → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  obtain ⟨H, eH⟩ : ∃ y, y = h.alloc (.obj 11404 pNew) := ⟨_, rfl⟩
  have sH : H.size = h.size + 1 := by rw [eH, size_alloc]
  have kH : ∀ x, x < h.size → H.get? x = h.get? x := fun x hx => by rw [eH]; exact get?_alloc_lt hx
  have hpH : H.get? h.size = some (.obj 11404 pNew) := by rw [eH]; exact get?_alloc_self _ _
  have stH : H.statics = h.statics := by rw [eH]; rfl
  have dnH : H.done = h.done := by rw [eH]; rfl
  have hsH : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stH]
  have hstH : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hsH, dnH]
  obtain ⟨K, r, d', hcall, hsf, hfu, hszK, hkK, hstK, hdnK⟩ :=
    stringFormat_oneSpec env (hR.keep stH dnH kH) (hr.of_statics stH dnH) (hLR.of_statics stH dnH)
      (by simp only [hsH]; exact hff) (by rw [hstH]; exact hits) (by rw [hstH]; exact hfl) (by simp only [hsH]; exact hpre)
      (Specs.HttpFormat.StrFields.keep hf (kH s (get?_lt hf.obj.choose_spec.1)) (kH sva (get?_lt hf.arr))) hfb hpct hn0 hsl hn2 hrest
      (Specs.HttpFormat.StrFields.keep ha (kH a (get?_lt ha.obj.choose_spec.1)) (kH asv (get?_lt ha.arr))) hab
      (by rw [kH ar (get?_lt har)]; exact har) ha0 hargs hL
  have hpK : K.get? h.size = some (.obj 11404 pNew) := by rw [hkK h.size (by omega)]; exact hpH
  obtain ⟨tw, u, s3, hst, ht1, ht2, ht3⟩ := hPR.thr
  have hsK : ∀ c, K.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, hstK, stH]
  obtain ⟨Y, hinit, fs', hYa, hY1, hYk, hYs, hYst, hYdn, -⟩ := protoInit_runs env (msg := .addr r) hpK
    (by simp [Heap.started, hsK, hst]) (by rw [hsK]; exact hst) ht1 ht2 ht3
  obtain ⟨sfs, hro, -, -⟩ := hsf.obj
  have hrne : r ≠ h.size := by intro e; rw [e, hpK] at hro; cases hro
  have hr1ne : r + 1 ≠ h.size := by intro e; have := hsf.arr; rw [e, hpK] at this; cases this
  refine ⟨Y, r, d', fs', ?_, hYa, hY1, Specs.HttpFormat.StrFields.keep hsf (hYk r (get?_lt hro) hrne)
    (hYk (r + 1) (get?_lt hsf.arr) hr1ne), hfu, by omega,
    fun x hx => by rw [hYk x (by omega) (by omega), hkK x (by omega), kH x hx],
    by rw [hYst, hstK, stH], by rw [hYdn, hdnK, dnH]⟩
  refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».correct _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hPR.pe) ?_
  rw [show (GenHttp.Prog env).fieldsOf 11404 = pNew by kernel_rfl, ← eH]
  refine ARun.callRet hcall rfl ?_
  refine ARun.callRet (rv := none) hinit rfl ?_
  exact ARun.halt

/-! ### `readStatusLineFeed` on a line that does not start with `HTTP/1.` -/

theorem sx_ubyte : ∀ n : Fin 256, (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 n.val))).toNat % 256 = n.val := by
  decide

/-- The bytes of a `LATIN1` string of the characters `cs`, read back: `cs`. -/
theorem lineFrom_bytes {d : Array I32} {cs : List Nat} (hsz : d.size = cs.length) (hch : ∀ c ∈ cs, c < 256)
    (hb : ∀ (i : Nat) (hi : i < cs.length), d[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i])))) :
    lineFrom d 0 d.size = cs := by
  apply List.ext_getElem (by simp [lineFrom_length, hsz])
  intro i h1 h2
  simp only [lineFrom, List.getElem_map, List.getElem_range, Nat.zero_add, ubyte]
  have hi := hb i h2
  obtain ⟨hid, hdi⟩ := Array.getElem?_eq_some_iff.1 hi
  rw [show d.getD i 0#32 = d[i] by simp [Array.getD, hid], hdi]
  exact sx_ubyte ⟨cs[i], hch _ (List.getElem_mem h2)⟩

theorem byteVals_of {d : Array I32} {cs : List Nat} (hsz : d.size = cs.length)
    (hb : ∀ (i : Nat) (hi : i < cs.length), d[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i])))) :
    ByteVals d := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < cs.length := by simp at hi; omega
  obtain ⟨hid, hdi⟩ := Array.getElem?_eq_some_iff.1 (hb i hi')
  simp only [Array.getElem_toList, hdi]
  have : ∀ x : BitVec 8, BitVec.setWidth 8 (BitVec.signExtend 32 x) = x := by decide
  rw [this]

/-- A string whose characters do not start with `HTTP/1.` does not have the literal's bytes first. -/
theorem sameFrom_lit_false {d : Array I32} {cs : List Nat} (h7 : 7 ≤ cs.length) (hbad : cs.take 7 ≠ lit)
    (hch : ∀ c ∈ cs, c < 256)
    (hb : ∀ (i : Nat) (hi : i < cs.length), d[i]? = some (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 cs[i])))) :
    sameFrom d (strBytes lit) 0 7 = false := by
  apply Bool.eq_false_iff.2
  intro hs
  apply hbad
  simp only [sameFrom, List.all_eq_true, List.mem_range, decide_eq_true_eq, Nat.zero_add] at hs
  have hl : lit.length = 7 := by decide
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  have hj : j < 7 := by omega
  have e := hs j hj
  obtain ⟨hjd, hdj⟩ := Array.getElem?_eq_some_iff.1 (hb j (by omega))
  rw [show d.getD j 0#32 = d[j] by simp [Array.getD, hjd], hdj, sx_lit ⟨j, hj⟩] at e
  have e2 := congrArg (fun x : I32 => x.toNat % 256) e
  simp only at e2
  have hlit : lit.getD j 0 < 256 := by
    have : ∀ k : Fin 7, lit.getD k.val 0 < 256 := by decide
    exact this ⟨j, hj⟩
  have k1 := sx_ubyte ⟨cs[j], hch _ (List.getElem_mem _)⟩
  have k2 := sx_ubyte ⟨lit.getD j 0, hlit⟩
  simp only at k1 k2
  have key : cs[j] = lit.getD j 0 := by rw [← k1, ← k2]; exact e2
  simp only [List.getElem_take]
  rw [key]; simp [List.getD, List.getElem?_eq_getElem h2]

/-- The heap's interned string of `s`, if it has one, is a `LATIN1` string of its bytes. -/
def LatinLitOK (h : Heap) (s : String) : Prop :=
  h.strings.lookup (utf16 s) = none ∨ ∃ a va, h.strings.lookup (utf16 s) = some a ∧ StrFields h a va 0#32 (strBytes (utf16 s))

/-- **`ldc s`** of a `LATIN1` literal: a `LATIN1` string of its bytes; the heap only grows. -/
theorem intern_latin {h : Heap} {s : String} (hc : strCoder (utf16 s) = 0#32) (hsm : (strBytes (utf16 s)).size < 2 ^ 31)
    (hl : LatinLitOK h s) :
    ∃ va, StrFields (h.intern s).2 (h.intern s).1 va 0#32 (strBytes (utf16 s)) ∧
      (h.intern s).2.statics = h.statics ∧ (h.intern s).2.done = h.done ∧
      (∀ x, x < h.size → (h.intern s).2.get? x = h.get? x) ∧
      h.size ≤ (h.intern s).2.size ∧ (h.intern s).2.size ≤ h.size + 2 := by
  unfold Heap.intern
  unfold Heap.internUnits
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · rw [hn]
    simp only [Heap.newStringUnits]
    refine ⟨h.size, ⟨⟨#[.ref (.addr h.size), .int (strCoder (utf16 s)), .int 0#32, .int 0#32], ?_, rfl, ?_⟩, ?_, Or.inl rfl, hsm, ?_⟩, ?_, ?_⟩
    · show ((h.alloc _).alloc _).get? (h.alloc _).size = _
      exact get?_alloc_self _ _
    · simp [hc]
    · show ((h.alloc _).alloc _).get? h.size = _
      rw [get?_alloc_lt (by rw [size_alloc]; omega)]; exact get?_alloc_self _ _
    · intro e; cases e
    · rfl
    · refine ⟨rfl, fun x hx => ?_, ?_, ?_⟩
      · show ((h.alloc _).alloc _).get? x = h.get? x
        rw [get?_alloc_lt (by rw [size_alloc]; omega), get?_alloc_lt hx]
      · show h.size ≤ ((h.alloc _).alloc _).size
        rw [size_alloc, size_alloc]; omega
      · show ((h.alloc _).alloc _).size ≤ h.size + 2
        rw [size_alloc, size_alloc]; omega
  · simp only [hs]
    refine ⟨va, hf, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl | (intros; trivial) | omega

/-- The format of the status line's errors. -/
abbrev badFmt : String := "Invalid status line: \"%s\""

theorem setWidth_signExtend8 : ∀ x : BitVec 8, BitVec.setWidth 8 (BitVec.signExtend 32 x) = x := by decide

/-- The bytes of a `LATIN1` literal are byte values. -/
theorem byteVals_strBytes {u : List Nat} (hc : strCoder u = 0#32) : ByteVals (strBytes u) := by
  have hall : u.all (fun u => decide (u < 256)) = true := by
    unfold strCoder at hc; cases e : u.all (fun u => decide (u < 256)) <;> simp_all
  unfold ByteVals strBytes
  rw [hall]
  intro x hx
  simp only [cond_true, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  rw [setWidth_signExtend8]

theorem badFmt_facts : strCoder (utf16 badFmt) = 0#32 ∧ (strBytes (utf16 badFmt)).size = 25 ∧
    scanFrom (strBytes (utf16 badFmt)) 37#32 0 25 = some 22 ∧ latin1At (strBytes (utf16 badFmt)) 23 = 115 ∧
    scanFrom (strBytes (utf16 badFmt)) 37#32 24 1 = none ∧
    lineFrom (strBytes (utf16 badFmt)) 0 22 = utf16 "Invalid status line: \"" ∧
    lineFrom (strBytes (utf16 badFmt)) 24 1 = utf16 "\"" := by
  decide +kernel

theorem badFmt_bytes : ByteVals (strBytes (utf16 badFmt)) := byteVals_strBytes badFmt_facts.1

end Specs.HttpProto
