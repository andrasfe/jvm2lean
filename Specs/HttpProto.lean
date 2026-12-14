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
  Specs.HttpHeadersOf Specs.HttpNull Specs.HttpFormat Specs.JDKStartsWith Specs.JDKInteger Specs.JDKSubstring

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


theorem _root_.Specs.HttpStatusLine.Kept.intern {h H : Heap} {p b : Nat} (k : Kept h H p b) (s : String) : Kept h (H.intern s).2 p b := by
  obtain ⟨st, dn, mi, gr, bl⟩ := intern_facts H s
  exact ⟨st.trans k.statics, dn.trans k.done, fun a ha hpa hba => (bl a (by have := k.grows; omega)).trans (k.objs a ha hpa hba),
    Nat.le_trans k.grows gr, mi.trans k.mirrors⟩

theorem _root_.Specs.HttpStatusLine.Kept.parseReady {h H : Heap} {p b e0 ia : Nat} {pfs bfs : Array Value} (k : Kept h H p b) (hR : ParseReady h e0 ia)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs)) : ParseReady H e0 ia := by
  have hs : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, k.statics]
  have hst : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hs, k.done]
  have kk : ∀ {x : Nat} {o : HeapObj}, h.get? x = some o → (∀ fs, o ≠ .obj 12176 fs) → (∀ fs, o ≠ .obj 2935 fs) →
      H.get? x = some o := by
    intro x o hx h1 h2
    rw [k.objs x (get?_lt hx) (fun e => by rw [e, hp] at hx; exact h1 pfs (Option.some.inj hx).symm)
      (fun e => by rw [e, hb] at hx; exact h2 bfs (Option.some.inj hx).symm)]; exact hx
  obtain ⟨⟨s1, s2, s3, s4⟩, m, f, l, fx, sp, cv, lr, lt, lw⟩ := hR
  obtain ⟨ws, hws, hw3, he0⟩ := lr
  obtain ⟨a1, a2, vs, fs, hv, hv2, hia⟩ := lt
  obtain ⟨vs', ia', fs', ba, B, hv', hv2', hia', hv4, hba, hB1, hB2, hB3⟩ := lw
  exact ⟨⟨by simp only [hs]; exact s1, by rw [hst]; exact s2, by simp only [hs]; exact s3, by simp only [hs]; exact s4⟩,
    by rw [hst]; exact m, by rw [hst]; exact f, by rw [hst]; exact l, by rw [hst]; exact fx, by rw [hst]; exact sp,
    by rw [hst]; exact cv, ⟨ws, by rw [hs]; exact hws, hw3, kk he0 (by simp) (by simp)⟩,
    ⟨by rw [hst]; exact a1, by rw [hst]; exact a2, vs, fs, by rw [hs]; exact hv, hv2, kk hia (by simp) (by simp)⟩,
    ⟨vs', ia', fs', ba, B, by rw [hs]; exact hv', hv2', kk hia' (by simp) (by simp), hv4, kk hba (by simp) (by simp),
      hB1, hB2, hB3⟩⟩

/-- **`readStatusLineFeed(input)`** after a status line whose first seven characters are not
    `HTTP/1.`: it throws a new `ProtocolException` whose message is `Invalid status line: "`, the
    line, `"`. -/
theorem readStatusLineFeed_badPrefix (env : Env) {h : Heap} {p b hb sbA va e0 ia loc f : Nat} {cs : List Nat}
    {pos lim off : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64} {x y : Ref}
    (hr : SBGrowReady h) (hl : LitOK h) (hlF0 : LatinLitOK h badFmt)
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hp : h.get? p = some (.obj 12176 pfs)) (hpsz : 7 ≤ pfs.size) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hp5 : pfs[5]? = some (.long S)) (hp6 : pfs[6]? = some (.ref x))
    (hst : h.staticsOf? 12181 = some vs) (hy : vs[3]? = some (.ref y)) (hxy : x ≠ y)
    (hsb : SB h sbA va cs) (hlen : 7 ≤ cs.length) (hbad : cs.take 7 ≠ lit)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hlf : ubyte data (pos + off) = 10)
    (hL : 8 * (16 + 25 + cs.length) + 16 ≤ softMax) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid status line: \"" ++ cs ++ utf16 "\"" ∧
      (∀ x, x < h.size → x ≠ p → x ≠ b → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  have hrS := hr.toSBReady
  have hA := hr.support
  -- the objects
  have hbo := hB.obj
  have npb : p ≠ b := fun e => by rw [e, hbo] at hp; cases hp
  have hps := get?_lt hp
  have nphb : p ≠ hb := fun e => by have := hB.fdata; rw [← e, hp] at this; cases this
  obtain ⟨sfs, sobj, _⟩ := hsb.obj
  obtain ⟨sdata, sarr, _⟩ := hsb.arr
  have nsb : sbA ≠ b := fun e => by rw [e, hbo] at sobj; cases sobj
  have nvb : va ≠ b := fun e => by rw [e, hbo] at sarr; cases sarr
  have hshort := hsb.short
  have hne : cs ≠ [] := by intro e; rw [e] at hlen; simp at hlen
  -- (b6) the LF
  let H1 := advanced h b fs pos
  have k1 : Kept h H1 p b := (Kept.refl h p b).put b _ (Or.inr (Or.inl rfl))
  have h1p : H1.get? p = some (.obj 12176 pfs) := by simp only [H1, advanced]; rw [get?_put_ne npb]; exact hp
  have hsb1 : SB H1 sbA va cs := hsb.frame (by simp only [H1, advanced]; rw [get?_put_ne nsb])
    (by simp only [H1, advanced]; rw [get?_put_ne nvb])
  have hs1 : H1.size = h.size := size_put _ _ _
  -- (b30) the line as a string
  obtain ⟨H2, d1, hts, hsf2, hu, fr2, hsz2, hbytes⟩ := sb_toString (sbProg_http env) (k1.sbReady hrS) hsb1 hne
  have k2 : Kept h H2 p b := k1.frame fr2
  have h2p : H2.get? p = some (.obj 12176 pfs) := by rw [fr2.below p (by omega)]; exact h1p
  let S1 := H1.size
  let pfs1 := pfs.setIfInBounds 1 (.ref (.addr S1))
  let H3 := H2.put p (.obj 12176 pfs1)
  have k3 : Kept h H3 p b := k2.put p _ (Or.inl rfl)
  have h3p : H3.get? p = some (.obj 12176 pfs1) := get?_put_self (get?_lt h2p)
  have hsf3 : StrFields H3 S1 (S1 + 1) 0#32 d1 := by
    obtain ⟨f0, o0, rest⟩ := hsf2.obj
    exact ⟨⟨f0, by simp only [H3]; rw [get?_put_ne (by omega)]; exact o0, rest⟩,
      by simp only [H3]; rw [get?_put_ne (by omega)]; exact hsf2.arr, hsf2.coder01, hsf2.small, hsf2.even⟩
  have hd1 : d1.size = cs.length := by
    have := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu] at this; simpa using this.symm
  have hlen3 := length_runs (strProg_http env) (k3.sbReady hrS).str hsf3
  rw [hu] at hlen3
  let pfs2 := pfs1.setIfInBounds 5 (.long ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)))
  let H4 := H3.put p (.obj 12176 pfs2)
  have k4 : Kept h H4 p b := k3.put p _ (Or.inl rfl)
  have hr4 : SBReady H4 := k4.sbReady hrS
  have h4p : H4.get? p = some (.obj 12176 pfs2) := get?_put_self (get?_lt h3p)
  let H5 := sbMade H4
  obtain ⟨fr5, hsz5⟩ := sbMade_frame H4
  have k5 : Kept h H5 p b := k4.frame fr5
  have h5p : H5.get? p = some (.obj 12176 pfs2) := by rw [fr5.below p (by have := k4.grows; omega)]; exact h4p
  let pfs3 := pfs2.setIfInBounds 0 (.ref (.addr H4.size))
  let H6 := H5.put p (.obj 12176 pfs3)
  have k6 : Kept h H6 p b := k5.put p _ (Or.inl rfl)
  have h6p : H6.get? p = some (.obj 12176 pfs3) := get?_put_self (get?_lt h5p)
  have str6 : H6.strings = h.strings := by
    show (H5.put p _).strings = h.strings
    rw [show (H5.put p (.obj 12176 pfs3)).strings = H5.strings from rfl, fr5.strings, show H4.strings = H2.strings from rfl,
      fr2.strings]; rfl
  have hl6 : LitOK H6 := k6.litOK str6 hl hp hbo
  obtain ⟨vL, hsfL, st7, dn7, below7, gr7, _⟩ := intern_lit hl6
  let H7 := (H6.intern "HTTP/1.").2
  have k7 : Kept h H7 p b := ⟨st7.trans k6.statics, dn7.trans k6.done,
    fun a ha hpa hba => (below7 a (by have := k6.grows; omega)).trans (k6.objs a ha hpa hba), Nat.le_trans k6.grows gr7,
    (intern_mirrors H6 "HTTP/1.").trans k6.mirrors⟩
  have hr7 : SBReady H7 := k7.sbReady hrS
  have h7p : H7.get? p = some (.obj 12176 pfs3) := by rw [below7 p (by have := k6.grows; omega)]; exact h6p
  have hS1 : S1 + 1 < H4.size := by
    have := hsz2; have g3 : H3.size = H2.size := size_put _ _ _; have g4 : H4.size = H3.size := size_put _ _ _
    simp only [S1]; omega
  have g6 : S1 + 1 < H6.size := by
    simp only [H6, H5, size_put]; rw [hsz5]; omega
  have hsf7 : StrFields H7 S1 (S1 + 1) 0#32 d1 := by
    obtain ⟨f0, o0, rest⟩ := hsf3.obj
    have e1 : H7.get? S1 = H3.get? S1 := by
      rw [below7 S1 (by omega)]
      simp only [H6]; rw [get?_put_ne (by omega), fr5.below S1 (by omega)]
      simp only [H4]; rw [get?_put_ne (by omega)]
    have e2 : H7.get? (S1 + 1) = H3.get? (S1 + 1) := by
      rw [below7 (S1 + 1) g6]
      simp only [H6]; rw [get?_put_ne (by omega), fr5.below (S1 + 1) (by omega)]
      simp only [H4]; rw [get?_put_ne (by omega)]
    exact ⟨⟨f0, by rw [e1]; exact o0, rest⟩, by rw [e2]; exact hsf3.arr, hsf3.coder01, hsf3.small, hsf3.even⟩
  obtain ⟨_, _, hbsz, _⟩ := lit_facts
  have hsw := startsWith_runs (swProg_http env) hr7.str (by
      have : H7.started 5452 = h.started 5452 := by simp [Heap.started, Heap.staticsOf?, k7.statics, k7.done]
      rw [this]; exact hA)
    hsf7 hsfL (by omega) (by omega)
  rw [hbsz, sameFrom_lit_false (by omega) hbad hsb.chars hbytes] at hsw
  -- (b56) the error
  obtain ⟨cF, hszF, hscan, hlat, hrest, hP, hQ⟩ := badFmt_facts
  have hlF : LatinLitOK H7 badFmt := by
    unfold LatinLitOK
    have e : H7.strings.lookup (utf16 badFmt) = h.strings.lookup (utf16 badFmt) := by
      simp only [H7]; rw [intern_lookup' (by decide), str6]
    rw [e]
    rcases hlF0 with hn | ⟨a, va', hs, hf⟩
    · exact Or.inl hn
    · obtain ⟨fs0, hobj0, _⟩ := hf.obj
      have nap : a ≠ p := fun e => by rw [e, hp] at hobj0; cases hobj0
      have nab : a ≠ b := fun e => by rw [e, hbo] at hobj0; cases hobj0
      have nvp : va' ≠ p := fun e => by have := hf.arr; rw [e, hp] at this; cases this
      have nvb : va' ≠ b := fun e => by have := hf.arr; rw [e, hbo] at this; cases this
      exact Or.inr ⟨a, va', hs, k7.strFields hf nap nab nvp nvb⟩
  obtain ⟨vF, hsfF, -, -, belowF, grF, -⟩ := intern_latin cF (by rw [hszF]; decide) hlF
  let F7 := H7.intern badFmt
  let H8a := F7.2.alloc (.rarr (.cls 0) (Array.replicate (BitVec.toNat 1#32) Ref.null))
  let H8 := H8a.put F7.2.size (.rarr (.cls 0) ((Array.replicate (BitVec.toNat 1#32) Ref.null).setIfInBounds (BitVec.toNat 0#32) (.addr S1)))
  have e1 : (Array.replicate (BitVec.toNat 1#32) Ref.null).setIfInBounds (BitVec.toNat 0#32) (Ref.addr S1) = #[.addr S1] := rfl
  have kF : Kept h F7.2 p b := k7.intern badFmt
  have k8a : Kept h H8a p b := kF.alloc _
  have k8 : Kept h H8 p b := k8a.put _ _ (Or.inr (Or.inr (by have := kF.grows; omega)))
  have g7 : S1 + 1 < H7.size := Nat.lt_of_lt_of_le g6 gr7
  have gF : H7.size ≤ F7.2.size := grF
  have hS1F : S1 + 1 < F7.2.size := Nat.lt_of_lt_of_le g7 gF
  have hsFa : F7.2.size < H8a.size := by simp only [H8a, size_alloc]; omega
  have keepF : ∀ z, z < F7.2.size → H8a.get? z = F7.2.get? z := fun z hz => get?_alloc_lt hz
  have keep8 : ∀ z, z < F7.2.size → H8.get? z = F7.2.get? z := fun z hz => by
    simp only [H8]; rw [get?_put_ne (by omega)]; exact keepF z hz
  have hsfS8a : StrFields H8a S1 (S1 + 1) 0#32 d1 := Specs.HttpFormat.StrFields.keep hsf7
    (by rw [keepF S1 (by omega), belowF S1 (by omega)]) (by rw [keepF (S1 + 1) hS1F, belowF (S1 + 1) g7])
  have hsfS8 : StrFields H8 S1 (S1 + 1) 0#32 d1 := Specs.HttpFormat.StrFields.keep hsf7
    (by rw [keep8 S1 (by omega), belowF S1 (by omega)]) (by rw [keep8 (S1 + 1) hS1F, belowF (S1 + 1) g7])
  have hsfF8 : StrFields H8 F7.1 vF 0#32 (strBytes (utf16 badFmt)) := Specs.HttpFormat.StrFields.keep hsfF
    (keep8 _ (get?_lt hsfF.obj.choose_spec.1)) (keep8 _ (get?_lt hsfF.arr))
  have har8 : H8.get? F7.2.size = some (.rarr (.cls 0) #[.addr S1]) := by
    simp only [H8]; rw [e1]; exact get?_put_self hsFa
  have hd1' : d1.size = cs.length := hd1
  have hfmt := protocolException_oneSpec env (p := p) (n := 22) (hPR.of_statics k8.statics k8.done) (k8.parseReady hR hp hbo)
    (hr.of_statics k8.statics k8.done) (hLR.of_statics k8.statics k8.done)
    (by simp only [Heap.staticsOf?, k8.statics]; exact hff)
    (by simp only [Heap.started, Heap.staticsOf?, k8.statics, k8.done] at hits ⊢; exact hits)
    (by simp only [Heap.started, Heap.staticsOf?, k8.statics, k8.done] at hfl ⊢; exact hfl)
    (by simp only [Heap.staticsOf?, k8.statics]; exact hpre)
    hsfF8 badFmt_bytes (by rw [hszF]; exact hscan) (by decide) hlat (by rw [hszF]; decide) (by rw [hszF]; exact hrest)
    hsfS8 (byteVals_of hd1' hbytes) har8 rfl (by simp) (by rw [hszF, hd1']; exact hL)
  obtain ⟨Y, r, d', fs', hpe, hYa, hY1, hsfY, hfu, hszY, hkY, hstY, hdnY⟩ := hfmt
  have f1_1 : pfs1[1]? = some (.ref (.addr S1)) := setIf_self (by omega)
  have f1_5 : pfs1[5]? = some (.long S) := by rw [setIf_other (by decide)]; exact hp5
  have f3_1 : pfs3[1]? = some (.ref (.addr S1)) := by
    simp only [pfs3, pfs2]; rw [setIf_other (by decide), setIf_other (by decide)]; exact f1_1
  have h8ap : H8a.get? p = some (.obj 12176 pfs3) := by rw [keepF p (by have := kF.grows; omega), belowF p (by have := k7.grows; omega)]; exact h7p
  refine ⟨Y, H8.size, r, d', fs', ?_, hYa, hY1, hsfY, ?_, ?_, by rw [hstY, k8.statics], by rw [hdnY, k8.done]⟩
  · -- the run
    refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».correct _ _ _ h _).2 ?_)
    obtain ⟨sfs8, so8, -, -⟩ := hsfS8a.obj
    have hsub : (GenHttp.Prog env).subTy (.cls 1) (.cls 0) = true := by kernel_rfl
    dsimp only [H8, H8a, F7, H7, H6, H5, H4, H3, H1, pfs3, pfs2, pfs1, S1] at h1p h2p h3p h4p h5p h6p h7p f1_1 f1_5 f3_1 hsw hlen3 hts hpe hYa h8ap so8 ⊢
    have hst_h : h.started 12181 = true := by simp [Heap.started, hst]
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b0, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hst_h) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst, hy, RetTy.proj, show decide (x = y) = false from decide_eq_false hxy,
      Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b6]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    rw [hlf]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b9, show decide (BitVec.ofNat 32 10 = 10#32) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b30, Heap.withField, Heap.withObj, h1p, hp0, RetTy.proj]
    refine ARun.callRet hts rfl ?_
    simp only [Heap.withObj, Heap.withField, h2p, h3p, f1_5, f1_1, RetTy.proj]
    refine ARun.callRet hlen3 rfl ?_
    simp only [Heap.withObj, h3p]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hr4.sb) ?_
    refine ARun.callRet (rv := none) (sb_new (sbProg_http env) hr4) rfl ?_
    simp only [Heap.withObj, Heap.withField, h5p, h6p, f3_1, RetTy.proj]
    refine ARun.callRet hsw rfl ?_
    simp only [decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b56, show BitVec.slt (1#32 : I32) 0#32 = false by decide, Bool.cond_false,
      Heap.withField, Heap.withObj, h8ap, f3_1, RetTy.proj, Heap.withRArr, get?_alloc_self,
      show inBounds 0#32 (Array.replicate (BitVec.toNat 1#32) Ref.null).size = true by decide, Bool.cond_true,
      Heap.withAssignable, Heap.tyOf?, so8, hsub]
    refine ARun.callRet hpe rfl ?_
    simp only [Heap.withObj, hYa]
    exact ARun.halt
  · have hQ' : lineFrom (strBytes (utf16 badFmt)) (22 + 2) ((strBytes (utf16 badFmt)).size - (22 + 2)) = utf16 "\"" := by
      rw [hszF]; exact hQ
    rw [hfu, hP, hQ', lineFrom_bytes hd1' hsb.chars hbytes]
  · intro z hz hzp hzb
    rw [hkY z (by have := k8.grows; simp only [H8, size_put] at this ⊢; omega), k8.objs z hz hzp hzb]

/-- **The status line's error** (blocks 56, 72 and 108 of `readStatusLineFeed`, the same code):
    `throw protocolException("Invalid status line: \"%s\"", statusLine)` with the parser's
    `statusLine` a `LATIN1` string of bytes `d1` — a new `ProtocolException` whose message is
    `Invalid status line: "`, the line, `"`. -/
theorem latinLitOK_of_kept {h H : Heap} {p b : Nat} {pfs bfs : Array Value} (k : Kept h H p b)
    (hstr : H.strings.lookup (utf16 badFmt) = h.strings.lookup (utf16 badFmt)) (hl : LatinLitOK h badFmt)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs)) : LatinLitOK H badFmt := by
  unfold LatinLitOK
  rw [hstr]
  rcases hl with hn | ⟨a, va', hs, hf⟩
  · exact Or.inl hn
  · obtain ⟨fs0, hobj0, _⟩ := hf.obj
    have nap : a ≠ p := fun e => by rw [e, hp] at hobj0; cases hobj0
    have nab : a ≠ b := fun e => by rw [e, hb] at hobj0; cases hobj0
    have nvp : va' ≠ p := fun e => by have := hf.arr; rw [e, hp] at this; cases this
    have nvb : va' ≠ b := fun e => by have := hf.arr; rw [e, hb] at this; cases this
    exact Or.inr ⟨a, va', hs, k.strFields hf nap nab nvp nvb⟩

theorem statusThrow_runs (env : Env) {H : Heap} {p S1 e0 ia loc f : Nat} {pf : Array Value} {d1 : Array I32}
    (hr : SBGrowReady H) (hlF : LatinLitOK H badFmt) (hPR : ProtoReady H) (hR : ParseReady H e0 ia)
    (hLR : LocaleReady H loc) (hff : ∃ cs, H.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : H.started 3419 = true) (hfl : H.started 3532 = true)
    (hpre : ∃ ps, H.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hp : H.get? p = some (.obj 12176 pf)) (hp1 : pf[1]? = some (.ref (.addr S1)))
    (hsf : StrFields H S1 (S1 + 1) 0#32 d1) (hbv : ByteVals d1) (hL : 8 * (16 + 25 + d1.size) + 16 ≤ softMax) :
    ∃ Y e r d' fs',
      (∀ input c, AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step (GenHttp.Prog env)) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».St.b56 (.addr p) input c) H (.threw e Y)) ∧
      (∀ input c, AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step (GenHttp.Prog env)) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».St.b72 (.addr p) input c) H (.threw e Y)) ∧
      (∀ input c, AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step (GenHttp.Prog env)) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».St.b108 (.addr p) input c) H (.threw e Y)) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid status line: \"" ++ lineFrom d1 0 d1.size ++ utf16 "\"" ∧
      (∀ x, x < H.size → Y.get? x = H.get? x) ∧ Y.statics = H.statics ∧ Y.done = H.done := by
  obtain ⟨cF, hszF, hscan, hlat, hrest, hP, hQ⟩ := badFmt_facts
  obtain ⟨vF, hsfF, stF, dnF, belowF, grF, -⟩ := intern_latin cF (by rw [hszF]; decide) hlF
  obtain ⟨F, eF⟩ : ∃ y, y = (H.intern badFmt).2 := ⟨_, rfl⟩
  obtain ⟨fr, efr⟩ : ∃ y, y = (H.intern badFmt).1 := ⟨_, rfl⟩
  rw [← eF, ← efr] at hsfF; rw [← eF] at stF dnF belowF grF
  obtain ⟨H8a, eH8a⟩ : ∃ y, y = F.alloc (.rarr (.cls 0) (Array.replicate (BitVec.toNat 1#32) Ref.null)) := ⟨_, rfl⟩
  obtain ⟨H8, eH8⟩ : ∃ y, y = H8a.put F.size (.rarr (.cls 0) #[.addr S1]) := ⟨_, rfl⟩
  have hsFa : F.size < H8a.size := by rw [eH8a, size_alloc]; omega
  have keepF : ∀ z, z < F.size → H8a.get? z = F.get? z := fun z hz => by rw [eH8a]; exact get?_alloc_lt hz
  have keep8 : ∀ z, z < F.size → H8.get? z = F.get? z := fun z hz => by rw [eH8, get?_put_ne (by omega)]; exact keepF z hz
  have kH : ∀ z, z < H.size → H8.get? z = H.get? z := fun z hz => by rw [keep8 z (by omega), belowF z hz]
  have st8 : H8.statics = H.statics := by rw [eH8, eH8a]; exact stF
  have dn8 : H8.done = H.done := by rw [eH8, eH8a]; exact dnF
  have hs8 : ∀ c, H8.staticsOf? c = H.staticsOf? c := fun c => by simp [Heap.staticsOf?, st8]
  have hst8 : ∀ c, H8.started c = H.started c := fun c => by simp [Heap.started, hs8, dn8]
  have hS1 := get?_lt hsf.obj.choose_spec.1
  have hS1' := get?_lt hsf.arr
  have hsfS8a : StrFields H8a S1 (S1 + 1) 0#32 d1 := Specs.HttpFormat.StrFields.keep hsf
    (by rw [keepF S1 (by omega), belowF S1 hS1]) (by rw [keepF (S1 + 1) (by omega), belowF (S1 + 1) hS1'])
  have hsfS8 : StrFields H8 S1 (S1 + 1) 0#32 d1 := Specs.HttpFormat.StrFields.keep hsf (kH S1 hS1) (kH (S1 + 1) hS1')
  have hsfF8 : StrFields H8 fr vF 0#32 (strBytes (utf16 badFmt)) := Specs.HttpFormat.StrFields.keep hsfF
    (keep8 _ (get?_lt hsfF.obj.choose_spec.1)) (keep8 _ (get?_lt hsfF.arr))
  have har8 : H8.get? F.size = some (.rarr (.cls 0) #[.addr S1]) := by rw [eH8]; exact get?_put_self hsFa
  obtain ⟨Y, r, d', fs', hpe, hYa, hY1, hsfY, hfu, hszY, hkY, hstY, hdnY⟩ :=
    protocolException_oneSpec env (p := p) (n := 22) (hPR.of_statics st8 dn8) (hR.keep st8 dn8 kH)
    (hr.of_statics st8 dn8) (hLR.of_statics st8 dn8) (by simp only [hs8]; exact hff) (by rw [hst8]; exact hits)
    (by rw [hst8]; exact hfl) (by simp only [hs8]; exact hpre)
    hsfF8 badFmt_bytes (by rw [hszF]; exact hscan) (by decide) hlat (by rw [hszF]; decide) (by rw [hszF]; exact hrest)
    hsfS8 hbv har8 rfl (by simp) (by rw [hszF]; exact hL)
  obtain ⟨sfs8, so8, -, -⟩ := hsfS8a.obj
  have h8ap : H8a.get? p = some (.obj 12176 pf) := by rw [keepF p (by have := get?_lt hp; omega), belowF p (get?_lt hp)]; exact hp
  have hsub : (GenHttp.Prog env).subTy (.cls 1) (.cls 0) = true := by kernel_rfl
  have e1 : (Array.replicate (BitVec.toNat 1#32) Ref.null).setIfInBounds (BitVec.toNat 0#32) (Ref.addr S1) = #[.addr S1] := rfl
  have run56 : ∀ input c, AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step (GenHttp.Prog env)) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».St.b56 (.addr p) input c) H (.threw H8.size Y) := by
    intro input c
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b56, show BitVec.slt (1#32 : I32) 0#32 = false by decide, Bool.cond_false]
    rw [← eF, ← efr, ← eH8a]
    simp only [Heap.withField, Heap.withObj, h8ap, hp1, RetTy.proj, Heap.withRArr]
    rw [show H8a.get? F.size = some (.rarr (.cls 0) (Array.replicate (BitVec.toNat 1#32) Ref.null)) by
      rw [eH8a]; exact get?_alloc_self _ _]
    simp only [show inBounds 0#32 (Array.replicate (BitVec.toNat 1#32) Ref.null).size = true by decide, Bool.cond_true,
      Heap.withAssignable, Heap.tyOf?, so8, hsub, e1]
    rw [← eH8]
    refine ARun.callRet hpe rfl ?_
    simp only [Heap.withObj, hYa]
    exact ARun.halt
  have hQ' : lineFrom (strBytes (utf16 badFmt)) (22 + 2) ((strBytes (utf16 badFmt)).size - (22 + 2)) = utf16 "\"" := by
    rw [hszF]; exact hQ
  refine ⟨Y, H8.size, r, d', fs', run56, run56, run56, hYa, hY1, hsfY, by rw [hfu, hP, hQ'], fun x hx => ?_,
    by rw [hstY, st8], by rw [hdnY, dn8]⟩
  have g8 : H.size < H8.size := by rw [eH8, size_put, eH8a, size_alloc]; have := grF; omega
  rw [hkY x (by omega), kH x hx]

/-- **`readStatusLineFeed(input)`** after a status line that starts with `HTTP/1.` but has fewer
    than 12 characters: it throws a new `ProtocolException` whose message is
    `Invalid status line: "`, the line, `"`. -/
theorem readStatusLineFeed_short (env : Env) {h : Heap} {p b hb sbA va e0 ia loc f : Nat} {cs : List Nat}
    {pos lim off : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64} {x y : Ref}
    (hr : SBGrowReady h) (hl : LitOK h) (hlF0 : LatinLitOK h badFmt)
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hp : h.get? p = some (.obj 12176 pfs)) (hpsz : 7 ≤ pfs.size) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hp5 : pfs[5]? = some (.long S)) (hp6 : pfs[6]? = some (.ref x))
    (hst : h.staticsOf? 12181 = some vs) (hy : vs[3]? = some (.ref y)) (hxy : x ≠ y)
    (hsb : SB h sbA va cs) (hlen : 7 ≤ cs.length) (hshort : cs.length < 12) (hpre : cs.take 7 = lit)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hlf : ubyte data (pos + off) = 10) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid status line: \"" ++ cs ++ utf16 "\"" ∧
      (∀ x, x < h.size → x ≠ p → x ≠ b → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  have hrS := hr.toSBReady
  have hA := hr.support
  -- the objects
  have hbo := hB.obj
  have npb : p ≠ b := fun e => by rw [e, hbo] at hp; cases hp
  have hps := get?_lt hp
  have nphb : p ≠ hb := fun e => by have := hB.fdata; rw [← e, hp] at this; cases this
  obtain ⟨sfs, sobj, _⟩ := hsb.obj
  obtain ⟨sdata, sarr, _⟩ := hsb.arr
  have nsb : sbA ≠ b := fun e => by rw [e, hbo] at sobj; cases sobj
  have nvb : va ≠ b := fun e => by rw [e, hbo] at sarr; cases sarr
  have hshort := hsb.short
  have hne : cs ≠ [] := by intro e; rw [e] at hlen; simp at hlen
  -- (b6) the LF
  let H1 := advanced h b fs pos
  have k1 : Kept h H1 p b := (Kept.refl h p b).put b _ (Or.inr (Or.inl rfl))
  have h1p : H1.get? p = some (.obj 12176 pfs) := by simp only [H1, advanced]; rw [get?_put_ne npb]; exact hp
  have hsb1 : SB H1 sbA va cs := hsb.frame (by simp only [H1, advanced]; rw [get?_put_ne nsb])
    (by simp only [H1, advanced]; rw [get?_put_ne nvb])
  have hs1 : H1.size = h.size := size_put _ _ _
  -- (b30) the line as a string
  obtain ⟨H2, d1, hts, hsf2, hu, fr2, hsz2, hbytes⟩ := sb_toString (sbProg_http env) (k1.sbReady hrS) hsb1 hne
  have k2 : Kept h H2 p b := k1.frame fr2
  have h2p : H2.get? p = some (.obj 12176 pfs) := by rw [fr2.below p (by omega)]; exact h1p
  let S1 := H1.size
  let pfs1 := pfs.setIfInBounds 1 (.ref (.addr S1))
  let H3 := H2.put p (.obj 12176 pfs1)
  have k3 : Kept h H3 p b := k2.put p _ (Or.inl rfl)
  have h3p : H3.get? p = some (.obj 12176 pfs1) := get?_put_self (get?_lt h2p)
  have hsf3 : StrFields H3 S1 (S1 + 1) 0#32 d1 := by
    obtain ⟨f0, o0, rest⟩ := hsf2.obj
    exact ⟨⟨f0, by simp only [H3]; rw [get?_put_ne (by omega)]; exact o0, rest⟩,
      by simp only [H3]; rw [get?_put_ne (by omega)]; exact hsf2.arr, hsf2.coder01, hsf2.small, hsf2.even⟩
  have hd1 : d1.size = cs.length := by
    have := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu] at this; simpa using this.symm
  have hlen3 := length_runs (strProg_http env) (k3.sbReady hrS).str hsf3
  rw [hu] at hlen3
  let pfs2 := pfs1.setIfInBounds 5 (.long ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)))
  let H4 := H3.put p (.obj 12176 pfs2)
  have k4 : Kept h H4 p b := k3.put p _ (Or.inl rfl)
  have hr4 : SBReady H4 := k4.sbReady hrS
  have h4p : H4.get? p = some (.obj 12176 pfs2) := get?_put_self (get?_lt h3p)
  let H5 := sbMade H4
  obtain ⟨fr5, hsz5⟩ := sbMade_frame H4
  have k5 : Kept h H5 p b := k4.frame fr5
  have h5p : H5.get? p = some (.obj 12176 pfs2) := by rw [fr5.below p (by have := k4.grows; omega)]; exact h4p
  let pfs3 := pfs2.setIfInBounds 0 (.ref (.addr H4.size))
  let H6 := H5.put p (.obj 12176 pfs3)
  have k6 : Kept h H6 p b := k5.put p _ (Or.inl rfl)
  have h6p : H6.get? p = some (.obj 12176 pfs3) := get?_put_self (get?_lt h5p)
  have str6 : H6.strings = h.strings := by
    show (H5.put p _).strings = h.strings
    rw [show (H5.put p (.obj 12176 pfs3)).strings = H5.strings from rfl, fr5.strings, show H4.strings = H2.strings from rfl,
      fr2.strings]; rfl
  have hl6 : LitOK H6 := k6.litOK str6 hl hp hbo
  obtain ⟨vL, hsfL, st7, dn7, below7, gr7, _⟩ := intern_lit hl6
  let H7 := (H6.intern "HTTP/1.").2
  have k7 : Kept h H7 p b := ⟨st7.trans k6.statics, dn7.trans k6.done,
    fun a ha hpa hba => (below7 a (by have := k6.grows; omega)).trans (k6.objs a ha hpa hba), Nat.le_trans k6.grows gr7,
    (intern_mirrors H6 "HTTP/1.").trans k6.mirrors⟩
  have hr7 : SBReady H7 := k7.sbReady hrS
  have h7p : H7.get? p = some (.obj 12176 pfs3) := by rw [below7 p (by have := k6.grows; omega)]; exact h6p
  have hS1 : S1 + 1 < H4.size := by
    have := hsz2; have g3 : H3.size = H2.size := size_put _ _ _; have g4 : H4.size = H3.size := size_put _ _ _
    simp only [S1]; omega
  have g6 : S1 + 1 < H6.size := by
    simp only [H6, H5, size_put]; rw [hsz5]; omega
  have hsf7 : StrFields H7 S1 (S1 + 1) 0#32 d1 := by
    obtain ⟨f0, o0, rest⟩ := hsf3.obj
    have e1 : H7.get? S1 = H3.get? S1 := by
      rw [below7 S1 (by omega)]
      simp only [H6]; rw [get?_put_ne (by omega), fr5.below S1 (by omega)]
      simp only [H4]; rw [get?_put_ne (by omega)]
    have e2 : H7.get? (S1 + 1) = H3.get? (S1 + 1) := by
      rw [below7 (S1 + 1) g6]
      simp only [H6]; rw [get?_put_ne (by omega), fr5.below (S1 + 1) (by omega)]
      simp only [H4]; rw [get?_put_ne (by omega)]
    exact ⟨⟨f0, by rw [e1]; exact o0, rest⟩, by rw [e2]; exact hsf3.arr, hsf3.coder01, hsf3.small, hsf3.even⟩
  obtain ⟨_, _, hbsz, _⟩ := lit_facts
  have hsw := startsWith_runs (swProg_http env) hr7.str (by
      have : H7.started 5452 = h.started 5452 := by simp [Heap.started, Heap.staticsOf?, k7.statics, k7.done]
      rw [this]; exact hA)
    hsf7 hsfL (by omega) (by omega)
  rw [hbsz, sameFrom_lit (by omega) hpre hbytes] at hsw
  have hlen7 := length_runs (strProg_http env) hr7.str hsf7
  rw [hu] at hlen7
  have f1_1 : pfs1[1]? = some (.ref (.addr S1)) := setIf_self (by omega)
  have f1_5 : pfs1[5]? = some (.long S) := by rw [setIf_other (by decide)]; exact hp5
  have f3_1 : pfs3[1]? = some (.ref (.addr S1)) := by
    simp only [pfs3, pfs2]; rw [setIf_other (by decide), setIf_other (by decide)]; exact f1_1
  have hlFk : LatinLitOK H7 badFmt := latinLitOK_of_kept k7 (by simp only [H7]; rw [intern_lookup' (by decide), str6]) hlF0 hp hbo
  obtain ⟨Y, e, r, d', fs', -, r72, -, hYe, hY1, hsfY, hfu, hkY, hstY, hdnY⟩ := statusThrow_runs env
    (hr.of_statics k7.statics k7.done) hlFk (hPR.of_statics k7.statics k7.done) (k7.parseReady hR hp hbo)
    (hLR.of_statics k7.statics k7.done) (by simp only [Heap.staticsOf?, k7.statics]; exact hff)
    (by simp only [Heap.started, Heap.staticsOf?, k7.statics, k7.done] at hits ⊢; exact hits)
    (by simp only [Heap.started, Heap.staticsOf?, k7.statics, k7.done] at hfl ⊢; exact hfl)
    (by simp only [Heap.staticsOf?, k7.statics]; exact hpre5) h7p f3_1 hsf7 (byteVals_of hd1 hbytes)
    (by rw [hd1]; unfold softMax; omega)
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, by rw [hfu, lineFrom_bytes hd1 hsb.chars hbytes],
    fun z hz hzp hzb => by rw [hkY z (by have := k7.grows; omega), k7.objs z hz hzp hzb],
    by rw [hstY, k7.statics], by rw [hdnY, k7.done]⟩
  · dsimp only [H7, H6, H5, H4, H3, H1, pfs3, pfs2, pfs1, S1] at h1p h2p h3p h4p h5p h6p h7p f1_1 f1_5 f3_1 hsw hlen3 hlen7 hts r72 ⊢
    refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».correct _ _ _ h _).2 ?_)
    have hst_h : h.started 12181 = true := by simp [Heap.started, hst]
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b0, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hst_h) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst, hy, RetTy.proj, show decide (x = y) = false from decide_eq_false hxy,
      Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b6]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    rw [hlf]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b9, show decide (BitVec.ofNat 32 10 = 10#32) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b30, Heap.withField, Heap.withObj, h1p, hp0, RetTy.proj]
    refine ARun.callRet hts rfl ?_
    simp only [Heap.withObj, Heap.withField, h2p, h3p, f1_5, f1_1, RetTy.proj]
    refine ARun.callRet hlen3 rfl ?_
    simp only [Heap.withObj, h3p]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hr4.sb) ?_
    refine ARun.callRet (rv := none) (sb_new (sbProg_http env) hr4) rfl ?_
    simp only [Heap.withObj, Heap.withField, h5p, h6p, f3_1, RetTy.proj]
    refine ARun.callRet hsw rfl ?_
    simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b67, Heap.withField, Heap.withObj, h7p, f3_1, RetTy.proj]
    refine ARun.callRet hlen7 rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' 12 cs.length (by omega) (by omega), show decide (12 ≤ cs.length) = false by simp; omega,
      Bool.cond_false]
    exact ARun.jump (r72 _ _)

/-- **`readStatusLineFeed(input)`** after a status line `HTTP/1.x DDD...` whose code `DDD` is below
    100: it throws a new `ProtocolException` whose message is `Invalid status line: "`, the line,
    `"`. -/
theorem readStatusLineFeed_lowCode (env : Env) {h : Heap} {p b hb sbA va e0 ia loc f : Nat} {cs : List Nat}
    {pos lim off : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64} {x y : Ref}
    (hr : SBGrowReady h) (hl : LitOK h) (hlF0 : LatinLitOK h badFmt)
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hp : h.get? p = some (.obj 12176 pfs)) (hpsz : 7 ≤ pfs.size) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hp5 : pfs[5]? = some (.long S)) (hp6 : pfs[6]? = some (.ref x))
    (hst : h.staticsOf? 12181 = some vs) (hy : vs[3]? = some (.ref y)) (hxy : x ≠ y)
    (hsb : SB h sbA va cs) (hrD : DigitReady h) (hlen : 12 ≤ cs.length) (hpre : cs.take 7 = lit)
    (hdig : ∀ c ∈ (cs.drop 9).take 3, 48 ≤ c ∧ c < 58) (hlow : decVal ((cs.drop 9).take 3) < 100)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hlf : ubyte data (pos + off) = 10) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid status line: \"" ++ cs ++ utf16 "\"" ∧
      (∀ x, x < h.size → x ≠ p → x ≠ b → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  have hrS := hr.toSBReady
  have hA := hr.support
  -- the objects
  have hbo := hB.obj
  have npb : p ≠ b := fun e => by rw [e, hbo] at hp; cases hp
  have hps := get?_lt hp
  have nphb : p ≠ hb := fun e => by have := hB.fdata; rw [← e, hp] at this; cases this
  obtain ⟨sfs, sobj, _⟩ := hsb.obj
  obtain ⟨sdata, sarr, _⟩ := hsb.arr
  have nsb : sbA ≠ b := fun e => by rw [e, hbo] at sobj; cases sobj
  have nvb : va ≠ b := fun e => by rw [e, hbo] at sarr; cases sarr
  have hshort := hsb.short
  have hne : cs ≠ [] := by intro e; rw [e] at hlen; simp at hlen
  -- (b6) the LF
  let H1 := advanced h b fs pos
  have k1 : Kept h H1 p b := (Kept.refl h p b).put b _ (Or.inr (Or.inl rfl))
  have h1p : H1.get? p = some (.obj 12176 pfs) := by simp only [H1, advanced]; rw [get?_put_ne npb]; exact hp
  have hsb1 : SB H1 sbA va cs := hsb.frame (by simp only [H1, advanced]; rw [get?_put_ne nsb])
    (by simp only [H1, advanced]; rw [get?_put_ne nvb])
  have hs1 : H1.size = h.size := size_put _ _ _
  -- (b30) the line as a string
  obtain ⟨H2, d1, hts, hsf2, hu, fr2, hsz2, hbytes⟩ := sb_toString (sbProg_http env) (k1.sbReady hrS) hsb1 hne
  have k2 : Kept h H2 p b := k1.frame fr2
  have h2p : H2.get? p = some (.obj 12176 pfs) := by rw [fr2.below p (by omega)]; exact h1p
  let S1 := H1.size
  let pfs1 := pfs.setIfInBounds 1 (.ref (.addr S1))
  let H3 := H2.put p (.obj 12176 pfs1)
  have k3 : Kept h H3 p b := k2.put p _ (Or.inl rfl)
  have h3p : H3.get? p = some (.obj 12176 pfs1) := get?_put_self (get?_lt h2p)
  have hsf3 : StrFields H3 S1 (S1 + 1) 0#32 d1 := by
    obtain ⟨f0, o0, rest⟩ := hsf2.obj
    exact ⟨⟨f0, by simp only [H3]; rw [get?_put_ne (by omega)]; exact o0, rest⟩,
      by simp only [H3]; rw [get?_put_ne (by omega)]; exact hsf2.arr, hsf2.coder01, hsf2.small, hsf2.even⟩
  have hd1 : d1.size = cs.length := by
    have := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu] at this; simpa using this.symm
  have hlen3 := length_runs (strProg_http env) (k3.sbReady hrS).str hsf3
  rw [hu] at hlen3
  let pfs2 := pfs1.setIfInBounds 5 (.long ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 cs.length)))
  let H4 := H3.put p (.obj 12176 pfs2)
  have k4 : Kept h H4 p b := k3.put p _ (Or.inl rfl)
  have hr4 : SBReady H4 := k4.sbReady hrS
  have h4p : H4.get? p = some (.obj 12176 pfs2) := get?_put_self (get?_lt h3p)
  let H5 := sbMade H4
  obtain ⟨fr5, hsz5⟩ := sbMade_frame H4
  have k5 : Kept h H5 p b := k4.frame fr5
  have h5p : H5.get? p = some (.obj 12176 pfs2) := by rw [fr5.below p (by have := k4.grows; omega)]; exact h4p
  let pfs3 := pfs2.setIfInBounds 0 (.ref (.addr H4.size))
  let H6 := H5.put p (.obj 12176 pfs3)
  have k6 : Kept h H6 p b := k5.put p _ (Or.inl rfl)
  have h6p : H6.get? p = some (.obj 12176 pfs3) := get?_put_self (get?_lt h5p)
  have str6 : H6.strings = h.strings := by
    show (H5.put p _).strings = h.strings
    rw [show (H5.put p (.obj 12176 pfs3)).strings = H5.strings from rfl, fr5.strings, show H4.strings = H2.strings from rfl,
      fr2.strings]; rfl
  have hl6 : LitOK H6 := k6.litOK str6 hl hp hbo
  obtain ⟨vL, hsfL, st7, dn7, below7, gr7, _⟩ := intern_lit hl6
  let H7 := (H6.intern "HTTP/1.").2
  have k7 : Kept h H7 p b := ⟨st7.trans k6.statics, dn7.trans k6.done,
    fun a ha hpa hba => (below7 a (by have := k6.grows; omega)).trans (k6.objs a ha hpa hba), Nat.le_trans k6.grows gr7,
    (intern_mirrors H6 "HTTP/1.").trans k6.mirrors⟩
  have hr7 : SBReady H7 := k7.sbReady hrS
  have h7p : H7.get? p = some (.obj 12176 pfs3) := by rw [below7 p (by have := k6.grows; omega)]; exact h6p
  have hS1 : S1 + 1 < H4.size := by
    have := hsz2; have g3 : H3.size = H2.size := size_put _ _ _; have g4 : H4.size = H3.size := size_put _ _ _
    simp only [S1]; omega
  have g6 : S1 + 1 < H6.size := by
    simp only [H6, H5, size_put]; rw [hsz5]; omega
  have hsf7 : StrFields H7 S1 (S1 + 1) 0#32 d1 := by
    obtain ⟨f0, o0, rest⟩ := hsf3.obj
    have e1 : H7.get? S1 = H3.get? S1 := by
      rw [below7 S1 (by omega)]
      simp only [H6]; rw [get?_put_ne (by omega), fr5.below S1 (by omega)]
      simp only [H4]; rw [get?_put_ne (by omega)]
    have e2 : H7.get? (S1 + 1) = H3.get? (S1 + 1) := by
      rw [below7 (S1 + 1) g6]
      simp only [H6]; rw [get?_put_ne (by omega), fr5.below (S1 + 1) (by omega)]
      simp only [H4]; rw [get?_put_ne (by omega)]
    exact ⟨⟨f0, by rw [e1]; exact o0, rest⟩, by rw [e2]; exact hsf3.arr, hsf3.coder01, hsf3.small, hsf3.even⟩
  obtain ⟨_, _, hbsz, _⟩ := lit_facts
  have hsw := startsWith_runs (swProg_http env) hr7.str (by
      have : H7.started 5452 = h.started 5452 := by simp [Heap.started, Heap.staticsOf?, k7.statics, k7.done]
      rw [this]; exact hA)
    hsf7 hsfL (by omega) (by omega)
  rw [hbsz, sameFrom_lit (by omega) hpre hbytes] at hsw
  have hlen7 := length_runs (strProg_http env) hr7.str hsf7
  rw [hu] at hlen7
  -- (b86, b89) the code
  obtain ⟨H8, hsub, hsf8, fr8, hsz8, -⟩ := substring_runs (subProg_http env) hr7 hsf7 9 12 (by omega) (by omega) (by omega)
  have k8 : Kept h H8 p b := k7.frame fr8
  have hunits : fieldUnits 0#32 (ranged d1 9 12) = (cs.drop 9).take 3 :=
    units_ranged hlen hd1 hsb.chars hbytes
  have hpi := parseInt_digits (intProg_http env) (k8.sbReady hrS).str (k8.digitReady hrD hp hbo) hsf8
    (by rw [hunits]; exact hdig) (by rw [hunits]; simp only [List.length_take, List.length_drop]; omega)
    (by rw [hunits]; simp only [List.length_take, List.length_drop]; omega)
  rw [hunits] at hpi
  have h8p : H8.get? p = some (.obj 12176 pfs3) := by rw [fr8.below p (by have := k7.grows; omega)]; exact h7p
  let code := BitVec.ofNat 32 (decVal ((cs.drop 9).take 3))
  let pfs4 := pfs3.setIfInBounds 2 (.int code)
  let H9 := H8.put p (.obj 12176 pfs4)
  have h9p : H9.get? p = some (.obj 12176 pfs4) := get?_put_self (get?_lt h8p)
  have f1_1 : pfs1[1]? = some (.ref (.addr S1)) := setIf_self (by omega)
  have f1_5 : pfs1[5]? = some (.long S) := by rw [setIf_other (by decide)]; exact hp5
  have f3_1 : pfs3[1]? = some (.ref (.addr S1)) := by
    simp only [pfs3, pfs2]; rw [setIf_other (by decide), setIf_other (by decide)]; exact f1_1
  have k9 : Kept h H9 p b := k8.put p _ (Or.inl rfl)
  have hlFk : LatinLitOK H9 badFmt := latinLitOK_of_kept k9 (by show (H8.put p _).strings.lookup _ = _; rw [show (H8.put p (.obj 12176 pfs4)).strings = H8.strings from rfl, fr8.strings]; simp only [H7]; rw [intern_lookup' (by decide), str6]) hlF0 hp hbo
  have f4_1 : pfs4[1]? = some (.ref (.addr S1)) := by simp only [pfs4]; rw [setIf_other (by decide)]; exact f3_1
  have f4_2 : pfs4[2]? = some (.int code) := setIf_self (by simp [pfs3, pfs2, pfs1]; omega)
  have g7' : S1 + 1 < H7.size := Nat.lt_of_lt_of_le g6 gr7
  have nS1p : S1 ≠ p := by
    obtain ⟨sf7, so7, -⟩ := hsf7.obj
    intro e; rw [e, h7p] at so7; cases so7
  have nS1p' : S1 + 1 ≠ p := by intro e; have := hsf7.arr; rw [e, h7p] at this; cases this
  have hsf9 : StrFields H9 S1 (S1 + 1) 0#32 d1 := Specs.HttpFormat.StrFields.keep hsf7
    (by simp only [H9]; rw [get?_put_ne nS1p, fr8.below S1 (by omega)])
    (by simp only [H9]; rw [get?_put_ne nS1p', fr8.below (S1 + 1) g7'])
  obtain ⟨Y, e, r, d', fs', -, -, r108, hYe, hY1, hsfY, hfu, hkY, hstY, hdnY⟩ := statusThrow_runs env
    (hr.of_statics k9.statics k9.done) hlFk (hPR.of_statics k9.statics k9.done) (k9.parseReady hR hp hbo)
    (hLR.of_statics k9.statics k9.done) (by simp only [Heap.staticsOf?, k9.statics]; exact hff)
    (by simp only [Heap.started, Heap.staticsOf?, k9.statics, k9.done] at hits ⊢; exact hits)
    (by simp only [Heap.started, Heap.staticsOf?, k9.statics, k9.done] at hfl ⊢; exact hfl)
    (by simp only [Heap.staticsOf?, k9.statics]; exact hpre5) h9p f4_1 hsf9 (byteVals_of hd1 hbytes)
    (by rw [hd1]; unfold softMax; omega)
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, by rw [hfu, lineFrom_bytes hd1 hsb.chars hbytes],
    fun z hz hzp hzb => by rw [hkY z (by have := k9.grows; omega), k9.objs z hz hzp hzb],
    by rw [hstY, k9.statics], by rw [hdnY, k9.done]⟩
  · dsimp only [H9, H7, H6, H5, H4, H3, H1, pfs4, pfs3, pfs2, pfs1, S1, code] at h1p h2p h3p h4p h5p h6p h7p h8p h9p f1_1 f1_5 f3_1 f4_2 hsw hlen3 hlen7 hsub hpi hts r108 ⊢
    refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».correct _ _ _ h _).2 ?_)
    have hst_h : h.started 12181 = true := by simp [Heap.started, hst]
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b0, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hst_h) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst, hy, RetTy.proj, show decide (x = y) = false from decide_eq_false hxy,
      Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b6]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    rw [hlf]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b9, show decide (BitVec.ofNat 32 10 = 10#32) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b30, Heap.withField, Heap.withObj, h1p, hp0, RetTy.proj]
    refine ARun.callRet hts rfl ?_
    simp only [Heap.withObj, Heap.withField, h2p, h3p, f1_5, f1_1, RetTy.proj]
    refine ARun.callRet hlen3 rfl ?_
    simp only [Heap.withObj, h3p]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hr4.sb) ?_
    refine ARun.callRet (rv := none) (sb_new (sbProg_http env) hr4) rfl ?_
    simp only [Heap.withObj, Heap.withField, h5p, h6p, f3_1, RetTy.proj]
    refine ARun.callRet hsw rfl ?_
    simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b67, Heap.withField, Heap.withObj, h7p, f3_1, RetTy.proj]
    refine ARun.callRet hlen7 rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' 12 cs.length (by omega) (by omega), show decide (12 ≤ cs.length) = true by simp; omega,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b83, Heap.withField, Heap.withObj, h7p, f3_1, RetTy.proj]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b86]
    refine ARun.callRet hsub rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b89]
    refine ARun.callRet hpi rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b90, Heap.withObj, h8p]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b91]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b104, Heap.withField, Heap.withObj, h9p, f4_2, RetTy.proj,
      Specs.JDKBuffer.sle_ofNat' 100 (decVal ((cs.drop 9).take 3)) (by omega) (by omega),
      show decide (100 ≤ decVal ((cs.drop 9).take 3)) = false by simp; omega, Bool.cond_false]
    exact ARun.jump (r108 _ _)

end Specs.HttpProto
