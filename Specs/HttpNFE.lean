/-
  Specs/HttpNFE.lean — `parse(input)` on a status line whose code is not a number (issue #16).

  NOT trusted.  `readStatusLineFeed` reads the code with `Integer.parseInt(statusLine.substring(9,
  12))`; on a code whose first character is no digit and no sign `parseInt` throws
  `NumberFormatException.forInputString(s, 10)` — a new `NumberFormatException` "For input
  string: ..." —, which the parser catches, to throw
  `protocolException("Invalid status line: \"%s\"", statusLine)`.
-/
import Specs.HttpBadTrail
import GenHttp.Facts.java_lang_NumberFormatException
import GenHttp.Facts.java_lang_IllegalArgumentException

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpNFE

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto Specs.HttpCaps Specs.HttpLong Specs.HttpBadStatus Specs.HttpNull Specs.JDKSubstring
  Specs.JDKStartsWith Specs.HttpBadName

/-! ### `new NumberFormatException(message)` -/

/-- The heap after the native `fillInStackTrace(int)` on the `NumberFormatException` at `a`. -/
abbrev nRecorded (h : Heap) (a : Nat) (fs : Array Value) : Heap :=
  (h.alloc (.opaque "the JVM's record of a stack trace")).put a (.obj 2273 (fs.setIfInBounds 0 (.ref (.addr h.size))))

theorem nfill_runs (env : Env) {h : Heap} {a : Nat} {fs : Array Value} (ha : h.get? a = some (.obj 2273 fs)) :
    Runs (GenHttp.Prog env) (.invoke (.special 10114) [.ref (.addr a), .int 0#32] h)
      (.returned (some (.ref (.addr a))) (nRecorded h a fs)) := by
  refine ⟨1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve, thenOk]
  rw [show (GenHttp.Prog env).methods 10114 = some GenHttp.java_lang_Throwable.«fillInStackTrace_I_Ljava_lang_Throwable».method
    from rfl]
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace_I_Ljava_lang_Throwable».method, Bool.cond_true]
  rw [show (GenHttp.Prog env).native = nativeCall env GenHttp.refl from rfl, nativeCall_fill]
  simp [ha, NativeResult.keepDone, show (GenHttp.Prog env).classes.fieldIdx? 2273 "backtrace" = some 0 by kernel_rfl]
  rfl

/-- The heap after `Throwable.fillInStackTrace()` on the `NumberFormatException` at `a` (fields
    `fs`, its `stackTrace` `UNASSIGNED_STACK` at `u`). -/
abbrev nFilled (h : Heap) (a u : Nat) (fs : Array Value) : Heap :=
  ((nRecorded (h.lock a) a fs).put a
    (.obj 2273 ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 3 (.ref (.addr u))))).unlock a

/-- **`fillInStackTrace()` of a `NumberFormatException`** (virtual: `Throwable`'s, synchronized): the
    native records the stack, `stackTrace` is `UNASSIGNED_STACK` again. -/
theorem nTfill_runs (env : Env) {h : Heap} {a u : Nat} {fs tw : Array Value}
    (ha : h.get? a = some (.obj 2273 fs)) (hf3 : fs[3]? = some (.ref (.addr u)))
    (hs : h.started 2339 = true) (hst : h.staticsOf? 2339 = some tw) (ht2 : tw[2]? = some (.ref (.addr u))) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 10113) [.ref (.addr a)] h)
      (.returned (some (.ref (.addr a))) (nFilled h a u fs)) := by
  refine runs_virtual_of_select ha (show (GenHttp.Prog env).select 2273 10113 = some 10113 by kernel_rfl)
    (GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».at_prog env) rfl
    ((GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b0, Ref.withAddr, Heap.withField, Heap.withObj, get?_lock, ha, hf3, RetTy.proj]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b6, show decide (Ref.addr u = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b10]
  refine ARun.callRet (nfill_runs env (h := h.lock a) (by rw [get?_lock]; exact ha)) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b13]
  have hsR : (nRecorded (h.lock a) a fs).staticsOf? 2339 = some tw := by
    simp only [nRecorded, Heap.staticsOf?, PipeIO.statics_put, statics_alloc, statics_lock]; exact hst
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsR])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsR, ht2, RetTy.proj]
  refine ARun.jump ?_
  have hR : (nRecorded (h.lock a) a fs).get? a = some (.obj 2273 (fs.setIfInBounds 0 (.ref (.addr h.size)))) := by
    simp only [nRecorded]; exact get?_put_self (by simp [size_alloc]; exact Nat.lt_succ_of_lt (get?_lt ha))
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b16, Heap.withObj, hR]
  refine ARun.jump ?_
  have hc : ((nRecorded (h.lock a) a fs).put a
      (.obj 2273 ((fs.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 3 (.ref (.addr u))))).lockCount a = h.lockCount a + 1 := by
    simp only [nRecorded, Heap.lockCount, locks_put, locks_alloc]; exact lockCount_lock h a
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b17, Ref.withAddr, hc, show decide (h.lockCount a + 1 = 0) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step, GenHttp.java_lang_Throwable.«fillInStackTrace__Ljava_lang_Throwable».step_b20]
  exact ARun.halt

section filled
variable (X : Heap) (a u : Nat) (fs : Array Value)

theorem nFilled_self (ha : a < X.size) : (nFilled X a u fs).get? a =
    some (.obj 2273 ((fs.setIfInBounds 0 (.ref (.addr X.size))).setIfInBounds 3 (.ref (.addr u)))) := by
  simp only [nFilled, nRecorded, get?_unlock]
  rw [get?_put_self (by simp [size_put, size_alloc]; omega)]

theorem nFilled_other (x : Nat) (hx : x < X.size) (hxa : x ≠ a) : (nFilled X a u fs).get? x = X.get? x := by
  simp only [nFilled, nRecorded, get?_unlock]
  rw [get?_put_ne hxa, get?_put_ne hxa, get?_alloc_lt (by simp; omega), get?_lock]

theorem nFilled_size : (nFilled X a u fs).size = X.size + 1 := by
  simp [nFilled, nRecorded, size_put, size_alloc]

theorem nFilled_statics : (nFilled X a u fs).statics = X.statics := by
  simp [nFilled, nRecorded]

theorem nFilled_done : (nFilled X a u fs).done = X.done := by
  simp [nFilled, nRecorded]

theorem nFilled_locks (b : Nat) : (nFilled X a u fs).lockCount b = X.lockCount b := by
  simp only [nFilled, nRecorded]
  by_cases hb : b = a
  · subst hb
    rw [lockCount_unlock, lockCount_put, lockCount_put, lockCount_alloc, lockCount_lock]; omega
  · rw [lockCount_unlock_ne _ _ _ hb, lockCount_put, lockCount_put, lockCount_alloc, lockCount_lock_ne _ _ _ hb]
end filled

/-- The fields of a new `NumberFormatException`. -/
abbrev nNew : Array Value := #[.ref .null, .ref .null, .ref .null, .ref .null, .int 0#32, .ref .null]

/-- **`Throwable(message)`** on a new `NumberFormatException`: as `throwableInit_runs`. -/
theorem nThrowableInit_runs (env : Env) {h : Heap} {a u : Nat} {tw : Array Value} {msg s3 : Ref}
    (ha : h.get? a = some (.obj 2273 nNew))
    (hs : h.started 2339 = true) (hst : h.staticsOf? 2339 = some tw) (ht1 : tw[1]? = some (.int 0#32))
    (ht2 : tw[2]? = some (.ref (.addr u))) (ht3 : tw[3]? = some (.ref s3)) :
    ∃ Y fs', Runs (GenHttp.Prog env) (.invoke (.special 10108) [.ref (.addr a), .ref msg] h) (.returned none Y) ∧
      Y.get? a = some (.obj 2273 fs') ∧ fs'[1]? = some (.ref msg) ∧
      (∀ x, x < h.size → x ≠ a → Y.get? x = h.get? x) ∧ Y.size = h.size + 1 ∧
      Y.statics = h.statics ∧ Y.done = h.done ∧ (∀ b, Y.lockCount b = h.lockCount b) ∧
      Y.mirrors = h.mirrors ∧ Y.strings = h.strings := by
  have has := get?_lt ha
  apply Exists.intro; apply Exists.intro
  refine ⟨?run, ?obj, ?msg, ?others, ?size, ?st, ?dn, ?locks, ?mir, ?str⟩
  case run =>
    refine runs_special (GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».step, GenHttp.java_lang_Throwable.«new_Ljava_lang_String_V».step_b0]
    refine ARun.callRet (runs_special (m := GenHttp.java_lang_Object.«new».method) rfl rfl ⟨1, rfl⟩) rfl ?_
    simp only [Heap.withObj, ha]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simpa [Heap.started, Heap.staticsOf?] using hs)) ?_
    have hst1 : ∀ (X : Heap) (o : HeapObj), (h.put a o).staticsOf? 2339 = some tw := fun _ _ => by
      simp only [Heap.staticsOf?, PipeIO.statics_put]; exact hst
    simp only [Heap.withStatic, Heap.withStatics, hst1 h, ht2, RetTy.proj, Heap.withObj, get?_put_self has, put_put]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst1 h])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst1 h, ht3, RetTy.proj, Heap.withObj, get?_put_self has, put_put]
    refine ARun.callRet (nTfill_runs env (get?_put_self has) (by simp)
      (by simpa [Heap.started, Heap.staticsOf?] using hs) (hst1 h _) ht2) rfl ?_
    have hpa : a < (h.put a (HeapObj.obj 2273 (((nNew.setIfInBounds 2
        (Value.ref (Ref.addr a))).setIfInBounds 3 (Value.ref (Ref.addr u))).setIfInBounds 5 (Value.ref s3)))).size := by
      simp [size_put]; exact has
    simp only [Heap.withObj, nFilled_self _ _ _ _ hpa]
    have hst' : h.statics.lookup 2339 = some tw := hst
    have hs' : h.started 2339 = true := hs
    simp only [Heap.started, Heap.staticsOf?, hst'] at hs'
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by
      simp only [Heap.started, Heap.staticsOf?, PipeIO.statics_put, nFilled_statics, done_put', nFilled_done, hst']; exact hs')) ?_
    simp only [Heap.withStatic, Heap.withStatics, Heap.staticsOf?, PipeIO.statics_put, nFilled_statics, hst', ht1, RetTy.proj,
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
  case mir => rfl
  case str => rfl

/-- What `new NumberFormatException(message)`'s constructor leaves (as `nThrowableInit_runs` states it). -/
def NMade (h Y : Heap) (a : Nat) (msg : Ref) : Prop :=
  ∃ fs', Y.get? a = some (.obj 2273 fs') ∧ fs'[1]? = some (.ref msg) ∧
    (∀ x, x < h.size → x ≠ a → Y.get? x = h.get? x) ∧ Y.size = h.size + 1 ∧
    Y.statics = h.statics ∧ Y.done = h.done ∧ (∀ b, Y.lockCount b = h.lockCount b) ∧
    Y.mirrors = h.mirrors ∧ Y.strings = h.strings

/-- **`new NumberFormatException(message)`**'s constructor, through `IllegalArgumentException(message)`,
    `RuntimeException(message)`, `Exception(message)` and `Throwable(message)`. -/
theorem nfeInit_runs (env : Env) {h : Heap} {a u : Nat} {tw : Array Value} {msg s3 : Ref}
    (ha : h.get? a = some (.obj 2273 nNew))
    (hs : h.started 2339 = true) (hst : h.staticsOf? 2339 = some tw) (ht1 : tw[1]? = some (.int 0#32))
    (ht2 : tw[2]? = some (.ref (.addr u))) (ht3 : tw[3]? = some (.ref s3)) :
    ∃ Y, Runs (GenHttp.Prog env) (.invoke (.special 9327) [.ref (.addr a), .ref msg] h) (.returned none Y) ∧ NMade h Y a msg := by
  obtain ⟨Y, fs', hrun, hY⟩ := nThrowableInit_runs env (msg := msg) ha hs hst ht1 ht2 ht3
  refine ⟨Y, ?_, fs', hY⟩
  refine runs_special (GenHttp.java_lang_NumberFormatException.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_lang_NumberFormatException.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_NumberFormatException.«new_Ljava_lang_String_V».step, GenHttp.java_lang_NumberFormatException.«new_Ljava_lang_String_V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (GenHttp.java_lang_IllegalArgumentException.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_lang_IllegalArgumentException.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_IllegalArgumentException.«new_Ljava_lang_String_V».step, GenHttp.java_lang_IllegalArgumentException.«new_Ljava_lang_String_V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (GenHttp.java_lang_RuntimeException.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_lang_RuntimeException.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_RuntimeException.«new_Ljava_lang_String_V».step, GenHttp.java_lang_RuntimeException.«new_Ljava_lang_String_V».step_b0]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».at_prog env) rfl ((GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».step, GenHttp.java_lang_Exception.«new_Ljava_lang_String_V».step_b0]
  exact ARun.callRet (rv := none) hrun rfl ARun.halt


/-! ### `NumberFormatException.forInputString(s, 10)` -/

/-- `builder.append(s)` (`StringBuilder`'s, virtual) from `AbstractStringBuilder.append(s)`. -/
theorem appendStr_bridge (env : Env) {h H : Heap} {b a : Nat} {fs : Array Value} (hb : h.get? b = some (.obj 2314 fs))
    (hrun : Runs (GenHttp.Prog env) (.invoke (.special 8254) [.ref (.addr b), .ref (.addr a)] h)
      (.returned (some (.ref (.addr b))) H)) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 9743) [.ref (.addr b), .ref (.addr a)] h)
      (.returned (some (.ref (.addr b))) H) := by
  refine runs_virtual_of_select hb (show (GenHttp.Prog env).select 2314 9743 = some 9743 by kernel_rfl)
    (GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_StringBuilder».at_prog env) rfl ((GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_StringBuilder».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_StringBuilder».step, GenHttp.java_lang_StringBuilder.«append_Ljava_lang_String_Ljava_lang_StringBuilder».step_b0]
  exact ARun.callRet hrun rfl ARun.halt

/-- What a heap keeps from an earlier one: its statics, its classes' states, the objects that
    were there, its class objects; it only grows. -/
structure Grown (h H : Heap) : Prop where
  statics : H.statics = h.statics
  done : H.done = h.done
  below : ∀ x, x < h.size → H.get? x = h.get? x
  grows : h.size ≤ H.size
  mirrors : H.mirrors = h.mirrors

theorem Grown.trans {h H K : Heap} (g1 : Grown h H) (g2 : Grown H K) : Grown h K :=
  ⟨g2.statics.trans g1.statics, g2.done.trans g1.done,
    fun x hx => (g2.below x (by have := g1.grows; omega)).trans (g1.below x hx), Nat.le_trans g1.grows g2.grows,
    g2.mirrors.trans g1.mirrors⟩

theorem LatinLitOK.mono {h H : Heap} {s : String} (hl : LatinLitOK h s) (g : Grown h H)
    (hstr : H.strings.lookup (utf16 s) = h.strings.lookup (utf16 s)) : LatinLitOK H s := by
  unfold LatinLitOK
  rw [hstr]
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · exact Or.inl hn
  · exact Or.inr ⟨a, va, hs, Specs.HttpFormat.StrFields.keep hf (g.below a (get?_lt hf.obj.choose_spec.1))
      (g.below va (get?_lt hf.arr))⟩

/-- `ldc s` of a `LATIN1` literal, as `intern_latin`, with what the heap keeps. -/
theorem intern_grown {h : Heap} {s : String} (hc : strCoder (utf16 s) = 0#32) (hsm : (strBytes (utf16 s)).size < 2 ^ 31)
    (hl : LatinLitOK h s) :
    ∃ va, StrFields (h.intern s).2 (h.intern s).1 va 0#32 (strBytes (utf16 s)) ∧ Grown h (h.intern s).2 := by
  obtain ⟨va, hsf, st, dn, below, gr, -⟩ := intern_latin hc hsm hl
  exact ⟨va, hsf, st, dn, below, gr, intern_mirrors h s⟩

/-- The first literal of the message. -/
abbrev nfePre : String := "For input string: \""

/-- **`builder.append(s)`** (`StringBuilder.append(String)`, virtual) of a `LATIN1` string to a `LATIN1` builder of any
    capacity: the builder holds its characters, then the string's. -/
theorem sbc_appendStr (env : Env) {h : Heap} {b va cap a sva : Nat} {cs : List Nat} {data : Array I32}
    (hr : SBGrowReady h) (hsb : SBC h b va cs cap) (hf : StrFields h a sva 0#32 data) (hbv : ByteVals data)
    (hL : cap + max (cs.length + data.size - cap) (cap + 2) ≤ softMax) (hn30 : cs.length + data.size < 2 ^ 30) :
    ∃ h' va' cap', Runs (GenHttp.Prog env) (.invoke (.virtual 9743) [.ref (.addr b), .ref (.addr a)] h)
        (.returned (some (.ref (.addr b))) h') ∧
      SBC h' b va' (cs ++ lineFrom data 0 data.size) cap' ∧ cap' ≤ max (cs.length + data.size) (2 * cap + 2) ∧ (va' = va ∨ h.size ≤ va') ∧ h.size ≤ h'.size ∧
      (∀ x, x < h.size → x ≠ b → x ≠ va → h'.get? x = h.get? x) ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  obtain ⟨fs, hobj, hfs4, hf0, hf1, hf3⟩ := hsb.obj
  obtain ⟨d, harr, hcap, hdata⟩ := hsb.arr
  have hfits := hsb.fits
  have hsm : cap ≤ 2147483639 := hsb.small
  have hL' : cap + max (cs.length + data.size - cap) (cap + 2) ≤ 2147483639 := hL
  have hbv' : b ≠ va := hsb.ne
  have hbl := get?_lt hobj
  have hvl := get?_lt harr
  obtain ⟨sfs, so, -, -⟩ := hf.obj
  have hlenl : (cs ++ lineFrom data 0 data.size).length = cs.length + data.size := by simp [lineFrom_length]
  have hchars : ∀ c ∈ cs ++ lineFrom data 0 data.size, c < 256 := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hsb.chars c hc
    · simp only [lineFrom, List.mem_map, List.mem_range] at hc
      obtain ⟨j, -, rfl⟩ := hc; simp only [ubyte]; omega
  have hcnt : BitVec.ofNat 32 cs.length + BitVec.ofNat 32 data.size = BitVec.ofNat 32 (cs ++ lineFrom data 0 data.size).length := by
    rw [hlenl]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have hc0 : (fieldUnits 0#32 data).length = data.size := by simp [fieldUnits]
  by_cases hroom : cs.length + data.size ≤ cap
  · have hrun := asbAppendString_room env hr hobj hf0 hf1 hf3 harr hf (by omega) (by omega)
    refine ⟨_, va, cap, appendStr_bridge env hobj hrun, ⟨⟨_, get?_put_self (by simp [size_put]; exact hbl),
      by simp [hfs4], by simp [Array.getElem?_setIfInBounds, hf0], by simp [Array.getElem?_setIfInBounds, hf1],
      by simp [Array.getElem?_setIfInBounds, hfs4, hcnt]⟩,
      ⟨_, by rw [get?_put_ne (Ne.symm hbv')]; exact get?_put_self hvl, by rw [Specs.JDKSubstring.copyWithin_size, hcap], ?_⟩,
      by rw [hlenl]; exact hroom, hsb.small, hchars, hbv'⟩, by omega, Or.inl rfl, by simp [size_put], ?_, rfl, rfl, rfl, rfl⟩
    · have := contents_after (st := 0) (len := data.size) hbv hdata (by omega) (by omega)
      simpa using this
    · intro x _ hxb hxv; rw [get?_put_ne hxb, get?_put_ne hxv]
  · have hrun := asbAppendString_grow env hr hobj hf0 hf1 hf3 harr hf (by omega) (by omega) (by rw [hcap]; exact hL) hn30
    rw [hcap] at hrun
    obtain ⟨N, eN⟩ : ∃ y, y = cap + max (cs.length + data.size - cap) (cap + 2) := ⟨_, rfl⟩
    rw [← eN] at hrun
    have hCs : (copyWithin d 0 (Array.replicate N 0#32) 0 cap).size = N := by rw [Specs.JDKSubstring.copyWithin_size]; simp
    have hsC : (copiedOf h d N).size = h.size + 1 := by simp [copiedOf, size_put, size_alloc]
    have e00 : BitVec.signExtend 32 (BitVec.setWidth 8 (0#32 : I32)) = 0#32 := by decide
    refine ⟨_, h.size, N, appendStr_bridge env hobj hrun, ⟨⟨_, get?_put_self (by rw [size_put, size_put, hsC]; omega),
      by simp [hfs4], by simp [Array.getElem?_setIfInBounds, hfs4], by simp [Array.getElem?_setIfInBounds, hfs4, e00],
      by simp [Array.getElem?_setIfInBounds, hfs4, hcnt]⟩,
      ⟨_, by rw [get?_put_ne (by omega)]; exact get?_put_self (by rw [size_put, hsC]; omega),
        by rw [Specs.JDKSubstring.copyWithin_size, hCs], ?_⟩,
      by rw [hlenl]; omega, by rw [eN]; exact hL, hchars, by omega⟩, by rw [eN]; omega, Or.inr (Nat.le_refl _), by simp [size_put, size_alloc], ?_, rfl, rfl, rfl, rfl⟩
    · have := contents_after (cs := cs) (st := 0) (len := data.size) (D := copyWithin d 0 (Array.replicate N 0#32) 0 cap) hbv
        (fun i hi => by rw [← hcap, copyWithin_getElem? _ _ _ _ (by omega) (by simp; omega), if_pos (by omega)]; exact hdata i hi)
        (by omega) (by rw [hCs]; omega)
      simpa using this
    · intro x hx hxb _
      rw [get?_put_ne hxb, get?_put_ne (by omega), get?_put_ne hxb]; simp only [copiedOf]
      rw [get?_put_ne (by omega), get?_alloc_lt hx]


theorem nfeLit_facts : strCoder (utf16 nfePre) = 0#32 ∧ (strBytes (utf16 nfePre)).size = 19 ∧
    strCoder (utf16 "\"") = 0#32 ∧ (strBytes (utf16 "\"")).size = 1 ∧
    strCoder (utf16 "") = 0#32 ∧ (strBytes (utf16 "")).size = 0 := by
  decide +kernel

theorem grown_sbc {h0 h h' : Heap} {b va : Nat} (g : Grown h0 h) (hb : h0.size ≤ b) (hv : h0.size ≤ va)
    (st : h'.statics = h.statics) (dn : h'.done = h.done) (gr : h.size ≤ h'.size) (mi : h'.mirrors = h.mirrors)
    (k : ∀ x, x < h.size → x ≠ b → x ≠ va → h'.get? x = h.get? x) : Grown h0 h' :=
  ⟨st.trans g.statics, dn.trans g.done, fun x hx => (k x (by have := g.grows; omega) (by omega) (by omega)).trans (g.below x hx),
    Nat.le_trans g.grows gr, mi.trans g.mirrors⟩

theorem Grown.sbGrow {h H : Heap} (g : Grown h H) (hr : SBGrowReady h) : SBGrowReady H := hr.of_statics g.statics g.done

theorem Grown.strFields {h H : Heap} {a va : Nat} {coder : I32} {data : Array I32} (g : Grown h H)
    (hf : StrFields h a va coder data) : StrFields H a va coder data :=
  Specs.HttpFormat.StrFields.keep hf (g.below a (get?_lt hf.obj.choose_spec.1)) (g.below va (get?_lt hf.arr))

/-- **`NumberFormatException.forInputString(s, 10)`** of a `LATIN1` string `s`: a new
    `NumberFormatException` at the heap's end (its message `For input string: "`, `s`, `"`); what
    was there stays, and no string but the three literals is interned. -/
theorem forInputString_runs (env : Env) {h : Heap} {a sva : Nat} {data : Array I32}
    (hr : SBGrowReady h) (hPR : ProtoReady h) (hn : h.started 2273 = true)
    (hl1 : LatinLitOK h nfePre) (hl2 : LatinLitOK h "\"") (hl3 : LatinLitOK h "")
    (hf : StrFields h a sva 0#32 data) (hbv : ByteVals data) (hsz : data.size < 2 ^ 20) :
    ∃ Y, Calls (GenHttp.Prog env) 2273 GenHttp.java_lang_NumberFormatException.«forInputString».id
        [.ref (.addr a), .int 10#32] h (.returned (some (.ref (.addr h.size))) Y) ∧
      (∃ fs', Y.get? h.size = some (.obj 2273 fs')) ∧ Grown h Y ∧
      (∀ u, u ≠ utf16 nfePre → u ≠ utf16 "\"" → u ≠ utf16 "" → Y.strings.lookup u = h.strings.lookup u) := by
  have hQ := sbGrowProg_http env
  obtain ⟨c1, z1, c2, z2, c3, z3⟩ := nfeLit_facts
  -- the new exception
  obtain ⟨H0, eH0⟩ : ∃ y, y = h.alloc (.obj 2273 nNew) := ⟨_, rfl⟩
  have sH0 : H0.size = h.size + 1 := by rw [eH0, size_alloc]
  have g0 : Grown h H0 := ⟨by rw [eH0]; rfl, by rw [eH0]; rfl, fun x hx => by rw [eH0]; exact get?_alloc_lt hx,
    by omega, by rw [eH0]; rfl⟩
  have hN0 : H0.get? h.size = some (.obj 2273 nNew) := by rw [eH0]; exact get?_alloc_self _ _
  have hr0 : SBGrowReady H0 := g0.sbGrow hr
  -- the builder
  obtain ⟨H1, eH1⟩ : ∃ y, y = sbMade H0 := ⟨_, rfl⟩
  obtain ⟨fr1, sH1⟩ := sbMade_frame H0
  rw [← eH1] at fr1 sH1
  have hsb1 : SBC H1 H0.size (H0.size + 1) [] 16 := by rw [eH1]; exact (sbMade_sb H0).toSBC
  have gH1 : Grown H0 H1 := ⟨fr1.statics, fr1.done, fr1.below, fr1.grows, fr1.mirrors⟩
  have str1 : H1.strings = h.strings := by rw [fr1.strings, eH0]; rfl
  -- "For input string: \""
  obtain ⟨v1, hsf1, gi1⟩ := intern_grown c1 (by rw [z1]; decide) (LatinLitOK.mono hl1 (g0.trans gH1) (by rw [str1]))
  obtain ⟨H2, eH2⟩ : ∃ y, y = (H1.intern nfePre).2 := ⟨_, rfl⟩
  obtain ⟨r1, er1⟩ : ∃ y, y = (H1.intern nfePre).1 := ⟨_, rfl⟩
  rw [← eH2, ← er1] at hsf1; rw [← eH2] at gi1
  have gH2 : Grown H0 H2 := gH1.trans gi1
  have hsb2 : SBC H2 H0.size (H0.size + 1) [] 16 :=
    Specs.HttpFormat.SBC.keep hsb1 (gi1.below _ (by omega)) (gi1.below _ (by omega))
  obtain ⟨H3, va3, cap3, hrun3, hsb3, hcap3, hva3, hgr3, hk3, st3, dn3, mi3, str3⟩ :=
    sbc_appendStr env ((g0.trans gH2).sbGrow hr) hsb2 hsf1 (byteVals_strBytes c1) (by rw [z1]; simp only [List.length_nil]; unfold softMax; omega)
      (by rw [z1]; simp only [List.length_nil]; omega)
  simp only [List.nil_append, List.length_nil, z1, Nat.zero_add] at hsb3 hcap3
  have gH3 : Grown H0 H3 := grown_sbc gH2 (Nat.le_refl _) (by omega) st3 dn3 hgr3 mi3 hk3
  have v3 : H0.size ≤ va3 := by have := gH2.grows; rcases hva3 with e | e <;> omega
  have lk3 : ∀ u, u ≠ utf16 nfePre → H3.strings.lookup u = h.strings.lookup u := fun u hu => by
    rw [str3, eH2, intern_lookup' hu, str1]
  -- s
  have L3 : (lineFrom (strBytes (utf16 nfePre)) 0 19).length = 19 := lineFrom_length _ _ _
  obtain ⟨H4, va4, cap4, hrun4, hsb4, hcap4, hva4, hgr4, hk4, st4, dn4, mi4, str4⟩ :=
    sbc_appendStr env ((g0.trans gH3).sbGrow hr) hsb3 ((g0.trans gH3).strFields hf) hbv
      (by rw [L3]; unfold softMax; omega) (by rw [L3]; omega)
  rw [L3] at hcap4
  have gH4 : Grown H0 H4 := grown_sbc gH3 (Nat.le_refl _) v3 st4 dn4 hgr4 mi4 hk4
  have v4 : H0.size ≤ va4 := by have := gH3.grows; rcases hva4 with e | e <;> omega
  have lk4 : ∀ u, u ≠ utf16 nfePre → H4.strings.lookup u = h.strings.lookup u := fun u hu => by rw [str4]; exact lk3 u hu
  -- "\""
  obtain ⟨v5, hsf5, gi5⟩ := intern_grown c2 (by rw [z2]; decide)
    (LatinLitOK.mono hl2 (g0.trans gH4) (lk4 _ (by decide)))
  obtain ⟨H5, eH5⟩ : ∃ y, y = (H4.intern "\"").2 := ⟨_, rfl⟩
  obtain ⟨r5, er5⟩ : ∃ y, y = (H4.intern "\"").1 := ⟨_, rfl⟩
  rw [← eH5, ← er5] at hsf5; rw [← eH5] at gi5
  have gH5 : Grown H0 H5 := gH4.trans gi5
  obtain ⟨w4, so4, -⟩ := hsb4.obj
  obtain ⟨d4, sa4, -⟩ := hsb4.arr
  have hsb5 := Specs.HttpFormat.SBC.keep hsb4 (gi5.below _ (get?_lt so4)) (gi5.below _ (get?_lt sa4))
  have L4 : (lineFrom (strBytes (utf16 nfePre)) 0 19 ++ lineFrom data 0 data.size).length = 19 + data.size := by
    simp [lineFrom_length]
  obtain ⟨H6, va6, cap6, hrun6, hsb6, hcap6, hva6, hgr6, hk6, st6, dn6, mi6, str6⟩ :=
    sbc_appendStr env ((g0.trans gH5).sbGrow hr) hsb5 hsf5 (byteVals_strBytes c2)
      (by rw [L4, z2]; unfold softMax; omega) (by rw [L4, z2]; omega)
  rw [L4, z2] at hcap6
  have gH6 : Grown H0 H6 := grown_sbc gH5 (Nat.le_refl _) v4 st6 dn6 hgr6 mi6 hk6
  have v6 : H0.size ≤ va6 := by have := gH5.grows; rcases hva6 with e | e <;> omega
  have lk6 : ∀ u, u ≠ utf16 nfePre → u ≠ utf16 "\"" → H6.strings.lookup u = h.strings.lookup u := fun u hu hu2 => by
    rw [str6, eH5, intern_lookup' hu2]; exact lk4 u hu
  -- ""
  obtain ⟨v7, hsf7, gi7⟩ := intern_grown c3 (by rw [z3]; decide)
    (LatinLitOK.mono hl3 (g0.trans gH6) (lk6 _ (by decide) (by decide)))
  obtain ⟨H7, eH7⟩ : ∃ y, y = (H6.intern "").2 := ⟨_, rfl⟩
  obtain ⟨r7, er7⟩ : ∃ y, y = (H6.intern "").1 := ⟨_, rfl⟩
  rw [← eH7, ← er7] at hsf7; rw [← eH7] at gi7
  have gH7 : Grown H0 H7 := gH6.trans gi7
  obtain ⟨w6, so6, -⟩ := hsb6.obj
  obtain ⟨d6, sa6, -⟩ := hsb6.arr
  have hsb7 := Specs.HttpFormat.SBC.keep hsb6 (gi7.below _ (get?_lt so6)) (gi7.below _ (get?_lt sa6))
  have L6 : (lineFrom (strBytes (utf16 nfePre)) 0 19 ++ lineFrom data 0 data.size ++
      lineFrom (strBytes (utf16 "\"")) 0 1).length = 20 + data.size := by
    simp [lineFrom_length]; omega
  rw [z2] at hsb7
  obtain ⟨H8, va8, cap8, hrun8, hsb8, hcap8, hva8, hgr8, hk8, st8, dn8, mi8, str8⟩ :=
    sbc_appendStr env ((g0.trans gH7).sbGrow hr) hsb7 hsf7 (byteVals_strBytes c3)
      (by rw [L6, z3]; unfold softMax; omega) (by rw [L6, z3]; omega)
  have gH8 : Grown H0 H8 := grown_sbc gH7 (Nat.le_refl _) v6 st8 dn8 hgr8 mi8 hk8
  have lk8 : ∀ u, u ≠ utf16 nfePre → u ≠ utf16 "\"" → u ≠ utf16 "" → H8.strings.lookup u = h.strings.lookup u :=
    fun u hu hu2 hu3 => by rw [str8, eH7, intern_lookup' hu3]; exact lk6 u hu hu2
  -- `toString()`
  have hne : lineFrom (strBytes (utf16 nfePre)) 0 19 ++ lineFrom data 0 data.size ++
      lineFrom (strBytes (utf16 "\"")) 0 1 ++ lineFrom (strBytes (utf16 "")) 0 (strBytes (utf16 "")).size ≠ [] := by
    intro e; have := congrArg List.length e; simp [lineFrom_length] at this
  obtain ⟨H9, dS, hts, hsfS, -, fr9, sz9, -⟩ := sbc_toString_any hQ (((g0.trans gH8).sbGrow hr).toSBReady) hsb8 hne
  have gH9 : Grown H0 H9 := gH8.trans ⟨fr9.statics, fr9.done, fr9.below, fr9.grows, fr9.mirrors⟩
  -- `new NumberFormatException(message)`
  obtain ⟨tw, u, s3, htw, ht1, ht2, ht3⟩ := hPR.thr
  have st9 : H9.statics = h.statics := (g0.trans gH9).statics
  have htw9 : H9.staticsOf? 2339 = some tw := by simp only [Heap.staticsOf?, st9]; exact htw
  obtain ⟨Y, hrunY, fsY, hYo, -, hYk, hYs, hYst, hYdn, -, hYmi, hYstr⟩ :=
    nfeInit_runs env (msg := .addr H8.size) (h := H9) (by rw [gH9.below h.size (by rw [sH0]; omega)]; exact hN0)
      (by simp [Heap.started, htw9]) htw9 ht1 ht2 ht3
  refine ⟨Y, ?_, ⟨fsY, hYo⟩, ⟨by rw [hYst, st9], by rw [hYdn]; exact (g0.trans gH9).done,
    fun x hx => by rw [hYk x (by have := (g0.trans gH9).grows; omega) (by omega)]; exact (g0.trans gH9).below x hx,
    by have := (g0.trans gH9).grows; omega, by rw [hYmi]; exact (g0.trans gH9).mirrors⟩,
    fun u hu hu2 hu3 => by rw [hYstr, fr9.strings]; exact lk8 u hu hu2 hu3⟩
  -- the run
  rw [GenHttp.java_lang_NumberFormatException.«forInputString».calls_iff env _ _ h hn]
  simp only [AReaches, GenHttp.java_lang_NumberFormatException.«forInputString».step, GenHttp.java_lang_NumberFormatException.«forInputString».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hn) ?_
  rw [show (GenHttp.Prog env).fieldsOf 2273 = nNew by kernel_rfl, ← eH0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hr0.sb) ?_
  refine ARun.callRet (sb_new hQ.toSBProg hr0.toSBReady) rfl ?_
  rw [← eH1, ← eH2, ← er1]
  refine ARun.callRet hrun3 rfl ?_
  refine ARun.callRet hrun4 rfl ?_
  rw [← eH5, ← er5]
  refine ARun.callRet hrun6 rfl ?_
  simp only [decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_NumberFormatException.«forInputString».step, GenHttp.java_lang_NumberFormatException.«forInputString».step_b14]
  rw [← eH7, ← er7]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_NumberFormatException.«forInputString».step, GenHttp.java_lang_NumberFormatException.«forInputString».step_b24]
  refine ARun.callRet hrun8 rfl ?_
  refine ARun.callRet hts rfl ?_
  refine ARun.callRet hrunY rfl ?_
  exact ARun.halt

/-! ### `readStatusLineFeed`: the code is no number -/

/-- The parser's handler of the `NumberFormatException` (block 92): `throw protocolException("Invalid status line: \"%s\"", statusLine)`, as `statusThrow_runs`. -/
theorem statusThrow92_runs (env : Env) {H : Heap} {p S1 e0 ia loc f : Nat} {pf : Array Value} {d1 : Array I32}
    (hr : SBGrowReady H) (hlF : LatinLitOK H badFmt) (hPR : ProtoReady H) (hR : ParseReady H e0 ia)
    (hLR : LocaleReady H loc) (hff : ∃ cs, H.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : H.started 3419 = true) (hfl : H.started 3532 = true)
    (hpre : ∃ ps, H.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hp : H.get? p = some (.obj 12176 pf)) (hp1 : pf[1]? = some (.ref (.addr S1)))
    (hsf : StrFields H S1 (S1 + 1) 0#32 d1) (hbv : ByteVals d1) (hL : 8 * (16 + 25 + d1.size) + 16 ≤ softMax) :
    ∃ Y e r d' fs',
      (∀ input c s0, AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step (GenHttp.Prog env)) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».St.b92 (.addr p) input c s0) H (.threw e Y)) ∧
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
  have run56 : ∀ input c s0, AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step (GenHttp.Prog env)) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».St.b92 (.addr p) input c s0) H (.threw H8.size Y) := by
    intro input c s0
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«readStatusLineFeed».step_b92, show BitVec.slt (1#32 : I32) 0#32 = false by decide, Bool.cond_false]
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
  refine ⟨Y, H8.size, r, d', fs', run56, hYa, hY1, hsfY, by rw [hfu, hP, hQ'], fun x hx => ?_,
    by rw [hstY, st8], by rw [hdnY, dn8]⟩
  have g8 : H.size < H8.size := by rw [eH8, size_put, eH8a, size_alloc]; have := grF; omega
  rw [hkY x (by omega), kH x hx]


theorem latinLit_gen {h H : Heap} {p b : Nat} {s : String} {pfs bfs : Array Value} (k : Kept h H p b)
    (hstr : H.strings.lookup (utf16 s) = h.strings.lookup (utf16 s)) (hl : LatinLitOK h s)
    (hp : h.get? p = some (.obj 12176 pfs)) (hb : h.get? b = some (.obj 2935 bfs)) : LatinLitOK H s := by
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

/-- **`readStatusLineFeed(input)`** after a status line `HTTP/1.x c..` whose code starts with a
    character `c` that is no digit and no sign: `Integer.parseInt` throws a new
    `NumberFormatException`, which the parser catches, to throw a new `ProtocolException` whose
    message is `Invalid status line: "`, the line, `"`. -/
theorem readStatusLineFeed_nfe (env : Env) {h : Heap} {p b hb sbA va e0 ia loc f : Nat} {cs : List Nat}
    {pos lim off : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64} {x y : Ref} {c0 : Nat}
    (hr : SBGrowReady h) (hl : LitOK h) (hlF0 : LatinLitOK h badFmt)
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hp : h.get? p = some (.obj 12176 pfs)) (hpsz : 7 ≤ pfs.size) (hp0 : pfs[0]? = some (.ref (.addr sbA)))
    (hp5 : pfs[5]? = some (.long S)) (hp6 : pfs[6]? = some (.ref x))
    (hst : h.staticsOf? 12181 = some vs) (hy : vs[3]? = some (.ref y)) (hxy : x ≠ y)
    (hsb : SB h sbA va cs) (hrD : DigitReady h) (hlen : 12 ≤ cs.length) (hpre : cs.take 7 = lit)
    (hc9 : cs[9]? = some c0) (hnd : c0 < 48 ∨ 58 ≤ c0) (h45 : c0 ≠ 45) (h43 : c0 ≠ 43)
    (hnfe : h.started 2273 = true) (hl1 : LatinLitOK h nfePre) (hl2 : LatinLitOK h "\"") (hl3 : LatinLitOK h "")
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
  have hc0 : (fieldUnits 0#32 (ranged d1 9 12))[0]? = some c0 := by rw [hunits]; simpa using hc9
  have hc256 : c0 < 256 := hsb.chars c0 (List.mem_of_getElem? hc9)
  have str8 : ∀ u, u ≠ utf16 "HTTP/1." → H8.strings.lookup u = h.strings.lookup u := fun u hu => by
    rw [fr8.strings]; simp only [H7]; rw [intern_lookup' hu, str6]
  have hbvS : ByteVals (ranged d1 9 12) := Specs.HttpTwo.byteVals_ranged (byteVals_of hd1 hbytes) 9 12 (by omega) (by omega)
  have hrs : (ranged d1 9 12).size = 3 := by rw [ranged_size]
  obtain ⟨Y1, hfis, ⟨fsN, hYo1⟩, gY1, lkY1⟩ := forInputString_runs env (h := H8) (hr.of_statics k8.statics k8.done)
    (hPR.of_statics k8.statics k8.done) (by rw [started_of k8.statics k8.done]; exact hnfe)
    (latinLit_gen k8 (str8 _ (by decide)) hl1 hp hbo) (latinLit_gen k8 (str8 _ (by decide)) hl2 hp hbo)
    (latinLit_gen k8 (str8 _ (by decide)) hl3 hp hbo) hsf8 hbvS (by rw [hrs]; decide)
  have hpi := parseInt_none (intProg_http env) (k8.sbReady hrS).str (k8.digitReady hrD hp hbo) hsf8 hc0 hc256 hnd h45 h43
    (by rw [hunits]; simp only [List.length_take, List.length_drop]; omega) hfis hYo1
  have h8p : H8.get? p = some (.obj 12176 pfs3) := by rw [fr8.below p (by have := k7.grows; omega)]; exact h7p
  have f1_1 : pfs1[1]? = some (.ref (.addr S1)) := setIf_self (by omega)
  have f1_5 : pfs1[5]? = some (.long S) := by rw [setIf_other (by decide)]; exact hp5
  have f3_1 : pfs3[1]? = some (.ref (.addr S1)) := by
    simp only [pfs3, pfs2]; rw [setIf_other (by decide), setIf_other (by decide)]; exact f1_1
  have kY1 : Kept h Y1 p b := ⟨gY1.statics.trans k8.statics, gY1.done.trans k8.done,
    fun z hz hzp hzb => (gY1.below z (by have := k8.grows; omega)).trans (k8.objs z hz hzp hzb),
    Nat.le_trans k8.grows gY1.grows, gY1.mirrors.trans k8.mirrors⟩
  have hY1p : Y1.get? p = some (.obj 12176 pfs3) := by rw [gY1.below p (get?_lt h8p)]; exact h8p
  have hlFk : LatinLitOK Y1 badFmt := latinLitOK_of_kept kY1
    (by rw [lkY1 _ (by decide) (by decide) (by decide)]; exact str8 _ (by decide)) hlF0 hp hbo
  have g7' : S1 + 1 < H7.size := Nat.lt_of_lt_of_le g6 gr7
  have hsfY1 : StrFields Y1 S1 (S1 + 1) 0#32 d1 := gY1.strFields (Specs.HttpFormat.StrFields.keep hsf7
    (fr8.below S1 (by omega)) (fr8.below (S1 + 1) g7'))
  obtain ⟨Y, e, r, d', fs', r92, hYe, hY1, hsfY, hfu, hkY, hstY, hdnY⟩ := statusThrow92_runs env
    (hr.of_statics kY1.statics kY1.done) hlFk (hPR.of_statics kY1.statics kY1.done) (kY1.parseReady hR hp hbo)
    (hLR.of_statics kY1.statics kY1.done) (by simp only [Heap.staticsOf?, kY1.statics]; exact hff)
    (by simp only [Heap.started, Heap.staticsOf?, kY1.statics, kY1.done] at hits ⊢; exact hits)
    (by simp only [Heap.started, Heap.staticsOf?, kY1.statics, kY1.done] at hfl ⊢; exact hfl)
    (by simp only [Heap.staticsOf?, kY1.statics]; exact hpre5) hY1p f3_1 hsfY1 (byteVals_of hd1 hbytes)
    (by rw [hd1]; unfold softMax; omega)
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, by rw [hfu, lineFrom_bytes hd1 hsb.chars hbytes],
    fun z hz hzp hzb => by rw [hkY z (by have := kY1.grows; omega), kY1.objs z hz hzp hzb],
    by rw [hstY, kY1.statics], by rw [hdnY, kY1.done]⟩
  · dsimp only [H7, H6, H5, H4, H3, H1, pfs3, pfs2, pfs1, S1] at h1p h2p h3p h4p h5p h6p h7p h8p f1_1 f1_5 f3_1 hsw hlen3 hlen7 hsub hpi hts r92 ⊢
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
    have hsubN : (GenHttp.Prog env).isSub 2273 2273 = true := by kernel_rfl
    refine ARun.callThrew hpi ?_
    simp only [Program.catches, hYo1, hsubN, Bool.cond_true]
    exact ARun.jump (r92 _ _ _)

/-- **`parse(input)` on a status line whose code is no number**, on a new parser (state
    `INITIAL`, an empty builder): the buffer holds the line `HTTP/1.x c..` (12 to 15 characters,
    `c` no digit and no sign), CR LF. `Integer.parseInt` throws a `NumberFormatException`, the
    parser catches it, and `parse` throws a new `ProtocolException` whose message is
    `Invalid status line: "`, the line, `"`. -/
theorem parse_nfe (env : Env) {h : Heap} {p b hb sbA va e0 ia loc f : Nat}
    {pos lim off n0 : Nat} {data : Array I32} {fs pfs vs : Array Value} {S : I64} {MAX : I32} {c0 : Nat}
    (hl : LitOK h) (hlF : LatinLitOK h badFmt)
    (hr : SBGrowReady h) (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size)
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hB : BufAt h b hb fs pos lim off data)
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hn016 : n0 < 16)
    (hlit : (lineFrom data (pos + off) n0).take 7 = lit) (hrD : DigitReady h)
    (hc9 : (lineFrom data (pos + off) n0)[9]? = some c0) (hnd : c0 < 48 ∨ 58 ≤ c0) (h45 : c0 ≠ 45) (h43 : c0 ≠ 43)
    (hnfe : h.started 2273 = true) (hN1 : LatinLitOK h nfePre) (hN2 : LatinLitOK h "\"") (hN3 : LatinLitOK h "")
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10) (hroom : pos + n0 + 1 < lim) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h) (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Invalid status line: \"" ++ lineFrom data (pos + off) n0 ++ utf16 "\"" := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  have npb : p ≠ b := ne_obj hP.obj hB.obj (by decide)
  have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
  obtain ⟨sbfs, sbo, -⟩ := hsb.obj
  obtain ⟨sbd, sbv, sbsz, -⟩ := hsb.arr
  have nps : p ≠ sbA := ne_obj hP.obj sbo (by decide)
  have npv : p ≠ va := by intro e; have := hP.obj; rw [e, sbv] at this; cases this
  have nbs : b ≠ sbA := ne_obj hB.obj sbo (by decide)
  have nbv : b ≠ va := by intro e; have := hB.obj; rw [e, sbv] at this; cases this
  have nhs : hb ≠ sbA := by intro e; have := hB.fdata; rw [e, sbo] at this; cases this
  -- the states
  obtain ⟨s0, -, v0, -, -⟩ := hS 0 (by omega)
  obtain ⟨s1, -, v1, -, -⟩ := hS 1 (by omega)
  obtain ⟨s2, -, v2, -, -⟩ := hS 2 (by omega)
  obtain ⟨s3, -, v3, -, -⟩ := hS 3 (by omega)
  obtain ⟨s4, -, v4, -, -⟩ := hS 4 (by omega)
  obtain ⟨s7, -, v7, -, -⟩ := hS 7 (by omega)
  obtain ⟨s8, -, v8, -, -⟩ := hS 8 (by omega)
  obtain ⟨s9, -, v9, -, -⟩ := hS 9 (by omega)
  obtain ⟨s10, -, v10, -, -⟩ := hS 10 (by omega)
  obtain ⟨s11, -, v11, -, -⟩ := hS 11 (by omega)
  obtain ⟨s12, -, v12, -, -⟩ := hS 12 (by omega)
  -- (0) `requireNonNull(input, "null input")`: the string is interned
  obtain ⟨iS, iD, iM, iG, iO⟩ := intern_facts h "null input"
  obtain ⟨hI, eI⟩ : ∃ y, y = (h.intern "null input").2 := ⟨_, rfl⟩
  rw [← eI] at iS iD iM iG iO
  have soI : ∀ c, hI.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, iS]
  have kI : Kept h hI p b := ⟨iS, iD, fun a ha _ _ => iO a ha, iG, iM⟩
  have hSI : StatesOK hI vs := hS.keep (fun a fs ha => by rw [iO a (get?_lt ha)]; exact ha)
  have hpI : hI.get? p = some (.obj 12176 pfs) := by rw [iO p (get?_lt hP.obj)]; exact hP.obj
  have hBI : BufAt hI b hb fs pos lim off data :=
    hB.frame (iO b (get?_lt hB.obj)) (iO hb (get?_lt hB.fdata))
  have hsbI : SB hI sbA va [] := hsb.frame (iO sbA (get?_lt sbo)) (iO va (get?_lt sbv))
  have hrI : SBGrowReady hI := hr.of_statics iS iD
  -- (1) INITIAL: the state becomes STATUS_LINE
  obtain ⟨H0, eH0⟩ : ∃ y, y = hI.put p (.obj 12176 (pfs.setIfInBounds 6 (.ref (.addr s1)))) := ⟨_, rfl⟩
  have h0p : H0.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref (.addr s1)))) := by
    rw [eH0]; exact get?_put_self (get?_lt hpI)
  have k0 : ∀ a, a ≠ p → H0.get? a = hI.get? a := fun a hap => by rw [eH0, get?_put_ne hap]
  have hS0 : StatesOK H0 vs := hSI.keep (fun a fs ha => by rw [k0 a (ne_obj ha hpI (by decide))]; exact ha)
  have hB0 : BufAt H0 b hb fs pos lim off data := hBI.frame (k0 b (Ne.symm npb)) (k0 hb (Ne.symm nphb))
  have hsb0 : SB H0 sbA va [] := hsbI.frame (k0 sbA (Ne.symm nps)) (k0 va (Ne.symm npv))
  have st0 : H0.statics = h.statics := by rw [eH0]; exact iS
  have so0 : ∀ c, H0.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st0]
  -- (2) STATUS_LINE: the status line, up to its CR
  obtain ⟨H1, r1, sb1, ⟨fs1, B1⟩, h1p, st1, dn1, o1, mi1, str1⟩ := readResumeStatusLine_runs (n := n0) env
    (hrI.toSBReady.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide)]; exact hP.size) (by rw [so0]; exact hsp) hmax (by rw [so0]; exact hP.st) v2
    ⟨npb, nps, npv, nphb, nbs, nbv, nhs, hhv⟩ hsb0 hB0 hsl hscr (by omega) (by simp; omega) (by simpa using hM0)
  simp only [List.nil_append] at sb1
  have sbH : h.get? sbA = some (.obj 2314 sbfs) := sbo
  -- what is unchanged, from h
  have kh1 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H1.get? a = h.get? a := fun a ha hap hab has hav => by
    rw [o1 a hap hab has hav, k0 a hap, iO a ha]
  have stH1 : H1.statics = h.statics := st1.trans st0
  have dnH1 : H1.done = h.done := by rw [dn1, eH0]; exact iD
  have soH1 : ∀ c, H1.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stH1]
  have hS1 : StatesOK H1 vs := hS.keep (fun a fs ha => by
    rw [kh1 a (get?_lt ha) (ne_obj ha hP.obj (by decide)) (ne_obj ha hB.obj (by decide)) (ne_obj ha sbo (by decide))
      (by intro e; rw [e, sbv] at ha; cases ha)]; exact ha)
  have hl1 : LitOK H1 := by
    refine litOK_keep4 (h := hI) (by rw [eI]; exact litOK_intern hl) (by rw [str1, eH0]; rfl) (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  have hlF1 : LatinLitOK H1 badFmt := by
    refine latinLitOK_keep4 (h := hI) (by rw [eI]; exact latinLitOK_intern_null hlF) (by rw [str1, eH0]; rfl)
      (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a hap hab has hav, k0 a hap]
  have hR1 : ParseReady H1 e0 ia := parseReady_keep4 hR stH1 dnH1 kh1 hP.obj hB.obj sbo sbv
  have hstrN : ∀ u, u ≠ utf16 "null input" → H1.strings.lookup u = h.strings.lookup u := fun u hu => by
    rw [str1, eH0]
    show hI.strings.lookup _ = _
    rw [eI, intern_lookup' hu]
  obtain ⟨cN1, zN1, cN2, zN2, cN3, zN3⟩ := nfeLit_facts
  have hN1' : LatinLitOK H1 nfePre := latinLit_keep4 hN1 (hstrN _ (by decide)) kh1 hP.obj hB.obj sbo sbv sbsz (by rw [zN1]; decide)
  have hN2' : LatinLitOK H1 "\"" := latinLit_keep4 hN2 (hstrN _ (by decide)) kh1 hP.obj hB.obj sbo sbv sbsz (by rw [zN2]; decide)
  have hN3' : LatinLitOK H1 "" := latinLit_keep4 hN3 (hstrN _ (by decide)) kh1 hP.obj hB.obj sbo sbv sbsz (by rw [zN3]; decide)
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨s3, -, v3, -, -⟩ := hS 3 (by omega)
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  obtain ⟨Y, e, r, d', fs', hrun2, hYe, hY1, hsfY, hfu, -, -, -⟩ := readStatusLineFeed_nfe env
    (hr.of_statics stH1 dnH1) hl1 hlF1 (hPR.of_statics stH1 dnH1) hR1 (hLR.of_statics stH1 dnH1)
    (by simp only [soH1]; exact hff) (by rw [started_of stH1 dnH1]; exact hits) (by rw [started_of stH1 dnH1]; exact hfl)
    (by simp only [soH1]; exact hpre) h1p (by simp; omega)
    (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.size) (setIf_self (by simp; omega))
    (by rw [soH1]; exact hP.st) v3 (by simpa using n12) sb1 (digitReady_keep4 hrD stH1 dnH1 kh1 hP.obj hB.obj sbo sbv sbsz) (by rw [hlenS]; exact hn0) hlit hc9 hnd h45 h43
    (by rw [started_of stH1 dnH1]; exact hnfe) hN1' hN2' hN3' B1 (by omega)
    (by rw [show pos + n0 + 1 + off = pos + n0 + 1 + off from rfl]; exact hlf)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu⟩
  refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
  rw [← eI]
  refine ARun.callRet (requireNonNull2_runs env hI b _) rfl ?_
  refine ARun.jump ?_
  refine iter_0 env hpI (by rw [hp6]; exact v0) o0' k0' hBI (by omega) (by rw [soI]; exact hP.st) v1 ?_
  rw [← eH0]
  refine iter_1 env h0p (setIf_self (by omega)) o1' k1' hB0 (by omega) r1 ?_
  exact iter_2_threw env h1p (setIf_self (by simp only [Array.size_setIfInBounds]; omega)) o2' k2' B1 (by omega) hrun2

end Specs.HttpNFE
