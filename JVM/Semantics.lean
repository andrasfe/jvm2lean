/-
  JVM/Semantics.lean — what one instruction does.

  TRUSTED.  `stepInstr` executes one instruction on a frame and a heap.  Whatever needs
  more than one step of this machine (calling a method, initialising a class, creating an
  exception object, finding an exception handler) is returned as a request to the driver
  in `JVM/Exec.lean`.

  Validated against a real JVM by differential testing (random bytecode programs and the
  subject's own methods) and by mutation testing of this very file.
-/
import JVM.Instr

namespace JVM

/-! ### Result of one instruction -/

inductive StepResult where
  /-- Continue in the same method. -/
  | next (fr : Frame) (h : Heap)
  /-- The method terminated (normally, or outside the model). -/
  | done (o : Outcome)
  /-- `athrow`: the exception object at address `a` is thrown. -/
  | raise (a : Nat) (h : Heap)
  /-- The JVM itself raises an exception of class `e`. -/
  | sys (e : SysExn) (msg : SysMsg) (h : Heap)
  /-- Call `t`; `fr` is the caller frame with the arguments popped and the pc advanced. -/
  | call (t : Target) (args : List Value) (ret : RetTy) (fr : Frame) (h : Heap)
  /-- Class `c` must be initialised (JVMS §5.5); the instruction then completes as `k` says
      in the heap the initialisation leaves. -/
  | init (c : Nat) (h : Heap) (k : Heap → StepResult)

/-! ### Helpers -/

/-- Advance to the next instruction with operand stack `st`. -/
def Frame.advance (fr : Frame) (st : List Value) : Frame :=
  { pc := fr.pc + 1, locals := fr.locals, stack := st }

/-- Jump to `t` with operand stack `st`. -/
def Frame.jump (fr : Frame) (t : Nat) (st : List Value) : Frame :=
  { pc := t, locals := fr.locals, stack := st }

def Value.isCat2 : Value → Bool
  | .long _ => true
  | .double _ => true
  | _ => false

/-- `-1`, `0` or `1` as `a` is less than, equal to or greater than `b` (signed): the `lcmp` instruction. -/
def lcmpVal (a b : I64) : I32 :=
  bif a.slt b then 4294967295#32 else bif decide (a = b) then 0#32 else 1#32

/-- Array index check: `0 ≤ i < n` for a signed `i`. -/
def inBounds (i : I32) (n : Nat) : Bool := !i.slt 0#32 && decide (i.toNat < n)

/-- Narrowing of an `int` to a component, field or return type (JVMS §6.5 `bastore`, `castore`,
    `sastore`, `putfield`, `ireturn`): truncation to the type; `boolean` keeps bit 0. -/
def storeNorm : ElemKind → I32 → I32
  | .bool, v => v &&& 1#32
  | .byte, v => (v.setWidth 8).signExtend 32
  | .char, v => (v.setWidth 16).setWidth 32
  | .short, v => (v.setWidth 16).signExtend 32
  | .int, v => v
  | .float, v => v

/-- The value a field of declared type `t` holds after `v` is stored into it; `none` if `v`
    has the wrong kind (excluded by the verifier). -/
def FTy.store : FTy → Value → Option Value
  | .bool, .int v => some (.int (storeNorm .bool v))
  | .byte, .int v => some (.int (storeNorm .byte v))
  | .char, .int v => some (.int (storeNorm .char v))
  | .short, .int v => some (.int (storeNorm .short v))
  | .int, .int v => some (.int v)
  | .long, .long v => some (.long v)
  | .float, .float v => some (.float v)
  | .double, .double v => some (.double v)
  | .ref, .ref r => some (.ref r)
  | _, _ => none

/-- Pop `n` call arguments (last argument on top). Returns them in declaration order. -/
def splitArgs : Nat → List Value → List Value → Option (List Value × List Value)
  | 0, st, acc => some (acc, st)
  | _+1, [], _ => none
  | n+1, v :: st, acc => splitArgs n st (v :: acc)

/-- Message of the `ArrayIndexOutOfBoundsException` HotSpot raises for index `i` of an array of length `n`. -/
def aioobeMsg (i : I32) (n : Nat) : SysMsg :=
  .text ("Index " ++ toString i.toInt ++ " out of bounds for length " ++ toString n)

/-- Message of the `NegativeArraySizeException` for the requested length `n`. -/
def nasMsg (n : I32) : SysMsg := .text (toString n.toInt)

/-- Message of the `ArithmeticException` for an integer division by zero. -/
def divZeroMsg : SysMsg := .text "/ by zero"

/-! ### Values of declared kinds -/

/-- The Lean type carrying a value of kind `t`. -/
@[reducible] def RetTy.Carrier : RetTy → Type
  | .void => Unit
  | .int => I32
  | .long => I64
  | .float => F32
  | .double => F64
  | .ref => Ref

/-- Check a value against a kind.  Where nothing is expected, a value is dropped: bytecode
    that the JVM accepts never returns one there, but the JVM's linkers of method handles do
    (`MethodHandle.linkToStatic` called for `void`, as `VarHandleGuards.guard_*_V` calls it
    for an access that returns a value), and the JVM then leaves the value unused. -/
def RetTy.proj : (t : RetTy) → Option Value → Option t.Carrier
  | .void, _ => some ()
  | .int, some (.int v) => some v
  | .long, some (.long v) => some v
  | .float, some (.float v) => some v
  | .double, some (.double v) => some v
  | .ref, some (.ref r) => some r
  | _, _ => none

/-- Push a value of kind `t` onto an operand stack (`void`: nothing). -/
def RetTy.pushTo : (t : RetTy) → t.Carrier → List Value → List Value
  | .void, _, st => st
  | .int, v, st => .int v :: st
  | .long, v, st => .long v :: st
  | .float, v, st => .float v :: st
  | .double, v, st => .double v :: st
  | .ref, r, st => .ref r :: st

/-! ### The heap -/

/-- What using the contents of heap object `o` yields when the instruction cannot handle that
    kind of object: unsupported for the objects whose contents the model does not have, and
    stuck (ill-typed) otherwise. -/
def badObj : Option HeapObj → Outcome
  | some (.opaque what) => .unsupported ("use of " ++ what)
  | _ => .stuck

/-- UTF-16 code units of a string (Java's `char` sequence). -/
def utf16 (s : String) : List Nat :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 65536 then [n]
    else [55296 + (n - 65536) / 1024, 56320 + (n - 65536) % 1024]

/-- The `byte[]` contents of a `java.lang.String` with these code units: one byte per unit
    (coder `LATIN1`) if all are below 256, otherwise two bytes per unit, low byte first
    (coder `UTF16`; the byte order of the platforms the model is tested on). -/
def strBytes (units : List Nat) : Array I32 :=
  bif units.all (fun u => decide (u < 256)) then
    (units.map fun u => (BitVec.ofNat 8 u).signExtend 32).toArray
  else
    (units.flatMap fun u =>
      [(BitVec.ofNat 8 (u % 256)).signExtend 32, (BitVec.ofNat 8 (u / 256)).signExtend 32]).toArray

def strCoder (units : List Nat) : I32 :=
  bif units.all (fun u => decide (u < 256)) then 0#32 else 1#32

/-- Code units from the bytes of a `UTF16`-coded string (low byte first). -/
def pairUnits : List Nat → List Nat
  | lo :: hi :: rest => (lo + 256 * hi) :: pairUnits rest
  | _ => []

namespace Heap

/-- Allocate a new `java.lang.String` with these UTF-16 code units (fields `value`, `coder`,
    `hash`, `hashIsZero`, in that order: the layout of `java.lang.String` in the pinned JDK).
    Returns its address. -/
def newStringUnits (h : Heap) (units : List Nat) : Nat × Heap :=
  let h1 := h.alloc (.iarr .byte (strBytes units))
  (h1.size, h1.alloc (.obj Cls.string #[.ref (.addr h.size), .int (strCoder units), .int 0#32, .int 0#32]))

def newString (h : Heap) (s : String) : Nat × Heap := h.newStringUnits (utf16 s)

/-- The interned `String` with these contents: the same object every time. -/
def internUnits (h : Heap) (units : List Nat) : Nat × Heap :=
  match h.strings.lookup units with
  | some a => (a, h)
  | none =>
    let p := h.newStringUnits units
    (p.1, { p.2 with strings := (units, p.1) :: p.2.strings })

/-- The interned `String` with contents `s` (`ldc`, JVMS §5.1). -/
def intern (h : Heap) (s : String) : Nat × Heap := h.internUnits (utf16 s)

/-- UTF-16 code units of the `java.lang.String` object at `a`. -/
def strUnits? (h : Heap) (a : Nat) : Option (List Nat) :=
  match h.get? a with
  | some (.obj c fs) =>
    bif decide (c = Cls.string) then
      (match (fs[0]? : Option Value), (fs[1]? : Option Value) with
       | some (.ref (.addr va)), some (.int coder) =>
         (match h.get? va with
          | some (.iarr .byte data) =>
            some (bif decide (coder = 0#32) then data.toList.map (fun b => b.toNat % 256)
                  else pairUnits (data.toList.map fun b => b.toNat % 256))
          | _ => none)
       | _, _ => none)
    else none
  | _ => none

/-- The class-loader object of loader number `k`: `null` for the bootstrap loader, otherwise
    an object of which the model only has the identity. -/
def loaderObj (h : Heap) (k : Nat) : Ref × Heap :=
  bif decide (k = 0) then (.null, h)
  else (.addr (h.singleton ("class loader " ++ toString k) (.opaque "a class loader object")).1,
        (h.singleton ("class loader " ++ toString k) (.opaque "a class loader object")).2)

/-- The `java.lang.Module` object of the module called `name` (identity only). -/
def moduleObj (h : Heap) (name : String) : Nat × Heap :=
  h.singleton ("module " ++ name) (.opaque "a java.lang.Module object")

/-- The `java.lang.Class` object of type `t`: the same object every time.  When the JVM
    creates it, it sets the fields `componentType`, `modifiers`, `primitive`, `classLoader`
    and `module` (the constructor of `java.lang.Class` documents this); the other fields
    start out as in any new object. -/
def mirror (T : ClassTable) (h : Heap) (t : Ty) : Nat × Heap :=
  match h.mirrors.lookup t with
  | some a => (a, h)
  | none =>
    let comp : Ref × Heap :=
      match t with
      | .arr e => (.addr (mirror T h e).1, (mirror T h e).2)
      | _ => (.null, h)
    let ldr := comp.2.loaderObj (T.loaderOf t)
    let mdl := ldr.2.moduleObj (T.moduleOf t)
    let fs := T.fieldsOf Cls.class_
    let fs := T.setField Cls.class_ fs "componentType" (.ref comp.1)
    let fs := T.setField Cls.class_ fs "modifiers" (.int (BitVec.ofNat 32 (T.modifiersOf t)))
    let fs := T.setField Cls.class_ fs "primitive" (.int (bif t.isPrimitive then 1#32 else 0#32))
    let fs := T.setField Cls.class_ fs "classLoader" (.ref ldr.1)
    let fs := T.setField Cls.class_ fs "module" (.ref (.addr mdl.1))
    (mdl.2.size, { mdl.2.alloc (.obj Cls.class_ fs) with mirrors := (t, mdl.2.size) :: mdl.2.mirrors })

/-- Run-time type of the object at `a`, if the model knows it. -/
def tyOf? (h : Heap) (a : Nat) : Option Ty :=
  match h.get? a with
  | some (.iarr k _) => some (.arr (.prim k))
  | some (.larr false _) => some (.arr .long)
  | some (.larr true _) => some (.arr .double)
  | some (.rarr e _) => some (.arr e)
  | some (.obj c _) => some (.cls c)
  | _ => none

end Heap

/-- Case distinction on a reference: `null`, or the address of an object. -/
def Ref.withAddr {β : Type} (r : Ref) (onNull : β) (k : Nat → β) : β :=
  match r with
  | .null => onNull
  | .addr a => k a

namespace Heap

/-- Dereference `r` as an array with 32-bit storage whose kind satisfies `ok`. -/
def withIArr {β : Type} (h : Heap) (r : Ref) (ok : ElemKind → Bool) (onNull : β) (onBad : Outcome → β)
    (k : Nat → ElemKind → Array I32 → β) : β :=
  match r with
  | .null => onNull
  | .addr a =>
    match h.get? a with
    | some (.iarr kind data) => bif ok kind then k a kind data else onBad .stuck
    | o => onBad (badObj o)

/-- Dereference `r` as a `long[]` (`dbl = false`) or a `double[]` (`dbl = true`). -/
def withLArr {β : Type} (h : Heap) (r : Ref) (dbl : Bool) (onNull : β) (onBad : Outcome → β)
    (k : Nat → Array I64 → β) : β :=
  match r with
  | .null => onNull
  | .addr a =>
    match h.get? a with
    | some (.larr d data) => bif decide (d = dbl) then k a data else onBad .stuck
    | o => onBad (badObj o)

/-- Dereference `r` as an array of references. -/
def withRArr {β : Type} (h : Heap) (r : Ref) (onNull : β) (onBad : Outcome → β)
    (k : Nat → Ty → Array Ref → β) : β :=
  match r with
  | .null => onNull
  | .addr a =>
    match h.get? a with
    | some (.rarr e data) => k a e data
    | o => onBad (badObj o)

/-- Length of the array `r` refers to. -/
def withArrLen {β : Type} (h : Heap) (r : Ref) (onNull : β) (onBad : Outcome → β) (k : Nat → β) : β :=
  match r with
  | .null => onNull
  | .addr a =>
    match h.get? a with
    | some (.iarr _ data) => k data.size
    | some (.larr _ data) => k data.size
    | some (.rarr _ data) => k data.size
    | o => onBad (badObj o)

/-- Dereference `r` as an instance of a class. -/
def withObj {β : Type} (h : Heap) (r : Ref) (onNull : β) (onBad : Outcome → β)
    (k : Nat → Nat → Array Value → β) : β :=
  match r with
  | .null => onNull
  | .addr a =>
    match h.get? a with
    | some (.obj c fs) => k a c fs
    | o => onBad (badObj o)

/-- Read instance field `idx` of `r` as a value of kind `t`. -/
def withField {β : Type} (h : Heap) (r : Ref) (idx : Nat) (t : RetTy) (onNull : β) (onBad : Outcome → β)
    (k : t.Carrier → β) : β :=
  h.withObj r onNull onBad fun _ _ fs =>
    match t.proj fs[idx]? with
    | some x => k x
    | none => onBad .stuck

/-- The static fields of class `c` (whose initialisation has started). -/
def withStatics {β : Type} (h : Heap) (c : Nat) (onBad : Outcome → β) (k : Array Value → β) : β :=
  match h.staticsOf? c with
  | some vs => k vs
  | none => onBad .stuck

/-- Read static field `idx` of class `c` as a value of kind `t`. -/
def withStatic {β : Type} (h : Heap) (c idx : Nat) (t : RetTy) (onBad : Outcome → β) (k : t.Carrier → β) : β :=
  h.withStatics c onBad fun vs =>
    match t.proj vs[idx]? with
    | some x => k x
    | none => onBad .stuck

/-- The detail message of the `ClassCastException` for casting the object `r` refers to to `t`. -/
def castMsgAt (h : Heap) (P : Program) (r : Ref) (t : Ty) : SysMsg :=
  match r with
  | .addr a => (match h.tyOf? a with | some s => P.classes.castMsg s t | none => .opaque)
  | .null => .opaque

/-- The detail message of the `ArrayStoreException` for storing the object `r` refers to. -/
def storeMsgAt (h : Heap) (P : Program) (r : Ref) : SysMsg :=
  match r with
  | .addr a => (match h.tyOf? a with | some s => P.classes.storeMsg s | none => .opaque)
  | .null => .opaque

/-- Is the object `r` refers to assignable to type `t` (JVMS §6.5 `instanceof`)?
    `nullOk` is the answer for `null`. -/
def withAssignable {β : Type} (h : Heap) (P : Program) (r : Ref) (t : Ty) (nullOk : Bool) (onBad : Outcome → β)
    (k : Bool → β) : β :=
  match r with
  | .null => k nullOk
  | .addr a =>
    match h.tyOf? a with
    | some s => k (P.subTy s t)
    | none => onBad (badObj (h.get? a))

/-- Allocate the arrays of `multianewarray`: an array of type `t` with `counts.head` elements,
    each (if more counts follow and the array is not empty) a freshly allocated sub-array. -/
def allocMulti : Ty → List Nat → Heap → Ref × Heap
  | .arr (.prim k), [n], h => (.addr h.size, h.alloc (.iarr k (Array.replicate n 0#32)))
  | .arr .long, [n], h => (.addr h.size, h.alloc (.larr false (Array.replicate n 0#64)))
  | .arr .double, [n], h => (.addr h.size, h.alloc (.larr true (Array.replicate n 0#64)))
  | .arr e, [n], h => (.addr h.size, h.alloc (.rarr e (Array.replicate n .null)))
  | .arr e, n :: rest, h =>
    let step := fun (acc : Array Ref × Heap) (_ : Nat) =>
      let p := allocMulti e rest acc.2
      (acc.1.push p.1, p.2)
    let filled := (List.range n).foldl step (#[], h)
    (.addr filled.2.size, filled.2.alloc (.rarr e filled.1))
  | _, _, h => (.null, h)

end Heap

def isIntKind : ElemKind → Bool
  | .int => true
  | _ => false
/-- `baload`/`bastore` operate on both `byte[]` and `boolean[]` (JVMS §6.5). -/
def isByteKind : ElemKind → Bool
  | .byte => true
  | .bool => true
  | _ => false
def isCharKind : ElemKind → Bool
  | .char => true
  | _ => false
def isShortKind : ElemKind → Bool
  | .short => true
  | _ => false
def isFloatKind : ElemKind → Bool
  | .float => true
  | _ => false

/-- `<t>aload` for arrays loaded as `int`. -/
def arrLoad (ok : ElemKind → Bool) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .int i :: .ref r :: st =>
    h.withIArr r ok (.sys .nullPointer .none h) (fun o => .done o) fun _ _ data =>
      bif inBounds i data.size then .next (fr.advance (.int (data.getD i.toNat 0#32) :: st)) h
      else .sys .arrayIndex (aioobeMsg i data.size) h
  | _ => .done .stuck

/-- `<t>astore` for arrays loaded as `int`. -/
def arrStore (ok : ElemKind → Bool) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .int v :: .int i :: .ref r :: st =>
    h.withIArr r ok (.sys .nullPointer .none h) (fun o => .done o) fun a k data =>
      bif inBounds i data.size then
        .next (fr.advance st) (h.put a (.iarr k (data.setIfInBounds i.toNat (storeNorm k v))))
      else .sys .arrayIndex (aioobeMsg i data.size) h
  | _ => .done .stuck

def ibin (f : I32 → I32 → I32) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .int b :: .int a :: st => .next (fr.advance (.int (f a b) :: st)) h
  | _ => .done .stuck

def lbin (f : I64 → I64 → I64) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .long b :: .long a :: st => .next (fr.advance (.long (f a b) :: st)) h
  | _ => .done .stuck

/-- Long shifts take an `int` shift count. -/
def lshift (f : I64 → I32 → I64) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .int b :: .long a :: st => .next (fr.advance (.long (f a b) :: st)) h
  | _ => .done .stuck

def iun (f : I32 → Value) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .int a :: st => .next (fr.advance (f a :: st)) h
  | _ => .done .stuck

def lun (f : I64 → Value) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .long a :: st => .next (fr.advance (f a :: st)) h
  | _ => .done .stuck

def fbin (f : F32 → F32 → F32) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .float b :: .float a :: st => .next (fr.advance (.float (f a b) :: st)) h
  | _ => .done .stuck

def dbin (f : F64 → F64 → F64) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .double b :: .double a :: st => .next (fr.advance (.double (f a b) :: st)) h
  | _ => .done .stuck

def fun_ (f : F32 → Value) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .float a :: st => .next (fr.advance (f a :: st)) h
  | _ => .done .stuck

def dun (f : F64 → Value) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .double a :: st => .next (fr.advance (f a :: st)) h
  | _ => .done .stuck

def stackOp (st : Option (List Value)) (fr : Frame) (h : Heap) : StepResult :=
  match st with
  | some st => .next (fr.advance st) h
  | none => .done .stuck

/-- Branch to `t` if `b`, else fall through; operand stack becomes `st`. -/
def branch (b : Bool) (t : Nat) (st : List Value) (fr : Frame) (h : Heap) : StepResult :=
  bif b then .next (fr.jump t st) h else .next (fr.advance st) h

def switchStep (v : I32) (st : List Value) (fr : Frame) (h : Heap) : List (I32 × Nat) → Nat → StepResult
  | [], d => .next (fr.jump d st) h
  | (c, t) :: rest, d => bif decide (v = c) then .next (fr.jump t st) h else switchStep v st fr h rest d

/-- A call instruction: pop `n` values (receiver included) and issue the call. -/
def callStep (t : Target) (n : Nat) (ret : RetTy) (fr : Frame) (h : Heap) : StepResult :=
  match splitArgs n fr.stack [] with
  | some (args, st) => .call t args ret (fr.advance st) h
  | none => .done .stuck

/-- The `int`s among call-style popped values, if all of them are. -/
def intsOf : List Value → Option (List I32)
  | [] => some []
  | .int v :: vs =>
    (match intsOf vs with
     | some l => some (v :: l)
     | none => none)
  | _ => none

/-- `onNeg c` for the first negative count `c`, else `ok ()` (a function, so that it is only
    computed when all counts are valid). -/
def negOr {β : Type} (onNeg : I32 → β) (ok : Unit → β) : List I32 → β
  | [] => ok ()
  | c :: cs => bif c.slt 0#32 then onNeg c else negOr onNeg ok cs

/-! ### One instruction -/

def stepInstr (P : Program) (i : Instr) (fr : Frame) (h : Heap) : StepResult :=
  match i with
  | .nop => .next (fr.advance fr.stack) h
  -- constants
  | .aconst_null => .next (fr.advance (.ref .null :: fr.stack)) h
  | .iconst v => .next (fr.advance (.int v :: fr.stack)) h
  | .lconst v => .next (fr.advance (.long v :: fr.stack)) h
  | .fconst v => .next (fr.advance (.float v :: fr.stack)) h
  | .dconst v => .next (fr.advance (.double v :: fr.stack)) h
  | .ldc_str s => .next (fr.advance (.ref (.addr (h.intern s).1) :: fr.stack)) (h.intern s).2
  | .ldc_units us => .next (fr.advance (.ref (.addr (h.internUnits us).1) :: fr.stack)) (h.internUnits us).2
  | .ldc_class t => .next (fr.advance (.ref (.addr (h.mirror P.classes t).1) :: fr.stack)) (h.mirror P.classes t).2
  -- locals
  | .iload n =>
    match getLocal fr.locals n with
    | .int v => .next (fr.advance (.int v :: fr.stack)) h
    | _ => .done .stuck
  | .lload n =>
    match getLocal fr.locals n with
    | .long v => .next (fr.advance (.long v :: fr.stack)) h
    | _ => .done .stuck
  | .fload n =>
    match getLocal fr.locals n with
    | .float v => .next (fr.advance (.float v :: fr.stack)) h
    | _ => .done .stuck
  | .dload n =>
    match getLocal fr.locals n with
    | .double v => .next (fr.advance (.double v :: fr.stack)) h
    | _ => .done .stuck
  | .aload n =>
    match getLocal fr.locals n with
    | .ref r => .next (fr.advance (.ref r :: fr.stack)) h
    | _ => .done .stuck
  | .istore n =>
    match fr.stack with
    | .int v :: st => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.int v), stack := st } h
    | _ => .done .stuck
  | .lstore n =>
    match fr.stack with
    | .long v :: st => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.long v), stack := st } h
    | _ => .done .stuck
  | .fstore n =>
    match fr.stack with
    | .float v :: st => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.float v), stack := st } h
    | _ => .done .stuck
  | .dstore n =>
    match fr.stack with
    | .double v :: st => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.double v), stack := st } h
    | _ => .done .stuck
  | .astore n =>
    match fr.stack with
    | .ref r :: st => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.ref r), stack := st } h
    | _ => .done .stuck
  | .iinc n c =>
    match getLocal fr.locals n with
    | .int v => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.int (v + c)), stack := fr.stack } h
    | _ => .done .stuck
  -- operand stack (JVMS forms depend on the computational category)
  | .pop =>
    stackOp (match fr.stack with
      | v :: st => bif v.isCat2 then none else some st
      | _ => none) fr h
  | .pop2 =>
    stackOp (match fr.stack with
      | v1 :: st =>
        bif v1.isCat2 then some st else
        match st with
        | v2 :: st' => bif v2.isCat2 then none else some st'
        | _ => none
      | _ => none) fr h
  | .dup =>
    stackOp (match fr.stack with
      | v :: st => bif v.isCat2 then none else some (v :: v :: st)
      | _ => none) fr h
  | .dup_x1 =>
    stackOp (match fr.stack with
      | v1 :: v2 :: st => bif v1.isCat2 || v2.isCat2 then none else some (v1 :: v2 :: v1 :: st)
      | _ => none) fr h
  | .dup_x2 =>
    stackOp (match fr.stack with
      | v1 :: v2 :: st =>
        bif v1.isCat2 then none else
        bif v2.isCat2 then some (v1 :: v2 :: v1 :: st) else
        match st with
        | v3 :: st' => bif v3.isCat2 then none else some (v1 :: v2 :: v3 :: v1 :: st')
        | _ => none
      | _ => none) fr h
  | .dup2 =>
    stackOp (match fr.stack with
      | v1 :: st =>
        bif v1.isCat2 then some (v1 :: v1 :: st) else
        match st with
        | v2 :: st' => bif v2.isCat2 then none else some (v1 :: v2 :: v1 :: v2 :: st')
        | _ => none
      | _ => none) fr h
  | .dup2_x1 =>
    stackOp (match fr.stack with
      | v1 :: v2 :: st =>
        bif v1.isCat2 then (bif v2.isCat2 then none else some (v1 :: v2 :: v1 :: st)) else
        bif v2.isCat2 then none else
        match st with
        | v3 :: st' => bif v3.isCat2 then none else some (v1 :: v2 :: v3 :: v1 :: v2 :: st')
        | _ => none
      | _ => none) fr h
  | .dup2_x2 =>
    stackOp (match fr.stack with
      | v1 :: v2 :: st =>
        bif v1.isCat2 then
          (bif v2.isCat2 then some (v1 :: v2 :: v1 :: st) else
           match st with
           | v3 :: st' => bif v3.isCat2 then none else some (v1 :: v2 :: v3 :: v1 :: st')
           | _ => none)
        else bif v2.isCat2 then none else
          match st with
          | v3 :: st' =>
            bif v3.isCat2 then some (v1 :: v2 :: v3 :: v1 :: v2 :: st') else
            match st' with
            | v4 :: st'' => bif v4.isCat2 then none else some (v1 :: v2 :: v3 :: v4 :: v1 :: v2 :: st'')
            | _ => none
          | _ => none
      | _ => none) fr h
  | .swap =>
    stackOp (match fr.stack with
      | v1 :: v2 :: st => bif v1.isCat2 || v2.isCat2 then none else some (v2 :: v1 :: st)
      | _ => none) fr h
  -- int arithmetic (JLS §15.17-15.22: two's complement, wrapping)
  | .iadd => ibin (fun a b => a + b) fr h
  | .isub => ibin (fun a b => a - b) fr h
  | .imul => ibin (fun a b => a * b) fr h
  | .idiv =>
    match fr.stack with
    | .int b :: .int a :: st =>
      bif decide (b = 0#32) then .sys .arithmetic divZeroMsg h
      else .next (fr.advance (.int (a.sdiv b) :: st)) h
    | _ => .done .stuck
  | .irem =>
    match fr.stack with
    | .int b :: .int a :: st =>
      bif decide (b = 0#32) then .sys .arithmetic divZeroMsg h
      else .next (fr.advance (.int (a.srem b) :: st)) h
    | _ => .done .stuck
  | .ineg => iun (fun a => .int (-a)) fr h
  | .ishl => ibin (fun a b => a <<< (b &&& 31#32)) fr h
  | .ishr => ibin (fun a b => a.sshiftRight (b &&& 31#32).toNat) fr h
  | .iushr => ibin (fun a b => a >>> (b &&& 31#32)) fr h
  | .iand => ibin (fun a b => a &&& b) fr h
  | .ior => ibin (fun a b => a ||| b) fr h
  | .ixor => ibin (fun a b => a ^^^ b) fr h
  -- long arithmetic
  | .ladd => lbin (fun a b => a + b) fr h
  | .lsub => lbin (fun a b => a - b) fr h
  | .lmul => lbin (fun a b => a * b) fr h
  | .ldiv =>
    match fr.stack with
    | .long b :: .long a :: st =>
      bif decide (b = 0#64) then .sys .arithmetic divZeroMsg h
      else .next (fr.advance (.long (a.sdiv b) :: st)) h
    | _ => .done .stuck
  | .lrem =>
    match fr.stack with
    | .long b :: .long a :: st =>
      bif decide (b = 0#64) then .sys .arithmetic divZeroMsg h
      else .next (fr.advance (.long (a.srem b) :: st)) h
    | _ => .done .stuck
  | .lneg => lun (fun a => .long (-a)) fr h
  | .lshl => lshift (fun a b => a <<< (b &&& 63#32)) fr h
  | .lshr => lshift (fun a b => a.sshiftRight (b &&& 63#32).toNat) fr h
  | .lushr => lshift (fun a b => a >>> (b &&& 63#32)) fr h
  | .land => lbin (fun a b => a &&& b) fr h
  | .lor => lbin (fun a b => a ||| b) fr h
  | .lxor => lbin (fun a b => a ^^^ b) fr h
  -- float and double arithmetic (IEEE 754, round to nearest; never throws)
  | .fadd => fbin F32.add fr h
  | .fsub => fbin F32.sub fr h
  | .fmul => fbin F32.mul fr h
  | .fdiv => fbin F32.div fr h
  | .frem => fbin F32.rem fr h
  | .fneg => fun_ (fun a => .float (F32.neg a)) fr h
  | .dadd => dbin F64.add fr h
  | .dsub => dbin F64.sub fr h
  | .dmul => dbin F64.mul fr h
  | .ddiv => dbin F64.div fr h
  | .drem => dbin F64.rem fr h
  | .dneg => dun (fun a => .double (F64.neg a)) fr h
  -- conversions
  | .i2f => iun (fun a => .float (F32.ofI32 a)) fr h
  | .i2d => iun (fun a => .double (F64.ofI32 a)) fr h
  | .l2f => lun (fun a => .float (F32.ofI64 a)) fr h
  | .l2d => lun (fun a => .double (F64.ofI64 a)) fr h
  | .f2i => fun_ (fun a => .int (F32.toI32 a)) fr h
  | .f2l => fun_ (fun a => .long (F32.toI64 a)) fr h
  | .f2d => fun_ (fun a => .double (F32.toF64 a)) fr h
  | .d2i => dun (fun a => .int (F64.toI32 a)) fr h
  | .d2l => dun (fun a => .long (F64.toI64 a)) fr h
  | .d2f => dun (fun a => .float (F64.toF32 a)) fr h
  | .fcmpl =>
    match fr.stack with
    | .float b :: .float a :: st => .next (fr.advance (.int (F32.cmpl a b) :: st)) h
    | _ => .done .stuck
  | .fcmpg =>
    match fr.stack with
    | .float b :: .float a :: st => .next (fr.advance (.int (F32.cmpg a b) :: st)) h
    | _ => .done .stuck
  | .dcmpl =>
    match fr.stack with
    | .double b :: .double a :: st => .next (fr.advance (.int (F64.cmpl a b) :: st)) h
    | _ => .done .stuck
  | .dcmpg =>
    match fr.stack with
    | .double b :: .double a :: st => .next (fr.advance (.int (F64.cmpg a b) :: st)) h
    | _ => .done .stuck
  | .i2l => iun (fun a => .long (a.signExtend 64)) fr h
  | .l2i => lun (fun a => .int (a.setWidth 32)) fr h
  | .i2b => iun (fun a => .int ((a.setWidth 8).signExtend 32)) fr h
  | .i2c => iun (fun a => .int ((a.setWidth 16).setWidth 32)) fr h
  | .i2s => iun (fun a => .int ((a.setWidth 16).signExtend 32)) fr h
  | .lcmp =>
    match fr.stack with
    | .long b :: .long a :: st => .next (fr.advance (.int (lcmpVal a b) :: st)) h
    | _ => .done .stuck
  -- control flow
  | .if_ c t =>
    match fr.stack with
    | .int a :: st => branch (c.eval a 0#32) t st fr h
    | _ => .done .stuck
  | .if_icmp c t =>
    match fr.stack with
    | .int b :: .int a :: st => branch (c.eval a b) t st fr h
    | _ => .done .stuck
  | .if_acmp eq t =>
    match fr.stack with
    | .ref b :: .ref a :: st => branch (bif eq then decide (a = b) else !decide (a = b)) t st fr h
    | _ => .done .stuck
  | .ifnull t =>
    match fr.stack with
    | .ref a :: st => branch (decide (a = .null)) t st fr h
    | _ => .done .stuck
  | .ifnonnull t =>
    match fr.stack with
    | .ref a :: st => branch (!decide (a = .null)) t st fr h
    | _ => .done .stuck
  | .goto t => .next (fr.jump t fr.stack) h
  | .tableswitch cases d =>
    match fr.stack with
    | .int v :: st => switchStep v st fr h cases d
    | _ => .done .stuck
  | .lookupswitch cases d =>
    match fr.stack with
    | .int v :: st => switchStep v st fr h cases d
    | _ => .done .stuck
  -- returns
  | .ireturn k =>
    -- JVMS §6.5 ireturn: a method declared to return boolean, byte, char or short
    -- returns the value narrowed to that type
    match fr.stack with
    | .int v :: _ => .done (.returned (some (.int (storeNorm k v))) h)
    | _ => .done .stuck
  | .lreturn =>
    match fr.stack with
    | .long v :: _ => .done (.returned (some (.long v)) h)
    | _ => .done .stuck
  | .freturn =>
    match fr.stack with
    | .float v :: _ => .done (.returned (some (.float v)) h)
    | _ => .done .stuck
  | .dreturn =>
    match fr.stack with
    | .double v :: _ => .done (.returned (some (.double v)) h)
    | _ => .done .stuck
  | .areturn =>
    match fr.stack with
    | .ref r :: _ => .done (.returned (some (.ref r)) h)
    | _ => .done .stuck
  | .return_ => .done (.returned none h)
  -- fields
  | .getstatic c idx t =>
    .init c h fun h' =>
      h'.withStatic c idx t (fun o => .done o) fun x => .next (fr.advance (t.pushTo x fr.stack)) h'
  | .putstatic c idx t =>
    match fr.stack with
    | v :: st =>
      match t.store v with
      | some v' =>
        .init c h fun h' =>
          h'.withStatics c (fun o => .done o) fun vs =>
            .next (fr.advance st) (h'.setStatics c (vs.setIfInBounds idx v'))
      | none => .done .stuck
    | _ => .done .stuck
  | .getfield idx t =>
    match fr.stack with
    | .ref r :: st =>
      h.withField r idx t (.sys .nullPointer .none h) (fun o => .done o) fun x =>
        .next (fr.advance (t.pushTo x st)) h
    | _ => .done .stuck
  | .putfield idx t =>
    match fr.stack with
    | v :: .ref r :: st =>
      match t.store v with
      | some v' =>
        h.withObj r (.sys .nullPointer .none h) (fun o => .done o) fun a c fs =>
          .next (fr.advance st) (h.put a (.obj c (fs.setIfInBounds idx v')))
      | none => .done .stuck
    | _ => .done .stuck
  -- calls
  | .invokestatic c g nargs ret => callStep (.static c g) nargs ret fr h
  | .invokespecial g nargs ret => callStep (.special g) (nargs + 1) ret fr h
  | .invokevirtual g nargs ret => callStep (.virtual g) (nargs + 1) ret fr h
  | .invokeinterface iface g nargs ret => callStep (.interface iface g) (nargs + 1) ret fr h
  -- objects
  | .new c =>
    .init c h fun h' =>
      .next (fr.advance (.ref (.addr h'.size) :: fr.stack)) (h'.alloc (.obj c (P.fieldsOf c)))
  | .checkcast t =>
    -- `null` passes every cast
    match fr.stack with
    | .ref r :: st =>
      h.withAssignable P r t true (fun o => .done o) fun ok =>
        bif ok then .next (fr.advance (.ref r :: st)) h else .sys .classCast (h.castMsgAt P r t) h
    | _ => .done .stuck
  | .instanceof t =>
    -- `null` is an instance of nothing
    match fr.stack with
    | .ref r :: st =>
      h.withAssignable P r t false (fun o => .done o) fun ok =>
        .next (fr.advance (.int (bif ok then 1#32 else 0#32) :: st)) h
    | _ => .done .stuck
  | .athrow =>
    match fr.stack with
    | .ref r :: _ =>
      h.withObj r (.sys .nullPointer .none h) (fun o => .done o) fun a _ _ => .raise a h
    | _ => .done .stuck
  -- Monitors (JVMS §6.5).  The model has one thread, so entering never blocks; the entry
  -- count is kept because leaving a monitor the thread does not own is an error, as are
  -- `Object.wait` and `Object.notify` then.
  | .monitorenter =>
    match fr.stack with
    | .ref r :: st => r.withAddr (.sys .nullPointer .none h) fun a => .next (fr.advance st) (h.lock a)
    | _ => .done .stuck
  | .monitorexit =>
    match fr.stack with
    | .ref r :: st =>
      r.withAddr (.sys .nullPointer .none h) fun a =>
        bif decide (h.lockCount a = 0) then .sys .illegalMonitorState .none h
        else .next (fr.advance st) (h.unlock a)
    | _ => .done .stuck
  -- arrays
  | .newarray k =>
    match fr.stack with
    | .int n :: st =>
      bif n.slt 0#32 then .sys .negativeArraySize (nasMsg n) h
      else .next (fr.advance (.ref (.addr h.size) :: st)) (h.alloc (.iarr k (Array.replicate n.toNat 0#32)))
    | _ => .done .stuck
  | .newarray_long =>
    match fr.stack with
    | .int n :: st =>
      bif n.slt 0#32 then .sys .negativeArraySize (nasMsg n) h
      else .next (fr.advance (.ref (.addr h.size) :: st)) (h.alloc (.larr false (Array.replicate n.toNat 0#64)))
    | _ => .done .stuck
  | .newarray_double =>
    match fr.stack with
    | .int n :: st =>
      bif n.slt 0#32 then .sys .negativeArraySize (nasMsg n) h
      else .next (fr.advance (.ref (.addr h.size) :: st)) (h.alloc (.larr true (Array.replicate n.toNat 0#64)))
    | _ => .done .stuck
  | .anewarray e =>
    match fr.stack with
    | .int n :: st =>
      bif n.slt 0#32 then .sys .negativeArraySize (nasMsg n) h
      else .next (fr.advance (.ref (.addr h.size) :: st)) (h.alloc (.rarr e (Array.replicate n.toNat .null)))
    | _ => .done .stuck
  | .multianewarray t dims =>
    -- the counts are checked in order, first dimension first (JVMS §6.5)
    match splitArgs dims fr.stack [] with
    | some (cs, st) =>
      (match intsOf cs with
       | some counts =>
         negOr (fun c => .sys .negativeArraySize (nasMsg c) h)
           (fun _ => .next (fr.advance (.ref (h.allocMulti t (counts.map fun c => c.toNat)).1 :: st))
             (h.allocMulti t (counts.map fun c => c.toNat)).2) counts
       | none => .done .stuck)
    | none => .done .stuck
  | .arraylength =>
    match fr.stack with
    | .ref r :: st =>
      h.withArrLen r (.sys .nullPointer .none h) (fun o => .done o) fun n =>
        .next (fr.advance (.int (BitVec.ofNat 32 n) :: st)) h
    | _ => .done .stuck
  | .iaload => arrLoad isIntKind fr h
  | .baload => arrLoad isByteKind fr h
  | .caload => arrLoad isCharKind fr h
  | .saload => arrLoad isShortKind fr h
  | .laload =>
    match fr.stack with
    | .int i :: .ref r :: st =>
      h.withLArr r false (.sys .nullPointer .none h) (fun o => .done o) fun _ data =>
        bif inBounds i data.size then .next (fr.advance (.long (data.getD i.toNat 0#64) :: st)) h
        else .sys .arrayIndex (aioobeMsg i data.size) h
    | _ => .done .stuck
  | .daload =>
    match fr.stack with
    | .int i :: .ref r :: st =>
      h.withLArr r true (.sys .nullPointer .none h) (fun o => .done o) fun _ data =>
        bif inBounds i data.size then .next (fr.advance (.double (data.getD i.toNat 0#64) :: st)) h
        else .sys .arrayIndex (aioobeMsg i data.size) h
    | _ => .done .stuck
  | .faload =>
    match fr.stack with
    | .int i :: .ref r :: st =>
      h.withIArr r isFloatKind (.sys .nullPointer .none h) (fun o => .done o) fun _ _ data =>
        bif inBounds i data.size then .next (fr.advance (.float (data.getD i.toNat 0#32) :: st)) h
        else .sys .arrayIndex (aioobeMsg i data.size) h
    | _ => .done .stuck
  | .aaload =>
    match fr.stack with
    | .int i :: .ref r :: st =>
      h.withRArr r (.sys .nullPointer .none h) (fun o => .done o) fun _ _ data =>
        bif inBounds i data.size then .next (fr.advance (.ref (data.getD i.toNat .null) :: st)) h
        else .sys .arrayIndex (aioobeMsg i data.size) h
    | _ => .done .stuck
  | .iastore => arrStore isIntKind fr h
  | .bastore => arrStore isByteKind fr h
  | .castore => arrStore isCharKind fr h
  | .sastore => arrStore isShortKind fr h
  | .lastore =>
    match fr.stack with
    | .long v :: .int i :: .ref r :: st =>
      h.withLArr r false (.sys .nullPointer .none h) (fun o => .done o) fun a data =>
        bif inBounds i data.size then
          .next (fr.advance st) (h.put a (.larr false (data.setIfInBounds i.toNat v)))
        else .sys .arrayIndex (aioobeMsg i data.size) h
    | _ => .done .stuck
  | .dastore =>
    match fr.stack with
    | .double v :: .int i :: .ref r :: st =>
      h.withLArr r true (.sys .nullPointer .none h) (fun o => .done o) fun a data =>
        bif inBounds i data.size then
          .next (fr.advance st) (h.put a (.larr true (data.setIfInBounds i.toNat v)))
        else .sys .arrayIndex (aioobeMsg i data.size) h
    | _ => .done .stuck
  | .fastore =>
    match fr.stack with
    | .float v :: .int i :: .ref r :: st =>
      h.withIArr r isFloatKind (.sys .nullPointer .none h) (fun o => .done o) fun a k data =>
        bif inBounds i data.size then
          .next (fr.advance st) (h.put a (.iarr k (data.setIfInBounds i.toNat v)))
        else .sys .arrayIndex (aioobeMsg i data.size) h
    | _ => .done .stuck
  | .aastore =>
    -- JVMS §6.5 aastore: null check, bounds check, then the stored value must be assignable
    -- to the array's component type
    match fr.stack with
    | .ref v :: .int i :: .ref r :: st =>
      h.withRArr r (.sys .nullPointer .none h) (fun o => .done o) fun a e data =>
        bif inBounds i data.size then
          h.withAssignable P v e true (fun o => .done o) fun ok =>
            bif ok then .next (fr.advance st) (h.put a (.rarr e (data.setIfInBounds i.toNat v)))
            else .sys .arrayStore (h.storeMsgAt P v) h
        else .sys .arrayIndex (aioobeMsg i data.size) h
    | _ => .done .stuck
  | .unsupported what => .done (.unsupported what)

/-! ### Frames at a call -/

/-- Lay out arguments in the local variable array: a `long` or `double` takes two slots;
    the rest up to `maxLocals` is unassigned. -/
def mkLocals : Nat → List Value → List Value
  | 0, _ => []
  | n+1, [] => .top :: mkLocals n []
  | n+2, .long v :: vs => .long v :: .top :: mkLocals n vs
  | n+2, .double v :: vs => .double v :: .top :: mkLocals n vs
  | n+1, v :: vs => v :: mkLocals n vs

/-- The caller frame after the callee returned `x`. -/
def Frame.pushRet (fr : Frame) (ret : RetTy) (x : ret.Carrier) : Frame :=
  { pc := fr.pc, locals := fr.locals, stack := ret.pushTo x fr.stack }

def entryFrame (m : Method) (args : List Value) : Frame :=
  { pc := 0, locals := mkLocals m.maxLocals args, stack := [] }

end JVM
