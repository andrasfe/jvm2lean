/-
  JVM/Native.lean — methods of the JDK that the model implements directly.

  TRUSTED.  A native method has no bytecode to transcribe; its behaviour is written here
  by hand from its specification (Javadoc, JLS, JVMS) and validated by the same
  differential tests as the instruction semantics.  A few non-native methods are listed
  too ("intrinsics"): their Javadoc fixes the result exactly, and their bytecode asks the
  JVM for something this model does not have (the bit pattern of a NaN, the Java-level
  fields of a `java.lang.Class` object, the class loader).
  Any native method not listed is reported as `Outcome.unsupported`.
-/
import JVM.Semantics
import JVM.Zip

namespace JVM

/-! ### The environment

What a run depends on although neither the program nor the specifications of the JVM and
the JDK determine it: the clock, identity hash codes, results the JDK specifies only up to
an error bound, the bit pattern of a NaN, the settings the launcher passes in.  Nothing is
assumed about it, so a statement proved for every `Env` holds on every machine.  Each
question the program asks is counted in `Heap.asked`, and gets its own answer. -/
/-- A frame of whoever called the program — below its entry point in a stack trace — as the
    JVM describes it in a `java.lang.StackTraceElement`. -/
structure CallerFrame where
  /-- The binary name of the class (`java.lang.Thread`). -/
  declaringClass : String
  methodName : String
  fileName : Option String := none
  /-- −2 for a native method, −1 if unknown. -/
  lineNumber : Int := -1
  classLoaderName : Option String := none
  moduleName : Option String := none
  moduleVersion : Option String := none
  /-- `StackTraceElement.format`: 1 if the class has one of the JDK's class loaders, plus 2 if
      it is in a module of the JDK that cannot be upgraded. -/
  format : Nat := 0

structure Env where
  /-- The answer to question number `k` of kind `what` (`"nanoTime"`, `"Math.sin"`, ...) about
      `args` (the arguments of a `Math` function, as bit patterns; otherwise empty). -/
  answer : Nat → String → List (BitVec 64) → BitVec 64
  /-- The identity hash code of the object at an address. -/
  hash : Nat → BitVec 32
  /-- What `jdk.internal.util.SystemProps.Raw.vmProperties()` returns: key, value, key, value, ... -/
  vmProps : List String
  /-- What `SystemProps.Raw.platformProperties()` returns, by index (`none` is `null`). -/
  platformProps : List (Option String)
  /-- The answer to question number `k` of kind `what` about the text `arg` (UTF-16 code
      units), where the answer is a text: for instance the canonical form of a path name in
      the file system, or the bytes of a file.  `error msg`: the operation fails with an I/O
      error with that message. -/
  text : Nat → String → List Nat → Except (List Nat) (List Nat) := fun _ _ arg => .ok arg
  /-- The bytes the program can read from its standard input, up to the end of the input. -/
  stdin : List Nat := []
  /-- The frames below the program's entry point, innermost first: a stack trace taken on the
      first thread ends with them. -/
  callers : List CallerFrame := []
  /-- The working directory of the process: what a relative path name is relative to. -/
  cwd : String := "/"
  /-- Are names that differ only in the case of their letters names of one file (as on the
      volumes of macOS, unless they are made otherwise)?  One answer for all of the file
      system the program sees. -/
  volumeFolds : Bool := false
  /-- The permissions a new file or directory does not get whoever asks for them (the mask of
      the process, `umask`): 022 unless the process was started otherwise — not for the
      group and for others to write. -/
  umask : Nat := 18
  /-- The environment variables of the process: names and values. -/
  environ : List (String × String) := []

/-- A field as reflection shows it (`java.lang.reflect.Field`): what the class file says. -/
structure FieldMeta where
  name : String
  /-- The field's type; `none` if its class is not part of the program. -/
  ty : Option Ty
  /-- The access flags. -/
  modifiers : Nat
  /-- A final field the JVM does not let reflection write (static, or of a record or hidden class). -/
  trustedFinal : Bool
  /-- The `Signature` attribute, if any. -/
  signature : Option String
  /-- Does the field have a `RuntimeVisibleAnnotations` attribute?  Its bytes refer to the
      class file's constant pool, which the model does not have: the `Field` object gets an
      array of which only the identity is known. -/
  annotated : Bool
deriving Inhabited

/-- A method or constructor as reflection shows it: what the class file says. -/
structure ExecMeta where
  /-- `<init>` for a constructor, `<clinit>` for the static initialiser. -/
  name : String
  /-- The method's id in the program, if the program contains it. -/
  id : Option Nat
  /-- Parameter, return (`void` included) and declared exception types; `none` where the
      type's class is not part of the program. -/
  params : List (Option Ty)
  ret : Option Ty
  exceptions : List (Option Ty)
  /-- The access flags. -/
  modifiers : Nat
  signature : Option String
  /-- Does it have `RuntimeVisibleAnnotations`, `RuntimeVisibleParameterAnnotations`, `AnnotationDefault`? -/
  annotated : Bool
  paramAnnotated : Bool
  hasDefault : Bool
  /-- Is it annotated `@CallerSensitive` (in a class of the boot or platform loader)? -/
  callerSensitive : Bool := false
deriving Inhabited

def ExecMeta.isStatic (e : ExecMeta) : Bool := decide ((e.modifiers / 8) % 2 = 1)
def ExecMeta.isPrivate (e : ExecMeta) : Bool := decide ((e.modifiers / 2) % 2 = 1)
def ExecMeta.isPublic (e : ExecMeta) : Bool := decide (e.modifiers % 2 = 1)

/-- A constant-pool entry of a class file, of the kinds annotations refer to. -/
inductive CpEntry where
  | utf8 (s : String)
  | int (v : Int)
  | long (v : Int)
  /-- A `float`, by its bits. -/
  | float (bits : Nat)
  /-- A `double`, by its bits. -/
  | double (bits : Nat)

/-- A component of a record class, as its `Record` attribute describes it. -/
structure RecordMeta where
  name : String
  /-- The type the descriptor names (`none`: its class is not part of the program). -/
  ty : Option Ty
  /-- The `Signature` attribute of the component. -/
  signature : Option String := none
  annotated : Bool := false
  typeAnnotated : Bool := false

/-- Reflective data about the classes of the program (beyond what executing bytecode needs). -/
structure Meta where
  /-- The method `name:descriptor` that class `c` declares. -/
  declared : Nat → String → Option Nat
  /-- The class that declares class `c` as a member (the outer class of `c`'s own entry in its
      `InnerClasses` attribute, JVMS §4.7.6). -/
  declaring : Nat → Option Nat
  /-- The simple name in that entry (absent for an anonymous class). -/
  simpleName : Nat → Option String
  /-- The `EnclosingMethod` attribute (JVMS §4.7.7) of a local or anonymous class: the
      enclosing class, and name and descriptor of the enclosing method if there is one. -/
  enclosing : Nat → Option (Nat × Option (String × String))
  /-- The fields class `c` declares, in class-file order. -/
  fields : Nat → List FieldMeta
  /-- The methods and constructors class `c` declares, in class-file order (the position is
      the `slot` of the `Method` / `Constructor` object). -/
  execs : Nat → List ExecMeta
  /-- The access flags in the class file of class `c` (not those of its `InnerClasses` entry). -/
  classFlags : Nat → Nat
  /-- The nest host of class `c` (JVMS §5.4.4; `c` itself unless it is a valid member of another
      class's nest); `none` if that class is not part of the program. -/
  nestHost : Nat → Option Nat
  /-- Does module `m` of the run-time image contain the resource named `n` (not a class file)? -/
  imageHas : String → String → Bool
  /-- The contents (in hexadecimal) of the resource named `n` of module `m` of the run-time
      image, for the modules whose resources the translator included. -/
  imageData : String → String → Option String
  /-- The defining loader (0, 1, 2) of the class with this internal name, for a class that the
      loaders can find (in the run-time image or on the class path) but that is not part of
      the translated program. -/
  otherClass : String → Option Nat
  /-- The id of the class with this internal name (`java/lang/reflect/Field`), if it is part of the program. -/
  classNamed : String → Option Nat
  /-- The `SourceFile` attribute of class `c`. -/
  sourceFile : Nat → Option String := fun _ => none
  /-- Is the method `name:descriptor` of class `c` one whose frames the JVM leaves out of
      stack traces (`@Hidden`, in a class of the bootstrap loader)? -/
  hiddenFrame : Nat → String → Bool := fun _ _ => false
  /-- Is the method `name:descriptor` of class `c` native in its class file, with a body in
      the model?  Its frames are those of a native method. -/
  nativeFrame : Nat → String → Bool := fun _ _ => false
  /-- The direct superinterfaces of class `c`, in the order of its class file. -/
  interfaces : Nat → List Nat := fun _ => []
  /-- The `PermittedSubclasses` of a sealed class (an entry is `none` for a class that is not
      part of the program); `none` for a class without the attribute. -/
  permitted : Nat → Option (List (Option Nat)) := fun _ => none
  /-- The components of a record class (a final class with superclass `java.lang.Record` and a
      `Record` attribute: what HotSpot's `InstanceKlass::is_record` asks for); `none` for any
      other class. -/
  recordComponents : Nat → Option (List RecordMeta) := fun _ => none
  /-- The `Signature` attribute of class `c`. -/
  classSignature : Nat → Option String := fun _ => none
  /-- The classes the `InnerClasses` attribute of class `c` lists as its members, in the
      attribute's order (`none`: not part of the program). -/
  memberClasses : Nat → List (Option Nat) := fun _ => []
  /-- The `NestMembers` of a nest host that name it as their host (`none`: not part of the program). -/
  nestMembers : Nat → List (Option Nat) := fun _ => []
  /-- The version of the class file of class `c`: minor * 65536 + major. -/
  classVersion : Nat → Nat := fun _ => 0
  /-- Is class `c` one whose objects wait for a finalizer (HotSpot's `has_finalizer`: the class,
      or the nearest superclass that declares a method `finalize()V`, declares one whose code
      is not the single instruction `return`)?  Only in a program that can ask for a collection
      and makes such objects; in any other no finalizer ever runs. -/
  finalizes : Nat → Bool := fun _ => false
  /-- The classes the program may define at run time (`JVM.Class.runtime`), each with its class
      file cut at the constant-pool entry that holds its name: the bytes before the entry, the
      bytes between one occurrence and the next, the bytes after the last. -/
  definable : List (Nat × List (List Nat)) := []
  /-- For those of them that a run of the program made (learned: `Transcriber.definedClasses`
      — not the proxy classes and the like that the converter generates itself): the classes of
      the program that the class file names — in its constant pool as classes, and in the
      descriptors there.  Such a class was translated for one way of defining it: by one loader,
      hidden or not, in one nest. -/
  refs : List (Nat × List Nat) := []
  /-- ... the group of classes it was learned with: the classes one class loader of the
      program's defined in a run, which name one another (0: by itself) ... -/
  group : List (Nat × Nat) := []
  /-- ... and the name of the file it was learned as (`scripts/learn.py`). -/
  learnedKey : List (Nat × String) := []
  /-- The proxy classes among them: the interfaces a class was generated for (in order), its
      access flags, the class. -/
  proxies : List (List Nat × Nat × Nat) := []
  /-- The module of the classes of a package that the boot loader defines (packages with a
      class in the program; the name with dots). -/
  bootPackage : String → Option String := fun _ => none
  /-- The modules a package of a module is exported to, as the module's descriptor says
      (`some []`: to all; `none`: it is not exported). -/
  exports : String → String → Option (List String) := fun _ _ => none
  /-- The modules a module reads in the JDK's own module graph. -/
  reads : String → List String := fun _ => []
  /-- The bytes of the attributes of class `c` that the JVM hands to the library as they are:
      the run-time visible annotations of `class`, `field <n>`, `exec <n>`, `component <n>`
      (members numbered in class-file order), with ` type` appended for the type annotations,
      ` param` for the parameter annotations, ` default` for an `AnnotationDefault`. -/
  rawAttr : Nat → String → Option (List Nat) := fun _ _ => none
  /-- Entry `i` of the constant pool of class `c` (the entries the annotations refer to). -/
  cpEntry : Nat → Nat → Option CpEntry := fun _ _ => none
  /-- The `MethodParameters` attribute of method number `n` of class `c`: names and access flags. -/
  methodParameters : Nat → Nat → Option (List (Option String × Nat)) := fun _ _ => none
  /-- A constant of the platform the JDK was built for, by `class.field` (the values of
      `sun/nio/fs/UnixConstants`: `O_CREAT`, `ENOENT`, ...). -/
  platformConst : String → Option Int := fun _ => none
  /-- The `LineNumberTable` of the method `name:descriptor` of class `c`, for the model's
      instruction indices: index, line, index, line, ... (each line from its index up to the
      next index; indices ascending). -/
  lines : Nat → String → List Nat := fun _ _ => []
  /-- The bytecode indices of the method `name:descriptor` of class `c`, for the model's
      instruction indices: index, bytecode index, ... (the converter's, for the classes that
      are not the JDK's; an instruction the model adds has none). -/
  bcis : Nat → String → List Nat := fun _ _ => []

/-- One more question has been asked. -/
def Heap.ask (h : Heap) : Heap := { h with asked := h.asked + 1 }

/-- A question asked, in the log (`Heap.log`, which the model never reads). -/
def Heap.note (h : Heap) (q : Question) : Heap := { h with log := q :: h.log }

/-- The environment's answer to the next question, of kind `what` about `args`: asked, logged and
    counted. -/
def Heap.answer (h : Heap) (env : Env) (what : String) (args : List (BitVec 64)) : BitVec 64 × Heap :=
  (env.answer h.asked what args, (h.note (.num h.asked what args)).ask)

/-- ... asked and counted, but not logged: only the machine with threads' choice of the thread
    that moves next (`Config.pick`, JVM/Threads.lean; scripts/check_log.py allows it nowhere
    else).  It is asked at nearly every move of a program with more than one thread — millions in
    a TLS handshake (tests/features/feat/Tls_.java), a log that outgrew the interpreter's memory.
    `runT` (JVM/Trace.lean) is of `run`, which never asks it; a trace of the machine with threads
    (GitHub #4, stage 2) is to say how a schedule is recorded. -/
def Heap.answerUnlogged (h : Heap) (env : Env) (what : String) (args : List (BitVec 64)) : BitVec 64 × Heap :=
  (env.answer h.asked what args, h.ask)

/-- ... the same about a text. -/
def Heap.answerText (h : Heap) (env : Env) (what : String) (arg : List Nat) :
    Except (List Nat) (List Nat) × Heap :=
  (env.text h.asked what arg, (h.note (.text h.asked what arg)).ask)

/-- The answer to question number `k` (where a native numbers its questions itself, counting
    them with `Heap.asks`): asked and logged, not counted. -/
def Heap.answerAt (h : Heap) (env : Env) (k : Nat) (what : String) (args : List (BitVec 64)) : BitVec 64 × Heap :=
  (env.answer k what args, h.note (.num k what args))

/-- ... the same about a text. -/
def Heap.answerTextAt (h : Heap) (env : Env) (k : Nat) (what : String) (arg : List Nat) :
    Except (List Nat) (List Nat) × Heap :=
  (env.text k what arg, h.note (.text k what arg))

/-- Is `p` true of the answer to one of the questions number `k` of kind `what` about each of
    `argss`?  Asked in turn until it is (as `List.any` asks them): logged, not counted. -/
def Heap.anyAt (h : Heap) (env : Env) (k : Nat) (what : String) (argss : List (List (BitVec 64)))
    (p : BitVec 64 → Bool) : Bool × Heap :=
  argss.foldl (fun q args => bif q.1 then q else (match q.2.answerAt env k what args with | (x, h) => (p x, h))) (false, h)

/-- The same after `k` questions. -/
def Heap.asks (h : Heap) (k : Nat) : Heap := { h with asked := h.asked + k }

/-- The value of an element of a `byte[]` (which the heap keeps as 32 bits) for a byte given as
    a number from 0 to 255. -/
def byteOf (b : Nat) : I32 := (BitVec.ofNat 8 b).signExtend 32

/-- A new `String[]` with these elements (`none` is `null`), each a new `String`. -/
def Heap.newStrings (h : Heap) (xs : List (Option String)) : Nat × Heap :=
  let r := xs.foldl (fun (acc : Array Ref × Heap) x =>
    match x with
    | none => (acc.1.push .null, acc.2)
    | some s => (acc.1.push (.addr (acc.2.newString s).1), (acc.2.newString s).2)) (#[], h)
  (r.2.size, r.2.alloc (.rarr (.cls Cls.string) r.1))

/-- `System.arraycopy` on two arrays of the same component type (Javadoc of
    `System.arraycopy`): copies as if through a temporary array. -/
def copyWithin {α : Type} (src : Array α) (srcPos : Nat) (dst : Array α) (dstPos len : Nat) : Array α :=
  (List.range len).foldl (fun acc i => match src[srcPos + i]? with
    | some x => acc.setIfInBounds (dstPos + i) x
    | none => acc) dst

/-- The index checks of `System.arraycopy`. -/
def copyInRange (srcPos dstPos len : I32) (srcLen dstLen : Nat) : Bool :=
  !srcPos.slt 0#32 && !dstPos.slt 0#32 && !len.slt 0#32 &&
  decide (srcPos.toNat + len.toNat ≤ srcLen) && decide (dstPos.toNat + len.toNat ≤ dstLen)

/-! The detail messages of the exceptions of `System.arraycopy` (HotSpot:
`TypeArrayKlass::copy_array`, `ObjArrayKlass::copy_array`, `ObjArrayKlass::do_copy`,
`Klass::copy_array`).  Not specified; what the reference JVM produces. -/

/-- The message for indexes out of range: `what1` and `what2` name the arrays' element types
    ("int", "object array"). -/
def arraycopyRangeMsg (srcPos dstPos len : I32) (srcLen dstLen : Nat) (what1 what2 : String) : SysMsg :=
  .text (
    bif srcPos.slt 0#32 then
      "arraycopy: source index " ++ toString srcPos.toInt ++ " out of bounds for " ++ what1 ++ "[" ++ toString srcLen ++ "]"
    else bif dstPos.slt 0#32 then
      "arraycopy: destination index " ++ toString dstPos.toInt ++ " out of bounds for " ++ what2 ++ "[" ++ toString dstLen ++ "]"
    else bif len.slt 0#32 then "arraycopy: length " ++ toString len.toInt ++ " is negative"
    else bif decide (srcLen < srcPos.toNat + len.toNat) then
      "arraycopy: last source index " ++ toString (srcPos.toNat + len.toNat) ++ " out of bounds for " ++ what1 ++
        "[" ++ toString srcLen ++ "]"
    else
      "arraycopy: last destination index " ++ toString (dstPos.toNat + len.toNat) ++ " out of bounds for " ++ what2 ++
        "[" ++ toString dstLen ++ "]")

/-- HotSpot's name of the element type of an array of primitives. -/
def primArrayName? : HeapObj → Option String
  | .iarr .bool _ => some "boolean" | .iarr .byte _ => some "byte" | .iarr .char _ => some "char"
  | .iarr .short _ => some "short" | .iarr .int _ => some "int" | .iarr .float _ => some "float"
  | .larr false _ => some "long" | .larr true _ => some "double"
  | _ => none

/-- The message when source and destination are not arrays of one kind. -/
def arraycopyKindMsg (P : ClassTable) (h : Heap) (s d : Nat) : SysMsg :=
  let named := fun (a : Nat) (pre : String) =>
    match h.tyOf? a with
    | some t => bif P.isHiddenTy t || P.isRuntimeTy t then SysMsg.opaque else .text (pre ++ P.typeName t ++ " is not an array")
    | none => SysMsg.opaque
  match h.get? s, h.get? d with
  | some so, some dobj =>
    (match primArrayName? so, primArrayName? dobj, so, dobj with
     | some a, some b, _, _ => .text ("arraycopy: type mismatch: can not copy " ++ a ++ "[] into " ++ b ++ "[]")
     | some a, none, _, .rarr _ _ => .text ("arraycopy: type mismatch: can not copy " ++ a ++ "[] into object array[]")
     | some _, none, _, _ => named d "arraycopy: destination type "
     | none, some b, .rarr _ _, _ => .text ("arraycopy: type mismatch: can not copy object array[] into " ++ b ++ "[]")
     | none, none, .rarr _ _, _ => named d "arraycopy: destination type "
     | none, _, _, _ => named s "arraycopy: source type ")
  | _, _ => .opaque

/-- The message when an element of an array with elements of type `e1` cannot be stored in an
    array with elements of type `e2`. -/
def arraycopyElemMsg (P : ClassTable) (e1 e2 : Ty) : SysMsg :=
  bif P.isHiddenTy e1 || P.isRuntimeTy e1 || P.isHiddenTy e2 || P.isRuntimeTy e2 then .opaque
  else bif !P.subTy e2 e1 then
    .text ("arraycopy: type mismatch: can not copy " ++ P.typeName e1 ++ "[] into " ++ P.typeName e2 ++ "[]")
  else
    .text ("arraycopy: element type mismatch: can not cast one of the elements of " ++ P.typeName e1 ++
      "[] to the type of the destination array, " ++ P.typeName e2)

def boolVal (b : Bool) : Option Value := some (.int (bif b then 1#32 else 0#32))

namespace ClassTable

/-- `Class.isAssignableFrom`: identical types, or reference types related by subtyping. -/
def assignable (P : ClassTable) (s t : Ty) : Bool := decide (s = t) || P.subTy s t

end ClassTable

/-- The primitive type `Class.getPrimitiveClass` names. -/
def primNamed (units : List Nat) : Option Ty :=
  bif decide (units = utf16 "int") then some (.prim .int)
  else bif decide (units = utf16 "long") then some .long
  else bif decide (units = utf16 "boolean") then some (.prim .bool)
  else bif decide (units = utf16 "byte") then some (.prim .byte)
  else bif decide (units = utf16 "char") then some (.prim .char)
  else bif decide (units = utf16 "short") then some (.prim .short)
  else bif decide (units = utf16 "float") then some (.prim .float)
  else bif decide (units = utf16 "double") then some .double
  else bif decide (units = utf16 "void") then some .void
  else none

/-- The type a `java.lang.Class` object stands for. -/
def Heap.mirrorTy? (h : Heap) (r : Ref) : Option Ty :=
  match r with
  | .addr a => h.mirrorOf? a
  | .null => none

/-- Is this resource name that of a class file the run-time image may contain?  The model knows
every class of the image by name (those of the program and the others): a name `X.class` where
`X` is none of them names no resource of the image.  (Each module has its `module-info.class`.) -/
def imageClassFile (refl : Meta) (name : String) : Bool :=
  name.endsWith ".class" &&
    (let n := String.ofList (name.toList.take (name.length - 6))
     n.endsWith "module-info" || (refl.classNamed n).isSome || (refl.otherClass n).isSome)

/-- What a native method that expects a `Class` object answers for another reference: for an
    object of which only the identity is known (the class of a frame of the program's caller),
    that it is outside the model; for anything else, that the state is ill-typed. -/
def Heap.notMirror (h : Heap) (r : Ref) : Outcome :=
  match r with
  | .addr a => badObj (h.get? a)
  | .null => .stuck

/-- A new array with component type `e` and `n` elements, each the zero of the type. -/
def newArrayOf (e : Ty) (n : Nat) : Option HeapObj :=
  match e with
  | .prim k => some (.iarr k (Array.replicate n 0#32))
  | .long => some (.larr false (Array.replicate n 0#64))
  | .double => some (.larr true (Array.replicate n 0#64))
  | .void => none
  | e => some (.rarr e (Array.replicate n .null))

/-! ### `java.lang.Math`: functions the JDK specifies only up to an error bound

"The computed result must be within 1 ulp of the exact result" (2 ulp for some) leaves
several doubles to choose from, and JVMs do choose differently.  The model answers with the
cases the Javadoc fixes exactly, and otherwise with whatever the environment says. -/

def f64NaN : F64 := 0x7FF8000000000000#64
def f64PosInf : F64 := 0x7FF0000000000000#64
def f64NegInf : F64 := 0xFFF0000000000000#64
def f64One : F64 := 0x3FF0000000000000#64
def f64NegOne : F64 := 0xBFF0000000000000#64
def F64.isZero (v : F64) : Bool := decide (v &&& 0x7FFFFFFFFFFFFFFF#64 = 0#64)
def F64.isInf (v : F64) : Bool := decide (v &&& 0x7FFFFFFFFFFFFFFF#64 = f64PosInf)
def F64.isNeg (v : F64) : Bool := v.getLsbD 63
/-- `v < -1.0`, `v > 1.0` on non-NaN values, via the model's comparison. -/
def F64.ltD (a b : F64) : Bool := decide (F64.cmpg a b = (-1 : BitVec 32))

/-- The result of a one-argument `Math` function where its Javadoc fixes it exactly. -/
def libmExact (name : String) (v : F64) : Option F64 :=
  bif F64.isNaN v then some f64NaN else
  match name with
  | "sin" => bif v.isZero then some v else bif v.isInf then some f64NaN else none
  | "tan" => bif v.isZero then some v else bif v.isInf then some f64NaN else none
  | "cos" => bif v.isZero then some f64One else bif v.isInf then some f64NaN else none
  | "asin" => bif v.isZero then some v else bif F64.ltD f64One v || F64.ltD v f64NegOne then some f64NaN else none
  | "acos" => bif F64.ltD f64One v || F64.ltD v f64NegOne then some f64NaN else bif decide (v = f64One) then some 0#64 else none
  -- ("If the argument is infinite, then the result is the closest value to pi/2 with the same
  -- sign as the input")
  | "atan" =>
    bif v.isZero then some v
    else bif v.isInf then some (bif v.isNeg then 0xBFF921FB54442D18#64 else 0x3FF921FB54442D18#64) else none
  | "exp" => bif v.isZero then some f64One else bif v.isInf then some (bif v.isNeg then 0#64 else f64PosInf) else none
  | "log" =>
    bif v.isZero then some f64NegInf else bif v.isNeg then some f64NaN
    else bif v.isInf then some f64PosInf else bif decide (v = f64One) then some 0#64 else none
  | "log10" =>
    bif v.isZero then some f64NegInf else bif v.isNeg then some f64NaN
    else bif v.isInf then some f64PosInf else bif decide (v = f64One) then some 0#64 else none
  | "cbrt" => bif v.isZero || v.isInf then some v else none
  | "sinh" => bif v.isZero || v.isInf then some v else none
  | "cosh" => bif v.isZero then some f64One else bif v.isInf then some f64PosInf else none
  | "tanh" => bif v.isZero then some v else bif v.isInf then some (bif v.isNeg then f64NegOne else f64One) else none
  | "expm1" => bif v.isZero then some v else bif v.isInf then some (bif v.isNeg then f64NegOne else f64PosInf) else none
  | "log1p" =>
    bif v.isZero then some v else bif decide (v = f64NegOne) then some f64NegInf
    else bif F64.ltD v f64NegOne then some f64NaN else bif v.isInf then some f64PosInf else none
  | _ => none

/-- The result of `Math.hypot(a, b)` and `Math.atan2(a, b)` where their Javadoc fixes it
    exactly.  `hypot`: "If either argument is infinite, then the result is positive infinity.
    If either argument is NaN and neither argument is infinite, then the result is NaN.  If
    both arguments are zero, the result is positive zero."  `atan2(y, x)`: NaN if either is
    NaN; a zero of the sign of `y` for `y` zero and `x` positive, or `y` finite and `x`
    positive infinity; "the double value closest to pi" (of the sign of `y`) for `y` zero and
    `x` negative, or `y` finite and `x` negative infinity; "closest to pi/2" for `y` not zero
    and `x` zero, or `y` infinite and `x` finite; "closest to pi/4" and "to 3*pi/4" where both
    are infinite.  (Two zeros: the Javadoc speaks of a second argument that is "positive" or
    "negative" — not said of a zero.) -/
def libmExact2 (name : String) (a b : F64) : Option F64 :=
  let signed := fun (neg : Bool) (v : F64) => bif neg then v ||| 0x8000000000000000#64 else v
  match name with
  | "hypot" =>
    bif a.isInf || b.isInf then some f64PosInf
    else bif F64.isNaN a || F64.isNaN b then some f64NaN
    else bif a.isZero && b.isZero then some 0#64 else none
  | "atan2" =>
    bif F64.isNaN a || F64.isNaN b then some f64NaN
    -- (`a` is y, `b` is x)
    else bif a.isInf && b.isInf then
      some (signed a.isNeg (bif b.isNeg then 0x4002D97C7F3321D2#64 else 0x3FE921FB54442D18#64))
    else bif a.isInf then some (signed a.isNeg 0x3FF921FB54442D18#64)
    else bif b.isInf then some (signed a.isNeg (bif b.isNeg then 0x400921FB54442D18#64 else 0#64))
    else bif a.isZero && b.isZero then none
    else bif a.isZero then some (signed a.isNeg (bif b.isNeg then 0x400921FB54442D18#64 else 0#64))
    else bif b.isZero then some (signed a.isNeg 0x3FF921FB54442D18#64)
    else none
  | _ => none

/-- Name of the `java.lang.Math` method a key `java/lang/Math.<name>:(D)D` or `(DD)D` names. -/
def mathName (key : String) : Option String :=
  bif key.startsWith "java/lang/Math." then some (String.ofList ((key.toList.drop 15).takeWhile fun c => c != ':'))
  else none

/-- The `Math` functions with an error bound instead of an exact result. -/
def inexactMath : List String :=
  ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "log", "log10", "cbrt", "sinh", "cosh", "tanh",
   "expm1", "log1p", "atan2", "hypot"]

/-- A double the environment chooses (any bit pattern; a NaN is the model's NaN). -/
def askDouble (env : Env) (what : String) (args : List (BitVec 64)) (h : Heap) : NativeResult :=
  let (x, h) := h.answer env what args
  .ret (some (.double (F64.canon x))) h

/-- The environment's choice among `n` possibilities, by its answer to a question: the answer
    modulo `n`. -/
def choice (n : Nat) (a : I64) : Nat := a.toNat % n

/-- The environment says yes: its answer is an even number. -/
def agrees (a : I64) : Bool := decide (a.toNat % 2 = 0)

/-- The size of a block of a file store, as the environment's answer says it: 512 bytes or a
    power of two times as much, up to 65536. -/
def storeBlockSize (a : I64) : Nat := 512 * 2 ^ (a.toNat % 8)

/-- The low `bits` bits of a number: how an answer of the environment's becomes a number that
    is not negative and has a bound (a time, a size, an identifier). -/
def lowBits (bits : Nat) (a : I64) : I64 := a &&& BitVec.ofNat 64 (2 ^ bits - 1)

/-- A NaN bit pattern of the environment's choice, in a format with `m` mantissa bits. -/
def nanBits (answer : BitVec 64) (w m : Nat) : Nat :=
  let payload := answer.toNat % 2 ^ m
  let sign := (answer.toNat / 2 ^ m) % 2
  sign * 2 ^ (w - 1) + (2 ^ (w - 1 - m) - 1) * 2 ^ m + (bif decide (payload = 0) then 2 ^ (m - 1) else payload)

/-- Methods named `registerNatives` and `initIDs` (and `VM.initialize`, which does the same for
    `jdk.internal.misc.VM`) only prepare the JVM's own linkage of other native methods: nothing
    a Java program can observe. -/
def isLinkageOnly (key : String) : Bool :=
  key.endsWith ".registerNatives:()V" || key.endsWith ".initIDs:()V" ||
  key == "java/lang/ProcessImpl.init:()V" || key == "java/lang/ProcessHandleImpl.initNative:()V" ||
  key == "java/io/ObjectStreamClass.initNative:()V" ||
  key == "java/net/InetAddress.init:()V" || key == "java/net/Inet4Address.init:()V" ||
  key == "java/net/Inet6Address.init:()V" || key == "java/net/NetworkInterface.init:()V" ||
  key == "sun/nio/ch/UnixDispatcher.init:()V" ||
  key == "com/sun/management/internal/OperatingSystemImpl.initialize0:()V" ||
  key == "jdk/internal/misc/VM.initialize:()V" ||
  -- tells the JVM which Module object stands for the boot loader's unnamed module
  key == "jdk/internal/loader/BootLoader.setBootLoaderUnnamedModule0:(Ljava/lang/Module;)V" ||
  -- tell the JVM what a module reads and exports, for the access checks of its linking
  -- (JVMS §5.4.4); the model's programs are linked when they are translated
  key.startsWith "java/lang/Module.addReads0:" || key.startsWith "java/lang/Module.addExports0:" ||
  key.startsWith "java/lang/Module.addExportsToAll0:" || key.startsWith "java/lang/Module.addExportsToAllUnnamed0:" ||
  -- tell the operating system or the JVM's tools about a thread: its priority, its name,
  -- that its stack may be walked
  key == "java/lang/Thread.setPriority0:(I)V" || key == "java/lang/Thread.setNativeName:(Ljava/lang/String;)V" ||
  key == "java/lang/Thread.ensureMaterializedForStackWalk:(Ljava/lang/Object;)V" ||
  key == "java/lang/Thread.clearInterruptEvent:()V" ||
  -- pin / unpin the continuation mounted on the current thread: a platform thread has none
  -- (HotSpot's `Continuation::pin` returns at once), and the model has no virtual threads
  key == "jdk/internal/vm/Continuation.pin:()V" || key == "jdk/internal/vm/Continuation.unpin:()V"

/-! ### `jdk.internal.misc.Unsafe`: memory access by offset

The JDK's own classes read and write array elements and fields through `Unsafe`, addressing
them by an offset they obtain from `Unsafe` itself (`arrayBaseOffset`, `arrayIndexScale`,
`objectFieldOffset`) and treat as opaque, apart from adding element positions to an array's
base offset.  The model fixes a layout in the style of 64-bit HotSpot: array elements start
at offset 16 and are stored little-endian with their natural size (references: 4 bytes);
the field at layout position `i` of an object has offset `8 * (i + 2)`.  A static field is
addressed, as in HotSpot, through the `Class` object of its class: static field number `i`
has offset `staticBase + 8 * i` there.  Access outside an object, or to a field with
another type than the accessor's, is unsupported. -/

/-- Offsets from here on, in a `Class` object, address the static fields of its class. -/
def staticBase : Nat := 1048576

/-- The value kinds of `Unsafe` accessors. -/
inductive UKind where
  | bool | byte | short | char | int | long | float | double | ref
deriving DecidableEq

def UKind.bytes : UKind → Nat
  | .bool => 1 | .byte => 1 | .short => 2 | .char => 2 | .int => 4 | .long => 8 | .float => 4 | .double => 8
  | .ref => 4

def unsafeBase : Nat := 16

def ElemKind.bytes : ElemKind → Nat
  | .bool => 1 | .byte => 1 | .char => 2 | .short => 2 | .int => 4 | .float => 4

/-- What a byte of memory outside the Java heap holds until the program writes it: a JVM
    promises nothing about new memory (`Unsafe.allocateMemory`), so a program that reads it
    reads what the model does not know.  No element of a `byte[]` of the program is this
    value (they are bytes, sign-extended). -/
def notWritten : I32 := 256#32

/-- Is the name of a socket of the Unix domain (its bytes, as the program gave it) longer than
    the system's address takes?  libnio (`unixSocketAddressToSockaddr`) refuses a name of more
    bytes than `sizeof(sockaddr_un.sun_path) - 2` before it asks the system: "Unix domain path
    too long".  The model is of macOS, where `sun_path` has 104 bytes: 102 are taken, 103 are
    not. -/
def unixNameTooLong (name : List Nat) : Bool := decide (102 < name.length)

/-- More bytes than the model holds one by one (a file made long with nothing in it, a block
    of memory): 2^28 are held, one more is outside the model. -/
def tooLong (n : Nat) : Bool := decide (2 ^ 28 < n)

/-- Byte `p` of the contents of a primitive array (elements little-endian); none for a byte
    of memory that was not written. -/
def HeapObj.byteAt? : HeapObj → Nat → Option Nat
  | .iarr k d, p =>
    (d[p / k.bytes]?).bind fun v =>
      bif decide (k = .byte) && decide (v = notWritten) then none else some ((v.toNat / 256 ^ (p % k.bytes)) % 256)
  | .larr _ d, p => (d[p / 8]?).map fun v => (v.toNat / 256 ^ (p % 8)) % 256
  | _, _ => none

/-- The `n` bytes from position `p`, as a little-endian number. -/
def HeapObj.readLE (o : HeapObj) (p n : Nat) : Option Nat :=
  (List.range n).foldr (fun i acc =>
    match o.byteAt? (p + i), acc with
    | some b, some r => some (b + 256 * r)
    | _, _ => none) (some 0)

/-- The array with byte `p` of its contents replaced by `b`. A `boolean[]` only takes 0 and 1. -/
def HeapObj.setByte? : HeapObj → Nat → Nat → Option HeapObj
  | .iarr k d, p, b =>
    (match d[p / k.bytes]? with
     | some v =>
       let sh := 256 ^ (p % k.bytes)
       let old := v.toNat % 256 ^ k.bytes
       let new := old - ((old / sh) % 256) * sh + b * sh
       bif decide (k = .bool) && decide (1 < b) then none
       else some (.iarr k (d.setIfInBounds (p / k.bytes) (storeNorm k (BitVec.ofNat 32 new))))
     | none => none)
  | .larr dbl d, p, b =>
    (match d[p / 8]? with
     | some v =>
       let sh := 256 ^ (p % 8)
       some (.larr dbl (d.setIfInBounds (p / 8) (BitVec.ofNat 64 (v.toNat - ((v.toNat / sh) % 256) * sh + b * sh))))
     | none => none)
  | _, _, _ => none

/-- The array with the `n` bytes from position `p` replaced by the little-endian digits of `v`. -/
def HeapObj.writeLE (o : HeapObj) (p n v : Nat) : Option HeapObj :=
  (List.range n).foldl (fun acc i => acc.bind fun o' => o'.setByte? (p + i) ((v / 256 ^ i) % 256)) (some o)

/-- A number of `8 * k.bytes` bits as a value of kind `k` (`ref` excluded). -/
def UKind.ofBits : UKind → Nat → Value
  | .bool, n => .int (bif decide (n % 256 = 0) then 0#32 else 1#32)
  | .byte, n => .int ((BitVec.ofNat 8 n).signExtend 32)
  | .short, n => .int ((BitVec.ofNat 16 n).signExtend 32)
  | .char, n => .int (BitVec.ofNat 32 (n % 65536))
  | .int, n => .int (BitVec.ofNat 32 n)
  | .long, n => .long (BitVec.ofNat 64 n)
  | .float, n => .float (F32.canon (BitVec.ofNat 32 n))
  | .double, n => .double (F64.canon (BitVec.ofNat 64 n))
  | .ref, _ => .top

/-- The bits of a value of kind `k`, if the value has that kind. -/
def UKind.toBits : UKind → Value → Option Nat
  | .bool, .int v => some (v.toNat % 2)
  | .byte, .int v => some (v.toNat % 256)
  | .short, .int v => some (v.toNat % 65536)
  | .char, .int v => some (v.toNat % 65536)
  | .int, .int v => some v.toNat
  | .long, .long v => some v.toNat
  | .float, .float v => some v.toNat
  | .double, .double v => some v.toNat
  | _, _ => none

/-- Does a field holding `v` have the kind `k` an accessor expects? -/
def UKind.fits : UKind → Value → Bool
  | .ref, .ref _ => true
  | .long, .long _ => true
  | .float, .float _ => true
  | .double, .double _ => true
  | .bool, .int _ => true | .byte, .int _ => true | .short, .int _ => true | .char, .int _ => true
  | .int, .int _ => true
  | _, _ => false

def unsafeOut : NativeResult := .fail (.unsupported "Unsafe access outside an object, or with another type than the field's")

/-- The kind of a field declared with type `t`. -/
def UKind.ofTy : Ty → Option UKind
  | .prim .bool => some .bool | .prim .byte => some .byte | .prim .char => some .char | .prim .short => some .short
  | .prim .int => some .int | .prim .float => some .float | .long => some .long | .double => some .double
  | .cls _ => some .ref | .arr _ => some .ref
  | .void => none

/-- The kind of the field that holds `v`: the value tells, except among the types the JVM
    computes with as `int`, where it is the declared type (`declared`). -/
def fieldKind (declared : Option Ty) (v : Value) : Option UKind :=
  match v with
  | .long _ => some .long
  | .float _ => some .float
  | .double _ => some .double
  | .ref _ => some .ref
  | .int _ =>
    (match declared.bind UKind.ofTy with
     | some .bool => some .bool | some .byte => some .byte | some .char => some .char
     | some .short => some .short | some .int => some .int
     | _ => none)
  | _ => none

/-- The declared type of the instance field at position `i` of the layout of class `c`
    (inherited fields first, then the declared instance fields in class-file order). -/
def fieldTyAt (refl : Meta) (P : ClassTable) : Nat → Nat → Nat → Option Ty
  | 0, _, _ => none
  | n+1, c, i =>
    match P c with
    | some C =>
      let inherited := match C.super.bind P with | some S => S.fields.size | none => 0
      bif decide (i < inherited) then
        (match C.super with | some s => fieldTyAt refl P n s i | none => none)
      else
        (((refl.fields c).filter fun f => decide ((f.modifiers / 8) % 2 = 0))[i - inherited]?).bind (·.ty)
    | none => none

/-- The declared type of the static field at position `i` among those class `c` declares. -/
def staticTyAt (refl : Meta) (c i : Nat) : Option Ty :=
  (((refl.fields c).filter fun f => decide ((f.modifiers / 8) % 2 = 1))[i]?).bind (·.ty)

/-- The bits of a value of kind `k`; none for a NaN, whose bits the model does not fix. -/
def UKind.bitsOf (k : UKind) (v : Value) : Option Nat :=
  match k, v with
  | .float, .float x => bif x.isNaN then none else some x.toNat
  | .double, .double x => bif x.isNaN then none else some x.toNat
  | k, v => k.toBits v

/-! A field occupies a slot of eight bytes: its value in the first bytes (little-endian), then
bytes that are always zero.  An accessor of another primitive kind than the field's reads and
writes the first bytes of the slot.  (The JDK does this: `Unsafe.compareAndExchangeByte`
works on the `int` at the field's offset, `compareAndSetFloat` on the `float`'s bits as an
`int`.)  A write that would make one of the zero bytes non-zero is outside the model. -/

/-- What an accessor of kind `k` reads from a slot of kind `fk` holding `v`. -/
def slotGet (fk k : UKind) (v : Value) : Option Value :=
  bif decide (fk = k) then some v
  else bif decide (fk = .ref) || decide (k = .ref) then none
  else (fk.bitsOf v).map fun bits => k.ofBits (bits % 256 ^ k.bytes)

/-- What the slot of kind `fk` holding `old` holds after an accessor of kind `k` wrote `v`. -/
def slotPut (fk k : UKind) (old v : Value) : Option Value :=
  bif decide (fk = k) then (bif k.fits v then some v else none)
  else bif decide (fk = .ref) || decide (k = .ref) then none
  else
    (match fk.bitsOf old, k.bitsOf v with
     | some ob, some nb =>
       let merged := bif decide (k.bytes < fk.bytes) then ob - ob % 256 ^ k.bytes + nb else nb
       bif decide (merged < 256 ^ fk.bytes) && (!decide (fk = .bool) || decide (merged ≤ 1)) then some (fk.ofBits merged)
       else none
     | _, _ => none)

/-! #### Memory outside the Java heap

`Unsafe.allocateMemory` gives a block of bytes that is addressed by a number.  In the model a
block is a `byte[]` of the heap, and its address is `memBase + 2^32 *` the heap address of
that array: blocks do not overlap, and an address tells its block.  New memory holds nothing
the model knows (`notWritten`: a JVM promises nothing about its contents), and reading it
before writing it is outside the model; freed memory is no longer a block, and an access
outside a block is outside the model too. -/

def memBase : Nat := 2 ^ 52

/-- Where the byte at offset `off` of `o` is: the heap address of a primitive array and the
    position of the byte in its contents.  For `o = null`, `off` is an address in memory
    outside the Java heap. -/
def byteLoc (h : Heap) (o : Ref) (off : Nat) : Option (Nat × Nat) :=
  match o with
  | .null =>
    bif decide (memBase ≤ off) then
      (match h.get? ((off - memBase) / 2 ^ 32) with
       | some (.iarr .byte _) => some ((off - memBase) / 2 ^ 32, (off - memBase) % 2 ^ 32)
       | _ => none)
    else none
  | .addr a =>
    (match h.get? a with
     | some (.iarr _ _) => bif decide (unsafeBase ≤ off) then some (a, off - unsafeBase) else none
     | some (.larr _ _) => bif decide (unsafeBase ≤ off) then some (a, off - unsafeBase) else none
     | _ => none)

/-- The `n` bytes from position `p` of the contents of the array at `a`. -/
def Heap.readBytes (h : Heap) (a p n : Nat) : Option (List Nat) :=
  match h.get? a with
  | some o =>
    (List.range n).foldr (fun i acc =>
      match o.byteAt? (p + i), acc with
      | some b, some r => some (b :: r)
      | _, _ => none) (some [])
  | none => none

/-- The heap with `bytes` written from position `p` of the contents of the array at `a`. -/
def Heap.writeBytes (h : Heap) (a p : Nat) (bytes : List Nat) : Option Heap :=
  match h.get? a with
  | some o =>
    ((bytes.zipIdx).foldl (fun (acc : Option HeapObj) x => acc.bind fun o' => o'.setByte? (p + x.2) x.1) (some o)).map
      fun o' => h.put a o'
  | none => none

def unsafeOutside : NativeResult :=
  .fail (.unsupported "Unsafe access to memory outside the Java heap that is not allocated, or reading such memory before it was written")

/-- `Unsafe.get<K>(o, offset)`. -/
def unsafeGet (refl : Meta) (P : ClassTable) (h : Heap) (k : UKind) (o : Ref) (off : I64) : Except NativeResult Value :=
  match o with
  | .null =>
    (match byteLoc h .null off.toNat with
     | some (a, p) =>
       bif decide (k = .ref) then .error unsafeOut
       else (match (h.get? a).bind fun x => x.readLE p k.bytes with
             | some n => .ok (k.ofBits n)
             | none => .error unsafeOutside)
     | none => .error unsafeOutside)
  | .addr a =>
    match h.get? a with
    | some (.obj c fs) =>
      bif decide (staticBase ≤ off.toNat) then
        -- a static field of the class this `Class` object stands for
        (match (h.mirrorOf? a).bind fun t => match t with | .cls sc => (h.staticsOf? sc).map fun vs => (sc, vs) | _ => none with
         | some (sc, vs) =>
           let i := (off.toNat - staticBase) / 8
           (match vs[i]? with
            | some v =>
              (match (fieldKind (staticTyAt refl sc i) v).bind fun fk => slotGet fk k v with
               | some r => bif decide (off.toNat % 8 = 0) then .ok r else .error unsafeOut
               | none => .error unsafeOut)
            | none => .error unsafeOut)
         | none => .error unsafeOut)
      else
      (match fs[off.toNat / 8 - 2]? with
       | some v =>
         (match (fieldKind (fieldTyAt refl P 1000 c (off.toNat / 8 - 2)) v).bind fun fk => slotGet fk k v with
          | some r => bif decide (off.toNat % 8 = 0) && decide (16 ≤ off.toNat) then .ok r else .error unsafeOut
          | none => .error unsafeOut)
       | none => .error unsafeOut)
    | some (.rarr _ d) =>
      (match d[(off.toNat - unsafeBase) / 4]? with
       | some r =>
         bif decide (k = .ref) && decide (unsafeBase ≤ off.toNat) && decide ((off.toNat - unsafeBase) % 4 = 0) then .ok (.ref r)
         else .error unsafeOut
       | none => .error unsafeOut)
    | some arr =>
      bif decide (k = .ref) || decide (off.toNat < unsafeBase) then .error unsafeOut
      else (match arr.readLE (off.toNat - unsafeBase) k.bytes with
            | some n => .ok (k.ofBits n)
            | none => .error (match arr with
                              | .iarr _ _ => unsafeOut
                              | .larr _ _ => unsafeOut
                              | o' => .fail (badObj (some o'))))
    | none => .error (.fail .stuck)

/-- `Unsafe.put<K>(o, offset, v)`. -/
def unsafePut (refl : Meta) (P : ClassTable) (h : Heap) (k : UKind) (o : Ref) (off : I64) (v : Value) : Except NativeResult Heap :=
  match o with
  | .null =>
    (match byteLoc h .null off.toNat, k.toBits v with
     | some (a, p), some bits =>
       (match (h.get? a).bind fun x => x.writeLE p k.bytes bits with
        | some x' => .ok (h.put a x')
        | none => .error unsafeOutside)
     | some _, none => .error unsafeOut
     | none, _ => .error unsafeOutside)
  | .addr a =>
    match h.get? a with
    | some (.obj c fs) =>
      bif decide (staticBase ≤ off.toNat) then
        (match (h.mirrorOf? a).bind fun t => match t with | .cls sc => (h.staticsOf? sc).map fun vs => (sc, vs) | _ => none with
         | some (sc, vs) =>
           let i := (off.toNat - staticBase) / 8
           (match vs[i]? with
            | some old =>
              (match (fieldKind (staticTyAt refl sc i) old).bind fun fk => slotPut fk k old v with
               | some new => bif decide (off.toNat % 8 = 0) then .ok (h.setStatics sc (vs.setIfInBounds i new)) else .error unsafeOut
               | none => .error unsafeOut)
            | none => .error unsafeOut)
         | none => .error unsafeOut)
      else
      (match fs[off.toNat / 8 - 2]? with
       | some old =>
         (match (fieldKind (fieldTyAt refl P 1000 c (off.toNat / 8 - 2)) old).bind fun fk => slotPut fk k old v with
          | some new =>
            bif decide (off.toNat % 8 = 0) && decide (16 ≤ off.toNat) then
              .ok (h.put a (.obj c (fs.setIfInBounds (off.toNat / 8 - 2) new)))
            else .error unsafeOut
          | none => .error unsafeOut)
       | none => .error unsafeOut)
    | some (.rarr e d) =>
      (match v with
       | .ref r =>
         bif decide (k = .ref) && decide (unsafeBase ≤ off.toNat) && decide ((off.toNat - unsafeBase) % 4 = 0) &&
             decide ((off.toNat - unsafeBase) / 4 < d.size) then
           .ok (h.put a (.rarr e (d.setIfInBounds ((off.toNat - unsafeBase) / 4) r)))
         else .error unsafeOut
       | _ => .error unsafeOut)
    | some arr =>
      bif decide (off.toNat < unsafeBase) then .error unsafeOut
      else (match k.toBits v with
            | some n =>
              (match arr.writeLE (off.toNat - unsafeBase) k.bytes n with
               | some arr' => .ok (h.put a arr')
               | none => .error unsafeOut)
            | none => .error unsafeOut)
    | none => .error (.fail .stuck)

def unsafeKinds : List (String × UKind) :=
  [("Int", .int), ("Long", .long), ("Reference", .ref), ("Boolean", .bool), ("Byte", .byte),
   ("Short", .short), ("Char", .char), ("Float", .float), ("Double", .double)]

/-- The kind of `get<K>`, `get<K>Volatile`, `put<K>`, `put<K>Volatile` (the flag: is it a put). -/
def unsafeAccessor (name : String) : Option (Bool × UKind) :=
  unsafeKinds.findSome? fun p =>
    if name == "get" ++ p.1 || name == "get" ++ p.1 ++ "Volatile" then some (false, p.2)
    else if name == "put" ++ p.1 || name == "put" ++ p.1 ++ "Volatile" then some (true, p.2)
    else none

/-- The kind of `compareAndSet<K>` / `compareAndExchange<K>` (the flag: exchange). -/
def unsafeCas (name : String) : Option (Bool × UKind) :=
  [("Int", UKind.int), ("Long", UKind.long), ("Reference", UKind.ref)].findSome? fun p =>
    if name == "compareAndSet" ++ p.1 then some (false, p.2)
    else if name == "compareAndExchange" ++ p.1 then some (true, p.2)
    else none

/-- Offset of the field `name` that class `c` itself declares. -/
def fieldOffset? (P : ClassTable) (c : Nat) (name : String) : Option Nat :=
  match P c with
  | some C =>
    let inherited := match C.super.bind P with | some S => S.fields.size | none => 0
    ((C.fieldNames.drop inherited).idxOf? name).map fun i => 8 * (inherited + i + 2)
  | none => none

/-- The class and the name of the field a `java.lang.reflect.Field` object stands for. -/
def fieldOf (P : ClassTable) (h : Heap) (f : Ref) : Option (Nat × String) :=
  match f with
  | .addr a =>
    (match h.get? a with
     | some (.obj fc fs) =>
       (match (P.fieldIdx? fc "clazz").bind (fun i => fs[i]?), (P.fieldIdx? fc "name").bind (fun i => fs[i]?) with
        | some (.ref cr), some (.ref (.addr n)) =>
          (match h.mirrorTy? cr, h.strUnits? n with
           | some (.cls c), some us => some (c, String.ofList (us.map Char.ofNat))
           | _, _ => none)
        | _, _ => none)
     | _ => none)
  | .null => none

/-- The methods of `jdk.internal.misc.Unsafe` the model implements; `name` is the method name. -/
def unsafeCall (refl : Meta) (P : ClassTable) (name : String) (args : List Value) (h : Heap) : Option NativeResult :=
  match name, args with
  | "ensureClassInitialized0", [_, .ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => some (.init c h)
     | some _ => some (.ret none h)
     | none => some (.fail .stuck))
  -- Unsafe.shouldBeInitialized: "Detects if the given class may need to be initialized. [...]
  -- @return false only if a call to ensureClassInitialized would have no effect".  In the
  -- model that call has no effect on a class whose initialisation has started (for a class
  -- without static state the model keeps no record: the answer is the permitted `true`).
  -- HotSpot answers `true` also while the class's own initialiser is running.
  | "shouldBeInitialized0", [_, .ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => some (.ret (boolVal (!h.started c)) h)
     | some _ => some (.ret (boolVal false) h)
     | none => some (.fail .stuck))
  | "arrayBaseOffset0", [_, .ref r] =>
    (match h.mirrorTy? r with
     | some (.arr _) => some (.ret (some (.int 16#32)) h)
     | _ => some (.fail .stuck))
  | "arrayIndexScale0", [_, .ref r] =>
    (match h.mirrorTy? r with
     | some (.arr (.prim k)) => some (.ret (some (.int (BitVec.ofNat 32 k.bytes))) h)
     | some (.arr .long) => some (.ret (some (.int 8#32)) h)
     | some (.arr .double) => some (.ret (some (.int 8#32)) h)
     | some (.arr _) => some (.ret (some (.int 4#32)) h)
     | _ => some (.fail .stuck))
  | "objectFieldOffset1", [_, .ref r, .ref (.addr n)] =>
    (match h.mirrorTy? r, h.strUnits? n with
     | some (.cls c), some us =>
       (match fieldOffset? P c (String.ofList (us.map Char.ofNat)) with
        | some off => some (.ret (some (.long (BitVec.ofNat 64 off))) h)
        | none => some (.fail (.unsupported "Unsafe.objectFieldOffset of a field the class does not declare (InternalError)")))
     | _, _ => some (.fail .stuck))
  | "objectFieldOffset0", [_, .ref f] =>
    (match fieldOf P h f with
     | some (c, name) =>
       (match fieldOffset? P c name with
        | some off => some (.ret (some (.long (BitVec.ofNat 64 off))) h)
        | none => some (.fail (.unsupported "Unsafe.objectFieldOffset of a static field")))
     | none => some (.fail .stuck))
  | "staticFieldBase0", [_, .ref f] =>
    (match fieldOf P h f with
     | some (c, _) => some (.ret (some (.ref (.addr (h.mirror P (.cls c)).1))) (h.mirror P (.cls c)).2)
     | none => some (.fail .stuck))
  | "staticFieldOffset0", [_, .ref f] =>
    (match fieldOf P h f with
     | some (c, name) =>
       (match P.staticIdx? c name with
        | some i => some (.ret (some (.long (BitVec.ofNat 64 (staticBase + 8 * i)))) h)
        | none => some (.fail (.unsupported "Unsafe.staticFieldOffset of an instance field")))
     | none => some (.fail .stuck))
  -- memory outside the Java heap
  | "allocateMemory0", [_, .long n] =>
    bif !tooLong n.toNat then
      some (.ret (some (.long (BitVec.ofNat 64 (memBase + 2 ^ 32 * h.size)))) (h.alloc (.iarr .byte (Array.replicate n.toNat notWritten))))
    else some (.fail (.unsupported "a very large block of memory outside the Java heap"))
  | "freeMemory0", [_, .long a] =>
    (match byteLoc h .null a.toNat with
     | some (b, 0) => some (.ret none (h.put b (.opaque "freed memory")))
     | _ => some (.fail (.unsupported "freeing memory that is not the start of an allocated block")))
  | "reallocateMemory0", [_, .long a, .long n] =>
    (match byteLoc h .null a.toNat with
     | some (b, 0) =>
       (match h.get? b with
        | some (.iarr .byte d) =>
          bif !tooLong n.toNat then
            some (.ret (some (.long (BitVec.ofNat 64 (memBase + 2 ^ 32 * h.size))))
              ((h.alloc (.iarr .byte ((d.toList.take n.toNat ++ List.replicate (n.toNat - d.size) notWritten).toArray))).put b (.opaque "freed memory")))
          else some (.fail (.unsupported "a very large block of memory outside the Java heap"))
        | _ => some (.fail .stuck))
     | _ => some (.fail (.unsupported "reallocating memory that is not the start of an allocated block")))
  | "setMemory0", [_, .ref o, .long off, .long n, .int v] =>
    (match byteLoc h o off.toNat with
     | some (a, p) =>
       (match h.writeBytes a p (List.replicate n.toNat (v.toNat % 256)) with
        | some h' => some (.ret none h')
        | none => some unsafeOutside)
     | none => some unsafeOutside)
  | "copyMemory0", [_, .ref src, .long so, .ref dst, .long dof, .long n] =>
    (match byteLoc h src so.toNat, byteLoc h dst dof.toNat with
     | some (sa, sp), some (da, dp) =>
       (match (h.readBytes sa sp n.toNat).bind fun bs => h.writeBytes da dp bs with
        | some h' => some (.ret none h')
        | none => some unsafeOutside)
     | _, _ => some unsafeOutside)
  -- copySwapMemory0(src, srcOffset, dst, dstOffset, bytes, elemSize): a copy with the bytes of
  -- each element of `elemSize` bytes in reverse order
  | "copySwapMemory0", [_, .ref src, .long so, .ref dst, .long dof, .long n, .long size] =>
    (match byteLoc h src so.toNat, byteLoc h dst dof.toNat with
     | some (sa, sp), some (da, dp) =>
       bif decide (size.toNat = 0) then some (.fail .stuck)
       else
         (match (h.readBytes sa sp n.toNat).bind fun bs =>
                  h.writeBytes da dp (((List.range (n.toNat / size.toNat)).map fun i => ((bs.drop (i * size.toNat)).take size.toNat).reverse).flatten) with
          | some h' => some (.ret none h')
          | none => some unsafeOutside)
     | _, _ => some unsafeOutside)
  | "fullFence", [_] => some (.ret none h)
  | _, [_, .ref o, .long off] =>
    (match unsafeAccessor name with
     | some (false, k) =>
       (match unsafeGet refl P h k o off with
        | .ok v => some (.ret (some v) h)
        | .error e => some e)
     | _ => none)
  | _, [_, .ref o, .long off, v] =>
    (match unsafeAccessor name with
     | some (true, k) =>
       (match unsafePut refl P h k o off v with
        | .ok h' => some (.ret none h')
        | .error e => some e)
     | _ => none)
  | _, [_, .ref o, .long off, expected, v] =>
    (match unsafeCas name with
     | some (exchange, k) =>
       (match unsafeGet refl P h k o off with
        | .ok cur =>
          bif decide (cur = expected) then
            (match unsafePut refl P h k o off v with
             | .ok h' => some (.ret (bif exchange then some cur else boolVal true) h')
             | .error e => some e)
          else some (.ret (bif exchange then some cur else boolVal false) h)
        | .error e => some e)
     | none => none)
  | _, _ => none

/-- The output stream number of a `java.io.FileOutputStream`: the field `fd` of its
    `FileDescriptor`. -/
def fdOf (P : ClassTable) (h : Heap) (stream : Ref) : Option I32 :=
  match stream with
  | .addr a =>
    (match h.get? a with
     | some (.obj c fs) =>
       (match (P.fieldIdx? c "fd").bind fun i => fs[i]? with
        | some (.ref (.addr d)) =>
          (match h.get? d with
           | some (.obj dc dfs) =>
             (match (P.fieldIdx? dc "fd").bind fun i => dfs[i]? with
              | some (.int n) => some n
              | _ => none)
           | _ => none)
        | _ => none)
     | _ => none)
  | .null => none

/-- Write `bytes` on the open file with descriptor number `n`: at its position, or at the end
    if it was opened for appending; the position moves past them.  The record of a descriptor
    is in the heap under its number (`Heap.named`): `descriptor n`, a one-element `long[]`
    with the position; `descriptor n data`, the `byte[]` with the contents of the file;
    `descriptor n append` if it was opened for appending. -/
def Heap.fdWrite (h : Heap) (n : Nat) (bytes : List Nat) : Option Heap :=
  let key := "descriptor " ++ toString n
  match h.named.lookup key, h.named.lookup (key ++ " data") with
  | some pc, some dc =>
    (match h.get? pc, h.get? dc with
     | some (.larr _ p), some (.iarr _ d) =>
       -- (writing no bytes is nothing: not even a file that grows to the position, POSIX `write`)
       bif bytes.isEmpty then some h else
       let pos := bif (h.named.lookup (key ++ " append")).isSome then d.size else (p.getD 0 0#64).toNat
       let old := d.toList
       let new := old.take pos ++ List.replicate (pos - old.length) 0#32 ++
         bytes.map byteOf ++ old.drop (pos + bytes.length)
       -- (a time of modification the program had set is no longer the file's: `Heap.fsStamp`)
       let h' := bif (h.named.lookup ("mtime@" ++ toString dc)).isSome then
           { h with named := h.named.filter fun e => !(e.1 == "mtime@" ++ toString dc) }
         else h
       some ((h'.put dc (.iarr .byte new.toArray)).put pc (.larr false #[BitVec.ofNat 64 (pos + bytes.length)]))
     | _, _ => none)
  | _, _ => none

/-- Writing `bytes` to the stream: to standard output or standard error (file descriptors 1
    and 2, which the model assumes writable) it is recorded as output; otherwise it goes into
    the file the descriptor is open on.  `error`: the message of the IOException for a closed
    stream, or for a file that was opened for reading only (`descriptor n readonly`). -/
def writeOut (P : ClassTable) (h : Heap) (stream : Ref) (bytes : List Nat) : Except String NativeResult :=
  match fdOf P h stream with
  | some n =>
    bif decide (n = 1#32) || decide (n = 2#32) then .ok (.ret none { h with out := (n.toNat, bytes) :: h.out })
    else bif n.slt 0#32 then .error "Stream Closed"
    else bif (h.named.lookup ("descriptor " ++ toString n.toNat ++ " readonly")).isSome then .error "Bad file descriptor"
    else
      (match h.fdWrite n.toNat bytes with
       | some h' => .ok (.ret none h')
       | none => .ok (.fail (.unsupported "writing to a descriptor the model has no record of")))
  | none => .ok (.fail (.unsupported "writing to a stream without a file descriptor"))

/-- `System.arraycopy` between arrays of references when the component types do not make
    every store legal: elements are copied in order until one is not assignable (Javadoc:
    "source array components from positions srcPos through srcPos+k-1 will already have been
    copied"). The result: the destination contents, and whether every element was stored. -/
def copyChecked (P : ClassTable) (h : Heap) (e2 : Ty) (src : Array Ref) (srcPos : Nat) (dst : Array Ref)
    (dstPos len : Nat) : Option (Array Ref × Bool) :=
  (List.range len).foldl (fun acc i =>
    match acc with
    | some (d, true) =>
      (match src[srcPos + i]? with
       | some .null => some (d.setIfInBounds (dstPos + i) .null, true)
       | some (.addr a) =>
         (match h.tyOf? a with
          | some s => bif P.subTy s e2 then some (d.setIfInBounds (dstPos + i) (.addr a), true) else some (d, false)
          | none => none)
       | none => none)
    | r => r) (some (dst, true))

/-- The `Class` object of a type; for a type whose class is not part of the translated program,
    an object of which only the identity is known (the JVM would load the class here; whatever
    the program does with it is outside the model). -/
def Heap.mirrorOpt (h : Heap) (P : ClassTable) (t : Option Ty) : Nat × Heap :=
  match t with
  | some t => h.mirror P t
  | none => (h.size, h.alloc (.opaque "a class that is not part of the translated program"))

/-- A new `Class[]` holding the `Class` objects of these types (see `Heap.mirrorOpt`). -/
def classArrayOpt (P : ClassTable) (h : Heap) (ts : List (Option Ty)) : Nat × Heap :=
  let r := ts.foldl (fun (acc : Array Ref × Heap) t => (acc.1.push (.addr (acc.2.mirrorOpt P t).1), (acc.2.mirrorOpt P t).2)) (#[], h)
  (r.2.size, r.2.alloc (.rarr (.cls Cls.class_) r.1))

/-- A new `byte[]` with these bytes, or `null` (HotSpot's `Annotations::make_java_array`). -/
def optBytes (h : Heap) (bs : Option (List Nat)) : Ref × Heap :=
  match bs with
  | some bs => (.addr h.size, h.alloc (.iarr .byte (bs.map byteOf).toArray))
  | none => (.null, h)

/-- A new `java.lang.reflect.Field` for field number `slot` of class `c`, with the fields
    HotSpot's `Reflection::new_field` sets: the declaring class, the slot, the interned name,
    the type, the modifiers, the signature and the annotation bytes. -/
def newField (P : ClassTable) (raw : String → Option (List Nat)) (fieldCls c slot : Nat) (f : FieldMeta) (h : Heap) :
    Option (Nat × Heap) :=
  match some f.ty with
  | none => none
  | some t =>
    let nm := h.intern f.name
    let ty := nm.2.mirrorOpt P t
    let cl := ty.2.mirror P (.cls c)
    let sg : Ref × Heap :=
      match f.signature with
      | some s => (.addr (cl.2.newString s).1, (cl.2.newString s).2)
      | none => (.null, cl.2)
    let an := optBytes sg.2 (raw ("field " ++ toString slot))
    let fs := P.fieldsOf fieldCls
    let fs := P.setField fieldCls fs "clazz" (.ref (.addr cl.1))
    let fs := P.setField fieldCls fs "slot" (.int (BitVec.ofNat 32 slot))
    let fs := P.setField fieldCls fs "name" (.ref (.addr nm.1))
    let fs := P.setField fieldCls fs "type" (.ref (.addr ty.1))
    let fs := P.setField fieldCls fs "modifiers" (.int (BitVec.ofNat 32 f.modifiers))
    let fs := P.setField fieldCls fs "trustedFinal" (.int (bif f.trustedFinal then 1#32 else 0#32))
    let fs := P.setField fieldCls fs "signature" (.ref sg.1)
    let fs := P.setField fieldCls fs "annotations" (.ref an.1)
    some (an.2.size, an.2.alloc (.obj fieldCls fs))

/-- `some` of all the elements, if none is missing. -/
def allSome {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (allSome xs).map fun r => x :: r

/-- A new `Class[]` holding the `Class` objects of these types. -/
def classArray (P : ClassTable) (h : Heap) (ts : List Ty) : Nat × Heap :=
  let r := ts.foldl (fun (acc : Array Ref × Heap) t => (acc.1.push (.addr (acc.2.mirror P t).1), (acc.2.mirror P t).2)) (#[], h)
  (r.2.size, r.2.alloc (.rarr (.cls Cls.class_) r.1))

/-- An object of which only the identity is known, if `present`; else `null`. -/
def optOpaque (h : Heap) (present : Bool) (what : String) : Ref × Heap :=
  bif present then (.addr h.size, h.alloc (.opaque what)) else (.null, h)

/-- A new `java.lang.reflect.Constructor` (class id `cc`) or `Method` (class id `mc`) for entry
    `slot` of class `c`, with the fields HotSpot's `Reflection::new_constructor` /
    `new_method` set. -/
def newExec (P : ClassTable) (raw : String → Option (List Nat)) (ec c slot : Nat) (e : ExecMeta) (isMethod : Bool) (h : Heap) :
    Option (Nat × Heap) :=
  match some e.params, some e.exceptions, some e.ret with
  | some ps, some xs, some rt =>
    let cl := h.mirror P (.cls c)
    let pa := classArrayOpt P cl.2 ps
    let xa := classArrayOpt P pa.2 xs
    let sg : Ref × Heap :=
      match e.signature with
      | some s => (.addr (xa.2.newString s).1, (xa.2.newString s).2)
      | none => (.null, xa.2)
    let an := optBytes sg.2 (raw ("exec " ++ toString slot))
    let pn := optBytes an.2 (raw ("exec " ++ toString slot ++ " param"))
    let fs := P.fieldsOf ec
    let fs := P.setField ec fs "clazz" (.ref (.addr cl.1))
    let fs := P.setField ec fs "slot" (.int (BitVec.ofNat 32 slot))
    let fs := P.setField ec fs "parameterTypes" (.ref (.addr pa.1))
    let fs := P.setField ec fs "exceptionTypes" (.ref (.addr xa.1))
    let fs := P.setField ec fs "modifiers" (.int (BitVec.ofNat 32 e.modifiers))
    let fs := P.setField ec fs "signature" (.ref sg.1)
    let fs := P.setField ec fs "annotations" (.ref an.1)
    let fs := P.setField ec fs "parameterAnnotations" (.ref pn.1)
    bif isMethod then
      let nm := pn.2.intern e.name
      let rm := nm.2.mirrorOpt P rt
      let ad := optBytes rm.2 (raw ("exec " ++ toString slot ++ " default"))
      let fs := P.setField ec fs "name" (.ref (.addr nm.1))
      let fs := P.setField ec fs "returnType" (.ref (.addr rm.1))
      let fs := P.setField ec fs "annotationDefault" (.ref ad.1)
      some (ad.2.size, ad.2.alloc (.obj ec fs))
    else some (pn.2.size, pn.2.alloc (.obj ec fs))
  | _, _, _ => none

/-- The order in which the JVM lists the methods of a class is not specified (HotSpot keeps
    them sorted by the addresses of their names): the environment chooses it.  Every order
    is possible (a Fisher–Yates shuffle with the answers to one question). -/
def envOrder {α : Type} (env : Env) (k : Nat) (xs : Array α) : Array α :=
  (List.range xs.size).foldl (fun acc t =>
    let i := xs.size - 1 - t
    acc.swapIfInBounds i (choice (i + 1) (env.answer k ("order " ++ toString t) []))) xs

/-- `envOrder` asked by the program: the order, with its questions in the log. -/
def Heap.orderAt {α : Type} (h : Heap) (env : Env) (k : Nat) (xs : Array α) : Array α × Heap :=
  (envOrder env k xs, (List.range xs.size).foldl (fun acc t => acc.note (.num k ("order " ++ toString t) [])) h)

/-- `Class.getDeclaredConstructors0` / `getDeclaredMethods0`: a new array with a new object
    per declared constructor (method), in an order the environment chooses. -/
def declaredExecs (env : Env) (P : ClassTable) (raw : String → Option (List Nat)) (ec c : Nat) (execs : List ExecMeta)
    (isMethod publicOnly : Bool) (h : Heap) : Option (Nat × Heap) :=
  let sel := (execs.zipIdx.filter fun p =>
    (bif isMethod then p.1.name != "<init>" && p.1.name != "<clinit>" else p.1.name == "<init>") &&
    (!publicOnly || p.1.isPublic)).toArray
  let o := h.orderAt env h.asked sel
  let r := o.1.foldl (fun (acc : Option (Array Ref × Heap)) (p : ExecMeta × Nat) =>
    match acc with
    | some (refs, h') => (newExec P raw ec c p.2 p.1 isMethod h').map fun q => (refs.push (.addr q.1), q.2)
    | none => none) (some (#[], o.2.ask))
  r.map fun q => (q.2.size, q.2.alloc (.rarr (.cls ec) q.1))

/-- The class and the entry a `java.lang.reflect.Method` or `Constructor` object stands for. -/
def execOf (refl : Meta) (P : ClassTable) (h : Heap) (e : Ref) : Option (Nat × ExecMeta) :=
  match e with
  | .addr a =>
    (match h.get? a with
     | some (.obj ec fs) =>
       (match (P.fieldIdx? ec "clazz").bind (fun i => fs[i]?), (P.fieldIdx? ec "slot").bind (fun i => fs[i]?) with
        | some (.ref cr), some (.int slot) =>
          (match h.mirrorTy? cr with
           | some (.cls c) => ((refl.execs c)[slot.toNat]?).map fun m => (c, m)
           | _ => none)
        | _, _ => none)
     | _ => none)
  | .null => none

/-- The class and the number of the member a `Field`, `Method` or `Constructor` object stands for. -/
def memberSlot? (P : ClassTable) (h : Heap) (e : Ref) : Option (Nat × Nat) :=
  match e with
  | .addr a =>
    (match h.get? a with
     | some (.obj ec fs) =>
       (match (P.fieldIdx? ec "clazz").bind (fun i => fs[i]?), (P.fieldIdx? ec "slot").bind (fun i => fs[i]?) with
        | some (.ref cr), some (.int slot) =>
          (match h.mirrorTy? cr with
           | some (.cls c) => some (c, slot.toNat)
           | _ => none)
        | _, _ => none)
     | _ => none)
  | .null => none

/-- Kinds of primitive values in reflection's argument conversion. -/
inductive PKind where
  | bool | byte | char | short | int | long | float | double
deriving DecidableEq

def PKind.ofTy : Ty → Option PKind
  | .prim .bool => some .bool | .prim .byte => some .byte | .prim .char => some .char
  | .prim .short => some .short | .prim .int => some .int | .prim .float => some .float
  | .long => some .long | .double => some .double
  | _ => none

/-- The primitive kind a wrapper class (`java.lang.Integer`, ...) boxes. -/
def wrapperKind (refl : Meta) (c : Nat) : Option PKind :=
  [("java/lang/Boolean", PKind.bool), ("java/lang/Byte", .byte), ("java/lang/Character", .char),
   ("java/lang/Short", .short), ("java/lang/Integer", .int), ("java/lang/Long", .long),
   ("java/lang/Float", .float), ("java/lang/Double", .double)].findSome? fun p =>
    bif refl.classNamed p.1 == some c then some p.2 else none

/-- Widening of a primitive value from kind `s` to kind `d`, where reflection allows it
    (JLS §5.1.2; `boolean` only to itself). -/
def widenTo (s d : PKind) (v : Value) : Option Value :=
  match s, d, v with
  | .bool, .bool, .int x => some (.int x)
  | .byte, .byte, .int x => some (.int x) | .byte, .short, .int x => some (.int x)
  | .char, .char, .int x => some (.int x) | .short, .short, .int x => some (.int x)
  | .byte, .int, .int x => some (.int x) | .char, .int, .int x => some (.int x)
  | .short, .int, .int x => some (.int x) | .int, .int, .int x => some (.int x)
  | .byte, .long, .int x => some (.long (x.signExtend 64)) | .char, .long, .int x => some (.long (x.zeroExtend 64))
  | .short, .long, .int x => some (.long (x.signExtend 64)) | .int, .long, .int x => some (.long (x.signExtend 64))
  | .long, .long, .long x => some (.long x)
  | .byte, .float, .int x => some (.float (F32.ofI32 x)) | .char, .float, .int x => some (.float (F32.ofI32 x))
  | .short, .float, .int x => some (.float (F32.ofI32 x)) | .int, .float, .int x => some (.float (F32.ofI32 x))
  | .long, .float, .long x => some (.float (F32.ofI64 x)) | .float, .float, .float x => some (.float x)
  | .byte, .double, .int x => some (.double (F64.ofI32 x)) | .char, .double, .int x => some (.double (F64.ofI32 x))
  | .short, .double, .int x => some (.double (F64.ofI32 x)) | .int, .double, .int x => some (.double (F64.ofI32 x))
  | .long, .double, .long x => some (.double (F64.ofI64 x)) | .float, .double, .float x => some (.double (F32.toF64 x))
  | .double, .double, .double x => some (.double x)
  | _, _, _ => none

/-- A reflective argument as a value of parameter type `t`: a reference must be assignable;
    for a primitive parameter the argument is a wrapper object, unboxed and widened
    (`Reflection::invoke` in HotSpot).  `none`: `IllegalArgumentException`. -/
def reflArg (refl : Meta) (P : ClassTable) (h : Heap) (r : Ref) (t : Ty) : Option Value :=
  match PKind.ofTy t with
  | some d =>
    (match r with
     | .addr a =>
       (match h.get? a with
        | some (.obj wc fs) =>
          (match wrapperKind refl wc, (P.fieldIdx? wc "value").bind fun i => fs[i]? with
           | some s, some v => widenTo s d v
           | _, _ => none)
        | _ => none)
     | .null => none)
  | none =>
    (match r with
     | .null => some (.ref .null)
     | .addr a => (h.tyOf? a).bind fun s => bif P.subTy s t then some (.ref (.addr a)) else none)

/-- The argument values of a reflective call (`args` is the `Object[]`, or `null` for none). -/
def reflArgs (refl : Meta) (P : ClassTable) (h : Heap) (args : Ref) (e : ExecMeta) : Option (List Value) :=
  let elems : Option (List Ref) :=
    match args with
    | .null => some []
    | .addr a => (match h.get? a with | some (.rarr _ d) => some d.toList | _ => none)
  match elems, allSome e.params with
  | some rs, some ts =>
    bif decide (rs.length = ts.length) then allSome ((rs.zip ts).map fun p => reflArg refl P h p.1 p.2) else none
  | _, _ => none

/-- Why the arguments of a reflective call do not fit, as the JVM's own implementation of
    such calls says it (HotSpot, `Reflection::invoke`: their number first, then each in its
    turn): the message of the IllegalArgumentException — none for `null` where a primitive
    type is asked for.  `none`: outside the model (a type that is not part of the program). -/
def reflMisfit (refl : Meta) (P : ClassTable) (h : Heap) (args : Ref) (e : ExecMeta) : Option (Option String) :=
  let elems : Option (List Ref) :=
    match args with
    | .null => some []
    | .addr a => (match h.get? a with | some (.rarr _ d) => some d.toList | _ => none)
  match elems, allSome e.params with
  | some rs, some ts =>
    bif !decide (rs.length = ts.length) then some (some "wrong number of arguments")
    else
      ((rs.zip ts).find? fun p => (reflArg refl P h p.1 p.2).isNone).map fun p =>
        -- (a `null` that does not fit: for a primitive type — `reflArg` takes it for any other)
        bif decide (p.1 = .null) then none else some "argument type mismatch"
  | _, _ => none

/-- What a reflective call calls (`Reflection::invoke`): the method itself if it is static,
    private or a constructor; otherwise the method the receiver's class selects. -/
def reflTarget (P : ClassTable) (c : Nat) (e : ExecMeta) (g : Nat) : Target :=
  bif e.isStatic then .static c g
  else bif e.isPrivate || e.name == "<init>" then .special g
  else bif (match P c with | some C => C.isInterface | none => false) then .interface c g
  else .virtual g

/-- `Class.getDeclaredFields0(publicOnly)`: a new `Field[]` with a new `Field` per declared
    field, in class-file order (HotSpot's `JVM_GetClassDeclaredFields`). -/
def declaredFields (P : ClassTable) (raw : String → Option (List Nat)) (fieldCls c : Nat) (fields : List FieldMeta)
    (publicOnly : Bool) (h : Heap) : Option (Nat × Heap) :=
  let r := (fields.zipIdx).foldl (fun (acc : Option (Array Ref × Heap)) (p : FieldMeta × Nat) =>
    match acc with
    | some (refs, h') =>
      bif publicOnly && decide (p.1.modifiers % 2 = 0) then some (refs, h')
      else (newField P raw fieldCls c p.2 p.1 h').map fun q => (refs.push (.addr q.1), q.2)
    | none => none) (some (#[], h))
  r.map fun q => (q.2.size, q.2.alloc (.rarr (.cls fieldCls) q.1))

/-- The type a name denotes for `Class.forName`: a binary class name (`java.lang.String`), or
    the descriptor of an array type with dots in its class names (`[Ljava.lang.String;`, `[[I`). -/
def forNameTy (refl : Meta) : List Char → Option Ty
  | '[' :: rest =>
    (match rest with
     | ['Z'] => some (.arr (.prim .bool)) | ['B'] => some (.arr (.prim .byte)) | ['C'] => some (.arr (.prim .char))
     | ['S'] => some (.arr (.prim .short)) | ['I'] => some (.arr (.prim .int)) | ['F'] => some (.arr (.prim .float))
     | ['J'] => some (.arr .long) | ['D'] => some (.arr .double)
     | '[' :: _ => (forNameTy refl rest).map .arr
     | 'L' :: cs =>
       bif cs.getLast? == some ';' && !cs.contains '/' then
         (refl.classNamed (String.ofList (cs.dropLast.map fun c => if c == '.' then '/' else c))).map fun c => .arr (.cls c)
       else none
     | _ => none)
  | cs =>
    bif cs.contains '/' || cs.contains ';' || cs.isEmpty then none
    else (refl.classNamed (String.ofList (cs.map fun c => if c == '.' then '/' else c))).map .cls

/-- Number of the loader a `ClassLoader` reference stands for (`JVM.Class.loader`), if the
    model knows the object. -/
def loaderKind (h : Heap) (r : Ref) : Option Nat :=
  match r with
  | .null => some 0
  | .addr a =>
    bif h.named.lookup "class loader 1" == some a then some 1
    else bif h.named.lookup "class loader 2" == some a then some 2
    else none

/-! ### Method handles: member names

`java.lang.invoke.MemberName` is the JDK's symbolic reference to a field or method; the JVM
resolves it (`MethodHandleNatives.resolve`, HotSpot's `MethodHandles::resolve_MemberName`)
and calls what it names (`MethodHandle.linkToStatic` and the other linker intrinsics).
The JVM keeps the result of resolution in fields that Java code cannot see; the model finds
the member again from the fields it can see (the declaring class, the name, the type). -/

/-- Descriptor of a type as in a method descriptor (`Ljava/lang/String;`, `[I`). -/
def ClassTable.descOf (P : ClassTable) : Ty → String
  | .prim .bool => "Z" | .prim .byte => "B" | .prim .char => "C" | .prim .short => "S"
  | .prim .int => "I" | .prim .float => "F" | .long => "J" | .double => "D" | .void => "V"
  | .cls c => "L" ++ (match P c with | some C => C.name | none => "?") ++ ";"
  | .arr e => "[" ++ P.descOf e

/-- The value of field `name` of the object at `a`. -/
def Heap.field? (h : Heap) (P : ClassTable) (a : Nat) (name : String) : Option Value :=
  match h.get? a with
  | some (.obj c fs) => (P.fieldIdx? c name).bind fun i => fs[i]?
  | _ => none

/-- Parameter and return types of a `java.lang.invoke.MethodType` object. -/
def methodTypeOf (P : ClassTable) (h : Heap) (t : Ref) : Option (List Ty × Ty) :=
  match t with
  | .addr a =>
    (match h.field? P a "rtype", h.field? P a "ptypes" with
     | some (.ref r), some (.ref (.addr pa)) =>
       (match h.mirrorTy? r, h.get? pa with
        | some rt, some (.rarr _ ps) => (allSome (ps.toList.map fun p => h.mirrorTy? p)).map fun ts => (ts, rt)
        | _, _ => none)
     | _, _ => none)
  | .null => none

/-- What the Java-visible fields of a `MemberName` say: the class, the name, the type, the flags. -/
def memberOf (P : ClassTable) (h : Heap) (mn : Nat) : Option (Nat × String × Ref × Nat) :=
  match h.field? P mn "clazz", h.field? P mn "name", h.field? P mn "type", h.field? P mn "flags" with
  | some (.ref cr), some (.ref (.addr na)), some (.ref tr), some (.int flags) =>
    (match h.mirrorTy? cr, h.strUnits? na with
     | some (.cls c), some us => some (c, String.ofList (us.map Char.ofNat), tr, flags.toNat)
     | _, _ => none)
  | _, _, _, _ => none

def ExecMeta.hasType (e : ExecMeta) (name : String) (ps : List Ty) (r : Ty) : Bool :=
  e.name == name && decide (e.params = ps.map some) && decide (e.ret = some r)

/-- The first class from `c` up its superclasses that declares a method satisfying `p`
    (JVMS §5.4.3.3, the steps that look at classes). -/
def lookupExec (refl : Meta) (P : ClassTable) : Nat → Nat → (ExecMeta → Bool) → Option (Nat × ExecMeta)
  | 0, _, _ => none
  | n+1, c, p =>
    match (refl.execs c).find? p with
    | some e => some (c, e)
    | none =>
      match (P c).bind (·.super) with
      | some s => lookupExec refl P n s p
      | none => none

/-- The same for a field with this name and type (JVMS §5.4.3.2, without the superinterfaces). -/
def lookupField (refl : Meta) (P : ClassTable) : Nat → Nat → String → Ty → Option (Nat × FieldMeta)
  | 0, _, _, _ => none
  | n+1, c, name, t =>
    match (refl.fields c).find? (fun f => f.name == name && decide (f.ty = some t)) with
    | some f => some (c, f)
    | none =>
      match (P c).bind (·.super) with
      | some s => lookupField refl P n s name t
      | none => none

/-- Does a superinterface of `c` declare a member that `p` accepts?  (Resolution would have
    to weigh it against what the superclasses declare; the model then gives up.) -/
def interfaceDeclares (P : ClassTable) (c : Nat) (p : Nat → Bool) : Bool :=
  match P c with
  | some C => C.supers.any fun s => (match P s with | some S => S.isInterface | none => false) && p s
  | none => false

/-- The package part of an internal class name (`java/lang` for `java/lang/String`). -/
def packageOf (name : String) : String :=
  String.ofList ((name.toList.reverse.dropWhile (· != '/')).drop 1).reverse

/-- Are classes `k` and `d` in the same run-time package (same package name, same defining loader)? -/
def samePackage (P : ClassTable) (k d : Nat) : Bool :=
  match P k, P d with
  | some K, some D => packageOf K.name == packageOf D.name && decide (K.loader = D.loader)
  | _, _ => false

/-- The access check of resolution (JVMS §5.4.4; HotSpot: `Reflection::verify_class_access` and
    `verify_member_access`): may class `caller` (none: no check) refer through class `c` to a
    member with access flags `modifiers` that class `d` declares?  `none` where the answer needs
    what the model does not have (which packages a module exports, a nest host outside the
    program). -/
def memberAccess (refl : Meta) (P : ClassTable) (h : Heap) (caller : Ref) (c d modifiers : Nat) : Option Bool :=
  match caller with
  | .null => some true
  | r =>
    (match h.mirrorTy? r with
     | some (.cls k) =>
       let isPublic := decide (modifiers % 2 = 1)
       let isPrivate := decide ((modifiers / 2) % 2 = 1)
       let isProtected := decide ((modifiers / 4) % 2 = 1)
       let isStatic := decide ((modifiers / 8) % 2 = 1)
       -- the class named by the reference
       let classOk : Option Bool :=
         bif decide (k = c) || samePackage P k c then some true
         else bif decide (refl.classFlags c % 2 = 1) then
           -- (HotSpot: Reflection::verify_class_access)  a public class: of the same module; or
           -- of a module the caller's module reads, in a package exported to it.  What the
           -- model knows is what the modules' descriptors say; readability and exports added
           -- at run time it does not know.
           let mk := P.moduleOf (.cls k)
           let mc := P.moduleOf (.cls c)
           bif mk == mc && (mk != "" || decide (P.loaderOf (.cls k) = P.loaderOf (.cls c))) then some true
           else bif mc == "" then (bif mk == "" then some true else none)
           else bif mk == "" || (refl.reads mk).contains mc then
             (match refl.exports mc ((packageOf (match P c with | some C => C.name | none => "")).replace "/" ".") with
              | some [] => some true
              | some ts => bif ts.contains mk then some true else none
              | none => none)
           else none
         else some false
       -- the member
       let memberOk : Option Bool :=
         bif decide (k = d) || isPublic then some true
         else bif isProtected && !(match P k with | some K => K.isInterface | none => true) && P.isSub k d &&
                 (isStatic || decide (k = c) || decide (d = c) || P.isSub k c || P.isSub c k) then some true
         else bif !isPrivate && samePackage P k d then some true
         else bif isPrivate then
           (match refl.nestHost k, refl.nestHost d with
            | some a, some b => some (decide (a = b))
            | _, _ => none)
         else some false
       (match classOk, memberOk with
        | some true, some true => some true
        | some false, _ => some false
        | some true, some false => some false
        | _, _ => none)
     | _ => none)

/-- The superinterfaces of `c` (and `c` itself, if it is an interface) that declare a method
    with this name and type which is neither private nor static; `concrete`: only one with a body. -/
def interfaceMethods (refl : Meta) (P : ClassTable) (c : Nat) (name : String) (ps : List Ty) (r : Ty) (concrete : Bool) : List Nat :=
  match P c with
  | some C =>
    ((bif C.isInterface then [c] else []) ++ C.supers).filter fun s =>
      (match P s with | some S => S.isInterface | none => false) &&
      (refl.execs s).any fun e => e.hasType name ps r && !e.isStatic && !e.isPrivate &&
        (!concrete || decide ((e.modifiers / 1024) % 2 = 0))
  | none => []

/-- Method resolution (JVMS §5.4.3.3, §5.4.3.4): the class or interface that declares the
    method `c.name` refers to, and the method.  First `c` and its superclasses (for an
    interface: `c`, then `Object`); then the superinterfaces: the one maximally specific
    method with a body, or else the only one there is.  `.error none`: there is no such
    method; `.error (some _)`: the JVM chooses among several abstract ones, the model does not. -/
def resolveMethod (refl : Meta) (P : ClassTable) (c : Nat) (name : String) (ps : List Ty) (r : Ty) :
    Except (Option String) (Nat × ExecMeta) :=
  let inIface := fun (i : Nat) => ((refl.execs i).find? fun e => e.hasType name ps r).map fun e => (i, e)
  let viaInterfaces : Except (Option String) (Nat × ExecMeta) :=
    let conc := interfaceMethods refl P c name ps r true
    (match conc.filter (fun i => !conc.any fun j => decide (j ≠ i) && P.isSub j i) with
     | [i] => (match inIface i with | some x => .ok x | none => .error none)
     | _ =>
       (match interfaceMethods refl P c name ps r false with
        | [] => .error none
        | [i] => (match inIface i with | some x => .ok x | none => .error none)
        | _ => .error (some "several superinterfaces declare it")))
  bif (match P c with | some C => C.isInterface | none => false) then
    (match inIface c with
     | some x => .ok x
     | none =>
       (match (refl.execs Cls.object).find? (fun e => e.hasType name ps r && e.isPublic && !e.isStatic) with
        | some e => .ok (Cls.object, e)
        | none => viaInterfaces))
  else
    (match lookupExec refl P 1000 c (fun e => e.hasType name ps r) with
     | some x => .ok x
     | none => viaInterfaces)

/-- `MethodHandleNatives.resolve(self, caller, lookupMode, speculativeResolve)`: fill in
    `self` with the member it names — its declaring class and its flags (the access flags, the
    kind of member, the kind of reference: `MethodHandles::init_method_MemberName`,
    `init_field_MemberName`) — and return it.  Supported: static methods and fields. -/
def resolveMember (refl : Meta) (P : ClassTable) (mn : Nat) (caller : Ref) (speculative : Bool) (h : Heap) : NativeResult :=
  match h.get? mn, memberOf P h mn with
  | some (.obj mc fs), some (c, name, tr, flags) =>
    let kind := (flags / 16777216) % 16
    -- no such member, or one the caller may not access: a LinkageError, which a speculative
    -- resolution turns into the answer `null`
    -- (the error's message is HotSpot's: an object of which only the identity is known)
    let linkageError := fun (helper : String) =>
      bif speculative then NativeResult.ret (some (.ref .null)) h
      else
        (match refl.classNamed "jvm2lean/Boot" with
         | some b =>
           (match refl.declared b (helper ++ ":(Ljava/lang/String;)V") with
            | some g => .call (.static b g) [.ref (.addr h.size)] (h.alloc (.opaque "the detail message of an error of resolution"))
            | none => .fail (.unsupported ("resolution of " ++ name ++ " fails (a LinkageError)")))
         | none => .fail (.unsupported ("resolution of " ++ name ++ " fails (a LinkageError)")))
    let notFound : NativeResult :=
      linkageError (bif decide ((flags / 262144) % 2 = 1) then "noSuchFieldError" else "noSuchMethodError")
    let noAccess : NativeResult := linkageError "illegalAccessError"
    let finish := fun (d flags' : Nat) (withMethod : Bool) =>
      let cl := h.mirror P (.cls d)
      let rm : Ref × Heap :=
        bif withMethod then
          (match refl.classNamed "java/lang/invoke/ResolvedMethodName" with
           | some rc =>
             (.addr cl.2.size, cl.2.alloc (.obj rc (P.setField rc (P.fieldsOf rc) "vmholder" (.ref (.addr cl.1)))))
           | none => (.null, cl.2))
        else (.null, cl.2)
      let fs := P.setField mc fs "clazz" (.ref (.addr cl.1))
      let fs := P.setField mc fs "flags" (.int (BitVec.ofNat 32 flags'))
      let fs := P.setField mc fs "method" (.ref rm.1)
      NativeResult.ret (some (.ref (.addr mn))) (rm.2.put mn (.obj mc fs))
    bif decide ((flags / 65536) % 2 = 1) || decide ((flags / 131072) % 2 = 1) then     -- IS_METHOD, IS_CONSTRUCTOR
      (match methodTypeOf P h tr with
       | some (ps, r) =>
         let ctor := decide ((flags / 131072) % 2 = 1)
         -- the JVM's own linkers and invokers (JVMS §2.9.3) have every type
         bif (match P c with | some C => C.name == "java/lang/invoke/MethodHandle" | none => false) &&
            (name == "invokeBasic" || name == "linkToStatic" || name == "linkToVirtual" || name == "linkToSpecial" ||
             name == "linkToInterface" || name == "linkToNative") then
           -- (native, synthetic, final; the linkers are static: HotSpot's Method::make_method_handle_intrinsic)
           bif name == "invokeBasic" then finish c (4368 + 65536 + 7 * 16777216) true
           else finish c (4376 + 65536 + 6 * 16777216) true
         else bif decide (kind = 6) then                     -- REF_invokeStatic
           (match lookupExec refl P 1000 c (fun e => e.hasType name ps r) with
            | some (d, e) =>
              bif !e.isStatic then
                linkageError "incompatibleClassChange"
              else
                (match memberAccess refl P h caller c d e.modifiers with
                 | some true =>
                   finish d (e.modifiers % 8192 + 65536 + 6 * 16777216 + (bif e.callerSensitive then 1048576 else 0)) true
                 | some false => noAccess
                 | none => .fail (.unsupported ("the access check of the resolution of method " ++ name)))
            | none =>
              bif interfaceDeclares P c (fun s => (refl.execs s).any fun e => e.hasType name ps r) then
                .fail (.unsupported ("resolution of method " ++ name ++ " through a superinterface"))
              else notFound)
         else bif decide (kind = 5) || decide (kind = 7) || decide (kind = 8) || decide (kind = 9) then
           (match resolveMethod refl P c name ps r with
            | .ok (d, e) =>
              bif e.isStatic then
                linkageError "incompatibleClassChange"
              else
                (match memberAccess refl P h caller c d e.modifiers with
                 | some true =>
                   let dIface := (match P d with | some D => D.isInterface | none => false)
                   let cIface := (match P c with | some C => C.isInterface | none => false)
                   -- (HotSpot: MethodHandles::init_method_MemberName)  A method that cannot be
                   -- overridden — private, final, of a final class — is called directly; one found
                   -- in an interface, through a class, is a virtual call recorded for that class.
                   let direct := decide (kind = 7) || decide (kind = 8) || e.isPrivate ||
                     (!dIface && (decide ((e.modifiers / 16) % 2 = 1) || decide ((refl.classFlags d / 16) % 2 = 1)))
                   let k' := bif direct then 7 else bif dIface && cIface then 9 else 5
                   finish (bif dIface && !cIface && !direct then c else d)
                     (e.modifiers % 8192 + (bif ctor then 131072 else 65536) + k' * 16777216 + (bif e.callerSensitive then 1048576 else 0)) true
                 | some false => noAccess
                 | none => .fail (.unsupported ("the access check of the resolution of method " ++ name)))
            | .error none => notFound
            | .error (some why) => .fail (.unsupported ("resolution of method " ++ name ++ ": " ++ why)))
         else .fail (.unsupported ("MethodHandleNatives.resolve of method " ++ name ++ " (reference kind " ++ toString kind ++ ")"))
       | none => .fail (.unsupported "MethodHandleNatives.resolve of a member whose type is not a MethodType"))
    else bif decide ((flags / 262144) % 2 = 1) then     -- IS_FIELD
      (match h.mirrorTy? tr with
       | some t =>
         (match lookupField refl P 1000 c name t with
          | some (d, f) =>
            bif decide (d ≠ c) && interfaceDeclares P c (fun s => (refl.fields s).any fun g => g.name == name) then
              .fail (.unsupported ("resolution of field " ++ name ++ " with a superinterface that declares one of that name"))
            else
            (match memberAccess refl P h caller c d f.modifiers with
             | none => .fail (.unsupported ("the access check of the resolution of field " ++ name))
             | some false => noAccess
             | some true =>
              let isStatic := decide ((f.modifiers / 8) % 2 = 1)
              let k := (bif isStatic then 2 else 1) + (bif decide (kind = 3) || decide (kind = 4) then 2 else 0)
              -- (the modifiers of a field are the flags a JVM keeps of those in the class file:
              -- JVM_RECOGNIZED_FIELD_MODIFIERS, 0x50DF — the converter has left the others out)
              finish d (f.modifiers + 262144 + k * 16777216 + (bif f.trustedFinal then 2097152 else 0)) false)
          | none =>
            bif interfaceDeclares P c (fun s => (refl.fields s).any fun g => g.name == name) then
              .fail (.unsupported ("resolution of field " ++ name ++ " through a superinterface"))
            else notFound)
       | none => .fail (.unsupported "MethodHandleNatives.resolve of a field whose type is not a Class"))
    else .fail (.unsupported ("MethodHandleNatives.resolve of " ++ name ++ " (not a method or field)"))
  | some _, none => .fail (.unsupported "MethodHandleNatives.resolve of a MemberName the model cannot read")
  | o, _ => .fail (badObj o)

/-- The static method a resolved `MemberName` names. -/
def memberTarget (refl : Meta) (P : ClassTable) (h : Heap) (mn : Nat) : Except String Target :=
  match memberOf P h mn with
  | some (c, name, tr, flags) =>
    bif decide ((flags / 65536) % 2 = 1) && decide ((flags / 16777216) % 16 = 6) then
      (match methodTypeOf P h tr with
       | some (ps, r) =>
         (match (refl.execs c).find? (fun e => e.hasType name ps r) with
          | some e =>
            (match e.id with
             | some g => bif e.isStatic then .ok (.static c g) else .error ("call of " ++ name ++ " through a MemberName that is not static")
             | none => .error ("call through a MemberName of a method that is not part of the translated program: " ++ name))
          | none => .error ("call through a MemberName that names no method: " ++ name))
       | none => .error "call through a MemberName whose type is not a MethodType")
    else .error ("call through a MemberName that is not a static method: " ++ name)
  | none => .error "call through a MemberName the model cannot read"

/-- Call the static method that the `MemberName` at the end of `args` names, with the other
    arguments (`MethodHandle.linkToStatic`); with `appendix`, the argument before it is passed
    last unless it is null (how the JVM calls the method a signature-polymorphic call site is
    linked to, JVMS §5.4.3.3 and `MethodHandleNatives.linkMethod`). -/
def callMember (refl : Meta) (P : ClassTable) (args : List Value) (appendix : Bool) (h : Heap) : NativeResult :=
  match args.getLast? with
  | some (.ref (.addr mn)) =>
    (match memberTarget refl P h mn with
     | .ok t =>
       let rest := args.dropLast
       bif appendix then
         (match rest.getLast? with
          | some (.ref .null) => .call t rest.dropLast h
          | some _ => .call t rest h
          | none => .fail .stuck)
       else .call t rest h
     | .error why => .fail (.unsupported why))
  | some (.ref .null) => .sys .nullPointer .none h
  | _ => .fail .stuck

/-- Does `pat` occur in `s`?  (By structural recursion: the kernel has to be able to evaluate
    what decides which native method a key names.) -/
def hasInfix : List Char → List Char → Bool
  | [], pat => pat.isEmpty
  | c :: cs, pat => pat.isPrefixOf (c :: cs) || hasInfix cs pat

/-- The key of the native method that stands for a linked signature-polymorphic call site
    (generated by the transcriber, one per call site). -/
def isLinkedSite (key : String) : Bool := hasInfix key.toList ".$linked:".toList

/-! ### Modules and class loaders as the JVM knows them

The fields `module` and `classLoader` of a `Class` object are set by the JVM.  It learns which
objects they are during start-up: a `Module` when `Module.defineModule0` defines it, the
platform and the application class loader when start-up has created them.  From then on the
model's `Class` objects refer to these objects (`Heap.named`), including the ones made before. -/

/-- The object the JVM keeps under `name` is from now on the one at `a`. -/
def Heap.rename (h : Heap) (name : String) (a : Nat) : Heap :=
  { h with named := (name, a) :: h.named.filter fun p => p.1 != name }

/-- Set field `field` of every existing `Class` object whose type satisfies `p` to `v`. -/
def Heap.patchMirrors (h : Heap) (P : ClassTable) (p : Ty → Bool) (field : String) (v : Value) : Heap :=
  h.mirrors.foldl (fun h' m =>
    bif p m.1 then
      (match h'.get? m.2 with
       | some (.obj c fs) => h'.put m.2 (.obj c (P.setField c fs field v))
       | _ => h')
    else h') h

/-- The packages of a module defined after start-up (the JVM's table of the packages of a
    class loader): `package <loader number> <name>` is the module's object.  (The modules of
    start-up are those of the JDK's image; the class table says which class is in which.) -/
def Heap.recordPackages (h : Heap) (k : Nat) (m : Nat) (pkgs : Ref) : Heap :=
  match pkgs with
  | .addr pa =>
    (match h.get? pa with
     | some (.rarr _ d) =>
       d.foldl (fun acc r =>
         match r with
         | .addr sa =>
           (match acc.strUnits? sa with
            | some us =>
              acc.rename ("package " ++ toString k ++ " " ++ String.ofList (us.map fun u => if u == 47 then '.' else Char.ofNat u)) m
            | none => acc)
         | .null => acc) h
     | _ => h)
  | .null => h

/-- `Module.defineModule0(module, ...)` (HotSpot: `Modules::define_module`): the module named
    `module.name` is this object.  For a module defined when the JVM has started (the
    application class loader exists), the packages it is defined with are recorded. -/
def defineModule (P : ClassTable) (m : Nat) (pkgs : Ref) (h : Heap) : NativeResult :=
  match h.field? P m "name" with
  | some (.ref (.addr na)) =>
    (match h.strUnits? na with
     | some us =>
       let name := String.ofList (us.map Char.ofNat)
       let h1 := (h.rename ("module " ++ name) m).patchMirrors P (fun t => P.moduleOf t == name) "module" (.ref (.addr m))
       bif (h.named.lookup "class loader 2").isSome then
         (match h.field? P m "loader" with
          | some (.ref l) =>
            (match loaderKind h l with
             | some k => .ret none (h1.recordPackages k m pkgs)
             -- (a loader of the program's: its packages by a number of the loader's own)
             | none =>
               (match l with
                | .addr la => .ret none (h1.recordPackages (1000000 + la) m pkgs)
                | .null => .fail .stuck))
          | _ => .fail .stuck)
       else .ret none h1
     | none => .fail .stuck)
  | _ => .fail (.unsupported "Module.defineModule0 of a module without a name")

/-- The nanoseconds a thread is to sleep or wait (none for a negative number). -/
def sleepNanos (n : I64) : Nat := bif n.slt 0#64 then 0 else n.toNat

/-- The libraries of the JDK whose loading does nothing a program can see: they have no
    `JNI_OnLoad`, or one that only keeps what the library needs for itself.  (`libawt`'s
    starts the system's window toolkit, unless the JVM is headless: of that a program sees
    nothing but through native methods, which the model has or reports one by one.
    `libsyslookup` is the JDK's way to the functions of the C library: those are the model's,
    ModelNative, tools/rt.) -/
def knownLibrary (path : String) : Bool :=
  ["extnet", "awt", "fontmanager", "management", "management_ext", "prefs", "rmi", "syslookup"].any fun n =>
    path.endsWith ("/lib" ++ n ++ ".dylib") || path.endsWith ("/lib" ++ n ++ ".so")

/-- Throw an exception with this message, by calling the method `helper` of `jvm2lean/Boot`
    (`ioException`: a `java.io.IOException`; `classNotFound`: a `ClassNotFoundException`). -/
def throwNamed (refl : Meta) (helper : String) (msg : List Nat) (h : Heap) : NativeResult :=
  match refl.classNamed "jvm2lean/Boot" with
  | some b =>
    (match refl.declared b (helper ++ ":(Ljava/lang/String;)V") with
     | some g => .call (.static b g) [.ref (.addr (h.newStringUnits msg).1)] (h.newStringUnits msg).2
     | none => .fail (.unsupported ("an exception the model cannot throw (" ++ helper ++ ")")))
  | none => .fail (.unsupported ("an exception the model cannot throw (" ++ helper ++ ")"))

/-! ### Classes defined at run time -/

/-- The name a class was defined with at run time (as `ClassLoader.defineClass` got it, with dots). -/
def Heap.runtimeName? (h : Heap) (c : Nat) : Option String :=
  (h.named.lookup ("defined " ++ toString c)).bind fun a => (h.strUnits? a).map fun us => String.ofList (us.map Char.ofNat)

/-- `Class.getName` of a type: for a class defined at run time, with the name it was defined
    with (`none`: it has not been defined). -/
def Heap.typeName? (h : Heap) (P : ClassTable) : Ty → Option String
  | .cls c =>
    bif P.isRuntimeTy (.cls c) then h.runtimeName? c else some (P.typeName (.cls c))
  | .arr e =>
    bif P.isRuntimeTy e then
      (match e with
       | .cls c => (h.runtimeName? c).map fun n => "[L" ++ n ++ ";"
       | e => (h.typeName? P e).map fun n => "[" ++ n)
    else some (P.typeName (.arr e))
  | t => some (P.typeName t)

/-- Does a class file match a class file cut at the entries with its name, for the name `entry`
    (the constant-pool entry: tag, length, bytes)? -/
def matchPieces (entry : List Nat) : List (List Nat) → List Nat → Bool
  | [], _ => false
  | [p], bs => bs == p
  | p :: rest, bs =>
    p.isPrefixOf bs && entry.isPrefixOf (bs.drop p.length) && matchPieces entry rest (bs.drop (p.length + entry.length))

/-- Is `file`, given to `defineClass` under the name `internal` (its entry in a constant pool:
    `entry`), the class file of the definable class `p`?  Its pieces fit; and a class file in
    one piece — it has its name in other places too — is the class only under the name it was
    generated with. -/
def definableMatch (P : ClassTable) (entry internal file : List Nat) (p : Nat × List (List Nat)) : Bool :=
  matchPieces entry p.2 file &&
    (decide (p.2.length ≠ 1) || (match P p.1 with | some C => utf16 C.name == internal | none => false))

/-- The class file that fits the pieces under the name with the constant-pool entry `entry`. -/
def joinPieces (entry : List Nat) : List (List Nat) → List Nat
  | [] => []
  | [p] => p
  | p :: rest => p ++ entry ++ joinPieces entry rest

/-- The class files of the program that are the class named `internal` (its entry in a
    constant pool: `entry`): of every definable class, as `definableMatch` has it. -/
def knownFiles (definable : List (Nat × List (List Nat))) (P : ClassTable) (entry internal : List Nat) : List (List Nat) :=
  definable.filterMap fun p =>
    bif decide (p.2.length ≠ 1) || (match P p.1 with | some C => utf16 C.name == internal | none => false) then
      some (joinPieces entry p.2)
    else none

/-- Is `file` the beginning, and not all, of one of these class files?  (A JVM reads a class
    file from its beginning and misses what is not there: `ClassFormatError`, "Truncated class
    file" — a class file says of everything in it how long it is, so no file is the beginning
    of another.) -/
def cutShort (known : List (List Nat)) (file : List Nat) : Bool :=
  known.any fun f => decide (file.length < f.length) && file.isPrefixOf f

/-- Is one of these class files the beginning, and not all, of `file`? -/
def cutLong (known : List (List Nat)) (file : List Nat) : Bool :=
  known.any fun f => decide (f.length < file.length) && f.isPrefixOf file

/-- The name (as a class file has it, in ASCII) of a class of the program whose file `file` is,
    or begins with, when that name is another one than `internal`: a JVM that is given a class
    file under a name the class does not have refuses it (`NoClassDefFoundError`, "wrong
    name"), and it has read the name before it comes to the file's end. -/
def wrongName (definable : List (Nat × List (List Nat))) (P : ClassTable) (internal file : List Nat) : Option (List Nat) :=
  definable.findSome? fun p =>
    match p.2 with
    | [] => none
    | [piece] =>
      (match P p.1 with
       | some C => bif piece.isPrefixOf file && !(utf16 C.name == internal) then some (utf16 C.name) else none
       | none => none)
    | first :: _ =>
      -- (the name the file has where the pieces leave room for one)
      bif first.isPrefixOf file then
        (match file.drop first.length with
         | 1 :: a :: b :: rest =>
           let own := rest.take (256 * a + b)
           bif decide (own.length = 256 * a + b) && !(own == internal) &&
              own.all (fun x => decide (0 < x) && decide (x < 128)) &&
              (joinPieces (1 :: a :: b :: own) p.2).isPrefixOf file then some own
           else none
         | _ => none)
      else none

/-- The name a class file has if it is, or begins with, the file of the definable class `p`:
    the class's own for a file in one piece, for one in pieces the name that stands between
    them — with the whole file of the class under that name. -/
def fileOf (P : ClassTable) (p : Nat × List (List Nat)) (file : List Nat) : Option (List Nat × List Nat) :=
  match p.2 with
  | [] => none
  | [piece] => (match P p.1 with | some C => some (utf16 C.name, piece) | none => none)
  | first :: _ =>
    bif first.isPrefixOf file then
      (match file.drop first.length with
       | 1 :: a :: b :: rest =>
         let own := rest.take (256 * a + b)
         bif decide (own.length = 256 * a + b) then some (own, joinPieces (1 :: a :: b :: own) p.2) else none
       | _ => none)
    else none

/-- Is the object a class loader that is not one of the JVM's own? -/
def programLoader (refl : Meta) (P : ClassTable) (h : Heap) (r : Ref) : Bool :=
  match r, refl.classNamed "java/lang/ClassLoader", loaderKind h r with
  | .addr a, some lc, none => (match h.get? a with | some (.obj c _) => P.isSub c lc | _ => false)
  | _, _, _ => false

/-- Does such a loader find classes with code of the program's own — does its class, or one it
    extends, declare a `loadClass` or a `findClass` and is no class of the JDK?  A JVM may ask
    a loader for classes earlier than the program needs them, to verify the class that names
    them: with the JDK's code nothing of that is visible; with the program's it could be, and
    whether a JVM does is the environment's (the same answer whenever it is asked).  With the
    heap, the question in its log if it was asked. -/
def earlyAsked (env : Env) (refl : Meta) (P : ClassTable) (h : Heap) (r : Ref) : Bool × Heap :=
  match r with
  | .addr a =>
    (match h.get? a with
     | some (.obj c _) =>
       bif programLoader refl P h r then
         bif ((c :: (match P c with | some C => C.supers | none => [])).any fun sc =>
            P.moduleOf (.cls sc) == "" &&
            ["loadClass:(Ljava/lang/String;)Ljava/lang/Class;", "loadClass:(Ljava/lang/String;Z)Ljava/lang/Class;",
             "findClass:(Ljava/lang/String;)Ljava/lang/Class;"].any fun key => (refl.declared sc key).isSome) then
           let (x, h) := h.answerAt env 0 "a JVM asks class loaders early" []
           (!agrees x, h)
         else (false, h)
       else (false, h)
     | _ => (false, h))
  | .null => (false, h)

/-- The number written with the decimal digits `cs` (`none`: no digits, or another character).
    As `String.toNat?` on what `toString` makes of a number, by steps the kernel computes. -/
def digitsNat? (cs : List Char) : Option Nat :=
  bif cs.isEmpty || cs.any (fun c => !c.isDigit) then none
  else some (cs.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)

/-- The classes the program has defined at run time with this loader: each with its name (with
    dots; a hidden class's has what the JVM added). -/
def Heap.definedBy (h : Heap) (P : ClassTable) (loader : Ref) : List (Nat × List Nat) :=
  h.named.filterMap fun e =>
    bif e.1.startsWith "defined " then
      (match digitsNat? (e.1.toList.drop 8), h.strUnits? e.2 with
       | some c, some name =>
         (match h.mirrors.lookup (.cls c) with
          | some m => bif h.field? P m "classLoader" == some (.ref loader) then some (c, name) else none
          | none => none)
       | _, _ => none)
    else none

/-- Bytes in hexadecimal. -/
def hexOf (bs : List Nat) : String :=
  let digit := fun (n : Nat) => Char.ofNat (bif decide (n < 10) then 48 + n else 87 + n)
  String.ofList (bs.flatMap fun b => [digit ((b / 16) % 16), digit (b % 16)])

/-- The module of the classes a loader defines in a package: the module that was defined with
    the package, else the loader's unnamed module (known for the application class loader). -/
def Heap.moduleOfPackage (h : Heap) (k : Nat) (pkg : String) : Option Nat :=
  match h.named.lookup ("package " ++ toString k ++ " " ++ pkg) with
  | some m => some m
  | none => bif k == 2 then h.named.lookup "module " else none

/-- `ClassLoader.defineClass1(loader, name, bytes, off, len, protectionDomain, source)`: the
    class file `bytes[off .. off+len)` must be, byte for byte, that of a class of the program
    marked as defined at run time (`Meta.definable`), with `name` in place of the name it was
    generated with; the class then exists, with a `Class` object that has the loader, the
    module of the name's package and the protection domain. -/
def defineNamed (env : Env) (refl : Meta) (P : ClassTable) (h : Heap) (loader name bytes : Ref) (off len : I32) (pd : Ref)
    (hidden : Bool := false) (nest : Option Nat := none) (classData : Ref := .null) (lookup : Ref := .null)
    (early : Bool := false) (unnamed : Bool := false) : NativeResult :=
  match name, bytes with
  | .addr na, .addr ba =>
    -- (the loader: one of the JVM's own, by its number; or one of the program's that finds
    -- classes as ClassLoader does — number 3 —, with the number of its parent)
    (match h.strUnits? na, h.get? ba,
           (loaderKind h loader).orElse fun _ => bif programLoader refl P h loader then some 3 else none with
     | some us, some (.iarr .byte d), some k =>
       -- (a negative offset or length is, as the unsigned number `toNat` gives, beyond any array)
       bif decide (d.size < off.toNat + len.toNat) then
         .fail (.unsupported "ClassLoader.defineClass with a range outside the array")
       else
         let file := ((d.toList.drop off.toNat).take len.toNat).map fun b => b.toNat % 256
         -- (a name in ASCII: its bytes in the class file are its characters)
         let internal := us.map fun u => if u == 46 then 47 else u
         let us := us.map fun u => if u == 47 then 46 else u
         let entry := 1 :: internal.length / 256 :: internal.length % 256 :: internal
         bif us.any (fun u => decide (u = 0) || decide (127 < u)) then
           .fail (.unsupported "ClassLoader.defineClass of a class with a name that is not in ASCII")
         else
         -- What a JVM refuses before it looks at anything else (HotSpot's ClassFileParser;
         -- tests/features, Dynamic_.refused and broken): a file of less than the eight bytes
         -- of magic number and version, and another magic number.
         bif decide (file.length < 8) then throwNamed refl "classFormatError" (utf16 "Truncated class file") h
         else bif !(file.take 4 == [202, 254, 186, 190]) then
           throwNamed refl "classFormatError"
             (utf16 ("Incompatible magic value " ++
                toString (((file.getD 0 0 * 256 + file.getD 1 0) * 256 + file.getD 2 0) * 256 + file.getD 3 0) ++
                " in class file ") ++ (bif unnamed then utf16 "<Unknown>" else internal)) h
         else
         -- A second class under a name the loader has defined one under (a hidden class has
         -- a name of its own): LinkageError, with the JVM's description of the loader — if
         -- the file is one a JVM accepts, which the model knows of the program's files.
         match (bif !hidden && (h.definedBy P loader).any (fun x => x.2 == us) then
                  refl.definable.find? (definableMatch P entry internal file) else none) with
         | some again =>
           (match refl.classNamed "java/lang/ModelLoading" with
            | some ml =>
              (match refl.declared ml "duplicate:(Ljava/lang/ClassLoader;Ljava/lang/String;I)V" with
               | some g =>
                 let kind : Nat := match P again.1 with
                   | some C => bif C.isInterface then 1 else bif decide ((refl.classFlags again.1 / 1024) % 2 = 1) then 2 else 0
                   | none => 0
                 .call (.static ml g) [.ref loader, .ref (.addr (h.newStringUnits us).1), .int (BitVec.ofNat 32 kind)]
                   (h.newStringUnits us).2
               | none => .fail (.unsupported "a second class under a name its loader has defined one under (LinkageError)"))
            | none => .fail (.unsupported "a second class under a name its loader has defined one under (LinkageError)"))
         | none =>
         -- (the first class with this file that the program has not defined yet: two
         -- definitions of one file, by two loaders, are two classes)
         let group := match loader with
           | .addr la => bif decide (k = 3) then h.named.lookup ("group of loader " ++ toString la) else none
           | .null => none
         -- (... defined in the same way: hidden or not, and in the nest of the same class — the
         -- translation of a class was made for one way)
         let fits := fun (p : Nat × List (List Nat)) =>
           definableMatch P entry internal file p &&
           -- (a class the converter generated itself — a proxy class — is defined by whichever
           -- loader the program gives it to, as an ordinary class)
           (bif (refl.refs.lookup p.1).isSome then
              (P.isHiddenTy (.cls p.1) == hidden) && decide (P.loaderOf (.cls p.1) = k) &&
              (match nest with
               | some host => refl.nestHost p.1 == some host
               | none => refl.nestHost p.1 == some p.1) &&
              -- (the classes of one loader of the program's are those of one group: the group
              -- of the first; a class that was learned by itself has none after it)
              (match group with
               | some g => !decide (g = 0) && (refl.group.lookup p.1).getD 0 == g
               | none => true)
            else !hidden && nest.isNone)
         -- (of those the program has not defined yet: for a loader's first class one of a
         -- group, of the group with the least number — the largest —, before one by itself)
         let free := (refl.definable.filter fits).filter fun p => !(h.named.lookup ("defined " ++ toString p.1)).isSome
         let grouped := free.filter fun p => !decide ((refl.group.lookup p.1).getD 0 = 0)
         let least := grouped.foldl (fun (best : Option (Nat × List (List Nat))) p =>
           match best with
           | some b => bif decide ((refl.group.lookup p.1).getD 0 < (refl.group.lookup b.1).getD 0) then some p else some b
           | none => some p) none
         (match least.orElse fun _ => free.head? with
          | some (c, _) =>
            let mine := h.definedBy P loader
            bif (h.named.lookup ("defined " ++ toString c)).isSome then
              .fail (.unsupported "a class defined at run time twice (by two class loaders)")
            -- A loader of the program's.  A JVM asks it for every class the new class names;
            -- the translated class asks it too (ModelLoading, tools/rt), when a JVM must.
            -- A JVM may also ask earlier: with code of the program's in the loader that could
            -- be seen, and whether it does is the environment's.
            else bif decide (k = 3) && early then
              .fail (.unsupported "a JVM that asks a class loader of the program's for classes before the program needs them")
            else
              let dotted := String.ofList (us.map Char.ofNat)
              let pkg := String.ofList ((dotted.toList.reverse.dropWhile (· != '.')).drop 1).reverse
              -- (a hidden class has, after its name, something no other class has: the JVM's
              -- choice — HotSpot's is an address)
              let hn := bif hidden then h.answerAt env h.asked "name of a hidden class" [] else (0#64, h)
              let us := bif hidden then us ++ utf16 ("/0x" ++ hexOf ((List.range 8).reverse.map fun i =>
                          (hn.1.toNat / 256 ^ i) % 256)) else us
              -- (a class defined for a lookup is in the package of the lookup class, and so in its module)
              (match ((match lookup with
                       | .addr la => (match h.field? P la "module" with | some (.ref (.addr m)) => some m | _ => none)
                       | .null => none).orElse fun _ =>
                        -- (a loader of the program's defines its classes in its unnamed module)
                        bif decide (k = 3) then
                          (match loader with
                           | .addr la =>
                             (h.moduleOfPackage (1000000 + la) pkg).orElse fun _ =>
                               (match h.field? P la "unnamedModule" with | some (.ref (.addr m)) => some m | _ => none)
                           | .null => none)
                        else h.moduleOfPackage k pkg).orElse (fun _ =>
                        -- (a package of a module of start-up: the module the class table names)
                        bif P.moduleOf (.cls c) == "" then none else h.named.lookup ("module " ++ P.moduleOf (.cls c))) with
               | some m =>
                 let nm := hn.2.newStringUnits us
                 let h1 := { nm.2 with named := ("defined " ++ toString c, nm.1) ::
                   (match loader, group with
                    | .addr la, none => bif decide (k = 3) then [("group of loader " ++ toString la, (refl.group.lookup c).getD 0)] else []
                    | _, _ => []) ++ nm.2.named }
                 let mir := h1.mirror P (.cls c)
                 (match mir.2.get? mir.1 with
                  | some (.obj cc fs) =>
                    let fs := P.setField Cls.class_ fs "classLoader" (.ref loader)
                    let fs := P.setField Cls.class_ fs "module" (.ref (.addr m))
                    let fs := P.setField Cls.class_ fs "protectionDomain" (.ref pd)
                    let fs := P.setField Cls.class_ fs "classData" (.ref classData)
                    .ret (some (.ref (.addr mir.1))) (mir.2.put mir.1 (.obj cc fs)).ask
                  | _ => .fail .stuck)
               | none => .fail (.unsupported "a class defined at run time in a package whose module the model does not know"))
          | none =>
            -- No class of the program has this file.  Is it one cut short, one with more at
            -- its end, or one of a class with another name?  Those a JVM refuses, in this
            -- order of looking (the name comes before the end of the file).
            bif cutShort (knownFiles refl.definable P entry internal) file then
              throwNamed refl "classFormatError" (utf16 "Truncated class file") h
            else bif cutLong (knownFiles refl.definable P entry internal) file then
              throwNamed refl "classFormatError" (utf16 "Extra bytes at the end of class file " ++ internal) h
            else match wrongName refl.definable P internal file with
            | some own =>
              throwNamed refl "noClassDefFound" (internal ++ utf16 " (wrong name: " ++ own ++ utf16 ")") h
            -- (the file, so that the program can be translated again with it: scripts/learn.py)
            | none =>
            .fail (.unsupported ("a class defined at run time that is not part of the translated program"
              ++ (bif (refl.definable.any fits) then " once more" else "")
              ++ " (" ++ String.ofList (us.map Char.ofNat) ++ ")" ++ (bif hidden then ", hidden" else "")
              ++ (match nest with | some host => ", a nestmate of " ++ P.typeName (.cls host) | none => "")
              ++ ", loader " ++ toString k
              ++ (bif decide (k = 3) && !(h.definedBy P loader).isEmpty then
                    ", with " ++ String.intercalate " " ((h.definedBy P loader).map fun x => (refl.learnedKey.lookup x.1).getD "-")
                  else "")
              ++ (match h.mirrorTy? lookup with
                  | some (.cls lc) => bif P.moduleOf (.cls lc) == "" then "" else ", module " ++ P.moduleOf (.cls lc)
                  | _ => "")
              ++ ": " ++ hexOf file)))
     | some _, some _, none => .fail (.unsupported "ClassLoader.defineClass with a class loader the model does not know")
     | _, _, _ => .fail .stuck)
  | _, _ => .fail (.unsupported "ClassLoader.defineClass without a name or without bytes")

/-- ... A definition without a name (`null`) has the name in the class file: that of the class
    of the program whose file it is, under its own name — if it is the file of none, the
    definition is reported like any other of a file that is not part of the program (the
    name: `?`). -/
def defineClass (env : Env) (refl : Meta) (P : ClassTable) (h : Heap) (loader name bytes : Ref) (off len : I32) (pd : Ref)
    (hidden : Bool := false) (nest : Option Nat := none) (classData : Ref := .null) (lookup : Ref := .null)
    (early : Bool := false) : NativeResult :=
  match name, bytes with
  | .null, .addr ba =>
    (match h.get? ba with
     | some (.iarr .byte d) =>
       let file := ((d.toList.drop off.toNat).take len.toNat).map fun b => b.toNat % 256
       let dotted := fun (internal : List Nat) => internal.map fun u => if u == 47 then 46 else u
       let own := refl.definable.findSome? fun p =>
         (fileOf P p file).bind fun nf => bif nf.2 == file then some (dotted nf.1) else none
       -- (of none: the name of a class whose file it begins, or begins with — for what a
       -- JVM says when it refuses the file)
       let own := own.orElse fun _ => refl.definable.findSome? fun p =>
         (fileOf P p file).bind fun nf => bif nf.2.isPrefixOf file || file.isPrefixOf nf.2 then some (dotted nf.1) else none
       let nm := h.newStringUnits (own.getD [63])
       defineNamed env refl P nm.2 loader (.addr nm.1) bytes off len pd hidden nest classData lookup early true
     | o => .fail (badObj o))
  | _, _ => defineNamed env refl P h loader name bytes off len pd hidden nest classData lookup early

/-- The JVM's record of the platform and the application class loader, and with the latter
    of its unnamed module (the module of the classes it defines from the class path). -/
def registerLoaders (P : ClassTable) (platform app : Nat) (h : Heap) : NativeResult :=
  let h1 := (h.rename "class loader 1" platform).patchMirrors P (fun t => decide (P.loaderOf t = 1)) "classLoader" (.ref (.addr platform))
  let h2 := (h1.rename "class loader 2" app).patchMirrors P (fun t => decide (P.loaderOf t = 2)) "classLoader" (.ref (.addr app))
  match h2.field? P app "unnamedModule" with
  | some (.ref (.addr um)) =>
    .ret none ((h2.rename "module " um).patchMirrors P (fun t => P.moduleOf t == "") "module" (.ref (.addr um)))
  | _ => .fail .stuck

/-- The bytes written as pairs of hexadecimal digits. -/
def bytesOfHex : List Char → List Nat
  | a :: b :: rest => (16 * hexDigit a + hexDigit b) :: bytesOfHex rest
  | _ => []

def throwIO (refl : Meta) (msg : List Nat) (h : Heap) : NativeResult := throwNamed refl "ioException" msg h

/-- A question to the environment about the text of the `String` at `a`, answered by a new
    `String` or by an `IOException`. -/
def askText (env : Env) (refl : Meta) (what : String) (a : Nat) (h : Heap) : NativeResult :=
  match h.strUnits? a with
  | some us =>
    (match h.answerText env what us with
     | (.ok r, h) => .ret (some (.ref (.addr (h.newStringUnits r).1))) (h.newStringUnits r).2
     | (.error msg, h) => throwIO refl msg h)
  | none => .fail (badObj (h.get? a))

/-- Set field `name` of the object at `a`. -/
def Heap.setFieldOf (h : Heap) (P : ClassTable) (a : Nat) (name : String) (v : Value) : Heap :=
  match h.get? a with
  | some (.obj c fs) => h.put a (.obj c (P.setField c fs name v))
  | _ => h

/-! ### The file system

The file system is the environment's, until the program changes it.  What the program has
created, written or removed is recorded in the heap under names (`Heap.named`), by absolute
path: `file <path>` is the `byte[]` with the contents of a regular file; `dir <path>` a
directory the program made; `gone <path>` something the program removed.  A path without a
record is what the environment says (`"file attributes"`, `"file contents"`, `"directory
entries"`) — except under a directory the program made or removed, where there is only what
the records say.  The model's file system has no permissions, no times and no links of its
own: every file that exists can be read and written; `.` and `..` are resolved in the
name. -/

/-- What a path leads to. -/
inductive FsKind where
  | absent
  | file
  | dir
  /-- Something else (a device, a socket). -/
  | other
deriving DecidableEq

/-- The parts of a path between slashes (`cur`: the part being read, backwards). -/
def splitSlash : List Nat → List Nat → List (List Nat)
  | [], cur => [cur.reverse]
  | c :: cs, cur => bif decide (c = 47) then cur.reverse :: splitSlash cs [] else splitSlash cs (c :: cur)

/-- The path with these components. -/
def joinSlash (parts : List (List Nat)) : List Nat :=
  match parts with
  | [] => [47]
  | _ => parts.foldr (fun c acc => 47 :: c ++ acc) []

/-- The components of the absolute path that `p` names in the working directory `cwd`,
    without `.`, `..` and empty components. -/
def pathParts (cwd p : List Nat) : List (List Nat) :=
  (splitSlash (bif (match p with | 47 :: _ => true | _ => false) then p else cwd ++ 47 :: p) []).foldl
    (fun (acc : List (List Nat)) c =>
      bif c.isEmpty || decide (c = [46]) then acc
      else bif decide (c = [46, 46]) then acc.dropLast
      else acc ++ [c]) []

/-- The directory an absolute path is in. -/
def parentPath (p : List Nat) : List Nat := joinSlash (pathParts [] p).dropLast

/-- The directories an absolute path is under, nearest first. -/
def ancestorPaths (p : List Nat) : List (List Nat) :=
  let parts := pathParts [] p
  (List.range parts.length).reverse.map fun n => joinSlash (parts.take n)

/-- A UTF-16 code unit as a character of a key: itself, except that a surrogate — half of a
    character outside the basic plane, no character by itself — is a character of a plane in
    which no code unit is. -/
def keyChar (u : Nat) : Char := Char.ofNat (bif decide (55296 ≤ u) && decide (u < 57344) then 983040 + u else u)

/-- The code unit a character of a key stands for. -/
def keyUnit (c : Char) : Nat := bif decide (983040 ≤ c.toNat) then c.toNat - 983040 else c.toNat

def fsKey (kind : String) (p : List Nat) : String := kind ++ " " ++ String.ofList (p.map keyChar)

/-- Does the text begin with `pre`?  (By their characters one by one, which the kernel
    computes — statements about the file system are checked by it, `JVM/Props.lean`.) -/
def beginsWith (s pre : String) : Bool := pre.toList.isPrefixOf s.toList

/-- The characters of which the model knows what a file system makes of them: those of ASCII,
    the letters of Latin-1 with their marks (one character each: `é`, not `e` and a mark), the
    ideographs of the first two blocks of Unicode (as far as they were there from the start)
    and the syllables of Hangul.  None of them is another character in another form, and none
    comes apart into, or together from, characters among them: two names of such characters
    are one name only if they are the same, or — where a volume says so — differ in the case
    of their letters.  For all others (a letter and its mark as two characters, a ligature,
    characters with a twin elsewhere in Unicode) that is the volume's own, by tables the
    model does not have. -/
def plainUnit (u : Nat) : Bool :=
  decide (u < 128) || (decide (192 ≤ u) && decide (u ≤ 255) && !decide (u = 223)) ||
    (decide (13312 ≤ u) && decide (u ≤ 19893)) || (decide (19968 ≤ u) && decide (u ≤ 40869)) ||
    (decide (44032 ≤ u) && decide (u ≤ 55203))

def plainName (c : List Nat) : Bool := c.all plainUnit

/-- A letter of ASCII or Latin-1 as the small one (`×`, 215, is no letter). -/
def foldUnit (u : Nat) : Nat :=
  bif (decide (65 ≤ u) && decide (u ≤ 90)) || (decide (192 ≤ u) && decide (u ≤ 222) && !decide (u = 215)) then u + 32 else u

/-- What the heap records about the path itself. -/
def Heap.fsOwn (h : Heap) (p : List Nat) : Option FsKind :=
  bif (h.named.lookup (fsKey "gone" p)).isSome then some .absent
  else bif (h.named.lookup (fsKey "file" p)).isSome then some .file
  else bif (h.named.lookup (fsKey "dir" p)).isSome then some .dir
  -- (a symbolic link the program made, looked at itself: neither a file nor a directory; nor
  -- is the name of a socket)
  else bif (h.named.lookup (fsKey "link" p)).isSome then some .other
  else bif (h.named.lookup (fsKey "socket" p)).isSome then some .other
  else none

/-- Descriptors on the directory at `p` have nothing to go by from now on: the directory is
    removed or renamed, and the model knows a directory by its path (`Heap.dirOpen`: the
    record of such a descriptor is a `char[]` with the path, which is emptied here). -/
def Heap.dirForget (h : Heap) (p : List Nat) : Heap :=
  h.named.foldl (fun (acc : Heap) e =>
    bif beginsWith e.1 "descriptor " then
      (match acc.get? e.2 with
       | some (.iarr .char d) => bif d.toList.map (·.toNat) == p then acc.put e.2 (.iarr .char #[]) else acc
       | _ => acc)
    else acc) h

/-- Record what is at `p` now, in place of what was recorded before. -/
def Heap.fsRecord (h : Heap) (p : List Nat) (kind : String) (a : Nat) : Heap :=
  let h := bif kind == "gone" then h.dirForget p else h
  -- (with what was at the path goes what the model kept about it by the path: permissions,
  -- and of what is no file with contents the owner, the times and the attributes of the user's
  -- own; and the directory the path is in has changed: a time of modification the program had
  -- set for it is the system's again)
  { h with named := (fsKey kind p, a) ::
      h.named.filter fun e => !(e.1 == fsKey "file" p || e.1 == fsKey "dir" p || e.1 == fsKey "gone" p ||
                                e.1 == fsKey "mode" p || e.1 == fsKey "link" p || e.1 == fsKey "socket" p ||
                                e.1 == fsKey "owner" p || e.1 == fsKey "atime" p || e.1 == fsKey "mtime" p ||
                                e.1 == fsKey "btime" p || beginsWith e.1 (fsKey "xattr/" p ++ "//") ||
                                e.1 == fsKey "mtime" (parentPath p)) }

/-- The permission bits of what is made with the bits `mode` asked for: those that the mask
    of the process leaves (`open`, `mkdir`). -/
def madeMode (env : Env) (mode : Nat) : Nat := mode % 512 - (mode % 512 &&& env.umask % 512)

/-- The names the program has for the file at `p` (as the keys of its records end): every path
    recorded for the same contents — a file with hard links —, or `p` alone. -/
def Heap.fsNames (h : Heap) (p : List Nat) : List String :=
  match h.named.lookup (fsKey "file" p) with
  | some a => h.named.filterMap fun e => bif e.1.startsWith "file " && e.2 == a then some (e.1.drop 5).toString else none
  | none => [String.ofList (p.map keyChar)]

/-- The permission bits the program has given what is at `p` (`chmod`), until something else
    is recorded for the path: for a file, under every name it has. -/
def Heap.fsSetMode (h : Heap) (p : List Nat) (mode : Nat) : Heap :=
  let keys := (h.fsNames p).map fun n => "mode " ++ n
  { h with named := keys.map (fun k => (k, mode % 4096)) ++ h.named.filter fun e => !keys.contains e.1 }

/-- Under which name the model keeps something about a file: by its contents object (`ident`),
    which all its names share; about anything else, by its path. -/
def fsAbout (what : String) (ident : Nat) (p : List Nat) : String :=
  bif decide (ident = 0) then fsKey what p else what ++ "@" ++ toString ident

/-- Forget what is kept under a name (a time the program has set, when the file is read or
    written again: from then on the time is the system's). -/
def Heap.fsForget (h : Heap) (key : String) : Heap :=
  bif (h.named.lookup key).isSome then { h with named := h.named.filter fun e => !(e.1 == key) } else h

/-- Keep `v` under a name, in place of what was there. -/
def Heap.fsKeep (h : Heap) (key : String) (v : Nat) : Heap :=
  { h with named := (key, v) :: h.named.filter fun e => !(e.1 == key) }

/-- A time of a file as the heap keeps it: its nanoseconds since 1970 (negative before 1970)
    plus 2^63, a number whose order is that of the times. -/
def stampNat (t : Int) : Nat := (t + 2 ^ 63).toNat

/-- The nanoseconds since 1970 of a time the heap keeps (`stampNat`). -/
def stampTime (v : Nat) : Int := (v : Int) - 2 ^ 63

/-- A time the program gives a file (nanoseconds since 1970, as the JDK passes it to
    `futimens`, `utimensat`, `fsetattrlist`), as the heap keeps it: the JDK's native code
    makes a `timespec` of it with C's division, so before 1970 only a whole second is one
    whose nanoseconds are not negative (the system refuses the others: EINVAL, after which the
    JDK tries the start of 1970 instead — outside the model). -/
def stampGiven (t : I64) : Option Nat :=
  bif t.slt 0#64 && !decide (t.srem 1000000000#64 = 0#64) then none else some (stampNat t.toInt)

/-- A time the heap keeps, as the file system of macOS (APFS) keeps it: its 64 bits, a number
    without sign (a time before 1970 is a large one). -/
def stampBits (v : Nat) : Nat := (v + 2 ^ 63) % 2 ^ 64

/-- The program gives a file the time `modification` of its last modification (`stampNat`).
    A time of creation the file has (set by the program, or the environment's once it was
    given) stays if it is not later; one that is later becomes the time of modification: no
    file of macOS (the system the model is of) was modified before it was made.  "Later" is in
    the order of `stampBits`: a time of modification before 1970 leaves a time of creation of
    1970 or after as it is.  (The tests see these on the JVM's machine: `Probe3_.madeBefore`,
    `Probe3_.epochs`.) -/
def Heap.fsModifiedAt (h : Heap) (ident : Nat) (p : List Nat) (modification : Nat) : Heap :=
  let h1 := h.fsKeep (fsAbout "mtime" ident p) modification
  match h.named.lookup (fsAbout "btime" ident p) with
  | some made => h1.fsKeep (fsAbout "btime" ident p)
      (bif decide (stampBits modification < stampBits made) then modification else made)
  | none => h1

/-- The times the program gives a file (`futimens`: of the last access and of the last
    modification, as `stampNat` keeps them). -/
def Heap.fsStamp (h : Heap) (ident : Nat) (p : List Nat) (access modification : Nat) : Heap :=
  ((h.fsKeep (fsAbout "atime" ident p) access).fsModifiedAt ident p modification)

/-- A time that the program has set and that is still the file's (`which`: `atime`, `mtime`,
    `btime`).  Once a file is mapped into memory, the times of its last access and
    modification are the system's: it marks them "at any time" while the mapping is there. -/
def Heap.fsStampOf (h : Heap) (which : String) (ident : Nat) (p : List Nat) : Option Nat :=
  bif !(which == "btime") && !decide (ident = 0) && (h.named.lookup ("mapped@" ++ toString ident)).isSome then none
  else h.named.lookup (fsAbout which ident p)

/-- The name under which an attribute of the user's own is kept (`fsetxattr`; `pre`: whose it
    is, `Heap.xattrOf`). -/
def xattrKey (pre : String) (name : List Nat) : String := pre ++ String.ofList (name.map keyChar)

/-- May the program access what is at `p` in the way `mode` says (`access`: 4 read, 2 write,
    1 execute)?  The environment's answer: the model has no users, and the permission bits do
    not decide it (the superuser, access control lists). -/
def Heap.fsAccess (env : Env) (h : Heap) (p : List Nat) (mode : Nat) : Bool × Heap :=
  -- (it is told the permission bits the program itself has given the file, plus one; 0: none)
  let bits := match h.named.lookup (fsKey "mode" p) with | some m => m + 1 | none => 0
  let (x, h) := h.answer env "file access" (BitVec.ofNat 64 mode :: BitVec.ofNat 64 bits :: p.map (BitVec.ofNat 64))
  (agrees x, h)

/-- The names the program has given to what it made in the directory with the components
    `dir` — and those of what it removed there. -/
def Heap.fsOwnNames (h : Heap) (dir : List (List Nat)) : List (List Nat) :=
  -- (records are `<kind> <path>`; as lists of characters, which the kernel compares)
  let pre := (fsKey "" (bif dir.isEmpty then [] else joinSlash dir) ++ "/").toList
  h.named.filterMap fun e =>
    ["file", "dir", "link", "socket", "gone"].findSome? fun kind =>
      bif (kind.toList ++ pre).isPrefixOf e.1.toList then
        let rest := e.1.toList.drop (kind.toList ++ pre).length
        bif rest.isEmpty || rest.contains '/' then none else some (rest.map keyUnit)
      else none

/-- The name under which the file system has what the program calls `c` in the directory
    `dir`.  It is `c` if the program has made (or removed) something of exactly that name
    there, or nothing at all.  Among names of plain characters (`plainUnit`), `c` is the name
    of what the program made there under a spelling that differs in the case of its letters,
    on a volume that takes such names for one (`fold`), and a name of its own otherwise.
    Whether a name with other characters is one of the names that are there, the model cannot
    say: none. -/
def Heap.fsSpell (h : Heap) (fold : Bool) (dir : List (List Nat)) (c : List Nat) : Option (List Nat) :=
  let own := h.fsOwnNames dir
  bif own.contains c || own.isEmpty then some c
  else bif !plainName c || own.any (fun n => !plainName n) then none
  else bif fold then some ((own.find? fun n => n.map foldUnit == c.map foldUnit).getD c)
  else some c

/-- What is at the absolute path `p`. -/
def Heap.fsKind (env : Env) (h : Heap) (p : List Nat) : FsKind × Heap :=
  match h.fsOwn p with
  | some k => (k, h)
  | none =>
    bif (ancestorPaths p).any fun q => (h.fsOwn q).isSome then (.absent, h)
    else
      let (x, h) := h.answer env "file attributes" (p.map (BitVec.ofNat 64))
      let x := choice 4 x
      (bif decide (x = 0) then .absent else bif decide (x = 1) then .other else bif decide (x = 2) then .file else .dir,
       h)

/-- The `byte[]` with the contents of the regular file at `p`: the one the heap records, or
    one made from the environment's bytes when the program first looks at the file (or the
    environment's error, with the heap that asked for them). -/
def Heap.fsData (env : Env) (h : Heap) (p : List Nat) : Except (List Nat × Heap) (Nat × Heap) :=
  match h.named.lookup (fsKey "file" p) with
  | some a => .ok (a, h)
  | none =>
    match h.answerText env "file contents" p with
    | (.ok bytes, h1) =>
      .ok (h.size, (h1.alloc (.iarr .byte (bytes.map byteOf).toArray)).fsRecord p "file" h.size)
    | (.error msg, h1) => .error (msg, h1)

/-- A new, empty regular file at `p` (or the file there, emptied). -/
def Heap.fsCreate (h : Heap) (p : List Nat) : Nat × Heap :=
  match h.named.lookup (fsKey "file" p) with
  -- (the file is changed: a time of modification the program had set is the system's again)
  | some a => (a, (h.put a (.iarr .byte #[])).fsForget ("mtime@" ++ toString a))
  | none => (h.size, (h.alloc (.iarr .byte #[])).fsRecord p "file" h.size)

/-- The names in the directory at `p`: what the environment lists (unless the program made the
    directory), without what the program removed, and what the program made there. -/
def Heap.fsEntries (env : Env) (h : Heap) (p : List Nat) : List (List Nat) × Heap :=
  let pre := fsKey "" (bif decide (p = [47]) then [] else p) ++ "/"
  -- (records are `<kind> <path>`: those of the children of `p`)
  let child := fun (kind : String) (key : String) =>
    bif beginsWith key (kind ++ pre) then
      let rest := key.toList.drop (kind ++ pre).toList.length
      bif rest.isEmpty || rest.contains '/' then none else some (rest.map keyUnit)
    else none
  let made := h.named.filterMap fun e =>
    (((child "file" e.1).orElse fun _ => child "dir" e.1).orElse fun _ => child "link" e.1).orElse fun _ => child "socket" e.1
  let gone := h.named.filterMap fun e => child "gone" e.1
  bif (h.fsOwn p).isSome || (ancestorPaths p).any fun q => (h.fsOwn q).isSome then (made.reverse, h)
  else
    match h.answerText env "directory entries" p with
    | (.ok names, h) =>
      (((splitSlash names []).filter fun n => !n.isEmpty && !gone.contains n && !made.contains n) ++ made.reverse, h)
    | (.error _, h) => (made.reverse, h)

/-- The number of the next descriptor: a new one, above those of the standard streams. -/
def Heap.fdNext (h : Heap) : Nat :=
  3 + (h.named.filter fun p =>
    p.1.startsWith "descriptor " && !p.1.endsWith " data" && !p.1.endsWith " append" && !p.1.endsWith " readonly").length

/-- A new descriptor on the contents at `data`, positioned at the start: its number. -/
def Heap.fdOpen (h : Heap) (data : Nat) (append readOnly : Bool) : Nat × Heap :=
  let n := h.fdNext
  let key := "descriptor " ++ toString n
  let h1 := h.alloc (.larr false #[0#64])
  (n, { h1 with named := (key, h.size) :: (key ++ " data", data) ::
                         (bif append then [(key ++ " append", 0)] else []) ++
                         (bif readOnly then [(key ++ " readonly", 0)] else []) ++ h1.named })

/-- The position and the contents of the open file with descriptor number `n`: the addresses
    of the two records, the position, the bytes. -/
def Heap.fdState (h : Heap) (n : Nat) : Option (Nat × Nat × Nat × Array I32) :=
  let key := "descriptor " ++ toString n
  match h.named.lookup key, h.named.lookup (key ++ " data") with
  | some pc, some dc =>
    (match h.get? pc, h.get? dc with
     | some (.larr _ p), some (.iarr _ d) => some (pc, dc, (p.getD 0 0#64).toNat, d)
     | _, _ => none)
  | _, _ => none

/-! ### Open directories

A descriptor on a directory is a record of the directory's absolute path (`Heap.named`, under
the descriptor's number: the address of a `char[]` with the path).  The model knows a
directory by its path, so the record is emptied when the program removes or renames the
directory (`Heap.dirForget`) — and when it closes the descriptor —, and what a program then
does with the descriptor is outside the model. -/

/-- A new descriptor on the directory at the absolute path `p`: its number. -/
def Heap.dirOpen (h : Heap) (p : List Nat) : Nat × Heap :=
  let h1 := h.alloc (.iarr .char (p.map (BitVec.ofNat 32)).toArray)
  (h.fdNext, { h1 with named := ("descriptor " ++ toString h.fdNext, h.size) :: h1.named })

/-- The path of the directory that descriptor `n` is on, if it is on one (`[]`: the record is
    emptied). -/
def Heap.fdDir (h : Heap) (n : Nat) : Option (List Nat) :=
  (h.named.lookup ("descriptor " ++ toString n)).bind fun a =>
    match h.get? a with
    | some (.iarr .char d) => some (d.toList.map (·.toNat))
    | _ => none

/-- The descriptor `n` is closed: if it is on a directory, its record is emptied. -/
def Heap.dirClose (h : Heap) (n : Nat) : Heap :=
  match h.named.lookup ("descriptor " ++ toString n) with
  | some a => (match h.get? a with | some (.iarr .char _) => h.put a (.iarr .char #[]) | _ => h)
  | none => h

/-- A name the program has for the file with the contents at `ident` (none, when it has
    removed them all). -/
def Heap.fdName (h : Heap) (ident : Nat) : Option (List Nat) :=
  h.named.findSome? fun e =>
    bif e.1.startsWith "file " && e.2 == ident then some ((e.1.drop 5).toString.toList.map keyUnit) else none

/-- Whose the attributes of the user's own are that go by the descriptor `fd` (the start of
    their names in the heap): the contents of a file, or a directory, known by its path. -/
def Heap.xattrOf (h : Heap) (fd : Nat) : Option String :=
  match h.fdState fd, h.fdDir fd with
  | some (_, dc, _, _), _ => some ("xattr@" ++ toString dc ++ " ")
  | none, some (c :: cs) => some (fsKey "xattr/" (c :: cs) ++ "//")
  | _, _ => none

/-- What a clone has of the file it is a clone of (`clonefile`; `a`: the contents of the
    file, `b`: those of the clone, named `q`): its permissions `mode` — without the bits that
    let a program run as the file's owner or group —, the times the program has set for it,
    and the attributes of the user's own. -/
def Heap.fsCloneAbout (h : Heap) (a b : Nat) (q : List Nat) (mode : Nat) : Heap :=
  let pre := "xattr@" ++ toString a ++ " "
  let stamps := ["atime", "mtime", "btime"].filterMap fun w =>
    (h.fsStampOf w a []).map fun v => (fsAbout w b [], v)
  let own := h.named.filterMap fun e =>
    bif e.1.startsWith pre then some ("xattr@" ++ toString b ++ " " ++ (e.1.drop pre.length).toString, e.2) else none
  ({ h with named := stamps ++ own ++ h.named }).fsSetMode q (mode % 1024)

/-! ### Reading: standard input and files

What a program reads comes from the environment: the bytes of standard input (`Env.stdin`),
the bytes of a file at the moment it is opened (`Env.text _ "file contents" path`).  The JVM's
record of an open descriptor — the bytes and how far they have been read — is kept in the heap
under the descriptor's number (`Heap.named`): the bytes as a `byte[]`, the position as a
one-element `long[]`.  A read delivers at least one byte and at most as many as asked for;
how many is the environment's choice (POSIX `read`).  The model has no read errors. -/

/-- The descriptor number of a stream object: the field `fd` of its `FileDescriptor`. -/
def streamFd (P : ClassTable) (h : Heap) (stream : Nat) : Option (Nat × I32) :=
  match h.field? P stream "fd" with
  | some (.ref (.addr d)) =>
    (match h.field? P d "fd" with
     | some (.int n) => some (d, n)
     | _ => none)
  | _ => none

/-- The bytes still unread on descriptor `n`, the address of its position cell, the position,
    and the heap (in which the record of descriptor 0 is made when first asked for). -/
def unread (env : Env) (h : Heap) (n : Nat) : Option (List Nat × Nat × Nat × Heap) :=
  let key := "descriptor " ++ toString n
  match h.named.lookup key, h.named.lookup (key ++ " data") with
  | some pc, some dc =>
    (match h.get? pc, h.get? dc with
     | some (.larr _ p), some (.iarr _ d) =>
       let pos := (p.getD 0 0#64).toNat
       -- (reading is an access: a time of access the program had set is no longer the file's)
       some ((d.toList.drop pos).map fun b => b.toNat % 256, pc, pos, h.fsForget ("atime@" ++ toString dc))
     | _, _ => none)
  | _, _ =>
    bif decide (n = 0) then
      -- standard input: its record is made at the first read
      let h1 := h.alloc (.larr false #[0#64])
      let h2 := h1.alloc (.iarr .byte (env.stdin.map byteOf).toArray)
      some (env.stdin.map (· % 256), h.size,
            0, { h2 with named := (key, h.size) :: (key ++ " data", h1.size) :: h2.named })
    else none

/-- Advance the position cell at `pc` to `pos`. -/
def Heap.setPosition (h : Heap) (pc pos : Nat) : Heap := h.put pc (.larr false #[BitVec.ofNat 64 pos])

/-- The path of the `java.io.File` object at `a`, as UTF-16 code units. -/
def filePath? (P : ClassTable) (h : Heap) (a : Nat) : Option (List Nat) :=
  match h.field? P a "path" with
  | some (.ref (.addr s)) => h.strUnits? s
  | _ => none

/-- A question to the environment about the file a `java.io.File` object names. -/
def askFile (env : Env) (P : ClassTable) (what : String) (a : Nat) (h : Heap) (k : BitVec 64 → Value) : NativeResult :=
  match filePath? P h a with
  | some us =>
    let (x, h) := h.answer env what (us.map (BitVec.ofNat 64))
    .ret (some (k x)) h
  | none => .fail (badObj (h.get? a))

/-- Set the field `fd` of the `FileDescriptor` at `d` (and, for a file opened for writing, its
    field `append`, as libjava's `fileOpen` does). -/
def Heap.setFd (h : Heap) (P : ClassTable) (d : Nat) (n : Nat) (append : Option Bool) : Heap :=
  let h1 := h.setFieldOf P d "fd" (.int (BitVec.ofNat 32 n))
  match append with
  | some a => h1.setFieldOf P d "append" (.int (bif a then 1#32 else 0#32))
  | none => h1

/-- Open the file `name`, which is at the path `p`, on the `FileDescriptor` at `d` (libjava `fileOpen`).  `write`: for
    writing; `create`: made if it is not there; `truncate`: emptied; `append`: writes go to
    the end.  FileNotFoundException "name (reason)" if it cannot be opened. -/
def openFile (env : Env) (refl : Meta) (P : ClassTable) (h : Heap) (d : Nat) (name p : List Nat)
    (write create truncate append : Bool) : NativeResult :=
  let notFound := fun (why : String) (h' : Heap) => throwNamed refl "fileNotFound" (name ++ utf16 (" (" ++ why ++ ")")) h'
  let opened := fun (data : Nat) (h' : Heap) =>
    .ret none ((h'.fdOpen data append !write).2.setFd P d (h'.fdOpen data append !write).1 (bif write then some append else none))
  match h.fsKind env p with
  | (.dir, h1) => notFound "Is a directory" h1
  | (.other, h1) =>
    -- a device (`/dev/urandom`): it can be read; the bytes are the environment's, as many as
    -- are asked for (the record of the descriptor is marked `descriptor n device`)
    -- (what is written to the system's sources of random bytes goes into the system's pool:
    -- nothing the program can read back; what it reads there is the environment's anyway)
    bif write && (p == utf16 "/dev/urandom" || p == utf16 "/dev/random") then
      opened h1.size (h1.alloc (.iarr .byte #[]))
    else bif write then .fail (.unsupported "writing to something that is neither a file nor a directory")
    else
      (match h1.answerText env "file contents" p with
       | (.ok bytes, h2) =>
         let h2 := h2.alloc (.iarr .byte (bytes.map byteOf).toArray)
         let o := h2.fdOpen h1.size false true
         .ret none ({ o.2 with named := ("descriptor " ++ toString o.1 ++ " device", 0) :: o.2.named }.setFd P d o.1 none)
       | (.error msg, h2) => throwNamed refl "fileNotFound" (name ++ utf16 " (" ++ msg ++ utf16 ")") h2)
  | (.absent, h1) =>
    bif create then
      (match h1.fsKind env (parentPath p) with
       | (.dir, h2) => opened (h2.fsCreate p).1 ((h2.fsCreate p).2.fsSetMode p (madeMode env 438))
       | (.absent, h2) => notFound "No such file or directory" h2
       | (_, h2) => notFound "Not a directory" h2)
    else notFound "No such file or directory" h1
  | (.file, h1) =>
    bif truncate then opened (h1.fsCreate p).1 (h1.fsCreate p).2
    else
      (match h1.fsData env p with
       | .ok (a, h2) => opened a h2
       | .error (msg, h2) => throwNamed refl "fileNotFound" (name ++ utf16 " (" ++ msg ++ utf16 ")") h2)

/-- A device never ends: when everything the environment gave has been read, it gives more. -/
def Heap.refill (env : Env) (h : Heap) (n : Nat) : Heap :=
  let key := "descriptor " ++ toString n
  bif (h.named.lookup (key ++ " device")).isSome then
    (match h.fdState n with
     | some (_, dc, pos, d) =>
       bif decide (d.size ≤ pos) then
         (match h.answerText env "device bytes" [n] with
          | (.ok bytes, h) => h.put dc (.iarr .byte (d ++ (bytes.map byteOf).toArray))
          | (.error _, h) => h)
       else h
     | none => h)
  else h

/-! ### Processes

A process the program starts is the environment's: whether it starts, its process id, what it
writes to its standard output and standard error, and how it ends.  The model keeps the ends
of the pipes as descriptors: what the program writes to the process goes nowhere the program
can see; what the process writes is known to the model as a whole when the process is started
(the environment says what) and reaches the program in pieces of the environment's choosing. -/

/-- Is descriptor `n` the reading end of a pipe? -/
def Heap.isPipe (h : Heap) (n : Nat) : Bool := (h.named.lookup ("descriptor " ++ toString n ++ " pipe")).isSome

/-- A new descriptor for the reading end of a pipe through which these bytes will come. -/
def Heap.pipeIn (h : Heap) (bytes : List Nat) : Nat × Heap :=
  let h1 := h.alloc (.iarr .byte (bytes.map byteOf).toArray)
  let o := h1.fdOpen h.size false true
  (o.1, { o.2 with named := ("descriptor " ++ toString o.1 ++ " pipe", 0) :: o.2.named })

/-- A new descriptor for the writing end of a pipe. -/
def Heap.pipeOut (h : Heap) : Nat × Heap := (h.alloc (.iarr .byte #[])).fdOpen h.size false false

/-- `readBytes(b, off, len)` of a stream (libjava `readBytes`): NullPointerException for a null
    array, IndexOutOfBoundsException for a bad range, 0 for `len = 0`, IOException "Stream
    Closed" for a closed stream; otherwise the number of bytes read, or -1 at the end.  From a
    regular file that is `len` bytes or what is left of the file (POSIX `read`; libjava
    restarts an interrupted call); from standard input at least one byte and at most `len`,
    and how many is the environment's choice (a pipe or a terminal delivers what it has). -/
def readInto (env : Env) (refl : Meta) (P : ClassTable) (h : Heap) (s : Nat) (b : Ref) (off len : I32) : NativeResult :=
  match b with
  | .null => .sys .nullPointer .none h
  | .addr ba =>
    (match h.get? ba, streamFd P h s with
     | some (.iarr .byte data), some (_, fd) =>
       -- (a negative offset or length is, as the unsigned number `toNat` gives, beyond any array)
       bif decide (data.size < off.toNat + len.toNat) then
         throwNamed refl "indexOutOfBounds" [] h
       else bif decide (len = 0#32) then .ret (some (.int 0#32)) h
       else bif decide (fd = -1#32) then throwNamed refl "ioException" (utf16 "Stream Closed") h
       else
         (match unread env (h.refill env fd.toNat) fd.toNat with
          | some (rest, pc, pos, h1) =>
            bif rest.isEmpty then .ret (some (.int (-1#32))) h1
            else
              let most := min len.toNat rest.length
              -- (standard input and a pipe deliver what they have: how much is the environment's)
              let (n, h2) := bif decide (fd = 0#32) || h1.isPipe fd.toNat then
                  (match h1.answer env "bytes read" [BitVec.ofNat 64 most] with | (x, h2) => (1 + choice most x, h2))
                else (most, h1)
              let chunk := rest.take n
              let data' := (chunk.zipIdx).foldl (fun (acc : Array I32) p =>
                acc.setIfInBounds (off.toNat + p.2) ((BitVec.ofNat 8 p.1).signExtend 32)) data
              .ret (some (.int (BitVec.ofNat 32 n))) ((h2.put ba (.iarr .byte data')).setPosition pc (pos + n))
          | none => .fail (.unsupported "reading from a descriptor the model has no record of"))
     | some (.iarr .byte _), none => .fail .stuck
     | o, _ => .fail (badObj o))

/-- `read0()` of a stream: one byte (0..255), or -1 at the end. -/
def readOne (env : Env) (refl : Meta) (P : ClassTable) (h : Heap) (s : Nat) : NativeResult :=
  match streamFd P h s with
  | some (_, fd) =>
    bif decide (fd = -1#32) then throwNamed refl "ioException" (utf16 "Stream Closed") h
    else
      (match unread env (h.refill env fd.toNat) fd.toNat with
       | some (b :: _, pc, pos, h1) => .ret (some (.int (BitVec.ofNat 32 b))) (h1.setPosition pc (pos + 1))
       | some ([], _, _, h1) => .ret (some (.int (-1#32))) h1
       | none => .fail (.unsupported "reading from a descriptor the model has no record of"))
  | none => .fail .stuck

/-- With the open file of the stream at `s`: the addresses of its position and contents, the
    position, the bytes.  IOException "Stream Closed" for a closed stream. -/
def withFile (refl : Meta) (P : ClassTable) (h : Heap) (s : Nat) (k : Nat → Nat → Nat → Array I32 → NativeResult) : NativeResult :=
  match streamFd P h s with
  | some (_, fd) =>
    bif decide (fd = -1#32) then throwNamed refl "ioException" (utf16 "Stream Closed") h
    else
      (match h.fdState fd.toNat with
       | some (pc, dc, pos, d) => k pc dc pos d
       | none => .fail (.unsupported "a descriptor the model has no record of"))
  | none => .fail .stuck

/-! ### Reflection on arrays (`java.lang.reflect.Array`), and more of `java.lang.Class` -/

def PKind.ofElem : ElemKind → PKind
  | .bool => .bool | .byte => .byte | .char => .char | .short => .short | .int => .int | .float => .float

/-- The class that boxes the values of a primitive kind. -/
def PKind.wrapper : PKind → String
  | .bool => "java/lang/Boolean" | .byte => "java/lang/Byte" | .char => "java/lang/Character"
  | .short => "java/lang/Short" | .int => "java/lang/Integer" | .long => "java/lang/Long"
  | .float => "java/lang/Float" | .double => "java/lang/Double"

/-- The length of an array object. -/
def arrayLen? : HeapObj → Option Nat
  | .iarr _ d => some d.size | .larr _ d => some d.size | .rarr _ d => some d.size | _ => none

/-- The kind of the elements of an array of a primitive type. -/
def primArrayKind? : HeapObj → Option PKind
  | .iarr k _ => some (PKind.ofElem k) | .larr false _ => some .long | .larr true _ => some .double | _ => none

/-- Element `i` of an array of a primitive type, as a value. -/
def primElem? (o : HeapObj) (i : Nat) : Option Value :=
  match o with
  | .iarr .float d => (d[i]?).map .float
  | .iarr _ d => (d[i]?).map .int
  | .larr false d => (d[i]?).map .long
  | .larr true d => (d[i]?).map .double
  | _ => none

/-- An array of a primitive type with `v`, a value of the kind of its elements, as element `i`. -/
def primStore? (o : HeapObj) (i : Nat) (v : Value) : Option HeapObj :=
  match o, v with
  | .iarr .float d, .float x => some (.iarr .float (d.setIfInBounds i x))
  | .iarr .float _, _ => none
  | .iarr k d, .int x => some (.iarr k (d.setIfInBounds i x))
  | .larr false d, .long x => some (.larr false (d.setIfInBounds i x))
  | .larr true d, .double x => some (.larr true (d.setIfInBounds i x))
  | _, _ => none

/-- A new wrapper object for a primitive value (HotSpot's `Reflection::box`: always a new
    object, not one of those `valueOf` keeps). -/
def Heap.box (h : Heap) (refl : Meta) (P : ClassTable) (k : PKind) (v : Value) : Option (Nat × Heap) :=
  (refl.classNamed k.wrapper).map fun wc => (h.size, h.alloc (.obj wc (P.setField wc (P.fieldsOf wc) "value" v)))

/-- The kind and the value a wrapper object boxes (`none`: the object is not a wrapper). -/
def unbox? (refl : Meta) (P : ClassTable) (h : Heap) (a : Nat) : Option (PKind × Value) :=
  match h.get? a with
  | some (.obj wc fs) =>
    (match wrapperKind refl wc, (P.fieldIdx? wc "value").bind fun i => fs[i]? with
     | some s, some v => some (s, v)
     | _, _ => none)
  | _ => none

/-- What `java.lang.reflect.Array` checks of its argument (`check_array` in HotSpot's jvm.cpp):
    it is not `null`, it is an array, and (for the accessors of primitive values) an array of a
    primitive type.  Then `k` gets the address, the array and its length. -/
def reflArray (refl : Meta) (h : Heap) (r : Ref) (primOnly : Bool) (k : Nat → HeapObj → Nat → NativeResult) :
    NativeResult :=
  match r with
  | .null => .sys .nullPointer .none h
  | .addr a =>
    (match h.get? a with
     | none => .fail .stuck
     | some o =>
       (match arrayLen? o with
        | none => throwNamed refl "illegalArgument" (utf16 "Argument is not an array") h
        | some n =>
          bif primOnly && (primArrayKind? o).isNone then
            throwNamed refl "illegalArgument" (utf16 "Argument is not an array of primitive type") h
          else k a o n))

/-- `Array.getInt` and its like (`JVM_GetPrimitiveArrayElement`): element `i`, widened to the
    kind asked for (`Reflection::array_get`, then `Reflection::widen`). -/
def reflArrayGet (refl : Meta) (h : Heap) (r : Ref) (i : I32) (want : PKind) : NativeResult :=
  reflArray refl h r true fun _ o n =>
    -- (a negative index is, as the unsigned number `toNat` gives, beyond any array: here and
    -- in the other accesses to arrays by reflection)
    bif decide (n ≤ i.toNat) then .sys .arrayIndex .none h
    else
      (match primArrayKind? o, primElem? o i.toNat with
       | some k, some v =>
         (match widenTo k want v with
          | some w => .ret (some w) h
          | none => throwNamed refl "illegalArgument" (utf16 "argument type mismatch") h)
       | _, _ => .fail .stuck)

/-- Storing a primitive value into an array of a primitive type (`Reflection::array_set`): the
    index is checked, then the value (`none`: what was given is not a wrapper object) is widened
    to the kind of the elements. -/
def reflArrayPut (refl : Meta) (h : Heap) (a : Nat) (o : HeapObj) (n : Nat) (i : I32) (src : Option (PKind × Value)) :
    NativeResult :=
  bif decide (n ≤ i.toNat) then .sys .arrayIndex .none h
  else
    (match primArrayKind? o, src with
     | some k, some (s, v) =>
       (match (widenTo s k v).bind fun w => primStore? o i.toNat w with
        | some o' => .ret none (h.put a o')
        | none => throwNamed refl "illegalArgument" (utf16 "argument type mismatch") h)
     | some _, none => throwNamed refl "illegalArgument" (utf16 "argument type mismatch") h
     | none, _ => .fail .stuck)

/-- The number of dimensions of a type. -/
def tyDims : Ty → Nat
  | .arr e => tyDims e + 1
  | _ => 0

/-- The type of arrays with `n` dimensions more than `t`. -/
def arrTimes : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => .arr (arrTimes n t)

/-- A new `java.lang.reflect.RecordComponent` (class id `rc`) for a component of record class
    `c`, with the fields HotSpot's `java_lang_reflect_RecordComponent::create` sets: the record
    class, the interned name, the type, the accessor (a new `Method` for the instance method
    the class declares with that name, no parameters and that return type; `null` if there is
    none), the interned signature.  `none`: a type is not part of the program. -/
def newRecordComponent (P : ClassTable) (refl : Meta) (rc c idx : Nat) (m : RecordMeta) (h : Heap) : Option (Nat × Heap) :=
  match m.ty with
  | none => none
  | some t =>
    let cl := h.mirror P (.cls c)
    let nm := cl.2.intern m.name
    let tm := nm.2.mirror P t
    let acc : Option (Ref × Heap) :=
      match (refl.execs c).zipIdx.find? (fun p => p.1.name == m.name && p.1.params.isEmpty && !p.1.isStatic &&
                                                  decide (p.1.ret = some t)) with
      | some p =>
        (match refl.classNamed "java/lang/reflect/Method" with
         | some mc => (newExec P (refl.rawAttr c) mc c p.2 p.1 true tm.2).map fun q => (.addr q.1, q.2)
         | none => none)
      | none => some (.null, tm.2)
    acc.map fun ac =>
      let sg : Ref × Heap :=
        match m.signature with
        | some s => (.addr (ac.2.intern s).1, (ac.2.intern s).2)
        | none => (.null, ac.2)
      let an := optBytes sg.2 (refl.rawAttr c ("component " ++ toString idx))
      let ta := optBytes an.2 (refl.rawAttr c ("component " ++ toString idx ++ " type"))
      let fs := P.fieldsOf rc
      let fs := P.setField rc fs "clazz" (.ref (.addr cl.1))
      let fs := P.setField rc fs "name" (.ref (.addr nm.1))
      let fs := P.setField rc fs "type" (.ref (.addr tm.1))
      let fs := P.setField rc fs "accessor" (.ref ac.1)
      let fs := P.setField rc fs "signature" (.ref sg.1)
      let fs := P.setField rc fs "annotations" (.ref an.1)
      let fs := P.setField rc fs "typeAnnotations" (.ref ta.1)
      (ta.2.size, ta.2.alloc (.obj rc fs))

/-! ### java.nio.file

The JDK's file system provider for Unix (`sun.nio.fs`) and its file channels (`sun.nio.ch`)
call the operating system with path names and buffers in memory outside the Java heap.  The
model's versions of these native methods work on the same file system as those of
`java.io` (above): the same records of files, directories and open descriptors. -/

/-- UTF-8 of a code point. -/
def utf8OfCode (c : Nat) : List Nat :=
  bif decide (c < 128) then [c]
  else bif decide (c < 2048) then [192 + c / 64, 128 + c % 64]
  else bif decide (c < 65536) then [224 + c / 4096, 128 + (c / 64) % 64, 128 + c % 64]
  else [240 + c / 262144, 128 + (c / 4096) % 64, 128 + (c / 64) % 64, 128 + c % 64]

/-- UTF-8 of UTF-16 code units (`hi`: a high surrogate that waits for its low one). -/
def utf8Go : Option Nat → List Nat → List Nat
  | none, [] => []
  | some hi, [] => utf8OfCode hi
  | none, u :: rest =>
    bif decide (55296 ≤ u) && decide (u < 56320) then utf8Go (some u) rest else utf8OfCode u ++ utf8Go none rest
  | some hi, u :: rest =>
    bif decide (56320 ≤ u) && decide (u < 57344) then
      utf8OfCode (65536 + (hi - 55296) * 1024 + (u - 56320)) ++ utf8Go none rest
    else bif decide (55296 ≤ u) && decide (u < 56320) then utf8OfCode hi ++ utf8Go (some u) rest
    else utf8OfCode hi ++ utf8OfCode u ++ utf8Go none rest

def utf8Of (us : List Nat) : List Nat := utf8Go none us

def utf16OfCode (c : Nat) : List Nat :=
  bif decide (c < 65536) then [c] else [55296 + (c - 65536) / 1024, 56320 + (c - 65536) % 1024]

/-- UTF-16 code units of well-formed UTF-8 (a sequence cut short gives U+FFFD). -/
def utf16OfUtf8 : List Nat → List Nat
  | [] => []
  | b :: rest =>
    bif decide (b < 128) then b :: utf16OfUtf8 rest
    else bif decide (b < 224) then
      (match rest with
       | c1 :: r => utf16OfCode ((b - 192) * 64 + (c1 - 128)) ++ utf16OfUtf8 r
       | [] => [65533])
    else bif decide (b < 240) then
      (match rest with
       | c1 :: c2 :: r => utf16OfCode ((b - 224) * 4096 + (c1 - 128) * 64 + (c2 - 128)) ++ utf16OfUtf8 r
       | _ => [65533])
    else
      (match rest with
       | c1 :: c2 :: c3 :: r =>
         utf16OfCode ((b - 240) * 262144 + (c1 - 128) * 4096 + (c2 - 128) * 64 + (c3 - 128)) ++ utf16OfUtf8 r
       | _ => [65533])

/-- The bytes of the NUL-terminated string at an address outside the Java heap. -/
def cstring (h : Heap) (addr : Nat) : Option (List Nat) :=
  match byteLoc h .null addr with
  | some (a, p) =>
    (match h.get? a with
     | some (.iarr .byte d) =>
       let bs := (d.toList.drop p).takeWhile fun b => b != 0#32
       -- (a string that runs into memory that was not written has no end the model knows)
       bif bs.any (fun b => b == notWritten) then none else some (bs.map fun b => b.toNat % 256)
     | _ => none)
  | none => none

/-- The bytes of the symbolic link the program made at `p` (`symlink`): what it points to, as
    it was given. -/
def Heap.fsLink (h : Heap) (p : List Nat) : Option (List Nat) :=
  (h.named.lookup (fsKey "link" p)).bind fun a =>
    match h.get? a with
    | some (.iarr .byte d) => some (d.toList.map fun b => b.toNat % 256)
    | _ => none

/-- The components of a path name walked from the root (`done`: where the walk is; then what
    is left of the name): `.` stays, `..` goes up, and a symbolic link the program made is
    replaced by what it points to — at the end of the name only if `last` (`stat` against
    `lstat`).  Links that were there before the program are the environment's: it answers for
    the name as it is.  The error: links without end (`ELOOP`: true), or a
    name of which the model cannot say what the file system takes it for (false). -/
def Heap.fsWalk (h : Heap) (fold : Bool) : Nat → Bool → List (List Nat) → List (List Nat) → Except Bool (List (List Nat))
  | 0, _, _, _ => .error true
  | _ + 1, _, done, [] => .ok done
  | fuel + 1, last, done, c :: rest =>
    bif c.isEmpty || decide (c = [46]) then h.fsWalk fold fuel last done rest
    else bif decide (c = [46, 46]) then h.fsWalk fold fuel last done.dropLast rest
    else
      -- (the name as the file system has it: `Heap.fsSpell`)
      match h.fsSpell fold done c with
      | none => .error false
      | some c =>
        match (bif rest.isEmpty && !last then none else h.fsLink (joinSlash (done ++ [c]))) with
        | some target =>
          let to := utf16OfUtf8 target
          h.fsWalk fold fuel last (bif (match to with | 47 :: _ => true | _ => false) then [] else done) (splitSlash to [] ++ rest)
        | none => h.fsWalk fold fuel last (done ++ [c]) rest

/-- The absolute path that the name `p` stands for in the working directory `cwd`. -/
def Heap.fsPath (h : Heap) (fold : Bool) (cwd p : List Nat) (last : Bool) : Except Bool (List Nat) :=
  (h.fsWalk fold 4096 last [] (splitSlash (bif (match p with | 47 :: _ => true | _ => false) then p else cwd ++ 47 :: p) [])).map joinSlash

/-- The absolute path that the C string at `addr` names (links followed). -/
def pathAt (env : Env) (h : Heap) (addr : I64) : Option (List Nat) :=
  (cstring h addr.toNat).bind fun bs => (h.fsPath env.volumeFolds (utf16 env.cwd) (utf16OfUtf8 bs) true).toOption

/-- The same, with a link at the end of the name taken as the link it is (`lstat`, `unlink`). -/
def linkPathAt (env : Env) (h : Heap) (addr : I64) : Option (List Nat) :=
  (cstring h addr.toNat).bind fun bs => (h.fsPath env.volumeFolds (utf16 env.cwd) (utf16OfUtf8 bs) false).toOption

/-- The absolute path that a name given to `java.io` stands for, as the system finds it: the
    symbolic links of the program on the way are followed (`last`: also one at the end of the
    name), and names are those the file system has (`Heap.fsSpell`).  `none`: the model cannot
    tell (links without end; names of which the volume says whether they are one). -/
def Heap.ioPath (env : Env) (h : Heap) (name : List Nat) (last : Bool) : Option (List Nat) :=
  (h.fsPath env.volumeFolds (utf16 env.cwd) name last).toOption

/-- `java.io` gives names that come from the file system — a listing, a canonical path — in
    composed form (libjava for macOS: `newStringPlatform`).  A name of plain characters
    (`plainUnit`) is its own composed form; that of another the model does not compute. -/
def composedNames : NativeResult :=
  .fail (.unsupported "a name with characters beyond the plain ones, as java.io gives it back (composed: Unicode's form C)")

def unclearName : NativeResult :=
  .fail (.unsupported "a name of a file that the model cannot resolve (links without end, or names of which the volume says whether they are one)")

/-- A new `byte[]` with these bytes. -/
def Heap.newBytes (h : Heap) (bs : List Nat) : Nat × Heap :=
  (h.size, h.alloc (.iarr .byte (bs.map byteOf).toArray))

def unixConst (refl : Meta) (name : String) : Option Nat :=
  -- (EPERM is no constant of `sun.nio.fs.UnixConstants`: the JDK never asks for it by name.
  -- It is error 1 of every Unix.)
  bif name == "EPERM" then some 1 else
  (refl.platformConst ("sun/nio/fs/UnixConstants." ++ name)).map Int.toNat

/-- The native method fails with the error `name` of the operating system (`ENOENT`, ...):
    `sun.nio.fs.UnixException` with its number on this platform. -/
def throwUnix (refl : Meta) (name : String) (h : Heap) : NativeResult :=
  match unixConst refl name with
  | some n => throwNamed refl "unixException" (utf16 (toString n)) h
  | none => .fail (.unsupported ("an error of the operating system whose number on this platform the program does not have (" ++ name ++ ")"))

/-- The text of an error of the operating system (`strerror`). -/
def unixErrorText (refl : Meta) (n : Nat) : String :=
  let is := fun (name : String) => unixConst refl name == some n
  bif is "ENOENT" then "No such file or directory" else bif is "EACCES" then "Permission denied"
  else bif is "EEXIST" then "File exists" else bif is "ENOTDIR" then "Not a directory"
  else bif is "EISDIR" then "Is a directory" else bif is "EINVAL" then "Invalid argument"
  else bif is "ENOTEMPTY" then "Directory not empty" else bif is "EXDEV" then "Cross-device link"
  else bif is "ENOSPC" then "No space left on device" else bif is "EROFS" then "Read-only file system"
  else bif is "EMFILE" then "Too many open files" else bif is "ELOOP" then "Too many levels of symbolic links"
  else bif is "ENOTSUP" then "Operation not supported" else bif is "EPERM" then "Operation not permitted"
  else bif is "ERANGE" then "Result too large"
  -- (no such attribute: ENOATTR on macOS, ENODATA on Linux)
  else bif is "XATTR_NOT_FOUND" then (bif decide (n = 93) then "Attribute not found" else "No data available")
  else "Unknown error: " ++ toString n

/-- `ProcessImpl.forkAndExec(..., fds, redirectErrorStream)`: the process id, with the
    descriptors of the pipes in `fds` (an entry that was -1 becomes the program's end of a new
    pipe; one that named a descriptor to give to the process becomes -1; with
    `redirectErrorStream` there is no pipe for standard error), or the IOException of libjava's
    `throwIOException` for a program that cannot be executed: "Exec failed, error: <number>
    (<text>) ".  A program named by an absolute path that
    is not there cannot be started (ENOENT), nor can a directory (EACCES); otherwise whether
    the process starts is the environment's. -/
def forkAndExec (env : Env) (refl : Meta) (h : Heap) (prog : Ref) (fa : Nat) (redirect : I32) : NativeResult :=
  let name : List Nat := match prog with
    | .addr pa => (match h.get? pa with
                   | some (.iarr .byte d) => utf16OfUtf8 ((d.toList.map fun b => b.toNat % 256).takeWhile (· != 0))
                   | _ => [])
    | .null => []
  let there : FsKind × Heap := bif name.head? == some 47 then h.fsKind env name else (.file, h)
  let h := there.2
  match h.get? fa with
  | some (.iarr .int fds) =>
    let outcome : Nat × Heap := match there.1 with
      | .absent => (1, h)
      | .dir => (2, h)
      | _ => (match h.answerAt env h.asked "process start" [] with | (x, h1) => (choice 3 x, h1))
    bif decide (outcome.1 = 0) then
      let (x, h1) := outcome.2.answerAt env (h.asked + 1) "child process id" []
      let pid := 2 + choice 4194303 x
      let text := fun (acc : Heap) (k : Nat) (fd : Nat) =>
        match acc.answerTextAt env (h.asked + k) "process output" [pid, fd] with
        | (.ok bs, acc) => (bs.map (· % 256), acc) | (.error _, acc) => ([], acc)
      let h0 := h1.asks 4
      let s0 := bif decide (fds.getD 0 0#32 = -1#32) then (BitVec.ofNat 32 h0.pipeOut.1, h0.pipeOut.2) else (-1#32, h0)
      let s1 := bif decide (fds.getD 1 0#32 = -1#32) then
          (let t := text s0.2 2 1; (BitVec.ofNat 32 (t.2.pipeIn t.1).1, (t.2.pipeIn t.1).2)) else (-1#32, s0.2)
      let s2 := bif decide (fds.getD 2 0#32 = -1#32) && decide (redirect = 0#32) then
          (let t := text s1.2 3 2; (BitVec.ofNat 32 (t.2.pipeIn t.1).1, (t.2.pipeIn t.1).2)) else (-1#32, s1.2)
      .ret (some (.int (BitVec.ofNat 32 pid))) (s2.2.put fa (.iarr .int #[s0.1, s1.1, s2.1]))
    else
      (match unixConst refl (bif decide (outcome.1 = 1) then "ENOENT" else "EACCES") with
       | some n =>
         throwNamed refl "ioException" (utf16 ("Exec failed, error: " ++ toString n ++ " (" ++ unixErrorText refl n ++ ") ")) outcome.2.ask
       | none => .fail (.unsupported "an error of the operating system whose number the program does not have"))
  | o => .fail (badObj o)

/-- A time the environment gives for what is at a path (`which`: 0 the last access, 1 the last
    modification, 2 the last change of its attributes, 3 its creation): seconds since 1970 and
    the nanoseconds of the second. -/
def fileTime (env : Env) (n : Nat) (which : Nat) (path : List I64) : I64 × I64 :=
  (lowBits 31 (env.answer n "file time" (BitVec.ofNat 64 which :: path)),
   BitVec.ofNat 64 (((env.answer n "file time" (BitVec.ofNat 64 which :: path)).toNat / 2147483648) % 1000000000))

/-- `fileTime` asked by the program: the time, with the question in the log. -/
def Heap.fileTimeAt (h : Heap) (env : Env) (n : Nat) (which : Nat) (path : List I64) : (I64 × I64) × Heap :=
  (fileTime env n which path, h.note (.num n "file time" (BitVec.ofNat 64 which :: path)))

/-- Fill in the `sun.nio.fs.UnixFileAttributes` at `attrs` for what is at `p` (`stat`): the
    type and the size are the model's; permissions (unless the program has set them: `chmod`),
    owner, device, inode and times (unless the program has set them) are the environment's. -/
def Heap.statInto (env : Env) (h : Heap) (P : ClassTable) (attrs : Nat) (p : List Nat) (kind : FsKind) (size : Nat)
    (ident : Nat := 0) (link : Bool := false) : Heap :=
  let path := p.map (BitVec.ofNat 64)
  let ty : Nat := bif link then 40960 else match kind with | .file => 32768 | .dir => 16384 | _ => 8192
  -- (the size of what is no file with contents — a directory, a device — is the file
  -- system's business; a link's is the length of what it points to)
  let size : Nat × Heap := match kind with
    | .file => (size, h)
    | _ => bif link then (size, h) else
      (match h.answerAt env h.asked "file length" path with | (x, h1) => ((lowBits 47 x).toNat, h1))
  let perms : Nat × Heap := match h.named.lookup (fsKey "mode" p) with
    | some m => (m, size.2)
    | none =>
      (match size.2.answerAt env h.asked "file permissions" (BitVec.ofNat 64 ty :: path) with | (x, h1) => (choice 512 x, h1))
  -- which file it is: the environment's number for the file (a regular file is known by its
  -- contents object `ident`, whatever its name is now; anything else by its path); the same
  -- whenever it is asked for
  let ino := perms.2.answerAt env 0 "file inode" (bif decide (ident = 0) then path else [BitVec.ofNat 64 ident])
  let dev := ino.2.answerAt env 0 "file device" []
  -- (the owner: a user in the low sixteen bits, a group above — the environment's, until the
  -- program has changed it: `chown`)
  let owner : I64 × Heap := match h.named.lookup (fsAbout "owner" ident p) with
    | some o => (BitVec.ofNat 64 o, dev.2)
    | none => dev.2.answerAt env h.asked "file owner" path
  -- (a file has the names the program has given it)
  let links : Nat × Heap := match kind with
    | .dir => (match owner.2.answerAt env h.asked "directory links" path with | (x, h1) => (2 + choice 64 x, h1))
    | _ => (bif decide (ident = 0) then 1 else max 1 (h.named.filter fun e => e.1.startsWith "file " && e.2 == ident).length,
            owner.2)
  -- (a time the program has set — `futimens`, `fsetattrlist` — stays until the file is read
  -- or written; the others are the environment's, each its own.  The questions of one `stat`
  -- are those of one moment — they have one number —, and the next question is another.
  -- The times of the last modification and of the making that the environment has given
  -- are the file's from then on, like one the program has set: nothing but the program
  -- changes a file, and what changes one forgets them.)
  let stamp := fun (which : String) => h.fsStampOf which ident p
  let sec := fun (which : String) (k : Nat) => match stamp which with
    | some ns => BitVec.ofInt 64 ((stampTime ns).fdiv 1000000000)
    | none => (fileTime env h.asked k path).1
  let nsec := fun (which : String) (k : Nat) => match stamp which with
    | some ns => BitVec.ofInt 64 ((stampTime ns).fmod 1000000000)
    | none => (fileTime env h.asked k path).2
  -- (the questions about the times, in the log: those of the times the program has not set)
  let timeAsked := fun (which : String) (k : Nat) (acc : Heap) => match stamp which with
    | some _ => acc
    | none => (acc.fileTimeAt env h.asked k path).2
  let hq := timeAsked "btime" 3 ((timeAsked "mtime" 1 (timeAsked "atime" 0 links.2)).fileTimeAt env h.asked 2 path).2
  let set := fun (acc : Heap) (f : String × Value) => acc.setFieldOf P attrs f.1 f.2
  -- (not of a file that is mapped into memory: its times are the system's at any time)
  let given := fun (which : String) (k : Nat) (acc : Heap) =>
    bif (stamp which).isSome || (!decide (ident = 0) && (h.named.lookup ("mapped@" ++ toString ident)).isSome) then acc
    else acc.fsKeep (fsAbout which ident p)
      (stampNat ((fileTime env h.asked k path).1.toNat * 1000000000 + (fileTime env h.asked k path).2.toNat))
  [("st_mode", Value.int (BitVec.ofNat 32 (ty + perms.1))), ("st_ino", .long (lowBits 63 ino.1)),
   ("st_dev", .long (lowBits 32 dev.1)), ("st_rdev", .long 0#64), ("st_nlink", .int (BitVec.ofNat 32 links.1)),
   ("st_uid", .int (BitVec.ofNat 32 (owner.1.toNat % 65536))), ("st_gid", .int (BitVec.ofNat 32 ((owner.1.toNat / 65536) % 65536))),
   ("st_size", .long (BitVec.ofNat 64 size.1)),
   ("st_atime_sec", .long (sec "atime" 0)), ("st_atime_nsec", .long (nsec "atime" 0)),
   ("st_mtime_sec", .long (sec "mtime" 1)), ("st_mtime_nsec", .long (nsec "mtime" 1)),
   ("st_ctime_sec", .long (fileTime env h.asked 2 path).1), ("st_ctime_nsec", .long (fileTime env h.asked 2 path).2),
   -- (of the time of creation, the JDK's code for macOS takes the seconds: "rely on default
   -- value of 0 for st_birthtime_nsec field on Darwin")
   ("st_birthtime_sec", .long (sec "btime" 3)), ("birthtime_available", .int 1#32)].foldl
    set (given "btime" 3 (given "mtime" 1 hq.ask))

/-- `chown(uid, gid)` on what is at `p` (a file: with the contents `ident`); -1 leaves the user
    or the group as it is.  The owner it has already is no change; whether the system lets the
    program make another one the owner is the environment's (EPERM if not). -/
def Heap.fsChown (h : Heap) (env : Env) (refl : Meta) (ident : Nat) (p : List Nat) (uid gid : I32) : NativeResult :=
  let (now, h1) := match h.named.lookup (fsAbout "owner" ident p) with
    | some o => (o, h)
    | none => (match h.answerAt env h.asked "file owner" (p.map (BitVec.ofNat 64)) with | (x, h1) => (x.toNat, h1))
  let u := bif decide (uid = -1#32) then now % 65536 else uid.toNat % 65536
  let g := bif decide (gid = -1#32) then now / 65536 % 65536 else gid.toNat % 65536
  bif decide (u = now % 65536) && decide (g = now / 65536 % 65536) then .ret none (h1.asks 2)
  else match h1.answerAt env (h.asked + 1) "change of owner allowed" [BitVec.ofNat 64 u, BitVec.ofNat 64 g] with
  | (x, h2) =>
    bif agrees x then .ret none ((h2.asks 2).fsKeep (fsAbout "owner" ident p) (u + 65536 * g))
    else throwUnix refl "EPERM" (h2.asks 2)

/-- `chmod` as `java.io.File` does it: the permission bits of what is at `p` become `f` of
    what they are (the program's, or the environment's); false if nothing is there. -/
def Heap.fsChmod (h : Heap) (env : Env) (p : List Nat) (f : Nat → Nat) : NativeResult :=
  match h.fsKind env p with
  | (.absent, h1) => .ret (boolVal false) h1
  | (k, h1) =>
    let ty : Nat := match k with | .file => 32768 | .dir => 16384 | _ => 8192
    (match h1.named.lookup (fsKey "mode" p) with
     | some m => .ret (boolVal true) (h1.fsSetMode p (f m))
     | none =>
       let (x, h2) := h1.answer env "file permissions" (BitVec.ofNat 64 ty :: p.map (BitVec.ofNat 64))
       .ret (boolVal true) (h2.fsSetMode p (f (choice 512 x))))

/-- `stat` of the path into `attrs`: the heap, or the name of the error. -/
def statPath (env : Env) (P : ClassTable) (h : Heap) (p : List Nat) (attrs : Nat) : Except (String × Heap) Heap :=
  match h.fsKind env p with
  | (.absent, h1) => .error ("ENOENT", h1)
  | (.file, h1) =>
    (match h1.fsData env p with
     | .ok (a, h2) => .ok (h2.statInto env P attrs p .file (match h2.get? a with | some (.iarr _ d) => d.size | _ => 0) a)
     | .error (_, h2) => .error ("EACCES", h2))
  | (k, h1) => .ok (h1.statInto env P attrs p k 0)

/-! ### Calls by a path

What `open`, `rmdir`, `unlink`, `rename` and `opendir` do with an absolute path: for the calls
that name it from the working directory, and for those that name it from an open directory
(`openat`, `unlinkat`, `renameat`, `fdopendir`). -/

/-- `open` of what is at the absolute path `p`: a new descriptor. -/
def openPath (env : Env) (refl : Meta) (h : Heap) (p : List Nat) (flags : I32) (mode : Nat) : NativeResult :=
  match unixConst refl "O_WRONLY", unixConst refl "O_RDWR", unixConst refl "O_CREAT", unixConst refl "O_EXCL",
        unixConst refl "O_TRUNC", unixConst refl "O_APPEND" with
  | some wr, some rw, some cr, some ex, some tr, some ap =>
    let has := fun (bit : Nat) => decide ((flags.toNat / bit) % 2 = 1)
    let write := has wr || has rw
    let opened := fun (data : Nat) (h' : Heap) =>
      NativeResult.ret (some (.int (BitVec.ofNat 32 (h'.fdOpen data (has ap) !write).1))) (h'.fdOpen data (has ap) !write).2
    (match h.fsKind env p with
     -- (a directory can be opened to be read: the descriptor is on the directory, `Heap.dirOpen`)
     | (.dir, h1) =>
       bif write then throwUnix refl "EISDIR" h1
       else .ret (some (.int (BitVec.ofNat 32 (h1.dirOpen p).1))) (h1.dirOpen p).2
     | (.other, _) => .fail (.unsupported "opening something that is neither a file nor a directory")
     | (.absent, h1) =>
       bif has cr then
         (match h1.fsKind env (parentPath p) with
          | (.dir, h2) => opened (h2.fsCreate p).1 ((h2.fsCreate p).2.fsSetMode p (madeMode env mode))
          | (.absent, h2) => throwUnix refl "ENOENT" h2
          | (_, h2) => throwUnix refl "ENOTDIR" h2)
       else throwUnix refl "ENOENT" h1
     | (.file, h1) =>
       bif has cr && has ex then throwUnix refl "EEXIST" h1
       else bif has tr && write then opened (h1.fsCreate p).1 (h1.fsCreate p).2
       else
         (match h1.fsData env p with
          | .ok (a, h2) => opened a h2
          | .error (_, h2) => throwUnix refl "EACCES" h2))
  | _, _, _, _, _, _ => .fail (.unsupported "the flags of `open` on this platform are not known to the program")

/-- What `open` and `openat` do with a name (`resolve last`: the absolute path the name stands
    for, with a link at its end followed or not).  A link of the program's at the end of the
    name is followed, unless the file must be a new one (`O_CREAT` with `O_EXCL`: the link is
    there, `EEXIST`) or the program says that it must not be (`O_NOFOLLOW`: `ELOOP`). -/
def openNamed (env : Env) (refl : Meta) (h : Heap) (flags : I32) (mode : Nat) (resolve : Bool → Option (List Nat)) : Option NativeResult :=
  let has := fun (name : String) => match unixConst refl name with
    | some bit => decide ((flags.toNat / bit) % 2 = 1)
    | none => false
  (resolve false).bind fun lp =>
    bif (h.fsLink lp).isSome && has "O_CREAT" && has "O_EXCL" then some (throwUnix refl "EEXIST" h)
    else bif (h.fsLink lp).isSome && has "O_NOFOLLOW" then some (throwUnix refl "ELOOP" h)
    else (resolve true).map fun p => openPath env refl h p flags mode

/-- `rmdir` of the absolute path `p`: a directory with nothing in it goes. -/
def rmdirPath (env : Env) (refl : Meta) (h : Heap) (p : List Nat) : NativeResult :=
  match h.fsKind env p with
  | (.absent, h1) => throwUnix refl "ENOENT" h1
  | (.dir, h1) =>
    (match h1.fsEntries env p with
     | ([], h2) => .ret none (h2.fsRecord p "gone" 0)
     | (_, h2) => throwUnix refl "ENOTEMPTY" h2)
  | (_, h1) => throwUnix refl "ENOTDIR" h1

/-- `unlink` of the absolute path `p`. -/
def unlinkPath (env : Env) (refl : Meta) (h : Heap) (p : List Nat) : NativeResult :=
  match h.fsKind env p with
  | (.absent, h1) => throwUnix refl "ENOENT" h1
  -- (what `unlink` says about a directory depends on the system: EPERM or EISDIR)
  | (.dir, _) => .fail (.unsupported "unlink of a directory")
  | (_, h1) => .ret none (h1.fsRecord p "gone" 0)

/-- The kinds of record the model keeps by a path (`fsKey`). -/
def fsKinds : List String :=
  ["file", "dir", "gone", "mode", "link", "socket", "owner", "atime", "mtime", "btime", "mount", "xattr/"]

/-- What the model has recorded by the path `p` and by the paths below it, recorded by `q`
    and the paths below it instead: a directory, with all it holds, under a new name.  The
    descriptors that are open on directories below it are emptied (what they name has
    another path: `unsupported` when they are used). -/
def Heap.fsMoveTree (h : Heap) (p q : List Nat) : Heap :=
  let from_ := p.map keyChar
  let moved := fun (key : String) =>
    fsKinds.findSome? fun kind =>
      let pre := kind.toList ++ [' ']
      bif pre.isPrefixOf key.toList then
        let rest := key.toList.drop pre.length
        bif from_.isPrefixOf rest && ((rest.drop from_.length).isEmpty || (rest.drop from_.length).head? == some '/') then
          some (String.ofList (pre ++ q.map keyChar ++ rest.drop from_.length))
        else none
      else none
  let h1 := h.named.foldl (fun (acc : Heap) e =>
    bif beginsWith e.1 "descriptor " then
      (match acc.get? e.2 with
       | some (.iarr .char d) =>
         bif (p ++ [47]).isPrefixOf (d.toList.map fun (x : I32) => x.toNat) then acc.put e.2 (.iarr .char #[]) else acc
       | _ => acc)
    else acc) h
  { h1 with named := h1.named.map fun e => ((moved e.1).getD e.1, e.2) }

/-- `rename` of the directory at `p` to `q` (JLS: none; POSIX `rename`): the heap after it, or
    the system's error and the heap then.  A directory moves with what it holds — to a name
    that is free, or onto a directory that is empty, which it replaces; not into itself.
    `none`: outside the model — the directory, or the one it would replace, is not one the
    program made (what the environment has in a directory, it has there by its path). -/
def renameDir (env : Env) (h : Heap) (p q : List Nat) : Option (Except (String × Heap) Heap) :=
  bif decide (p = q) then some (.ok h)
  else bif (p ++ [47]).isPrefixOf q then some (.error ("EINVAL", h))
  else
    -- (nothing is recorded by the name `q` any more — not that something was removed there)
    let cleared := fun (h' : Heap) =>
      { h'.fsRecord q "gone" 0 with named := (h'.fsRecord q "gone" 0).named.filter fun e => !(e.1 == fsKey "gone" q) }
    match h.fsOwn p with
    | some .dir =>
      (match h.fsKind env q with
       | (.absent, h1) =>
         (match h1.fsKind env (parentPath q) with
          | (.dir, h2) => some (.ok ((((cleared h2).fsMoveTree p q).fsRecord p "gone" 0).fsForget (fsKey "mtime" (parentPath q))))
          | (.absent, h2) => some (.error ("ENOENT", h2))
          | (_, h2) => some (.error ("ENOTDIR", h2)))
       | (.dir, h1) =>
         (match h1.fsOwn q, h1.fsEntries env q with
          -- (the empty directory goes, with what the model kept about it, and the other takes its name)
          | some .dir, ([], h2) => some (.ok (((cleared h2).fsMoveTree p q).fsRecord p "gone" 0))
          | some .dir, (_, h2) => some (.error ("ENOTEMPTY", h2))
          | _, _ => none)
       | (_, h1) => some (.error ("ENOTDIR", h1)))
    | _ => none

/-- `rename` of the absolute path `p` to `q`. -/
def renamePath (env : Env) (refl : Meta) (h : Heap) (p q : List Nat) : NativeResult :=
  match h.fsKind env p with
  | (.absent, h1) => throwUnix refl "ENOENT" h1
  | (.file, h1) =>
    -- (what is at `q`, then the contents of `p`: each question on the heap the one before leaves)
    (match h1.fsKind env q with
     | (.dir, h2) => throwUnix refl "EISDIR" h2
     | (.other, _) => .fail (.unsupported "renaming a file onto something that is not a file")
     | (_, h2) =>
       (match h2.fsData env p with
        | .error _ => .fail (.unsupported "renaming a file the environment does not give the contents of")
        | .ok (a, h3) =>
          (match h3.fsKind env (parentPath q) with
           | (.dir, h4) => .ret none ((h4.fsRecord p "gone" 0).fsRecord q "file" a)
           | (.absent, h4) => throwUnix refl "ENOENT" h4
           | (_, h4) => throwUnix refl "ENOTDIR" h4)))
  | (.dir, h1) =>
    (match renameDir env h1 p q with
     | some (.ok h2) => .ret none h2
     | some (.error (e, h2)) => throwUnix refl e h2
     | none => .fail (.unsupported "renaming a directory that the program did not make, or onto one"))
  | (.other, _) => .fail (.unsupported "renaming something that is neither a file nor a directory")

/-- The names of a directory in the order in which the file system gives them: any order
    (by their names, by when they were made, by a number it computes from them — a file
    system has its own), which is the environment's to choose (`envOrder`). -/
def listed {α : Type} (env : Env) (k : Nat) (names : List α) : List α :=
  bif decide (names.length ≤ 1) then names else (envOrder env k names.toArray).toList

/-- `listed` asked by the program: the names, with its questions in the log. -/
def Heap.listedAt {α : Type} (h : Heap) (env : Env) (k : Nat) (names : List α) : List α × Heap :=
  (listed env k names, bif decide (names.length ≤ 1) then h else (h.orderAt env k names.toArray).2)

/-- A new stream of the names in the directory at `p` (`opendir`): an array of the names, with
    a cell that says how far it has been read (the handle is the address of the array).  Their
    order is the environment's (`listed`). -/
def dirStream (env : Env) (h : Heap) (p : List Nat) : NativeResult :=
  -- (the directory is read: a time of access the program had set for it is the system's again)
  match (h.fsForget (fsKey "atime" p)).fsEntries env p with
  | (names, h2) =>
    let l := h2.listedAt env h2.asked names
    let h3 := bif decide (names.length ≤ 1) then l.2 else l.2.ask
    let r := l.1.foldl (fun (acc : Array Ref × Heap) n =>
      (acc.1.push (.addr (acc.2.newBytes (utf8Of n)).1), (acc.2.newBytes (utf8Of n)).2)) (#[], h3)
    .ret (some (.long (BitVec.ofNat 64 r.2.size))) ((r.2.alloc (.rarr (.arr (.prim .byte)) r.1)).alloc (.larr false #[0#64]))

/-- The absolute path that the C string at `addr` names for a call that goes by an open
    directory (`openat`): from the root if the name starts there, else from the directory that
    the descriptor `dfd` is on.  No name at all is nothing (`ENOENT`); the error `""`: the model
    has no directory for the descriptor (`Heap.fdDir`). -/
def dirPath (fold : Bool) (h : Heap) (dfd : I32) (addr : I64) (last : Bool) : Option (Except String (List Nat)) :=
  (cstring h addr.toNat).map fun bs =>
    bif bs.isEmpty then .error "ENOENT"
    else
      match (match utf16OfUtf8 bs, h.fdDir dfd.toNat with
             | 47 :: name, _ => (h.fsPath fold [] (47 :: name) last).toOption
             | name, some (c :: cs) => (h.fsPath fold (c :: cs) name last).toOption
             | _, _ => none) with
      | some p => .ok p
      | none => .error ""

/-- What a call says of a descriptor on a directory whose record is emptied. -/
def noDirectory : NativeResult :=
  .fail (.unsupported "a descriptor on a directory that the program has closed, or whose directory it has removed or renamed")

/-- What a call by an open directory says when `dirPath` gives no path. -/
def dirError (refl : Meta) (h : Heap) (e : String) : NativeResult :=
  bif e.isEmpty then noDirectory else throwUnix refl e h

/-- A number the system knows or does not (`ProcessHandle.Info`): -1 stands for "not known",
    as every negative answer of the environment does. -/
def knownOrNot (a : I64) : I64 := bif a.slt 0#64 then -1#64 else a

/-- Is descriptor `n` the program's standard output (1) or standard error (2)? -/
def isOutFd (n : Nat) : Bool := decide (n = 1) || decide (n = 2)

/-- Is a time the environment gives for what is at `p` its time from now on (as `stat` keeps
    it — `Heap.statInto`)?  Of what is no file with contents (`ident` 0); of a file whose
    contents the heap has (`ident`), unless it is mapped into memory: its times are the
    system's at any time. -/
def Heap.keepsTime (h : Heap) (isFile : Bool) (ident : Nat) (p : List Nat) : Bool :=
  bif decide (ident = 0) then !isFile
  else (h.named.lookup (fsKey "file" p)).isSome && !(h.named.lookup ("mapped@" ++ toString ident)).isSome

/-- The descriptor number in the `java.io.FileDescriptor` at `d`. -/
def fdNum (P : ClassTable) (h : Heap) (d : Ref) : Option Nat :=
  match d with
  | .addr a => (match h.field? P a "fd" with | some (.int n) => bif n.slt 0#32 then none else some n.toNat | _ => none)
  | .null => none

/-- Read up to `len` bytes at position `pos` of the open file `n` into memory at `addr`
    (`read`/`pread`): the count, or −1 at the end of the file (`IOStatus.EOF`), and the heap. -/
def Heap.fdReadInto (h : Heap) (d : Array I32) (pos : Nat) (addr len : Nat) : Option (Int × Heap) :=
  let chunk := (d.toList.drop pos).take len
  bif chunk.isEmpty && !decide (len = 0) then some (-1, h)
  else
    match byteLoc h .null addr with
    | some (a, p) => (h.writeBytes a p (chunk.map fun b => b.toNat % 256)).map fun h' => ((chunk.length : Int), h')
    | none => none

/-- The contents of a file with `bytes` written at `pos`. -/
def spliceBytes (d : Array I32) (pos : Nat) (bytes : List Nat) : Array I32 :=
  bif bytes.isEmpty then d else
  (d.toList.take pos ++ List.replicate (pos - d.size) 0#32 ++ bytes.map byteOf ++
    d.toList.drop (pos + bytes.length)).toArray

/-! ### Checksums (`java.util.zip.CRC32`, `Adler32`: zlib's functions) -/

/-- One byte into a CRC-32 register (the reflected polynomial 0xEDB88320, as in RFC 1952). -/
def crc32Byte (reg b : Nat) : Nat :=
  (List.range 8).foldl (fun r _ => bif decide (r % 2 = 1) then (r / 2) ^^^ 0xEDB88320 else r / 2) ((reg ^^^ b) % 4294967296)

/-- `crc32(crc, bytes)` of zlib: the checksum so far, updated with the bytes. -/
def crc32Update (crc : Nat) (bytes : List Nat) : Nat :=
  (bytes.foldl crc32Byte (crc ^^^ 0xFFFFFFFF)) ^^^ 0xFFFFFFFF

/-- `adler32(adler, bytes)` of zlib (RFC 1950). -/
def adler32Update (adler : Nat) (bytes : List Nat) : Nat :=
  let r := bytes.foldl (fun (acc : Nat × Nat) b => ((acc.1 + b) % 65521, (acc.2 + (acc.1 + b) % 65521) % 65521))
    (adler % 65536, (adler / 65536) % 65536)
  r.2 * 65536 + r.1

/-! ### Calling what a member name names

The natives of the model's `java.lang.invoke.ModelHandles` (tools/rt) and the JVM's linkers
(`MethodHandle.linkToVirtual` and the others).  A `MemberName` says which method by its class,
its name and its type; how it is called, the caller says: the method itself (static, special),
or the one the receiver's class selects. -/

/-- The method a resolved `MemberName` names: found again from its class, name and type (JVMS
    §5.4.3.3), with the class or interface that declares it. -/
def memberExec (refl : Meta) (P : ClassTable) (h : Heap) (mn : Nat) : Except String (Nat × ExecMeta) :=
  match memberOf P h mn with
  | some (c, name, tr, _) =>
    (match methodTypeOf P h tr with
     | some (ps, r) =>
       (match resolveMethod refl P c name ps r with
        | .ok x => .ok x
        | .error _ => .error ("call through a MemberName that names no method: " ++ name))
     | none => .error "call through a MemberName whose type is not a MethodType")
  | none => .error "call through a MemberName the model cannot read"

/-- From class `k` up its superclasses: the first that declares an instance method with the
    name and type of `e` that overrides the method `e` of `d` (JVMS §5.4.5: `e` is public or
    protected, or has package access and the class is in the package of `d`) or is `e` itself. -/
def selectInClasses (refl : Meta) (P : ClassTable) (d : Nat) (e : ExecMeta) : Nat → Nat → Option (Nat × ExecMeta)
  | 0, _ => none
  | n + 1, k =>
    let open_ := e.isPublic || decide ((e.modifiers / 4) % 2 = 1)
    match (refl.execs k).find? (fun x => x.name == e.name && decide (x.params = e.params) && decide (x.ret = e.ret) &&
             !x.isStatic && !x.isPrivate && (decide (k = d) || open_ || samePackage P k d)) with
    | some x => some (k, x)
    | none =>
      match (P k).bind (·.super) with
      | some s => selectInClasses refl P d e n s
      | none => none

/-- Method selection (JVMS §5.4.6) for a receiver of class `rc`, when the method resolved is
    `e`, declared by `d`: a private method is selected itself; else the overriding method of
    `rc` or the nearest superclass that has one; else the one maximally specific method with
    a body among the superinterfaces of `rc`. -/
def selectMethod (refl : Meta) (P : ClassTable) (rc d : Nat) (e : ExecMeta) : Except String (Nat × ExecMeta) :=
  bif e.isPrivate then .ok (d, e)
  else
    match selectInClasses refl P d e 1000 rc with
    | some x => .ok x
    | none =>
      (match allSome e.params, e.ret with
       | some ps, some r =>
         let conc := interfaceMethods refl P rc e.name ps r true
         (match conc.filter (fun i => !conc.any fun j => decide (j ≠ i) && P.isSub j i) with
          | [i] =>
            (match (refl.execs i).find? (fun x => x.hasType e.name ps r) with
             | some x => .ok (i, x)
             | none => .error "no method is selected")
          | [] => .error ("no method with a body is selected for " ++ e.name ++ " (AbstractMethodError)")
          | _ => .error ("several default methods are selected for " ++ e.name ++ " (IncompatibleClassChangeError)"))
       | _, _ => .error "a method with a type that is not part of the program")

/-- The call `kind` (6 static, 7 special, 5 virtual, 9 interface: the reference kinds of
    `java.lang.invoke`) of the method `e` of `d` with these arguments (the receiver first,
    unless static). -/
def kindCall (refl : Meta) (P : ClassTable) (h : Heap) (kind : Nat) (d : Nat) (e : ExecMeta) (args : List Value) : NativeResult :=
  let direct := fun (k : Nat) (x : ExecMeta) (vs : List Value) =>
    match x.id with
    | some g =>
      bif decide ((x.modifiers / 1024) % 2 = 1) then
        .fail (.unsupported ("call of the abstract method " ++ x.name ++ " (AbstractMethodError)"))
      else bif x.isStatic then .call (.static k g) vs h else .call (.special g) vs h
    | none => NativeResult.fail (.unsupported ("call through a MemberName of a method that is not part of the translated program: " ++ x.name))
  bif decide (kind = 6) then
    bif e.isStatic then direct d e args else .fail .stuck
  else
    match args with
    | .ref .null :: _ => .sys .nullPointer .none h
    | .ref (.addr ra) :: _ =>
      bif e.isStatic then .fail .stuck
      else bif decide (kind = 5) || decide (kind = 9) then
        (match h.tyOf? ra with
         | some t =>
           (match selectMethod refl P (match t with | .cls k => k | _ => Cls.object) d e with
            | .ok (k, x) => direct k x args
            | .error w => .fail (.unsupported w))
         | none => .fail .stuck)
      else direct d e args
    | _ => .fail .stuck

/-- An argument the lambda form interpreter passes, as a value of parameter type `t`: a
    reference as it is; a primitive value out of its wrapper object (the interpreter keeps
    every `int`-like value in an `Integer`). -/
def unboxArg (refl : Meta) (P : ClassTable) (h : Heap) (t : Option Ty) (r : Ref) : Option Value :=
  match t with
  | none => none
  | some t =>
    (match PKind.ofTy t with
     | none => some (.ref r)
     | some d =>
       (match r with
        | .null => none
        | .addr a =>
          (match unbox? refl P h a, d with
           | some (_, .long x), .long => some (.long x)
           | some (_, .float x), .float => some (.float x)
           | some (_, .double x), .double => some (.double x)
           | some (_, .int x), .bool => some (.int x) | some (_, .int x), .byte => some (.int x)
           | some (_, .int x), .char => some (.int x) | some (_, .int x), .short => some (.int x)
           | some (_, .int x), .int => some (.int x)
           | _, _ => none)))

/-- `ModelHandles.call*(member, kind, args)`: call the method `member` names with the boxed
    arguments `args` (the receiver first, unless the call is static). -/
def handleCall (refl : Meta) (P : ClassTable) (h : Heap) (mn : Ref) (kind : Nat) (args : Ref) : NativeResult :=
  match mn, args with
  | .addr m, .addr aa =>
    (match memberExec refl P h m, h.get? aa with
     | .ok (d, e), some (.rarr _ objs) =>
       let recv := bif decide (kind = 6) then [] else (objs.toList.take 1).map Value.ref
       let rest := bif decide (kind = 6) then objs.toList else objs.toList.drop 1
       bif decide (rest.length ≠ e.params.length) || (!decide (kind = 6) && objs.isEmpty) then .fail .stuck
       else
         (match allSome ((rest.zip e.params).map fun p => unboxArg refl P h p.2 p.1) with
          | some vs => kindCall refl P h kind d e (recv ++ vs)
          | none => .fail .stuck)
     | .error w, _ => .fail (.unsupported w)
     | _, _ => .fail .stuck)
  | _, _ => .sys .nullPointer .none h

/-- `MethodHandle.linkToVirtual / linkToSpecial / linkToInterface (args..., member)`: the JVM's
    linkers call what the `MemberName` in the last argument names, with the other arguments. -/
def linkCall (refl : Meta) (P : ClassTable) (h : Heap) (kind : Nat) (args : List Value) : NativeResult :=
  match args.getLast? with
  | some (.ref (.addr mn)) =>
    (match memberExec refl P h mn with
     | .ok (d, e) => kindCall refl P h kind d e args.dropLast
     | .error w => .fail (.unsupported w))
  | some (.ref .null) => .sys .nullPointer .none h
  | _ => .fail .stuck

/-- `MethodHandle.invokeBasic(args...)` on the handle in the first argument: the arguments are
    boxed (primitive values in new wrapper objects) and `ModelHandles.basic<X>` runs the JDK's
    interpreter on the handle's lambda form (`X`: the kind of the result, from the descriptor
    in `key`). -/
def invokeBasic (refl : Meta) (P : ClassTable) (key : String) (args : List Value) (h : Heap) : NativeResult :=
  match args with
  | .ref (.addr m) :: rest =>
    let boxed := rest.foldl (fun (acc : Option (Array Ref × Heap)) v =>
      acc.bind fun p =>
        match v with
        | .ref r => some (p.1.push r, p.2)
        | .int _ => (p.2.box refl P .int v).map fun q => (p.1.push (.addr q.1), q.2)
        | .long _ => (p.2.box refl P .long v).map fun q => (p.1.push (.addr q.1), q.2)
        | .float _ => (p.2.box refl P .float v).map fun q => (p.1.push (.addr q.1), q.2)
        | .double _ => (p.2.box refl P .double v).map fun q => (p.1.push (.addr q.1), q.2)
        | _ => none) (some (#[], h))
    let ret := ((key.toList.dropWhile (· != ')')).drop 1).headD 'V'
    let x := bif ret == 'V' then "V" else bif ret == 'J' then "J" else bif ret == 'F' then "F" else bif ret == 'D' then "D"
             else bif ret == 'L' || ret == '[' then "L" else "I"
    let desc := bif x == "L" then "Ljava/lang/Object;" else x
    (match boxed, refl.classNamed "java/lang/invoke/ModelHandles" with
     | some (rs, h1), some mc =>
       (match refl.declared mc ("basic" ++ x ++ ":(Ljava/lang/invoke/MethodHandle;[Ljava/lang/Object;)" ++ desc) with
        | some g => .call (.static mc g) [.ref (.addr m), .ref (.addr h1.size)] (h1.alloc (.rarr (.cls Cls.object) rs))
        | none => .fail (.unsupported "a call of a method handle (the model's class for it is not part of the program)"))
     | _, _ => .fail (.unsupported "a call of a method handle (the model's class for it is not part of the program)"))
  | .ref .null :: _ => .sys .nullPointer .none h
  | _ => .fail .stuck

/-- `MethodHandleNatives.init(self, ref)` (HotSpot: `MethodHandles::init_MemberName`): make
    `self` the name of what the `Field`, `Method` or `Constructor` object `ref` reflects — its
    class and its flags (the access flags, the kind of member, how it is called).  A method that
    cannot be overridden — private, final, of a final class — is called directly (special);
    one of an interface through the interface; any other is a virtual call. -/
def initMember (refl : Meta) (P : ClassTable) (h : Heap) (mn : Nat) (ref : Ref) : NativeResult :=
  match h.get? mn, memberSlot? P h ref, ref with
  | some (.obj mc fs), some (c, n), .addr ra =>
    let refCls := match h.get? ra with | some (.obj rc _) => some rc | _ => none
    let finish := fun (flags' : Nat) (withMethod : Bool) =>
      let cl := h.mirror P (.cls c)
      let rm : Ref × Heap :=
        bif withMethod then
          (match refl.classNamed "java/lang/invoke/ResolvedMethodName" with
           | some rc =>
             (.addr cl.2.size, cl.2.alloc (.obj rc (P.setField rc (P.fieldsOf rc) "vmholder" (.ref (.addr cl.1)))))
           | none => (.null, cl.2))
        else (.null, cl.2)
      let fs := P.setField mc fs "clazz" (.ref (.addr cl.1))
      let fs := P.setField mc fs "flags" (.int (BitVec.ofNat 32 flags'))
      let fs := P.setField mc fs "method" (.ref rm.1)
      NativeResult.ret none (rm.2.put mn (.obj mc fs))
    bif refCls.isSome && refCls == refl.classNamed "java/lang/reflect/Field" then
      (match (refl.fields c)[n]? with
       | some f =>
         let isStatic := decide ((f.modifiers / 8) % 2 = 1)
         finish (f.modifiers + 262144 + (bif isStatic then 2 else 1) * 16777216 + (bif f.trustedFinal then 2097152 else 0)) false
       | none => .fail .stuck)
    else
      (match (refl.execs c)[n]? with
       | some e =>
         let iface := (match P c with | some C => C.isInterface | none => false)
         bif e.name == "<init>" then finish (e.modifiers % 8192 + 131072 + 7 * 16777216) true
         else
           let direct := e.isPrivate || (!iface && (decide ((e.modifiers / 16) % 2 = 1) || decide ((refl.classFlags c / 16) % 2 = 1)))
           let k := bif e.isStatic then 6 else bif direct then 7 else bif iface then 9 else 5
           finish (e.modifiers % 8192 + 65536 + k * 16777216 + (bif e.callerSensitive then 1048576 else 0)) true
       | none => .fail .stuck)
  | _, _, _ => .fail (.unsupported "MethodHandleNatives.init of something that is not a field, method or constructor")

/-! ### java.util.zip: Inflater and Deflater

A stream (the `long` the JDK keeps as the address of zlib's `z_stream`) is the number `n` of a
record in the heap: at `n` a `byte[]` with the input taken so far; at `n + 1` a `long[]` with
0: 1 for an inflater, 2 for a deflater; 1: `nowrap`; 2: the number of bytes of output handed
out; 3: the address + 1 of the preset dictionary (0: none); 4, 5: level and strategy;
6: the address of the output produced so far (deflater); 7: 1 once the stream has ended.

What an inflater's output is, the format decides (`JVM.Zip.inflate`).  How far zlib reads
ahead when its output buffer is full, it does not: the environment says.  A deflater's
output is the environment's altogether (any valid compression of the input is a correct
answer of zlib, and which one it gives depends on its version); the model checks, wherever
the stream must be whole (a flush, the end), that it decompresses to the input. -/

def bytesOfArr (d : Array I32) : Array Nat := d.map fun b => b.toNat % 256
def arrOfBytes (bs : Array Nat) : Array I32 := bs.map byteOf

def Heap.zstream? (h : Heap) (n : Nat) : Option (Array Nat × Array I64) :=
  match h.get? n, h.get? (n + 1) with
  | some (.iarr .byte d), some (.larr false c) => bif decide (c.size = 8) then some (bytesOfArr d, c) else none
  | _, _ => none

def Heap.zbytes? (h : Heap) (a : Nat) : Option (Array Nat) :=
  match h.get? a with
  | some (.iarr .byte d) => some (bytesOfArr d)
  | _ => none

/-- A new stream; a deflater has its output array right behind. -/
def Heap.zinit (h : Heap) (kind nowrap level strategy : Nat) : Nat × Heap :=
  let h1 := h.alloc (.iarr .byte #[])
  let h2 := h1.alloc (.larr false #[BitVec.ofNat 64 kind, BitVec.ofNat 64 nowrap, 0, 0, BitVec.ofNat 64 level,
                                      BitVec.ofNat 64 strategy, BitVec.ofNat 64 (h.size + 2), 0])
  (h.size, bif kind == 2 then h2.alloc (.iarr .byte #[]) else h2)

/-- The preset dictionary of a stream. -/
def Heap.zdict (h : Heap) (c : Array I64) : Option (Array Nat) :=
  bif (c.getD 3 0) == 0 then none else h.zbytes? ((c.getD 3 0).toNat - 1)

/-- The bytes a native of `java.util.zip` is given: a range of a `byte[]`, or memory at an address. -/
def zinput (h : Heap) (src : Ref ⊕ Nat) (off len : Nat) : Option (List Nat) :=
  match src with
  | .inl (.addr a) => h.readBytes a off len
  | .inl .null => none
  | .inr addr => (byteLoc h .null addr).bind fun l => h.readBytes l.1 l.2 len

/-- ... and where it puts its output. -/
def zoutput (h : Heap) (dst : Ref ⊕ Nat) (off : Nat) (bytes : List Nat) : Option Heap :=
  match dst with
  | .inl (.addr a) => h.writeBytes a off bytes
  | .inl .null => none
  | .inr addr => (byteLoc h .null addr).bind fun l => h.writeBytes l.1 l.2 bytes

/-- The `long` an inflate or deflate native returns: bytes read, bytes written, two flags. -/
def zresult (read written : Nat) (f62 f63 : Bool) : Value :=
  .long (BitVec.ofNat 64 (read + written * 2 ^ 31 + (bif f62 then 2 ^ 62 else 0) + (bif f63 then 2 ^ 63 else 0)))

/-- `Inflater.inflate*` (the JDK's `Inflater.c`, zlib's `inflate`): as much output as the input
    at hand gives and the output buffer takes.  If the buffer is not filled, zlib has taken all
    the input (up to the end of the stream, if that is reached).  If it is filled, how much of
    the input zlib has taken beyond what the output needed is the environment's.  Invalid data:
    the fields `inputConsumed` and `outputConsumed` say how far zlib got, and a
    `DataFormatException` carries zlib's message. -/
def inflateCall (env : Env) (refl : Meta) (P : ClassTable) (h : Heap) (this : Ref) (n : Nat)
    (src : Ref ⊕ Nat) (off len : Nat) (dst : Ref ⊕ Nat) (doff m : Nat) : NativeResult :=
  match h.zstream? n, zinput h src off len with
  | some (taken, c), some inp =>
    let nowrap := (c.getD 1 0) != 0
    let d := (c.getD 2 0).toNat
    let dict := h.zdict c
    let all := taken ++ inp.toArray
    let r := Zip.inflate nowrap dict (2 ^ 62) all
    let w := min m (r.out.size - d)
    let finish := fun (k : Nat) (fin nd : Bool) (h0 : Heap) =>
      match zoutput h0 dst doff (r.out.extract d (d + w)).toList with
      | some h1 =>
        .ret (some (zresult k w fin nd))
          ((h1.put n (.iarr .byte (arrOfBytes (all.extract 0 (taken.size + k))))).put (n + 1) (.larr false (c.setIfInBounds 2 (BitVec.ofNat 64 (d + w)))))
      | none => .fail .stuck
    bif decide (w < m) then
      (match r.status with
       | .more => finish inp.length false false h
       | .full => finish inp.length false false h
       | .done => finish (r.used - taken.size) true false h
       | .needDict _ => finish (r.used - taken.size) false true h
       | .bad msg =>
         let (x, h0) := h.answer env "inflater input taken" [0, BitVec.ofNat 64 inp.length]
         let k := choice (inp.length + 1) x
         (match this, zoutput h0 dst doff (r.out.extract d (d + w)).toList with
          | .addr ta, some h1 =>
            let h2 := (h1.put n (.iarr .byte (arrOfBytes (all.extract 0 (taken.size + k))))).put (n + 1)
                        (.larr false (c.setIfInBounds 2 (BitVec.ofNat 64 (d + w))))
            throwNamed refl "dataFormat" (utf16 msg)
              ((h2.setFieldOf P ta "inputConsumed" (.int (BitVec.ofNat 32 k))).setFieldOf P ta "outputConsumed" (.int (BitVec.ofNat 32 w)))
          | _, _ => .fail .stuck))
    else
      let kmin := (Zip.inflate nowrap dict (d + m) all).used - taken.size
      let kmax := match r.status with
        | .done => r.used - taken.size
        | .needDict _ => r.used - taken.size
        | _ => inp.length
      let (k, h0) := bif decide (kmax ≤ kmin) then (kmax, h)
               else (match h.answer env "inflater input taken" [BitVec.ofNat 64 kmin, BitVec.ofNat 64 kmax] with
                     | (x, h0) => (kmin + choice (kmax - kmin + 1) x, h0))
      finish k (decide (r.status = .done) && decide (k = kmax) && decide (r.out.size = d + m)) false h0
  | _, _ => .fail .stuck

/-- Does a deflater's output end with the mark of a flush (an empty stored block: its last
    four bytes are 0, 0, 255, 255)?  The environment is told when it is asked for more output. -/
def endsWithSync (out : Array Nat) : Bool :=
  decide (4 ≤ out.size) && (out.extract (out.size - 4) out.size == #[0, 0, 255, 255])

/-- `Deflater.deflate*` (the JDK's `Deflater.c`, zlib's `deflate`).  Output still waiting goes
    out first; if it fills the buffer, nothing else happens.  Otherwise the environment says
    how much of the input zlib takes and which bytes it produces for it.  Then, as zlib
    promises: if the buffer is not filled, all the input was taken; and where the stream must
    be whole — at a flush (it ends with an empty stored block), at the end — it decompresses
    to the input taken.  An answer of the environment that is not like that is no answer of
    zlib: the run is unsupported. -/
def deflateCall (env : Env) (h : Heap) (n : Nat) (src : Ref ⊕ Nat) (off len : Nat) (dst : Ref ⊕ Nat) (doff m : Nat)
    (flush params : Nat) : NativeResult :=
  match h.zstream? n, zinput h src off len with
  | some (taken, c0), some inp =>
    -- (new level and strategy, if the call brings them)
    let c := bif params % 2 == 1 then (c0.setIfInBounds 4 (BitVec.ofNat 64 (params / 8))).setIfInBounds 5 (BitVec.ofNat 64 ((params / 2) % 4)) else c0
    (match h.zbytes? (c.getD 6 0).toNat with
     | some out =>
       let nowrap := (c.getD 1 0) != 0
       let d := (c.getD 2 0).toNat
       let dict := h.zdict c
       let ended := (c.getD 7 0) != 0
       let w0 := min m (out.size - d)
       bif decide (w0 < out.size - d) || (decide (w0 = m) && decide (0 < w0)) || ended then
         -- only output that was waiting
         (match zoutput h dst doff (out.extract d (d + w0)).toList with
          | some h1 =>
            .ret (some (zresult 0 w0 (ended && decide (d + w0 = out.size)) false))
              (h1.put (n + 1) (.larr false (c.setIfInBounds 2 (BitVec.ofNat 64 (d + w0)))))
          | none => .fail .stuck)
       else
         let (x, h0) := h.answerAt env h.asked "deflater input taken" [BitVec.ofNat 64 inp.length, BitVec.ofNat 64 (m - w0)]
         let r := choice (inp.length + 1) x
         let f := bif decide (r = inp.length) then flush else 0
         let taken' := taken ++ (inp.take r).toArray
         let covered := (Zip.inflate nowrap dict (2 ^ 62) out).out.size
         let synced := endsWithSync out
         let (e, h0) := match h0.answerTextAt env h.asked "deflate"
                     ([bif nowrap then 1 else 0, (c.getD 4 0).toNat, (c.getD 5 0).toNat, f, out.size, bif synced then 1 else 0,
                       Zip.adler32 1 taken', bif dict.isSome then 1 else 0, Zip.adler32 1 (dict.getD #[])]
                      ++ (taken'.extract covered taken'.size).toList) with
           | (.ok bs, h0) => (bs.map (· % 256), h0)
           | (.error _, h0) => ([], h0)
         let out' := out ++ e.toArray
         let whole := Zip.inflate nowrap dict (2 ^ 62) out'
         let valid :=
           bif f == 4 then decide (whole.status = .done) && decide (whole.used = out'.size) && whole.out == taken'
           else bif f == 2 || f == 3 then
             decide (whole.status = .more) && whole.out == taken' && decide (4 ≤ out'.size) &&
               (out'.extract (out'.size - 4) out'.size == #[0, 0, 255, 255])
           else true
         let w1 := min (m - w0) (out'.size - (d + w0))
         bif !valid then .fail (.unsupported "what the environment gives as compressed data is not a compression of the input")
         else bif decide (w0 + w1 < m) && decide (r < inp.length) then
           .fail (.unsupported "the environment has the deflater stop taking input while its output buffer has room")
         else
           (match zoutput h0.ask dst doff (out'.extract d (d + w0 + w1)).toList with
            | some h1 =>
              let fin := f == 4 && decide (d + w0 + w1 = out'.size)
              let c' := (c.setIfInBounds 2 (BitVec.ofNat 64 (d + w0 + w1))).setIfInBounds 7 (bif f == 4 then 1 else 0)
              .ret (some (zresult r (w0 + w1) fin false))
                (((h1.put n (.iarr .byte (arrOfBytes taken'))).put (c.getD 6 0).toNat (.iarr .byte (arrOfBytes out'))).put (n + 1) (.larr false c'))
            | none => .fail .stuck)
     | none => .fail .stuck)
  | _, _ => .fail .stuck

/-- `Inflater.setDictionary` / `Deflater.setDictionary` (zlib's `inflateSetDictionary`,
    `deflateSetDictionary`). -/
def zsetDictionary (refl : Meta) (h : Heap) (n : Nat) (src : Ref ⊕ Nat) (off len : Nat) : NativeResult :=
  match h.zstream? n, zinput h src off len with
  | some (taken, c), some bs =>
    let store := fun (h0 : Heap) =>
      .ret none ((h0.alloc (.iarr .byte (arrOfBytes bs.toArray))).put (n + 1) (.larr false (c.setIfInBounds 3 (BitVec.ofNat 64 (h0.size + 1)))))
    bif (c.getD 0 0) == 1 then
      bif (c.getD 1 0) != 0 then
        -- a bare deflate stream: the dictionary is its history from the start
        bif taken.isEmpty then store h else .fail (.unsupported "Inflater.setDictionary of a bare deflate stream after data")
      else
        -- a zlib stream takes the dictionary when it has asked for it, and only the one it asked for
        (match (Zip.inflate false none (2 ^ 62) taken).status with
         | .needDict id => bif decide (Zip.adler32 1 bs.toArray = id) then store h else throwNamed refl "illegalArgumentBare" [] h
         | _ => throwNamed refl "illegalArgumentBare" [] h)
    else
      bif taken.isEmpty && (h.zbytes? (c.getD 6 0).toNat == some #[]) then store h
      else .fail (.unsupported "Deflater.setDictionary after input")
  | _, _ => .fail .stuck

/-- `getAdler` (zlib's `strm->adler`): for an inflater the checksum of the output so far (the
    one that names the dictionary, while the stream waits for it; 0 for a bare deflate
    stream); for a deflater that of the input taken (1 for a bare deflate stream). -/
def zadler (h : Heap) (n : Nat) : Option Nat :=
  (h.zstream? n).map fun p =>
    let nowrap := (p.2.getD 1 0) != 0#64
    bif (p.2.getD 0 0) == 1#64 then
      bif nowrap then 0
      else
        let r := Zip.inflate false (h.zdict p.2) (2 ^ 62) p.1
        (match r.status with
         | .needDict id => id
         | _ => Zip.adler32 1 (r.out.extract 0 (p.2.getD 2 0).toNat))
    else bif nowrap then 1
    else bif p.1.isEmpty && (h.zdict p.2).isSome then Zip.adler32 1 ((h.zdict p.2).getD #[])
    else Zip.adler32 1 p.1

/-- `reset`: the stream as new, with its settings. -/
def zreset (h : Heap) (n : Nat) : Option Heap :=
  (h.zstream? n).map fun p =>
    let c := (((p.2.setIfInBounds 2 0).setIfInBounds 3 0).setIfInBounds 7 0)
    let h1 := (h.put n (.iarr .byte #[])).put (n + 1) (.larr false c)
    bif (p.2.getD 0 0) == 2 then h1.put (p.2.getD 6 0).toNat (.iarr .byte #[]) else h1

/-- The natives of `java.util.zip.Inflater` and `Deflater`. -/
def zipCall (env : Env) (refl : Meta) (P : ClassTable) (key : String) (args : List Value) (h : Heap) : Option NativeResult :=
  match key, args with
  | "java/util/zip/Inflater.init:(Z)J", [.int nowrap] =>
    some (.ret (some (.long (BitVec.ofNat 64 h.size))) (h.zinit 1 nowrap.toNat 0 0).2)
  | "java/util/zip/Deflater.init:(IIZ)J", [.int level, .int strategy, .int nowrap] =>
    some (.ret (some (.long (BitVec.ofNat 64 h.size))) (h.zinit 2 nowrap.toNat level.toNat strategy.toNat).2)
  | "java/util/zip/Inflater.inflateBytesBytes:(J[BII[BII)J", [.ref this, .long a, .ref i, .int io, .int il, .ref o, .int oo, .int ol] =>
    some (inflateCall env refl P h this a.toNat (.inl i) io.toNat il.toNat (.inl o) oo.toNat ol.toNat)
  | "java/util/zip/Inflater.inflateBytesBuffer:(J[BIIJI)J", [.ref this, .long a, .ref i, .int io, .int il, .long o, .int ol] =>
    some (inflateCall env refl P h this a.toNat (.inl i) io.toNat il.toNat (.inr o.toNat) 0 ol.toNat)
  | "java/util/zip/Inflater.inflateBufferBytes:(JJI[BII)J", [.ref this, .long a, .long i, .int il, .ref o, .int oo, .int ol] =>
    some (inflateCall env refl P h this a.toNat (.inr i.toNat) 0 il.toNat (.inl o) oo.toNat ol.toNat)
  | "java/util/zip/Inflater.inflateBufferBuffer:(JJIJI)J", [.ref this, .long a, .long i, .int il, .long o, .int ol] =>
    some (inflateCall env refl P h this a.toNat (.inr i.toNat) 0 il.toNat (.inr o.toNat) 0 ol.toNat)
  | "java/util/zip/Deflater.deflateBytesBytes:(J[BII[BIIII)J",
      [.ref _, .long a, .ref i, .int io, .int il, .ref o, .int oo, .int ol, .int flush, .int params] =>
    some (deflateCall env h a.toNat (.inl i) io.toNat il.toNat (.inl o) oo.toNat ol.toNat flush.toNat params.toNat)
  | "java/util/zip/Deflater.deflateBytesBuffer:(J[BIIJIII)J",
      [.ref _, .long a, .ref i, .int io, .int il, .long o, .int ol, .int flush, .int params] =>
    some (deflateCall env h a.toNat (.inl i) io.toNat il.toNat (.inr o.toNat) 0 ol.toNat flush.toNat params.toNat)
  | "java/util/zip/Deflater.deflateBufferBytes:(JJI[BIIII)J",
      [.ref _, .long a, .long i, .int il, .ref o, .int oo, .int ol, .int flush, .int params] =>
    some (deflateCall env h a.toNat (.inr i.toNat) 0 il.toNat (.inl o) oo.toNat ol.toNat flush.toNat params.toNat)
  | "java/util/zip/Deflater.deflateBufferBuffer:(JJIJIII)J",
      [.ref _, .long a, .long i, .int il, .long o, .int ol, .int flush, .int params] =>
    some (deflateCall env h a.toNat (.inr i.toNat) 0 il.toNat (.inr o.toNat) 0 ol.toNat flush.toNat params.toNat)
  | "java/util/zip/Inflater.setDictionary:(J[BII)V", [.long a, .ref b, .int off, .int len] =>
    some (zsetDictionary refl h a.toNat (.inl b) off.toNat len.toNat)
  | "java/util/zip/Deflater.setDictionary:(J[BII)V", [.long a, .ref b, .int off, .int len] =>
    some (zsetDictionary refl h a.toNat (.inl b) off.toNat len.toNat)
  | "java/util/zip/Inflater.setDictionaryBuffer:(JJI)V", [.long a, .long b, .int len] =>
    some (zsetDictionary refl h a.toNat (.inr b.toNat) 0 len.toNat)
  | "java/util/zip/Deflater.setDictionaryBuffer:(JJI)V", [.long a, .long b, .int len] =>
    some (zsetDictionary refl h a.toNat (.inr b.toNat) 0 len.toNat)
  | "java/util/zip/Inflater.getAdler:(J)I", [.long a] =>
    some (match zadler h a.toNat with | some v => .ret (some (.int (BitVec.ofNat 32 v))) h | none => .fail .stuck)
  | "java/util/zip/Deflater.getAdler:(J)I", [.long a] =>
    some (match zadler h a.toNat with | some v => .ret (some (.int (BitVec.ofNat 32 v))) h | none => .fail .stuck)
  | "java/util/zip/Inflater.reset:(J)V", [.long a] =>
    some (match zreset h a.toNat with | some h1 => .ret none h1 | none => .fail .stuck)
  | "java/util/zip/Deflater.reset:(J)V", [.long a] =>
    some (match zreset h a.toNat with | some h1 => .ret none h1 | none => .fail .stuck)
  | "java/util/zip/Inflater.end:(J)V", [.long _] => some (.ret none h)
  | "java/util/zip/Deflater.end:(J)V", [.long _] => some (.ret none h)
  | _, _ => none

/-! ### Sockets

A stream socket is a descriptor with a record in the heap (`Heap.socks`):
its state, the addresses and ports of its two ends, and — as for an open file — the bytes that
have arrived and how far they have been read.

A connection to the loopback address on which a socket of the program listens is made inside
the model: what one end writes is what the other reads, in order (how many bytes one `read`
delivers is the environment's choice, as on a pipe).  Any other connection goes to the
environment: whether it is made, and what comes back through it, are `Env`'s answers.

What is sent takes time to arrive, and how long is the environment's (`Heap.sockArrive`): a
reader that does not wait — a read or an accept on a socket that does not block, a poll with
a time-out, `available` — finds of it what the environment says has arrived by then, which
may be nothing; a reader that waits finds something.

An end that is closed while the other still writes, or with data it has not read, makes the
system reset the connection at a moment the program cannot know: whether a later read or write
at the other end fails is the environment's choice.

A datagram socket has, in place of the bytes, the datagrams that wait for it: each with its
sender's address and port.  A datagram for the loopback address goes to the socket of the
program that is bound to its port, if there is one — unless the environment loses it, or
puts it before others that wait (datagrams come with no promise but that none comes twice);
any other datagram goes to the environment and is not heard of again.

Whether a port can be bound that another socket of the program has depends on the options
of the two sockets and on the system; the model answers where the systems the JDK runs on
agree, and says `unsupported` where they do not.

The buffers between the two ends of a connection have an end (`Heap.sockSpace`): how many
bytes they hold is the environment's word when the connection is made.  On a socket that
does not block a write takes as many bytes as there is room for, or fewer (the environment's
choice), and none if there is no room; on one that blocks it takes them all, waiting until
the other end has read.

A datagram to a group (multicast) comes back to the sockets of the program that are members
of the group on the interface it leaves by (`dgramSend`); what the rest of the network does
with it is not the program's to see.

What is not here says so: failures other than "address in use" and "connection refused" are
`unsupported`. -/

/-- What is noted of socket `n` (`Heap.socks`). -/
def Heap.srec (h : Heap) (n : Nat) : List (String × Nat) := (h.socks.lookup n).getD []

def Heap.sget (h : Heap) (n : Nat) (what : String) : Option Nat := (h.srec n).lookup what

def Heap.sset (h : Heap) (n : Nat) (what : String) (v : Nat) : Heap :=
  { h with socks := (n, (what, v) :: (h.srec n).filter fun e => !(e.1 == what)) :: h.socks.filter fun e => !decide (e.1 = n) }

def Heap.sdel (h : Heap) (n : Nat) (what : String) : Heap :=
  bif (h.sget n what).isSome then
    { h with socks := (n, (h.srec n).filter fun e => !(e.1 == what)) :: h.socks.filter fun e => !decide (e.1 = n) }
  else h

/-- Is socket `n` a datagram socket? -/
def Heap.isDgram (h : Heap) (n : Nat) : Bool := h.sget n "dgram" == some 1

/-- The state of socket `n`: 1 new (a datagram socket stays so), 2 listening, 3 connected to
    a socket of the program, 4 connected to the environment, 5 closed, 6 a descriptor whose
    socket went to another descriptor (`dup0`); none if `n` is no socket. -/
def Heap.sstate (h : Heap) (n : Nat) : Option Nat := h.sget n "state"

/-- The sockets there are (also the closed ones). -/
def Heap.sockets (h : Heap) : List Nat :=
  h.socks.filterMap fun e => bif (e.2.lookup "state").isSome then some e.1 else none

/-- A new socket: its descriptor. -/
def Heap.sockNew (h : Heap) (ipv6 : Bool) : Nat × Heap :=
  let o := (h.alloc (.iarr .byte #[])).fdOpen h.size false false
  (o.1, (o.2.sset o.1 "state" 1).sset o.1 "ipv6" (bif ipv6 then 1 else 0))

/-- The bytes of the `java.net.InetAddress` at `r`: 4 (`Inet4Address`) or 16 (`Inet6Address`). -/
def inetBytes (P : ClassTable) (h : Heap) (r : Ref) : Option (List Nat) :=
  match r with
  | .addr a =>
    (match h.field? P a "holder6" with
     | some (.ref (.addr h6)) =>
       (match h.field? P h6 "ipaddress" with
        | some (.ref (.addr b)) =>
          (match h.get? b with
           | some (.iarr .byte d) => some (d.toList.map fun x => x.toNat % 256)
           | _ => none)
        | _ => none)
     | _ =>
       (match h.field? P a "holder" with
        | some (.ref (.addr ho)) =>
          (match h.field? P ho "address" with
           | some (.int v) => some [v.toNat / 16777216 % 256, v.toNat / 65536 % 256, v.toNat / 256 % 256, v.toNat % 256]
           | _ => none)
        | _ => none))
  | .null => none

/-- An IPv4-mapped IPv6 address as the IPv4 address it stands for. -/
def canonAddr (b : List Nat) : List Nat :=
  bif b.length == 16 && b.take 12 == List.replicate 10 0 ++ [255, 255] then b.drop 12 else b

def isAnyAddr (b : List Nat) : Bool := b.all fun x => x == 0

def isLoopbackAddr (b : List Nat) : Bool := b == [127, 0, 0, 1] || b == List.replicate 15 0 ++ [1]

/-- The bytes of the address recorded for socket `n` under `what` (`addr`, `raddr`). -/
def Heap.saddr (h : Heap) (n : Nat) (what : String) : Option (List Nat) :=
  (h.sget n what).bind fun a =>
    match h.get? a with
    | some (.iarr .byte d) => some (d.toList.map fun x => x.toNat % 256)
    | _ => none

def Heap.ssetAddr (h : Heap) (n : Nat) (what : String) (b : List Nat) : Heap :=
  (h.newBytes b).2.sset n what (h.newBytes b).1

/-- The descriptors waiting to be accepted on the listening socket `n`. -/
def Heap.squeue (h : Heap) (n : Nat) : List Nat :=
  match (h.sget n "queue").bind h.get? with
  | some (.iarr .int d) => d.toList.map (·.toNat)
  | _ => []

def Heap.ssetQueue (h : Heap) (n : Nat) (q : List Nat) : Heap :=
  (h.alloc (.iarr .int (q.map fun m => BitVec.ofNat 32 m).toArray)).sset n "queue" h.size

/-- Is a port taken by another open socket of the program, of the same kind (stream sockets
    and datagram sockets have their ports apart)? -/
def Heap.portTaken (h : Heap) (n port : Nat) : Bool :=
  h.sockets.any fun m =>
    m != n && h.sstate m != some 5 && h.sstate m != some 6 && h.isDgram m == h.isDgram n && h.sget m "port" == some port

/-- The options the program has set on socket `n` to something other than 0: level and
    option, in the system's numbering (`Net.setIntOption0`). -/
def Heap.soptions (h : Heap) (n : Nat) : List (Nat × Nat) :=
  (h.srec n).filterMap fun e =>
    bif e.1.startsWith "option " && e.2 != 0 then
      (match ((String.ofList (e.1.toList.drop 7)).splitOn " ").map String.toNat? with
       | [some l, some o] => some (l, o)
       | _ => none)
    else none

/-- The options the program has set on socket `n`, with their values: level, option (the
    system's numbering) and value. -/
def Heap.soptionValues (h : Heap) (n : Nat) : List (Nat × Nat × Nat) :=
  (h.srec n).filterMap fun e =>
    bif e.1.startsWith "option " then
      (match ((String.ofList (e.1.toList.drop 7)).splitOn " ").map String.toNat? with
       | [some l, some o] => some (l, o, e.2)
       | _ => none)
    else none

/-- Does socket `n` allow the reuse of local addresses (`SO_REUSEADDR`)?  It was made so, or
    the program has set an option that means it: which one that is, in the system's
    numbering, is the environment's to say.  (The questions asked, as `||` and `any` ask them,
    go into the log of `acc`.) -/
def Heap.reusesAddr (env : Env) (h : Heap) (n : Nat) (acc : Heap) : Bool × Heap :=
  bif h.sget n "reuse" == some 1 then (true, acc)
  else acc.anyAt env h.asked "option allows reuse of addresses"
    ((h.soptions n).map fun o => [BitVec.ofNat 64 o.1, BitVec.ofNat 64 o.2]) fun x => !agrees x

/-- Has the program set on socket `n` the option that lets sockets share an address and a
    port (`SO_REUSEPORT`)?  As above. -/
def Heap.sharesPort (env : Env) (h : Heap) (n : Nat) (acc : Heap) : Bool × Heap :=
  acc.anyAt env h.asked "option lets sockets share a port"
    ((h.soptions n).map fun o => [BitVec.ofNat 64 o.1, BitVec.ofNat 64 o.2]) fun x => !agrees x

/-- Have two local addresses an address in common?  (`a6`, `b6`: of a socket for IPv6, whose
    wildcard address stands for the addresses of both protocols.) -/
def addrOverlap (a : List Nat) (a6 : Bool) (b : List Nat) (b6 : Bool) : Bool :=
  canonAddr a == canonAddr b || (isAnyAddr a && isAnyAddr b) ||
    (isAnyAddr a && (a6 || decide ((canonAddr b).length = 4))) ||
    (isAnyAddr b && (b6 || decide ((canonAddr a).length = 4)))

/-- How much has been sent to socket `n`: for a connection, the bytes from its beginning, and
    one more when the other end has ended it; for a listening socket and for a datagram
    socket, the connections or datagrams that wait. -/
def Heap.sockSent (h : Heap) (n : Nat) : Nat :=
  match h.sstate n with
  | some 3 | some 4 =>
    (match h.fdState n with | some (_, _, _, d) => d.size | none => 0) + (bif (h.sget n "eof").isSome then 1 else 0)
  | some 2 => (h.squeue n).length
  | some 1 => bif h.isDgram n then (h.squeue n).length else 0
  | _ => 0

/-- How much of that has arrived (what a reader took had arrived).  The two ends of a pipe
    are one object of the system: what is written is there. -/
def Heap.arrived (h : Heap) (n : Nat) : Nat :=
  bif (h.sget n "immediate").isSome then h.sockSent n
  else
    let a := (h.sget n "arrived").getD 0
    match h.sstate n with
    | some 3 | some 4 => min (max a (match h.fdState n with | some (_, _, pos, _) => pos | none => 0)) (h.sockSent n)
    | _ => min a (h.sockSent n)

/-- What is on its way to socket `n`. -/
def Heap.inFlight (h : Heap) (n : Nat) : Nat := h.sockSent n - h.arrived n

/-- Time passes for what is on its way to socket `n`: how much of it has arrived now is the
    environment's choice — anything from nothing to all of it; for a reader that has waited
    for it (`waited`), not nothing. -/
def Heap.sockArrive (env : Env) (h : Heap) (n : Nat) (waited : Bool) : Heap :=
  let f := h.inFlight n
  bif decide (f = 0) then h
  else
    let (x, h1) := h.answer env "arrived" [BitVec.ofNat 64 f, bif waited then 1#64 else 0#64]
    let x := x.toNat
    h1.sset n "arrived" (h.arrived n + (bif waited then 1 + x % f else x % (f + 1)))

/-- Has something arrived at socket `n` for a reader: bytes or the end of the stream, a
    connection to accept, a datagram — or has the socket been closed under the reader? -/
def Heap.sockHas (h : Heap) (n : Nat) : Bool :=
  (h.sget n "preclosed").isSome ||
    (match h.sstate n with
     | some 3 | some 4 => (match h.fdState n with | some (_, _, pos, _) => decide (pos < h.arrived n) | none => true)
     | some 2 => decide (0 < h.arrived n)
     | some 1 => bif h.isDgram n then decide (0 < h.arrived n) else true
     | _ => true)

/-- A reader that waits on socket `n` (to which something is on its way, or at which
    something is) goes on: with what has arrived by now, or — nothing had — with what arrives. -/
def Heap.sockAwait (env : Env) (h : Heap) (n : Nat) : Heap := h.sockArrive env n (!h.sockHas n)

/-- An exception of the networking code (`java.net.ModelNet`, tools/rt), with this message. -/
def throwNet (refl : Meta) (helper : String) (msg : List Nat) (h : Heap) : NativeResult :=
  match refl.classNamed "java/net/ModelNet" with
  | some b =>
    (match refl.declared b (helper ++ ":(Ljava/lang/String;)V") with
     | some g => .call (.static b g) [.ref (.addr (h.newStringUnits msg).1)] (h.newStringUnits msg).2
     | none => .fail (.unsupported ("an exception the model cannot throw (" ++ helper ++ ")")))
  | none => .fail (.unsupported ("an exception the model cannot throw (" ++ helper ++ ")"))

/-- The first port from `49152 + first` on, round the `count` ephemeral ports from 49152, that
    is not `taken`; if all are, `49152 + first`. -/
def freePort (taken : Nat → Bool) (count first : Nat) : Nat :=
  (((List.range count).map fun k => 49152 + (first + k) % count).find? fun p => !taken p).getD (49152 + first)

/-- Give socket `n` a local port (the system's choice among the free ones) and address, if it
    has none. -/
def Heap.sockBound (env : Env) (h : Heap) (n : Nat) (addr : List Nat) : Heap :=
  bif (h.sget n "port").isSome then h
  else
    let (x, h1) := h.answer env "ephemeral port" []
    let first := choice 16384 x
    let port := freePort (h.portTaken n) 16384 first
    (h1.ssetAddr n "addr" addr).sset n "port" port

/-- `Net.bind0`: the address must be the wildcard or the loopback address; port 0 asks for a
    free port.  A port no socket of the program has is free, in use (BindException, with the
    system's text for EADDRINUSE) or refused for another reason (`unsupported`), as the
    environment says.  A port that sockets of the program
    have, at an address in common:
    - a socket with neither `SO_REUSEADDR` nor `SO_REUSEPORT` cannot bind it;
    - if only connections have it (their listener is closed), another socket may, where the
      system lets it: the environment's word;
    - against a socket that is bound to it: at the same address the binding fails unless both
      sockets have `SO_REUSEPORT` — or, the other not listening, both have `SO_REUSEADDR`;
      at another address (one of them the wildcard) it fails if the new socket has not
      `SO_REUSEADDR`, unless both have `SO_REUSEPORT`.  In the cases excepted the systems the
      JDK runs on differ, or sockets would share the port: `unsupported`. -/
def sockBind (env : Env) (refl : Meta) (h : Heap) (n : Nat) (addr : List Nat) (port : Nat) : NativeResult :=
  bif !(isAnyAddr addr || isLoopbackAddr (canonAddr addr)) then
    .fail (.unsupported "binding a socket to an address other than the wildcard and the loopback address")
  else bif (h.sget n "port").isSome then .fail (.unsupported "binding a socket that is bound")
  else bif decide (port = 0) then .ret none (h.sockBound env n addr)
  else
    let inUse := fun (h' : Heap) => throwNet refl "bindException" (utf16 "Address already in use") h'
    -- (free; in use; or refused in a way of the system's own — a port only the administrator
    -- may bind, for one)
    let asks := fun (h' : Heap) =>
      let (x, h') := h'.answer env "port in use" [BitVec.ofNat 64 port]
      let x := choice 3 x
      bif decide (x = 0) then NativeResult.ret none ((h'.ssetAddr n "addr" addr).sset n "port" port)
      else bif decide (x = 1) then inUse h'
      else .fail (.unsupported "a port the system refuses for another reason than its being in use")
    let v6 := fun (m : Nat) => h.sget m "ipv6" == some 1
    let addrOf := fun (m : Nat) => (h.saddr m "addr").getD []
    let holders := h.sockets.filter fun m =>
      m != n && h.sstate m != some 5 && h.sstate m != some 6 && h.isDgram m == h.isDgram n &&
        h.sget m "port" == some port && addrOverlap addr (v6 n) (addrOf m) (v6 m)
    bif holders.isEmpty then asks h
    else
      -- (`r m`, `s m` asked as `&&` and `any` ask them, the questions into the log of the
      -- heap at hand; `both f m`: `f n && f m`)
      let r := h.reusesAddr env
      let s := h.sharesPort env
      let both := fun (f : Nat → Heap → Bool × Heap) (m : Nat) (acc : Heap) =>
        match f n acc with | (true, acc) => f m acc | (false, acc) => (false, acc)
      let h1 := h.ask
      -- (`!r n && !s n`)
      let neither := match r n h1 with | (true, acc) => (false, acc) | (false, acc) => (match s n acc with | (b, acc) => (!b, acc))
      bif neither.1 then inUse neither.2
      else
        let bound := holders.filter fun m => h.isDgram m || h.sstate m == some 1 || h.sstate m == some 2
        bif bound.isEmpty then asks neither.2
        else
          -- (`bound.any`: at the same address `!(s n && s m)`, or for one not listening
          -- `!(s n && s m) && !(r n && r m)`; at another `!r n && !(s n && s m)`)
          let clash := bound.foldl (fun (q : Bool × Heap) m =>
            bif q.1 then q
            else bif canonAddr (addrOf m) == canonAddr addr || (isAnyAddr addr && isAnyAddr (addrOf m)) then
              (bif !h.isDgram m && h.sstate m == some 2 then (match both s m q.2 with | (b, acc) => (!b, acc))
               else (match both s m q.2 with
                     | (true, acc) => (false, acc)
                     | (false, acc) => (match both r m acc with | (b, acc) => (!b, acc))))
            else (match r n q.2 with
                  | (true, acc) => (false, acc)
                  | (false, acc) => (match both s m acc with | (b, acc) => (!b, acc)))) (false, neither.2)
          bif clash.1 then inUse clash.2
          else .fail (.unsupported "binding a port that another socket of the program has, with options that leave it to the system")

/-- `connect` of a datagram socket: nothing is sent; from now on the socket sends to that
    address and takes datagrams from there only.  Its local address becomes the one from
    which the system reaches the remote one: the loopback address for the loopback address;
    for any other, what the environment says. -/
def dgramConnect (env : Env) (h : Heap) (n : Nat) (dst : List Nat) (port : Nat) : NativeResult :=
  let any := bif h.sget n "ipv6" == some 1 then List.replicate 16 0 else [0, 0, 0, 0]
  let h1 := h.sockBound env n any
  let cur := (h1.saddr n "addr").getD any
  -- (the address before, for `disconnect0`)
  let h2 := match h1.sget n "addr" with | some a => h1.sset n "addr before" a | none => h1
  -- (datagrams of others that are still on their way will not be taken; those that have
  -- arrived stay)
  let fromPeer := fun (d : Nat) =>
    match h2.get? d with
    | some (.iarr .byte bs) =>
      let b := bs.toList.map fun x => x.toNat % 256
      canonAddr ((b.drop 1).take (b.headD 0)) == dst &&
        decide ((b.drop (1 + b.headD 0)).headD 0 * 256 + (b.drop (2 + b.headD 0)).headD 0 = port)
    | _ => false
  let q := h2.squeue n
  let h2 := bif decide (h2.inFlight n = 0) then h2
            else (h2.ssetQueue n (q.take (h2.arrived n) ++ (q.drop (h2.arrived n)).filter fromPeer)).sset n "arrived" (h2.arrived n)
  let connected := fun (h' : Heap) (own : List Nat) =>
    NativeResult.ret (some (.int 1#32))
      (((bif isAnyAddr cur then h'.ssetAddr n "addr" own else h').ssetAddr n "raddr" dst).sset n "rport" port)
  bif isLoopbackAddr dst then
    bif isAnyAddr cur || canonAddr cur == dst then connected h2 dst
    else .fail (.unsupported "connecting a datagram socket to the loopback address of another protocol than its own")
  else bif isAnyAddr dst then .fail (.unsupported "connecting a datagram socket to the wildcard address")
  else bif !isAnyAddr cur then
    .fail (.unsupported "connecting a datagram socket that is bound to the loopback address to another machine")
  else
    match h2.answerText env "local address towards" dst with
    | (.ok bs, h3) =>
      bif decide (bs.length = dst.length) && bs.all (fun b => decide (b < 256)) && !isAnyAddr bs then connected h3 bs
      else .fail (.unsupported "connecting a datagram socket to an address the environment knows no way to")
    | (.error _, _) => .fail (.unsupported "connecting a datagram socket to an address the environment knows no way to")

/-- The capacity of a connection's buffers in one direction: the environment's word (and the
    heap that asked for it). -/
def bufferCapacity (env : Env) (h : Heap) : Nat × Heap :=
  let (x, h) := h.answer env "buffer capacity" []
  (1 + choice 2147483647 x, h)

/-- A connection of socket `n` to the environment: what comes back through it is the
    environment's, known as a whole when the connection is made (like the output of a
    process); what is written to it goes nowhere the program can see, and the other end
    takes of it as much as the environment says. -/
def Heap.sockToEnv (env : Env) (h : Heap) (n : Nat) (remote : List Nat) (port : Nat) : Heap :=
  let (bytes, h1) := match h.answerText env "peer bytes" (remote ++ [port]) with
    | (.ok bs, h1) => (bs.map (· % 256), h1) | (.error _, h1) => ([], h1)
  match h1.fdState n with
  | some (_, dc, _, _) =>
    let h2 := h1.put dc (.iarr .byte (bytes.map byteOf).toArray)
    let h3 := { h2 with named := ("descriptor " ++ toString n ++ " pipe", 0) :: h2.named }
    -- (how many bytes the other end will take of what the program writes)
    let (x, h4) := h3.answer env "peer takes" []
    let h4 := h4.sset n "takes" x.toNat
    ((((h4.sset n "state" 4).sset n "eof" 1).ssetAddr n "raddr" remote).sset n "rport" port)
  | none => h1

/-- How an attempt to connect ends: the connection is made, it is refused, or something
    else (`unsupported`; the result for a datagram socket). -/
inductive Connecting where
  | made (h : Heap)
  | refused (h : Heap)
  /-- The system has no address for the attempt (EADDRNOTAVAIL). -/
  | unassignable (h : Heap)
  | other (r : NativeResult)

/-- The end of the attempt of socket `n` to connect to an address and port. -/
def sockConnecting (env : Env) (h : Heap) (n : Nat) (remote : List Nat) (port : Nat) : Connecting :=
  let dst := canonAddr remote
  match h.sstate n with
  | some 1 =>
    bif h.isDgram n then .other (dgramConnect env h n dst port)
    -- (no socket has port 0: how the attempt fails is the system's — "can't assign requested
    -- address" on one, as on macOS, refused on another)
    else bif decide (port = 0) then
      (match h.answer env "connection to port 0 has no address" [] with
       | (x, h1) => bif agrees x then .unassignable h1 else .refused h1)
    else bif isLoopbackAddr dst || isAnyAddr dst then
      -- this machine: a socket of the program that listens on the port, at that address or at
      -- the wildcard address
      let target := bif isAnyAddr dst then (bif dst.length == 4 then [127, 0, 0, 1] else List.replicate 15 0 ++ [1]) else dst
      let listener := h.sockets.find? fun m =>
        h.sstate m == some 2 && h.sget m "port" == some port &&
          (match h.saddr m "addr" with
           | some a => isAnyAddr a || canonAddr a == target
           | none => false)
      (match listener with
       | some l =>
         -- as many connections wait to be accepted as the listener asked room for: what the
         -- system does with one more — takes it, refuses it, lets it wait — is its own
         let beyond := decide ((h.sget l "backlog").getD 1 ≤ (h.squeue l).length)
         let (x, h) := bif beyond then (match h.answer env "connection beyond the backlog" [] with | (x, h) => (choice 3 x, h))
                       else (0, h)
         bif decide (x = 1) then .refused h
         else bif decide (x = 2) then .other (.fail (.unsupported "a connection that waits for room in the queue of a listening socket"))
         else
         let h1 := h.sockBound env n target
         let o := h1.sockNew (h1.sget l "ipv6" == some 1)
         let m := o.1
         let h2 := ((((o.2.sset m "state" 3).sset m "peer" n).ssetAddr m "addr" target).sset m "port" port)
         let h3 := (h2.ssetAddr m "raddr" ((h1.saddr n "addr").getD target)).sset m "rport" ((h1.sget n "port").getD 0)
         let h4 := ((((h3.sset n "state" 3).sset n "peer" m).ssetAddr n "raddr" target).sset n "rport" port)
         -- (the buffers of the two directions)
         let c := bufferCapacity env h4
         let h5 := c.2.sset m "capacity" c.1
         let c := bufferCapacity env h5
         let h6 := c.2.sset n "capacity" c.1
         .made (h6.ssetQueue l (h6.squeue l ++ [m]))
       | none =>
         -- nobody in the program listens there: another process may; or the connection is
         -- refused; or it fails in a way of the system's own (port 0, for one)
         let (x, h) := h.answer env "connection" (BitVec.ofNat 64 port :: dst.map (BitVec.ofNat 64))
         let x := choice 3 x
         bif decide (x = 0) then .refused h
         else bif decide (x = 1) then .made ((h.sockBound env n target).sockToEnv env n dst port)
         else .other (.fail (.unsupported "a connection that fails in another way than by being refused")))
    else bif (h.sockets.any fun m => h.sstate m == some 2 && h.sget m "port" == some port) then
      .other (.fail (.unsupported "a connection to another address of a machine on which the program itself listens on that port"))
    else
      let (x, h) := h.answer env "connection" (BitVec.ofNat 64 port :: dst.map (BitVec.ofNat 64))
      let x := choice 3 x
      bif decide (x = 0) then .refused h
      else bif decide (x = 1) then
        .made ((h.sockBound env n (bif dst.length == 4 then [0, 0, 0, 0] else List.replicate 16 0)).sockToEnv env n dst port)
      else .other (.fail (.unsupported "a connection that fails in another way than by being refused"))
  | some _ => .other (.fail (.unsupported "connecting a socket that is not new"))
  | none => .other (.fail (.unsupported "a descriptor that is no socket of the model"))

/-- `Net.connect0`: 1 (connected), or ConnectException "Connection refused".  On a socket
    that does not block the answer may come later (the environment's word): then -2
    (`IOStatus.UNAVAILABLE`), and `Net.pollConnect` or a `poll` for writing finds the answer
    when it has come (`Heap.connectAnswer`). -/
def sockConnect (env : Env) (refl : Meta) (h : Heap) (n : Nat) (remote : List Nat) (port : Nat) : NativeResult :=
  let mayBeLater := (h.sget n "nonblocking").isSome && !h.isDgram n && h.sstate n == some 1
  let (later, h1) := bif mayBeLater then (match h.answer env "connect at once" [] with | (x, h1) => (!agrees x, h1))
                     else (false, h)
  match sockConnecting env h1 n remote port with
  | .made h' => bif later then .ret (some (.int (-2#32))) (h'.sset n "connecting" 1) else .ret (some (.int 1#32)) h'
  | .refused h' =>
    bif later then .ret (some (.int (-2#32))) (h'.sset n "connecting" 2)
    else throwNet refl "connectException" (utf16 "Connection refused") h'
  | .unassignable h' => throwNet refl "bindException" (utf16 "Can't assign requested address") h'
  | .other r => r

/-- The answer to the connection socket `n` is making without blocking (`connecting`: 1 it
    will be made, 2 refused; 3, 4: and the answer has come): it comes for a caller that waits
    for it, and for one that only looks if the environment says it has. -/
def Heap.connectAnswer (env : Env) (h : Heap) (n : Nat) (waited : Bool) : Heap :=
  match h.sget n "connecting" with
  | some k =>
    bif decide (2 < k) then h
    else bif waited then h.sset n "connecting" (k + 2)
    else (match h.answer env "connection answered" [] with
          | (x, h1) => bif agrees x then h1.sset n "connecting" (k + 2) else h1)
  | none => h

/-- Is socket `n` waiting for the answer to a connection it is making? -/
def Heap.connectPending (h : Heap) (n : Nat) : Bool :=
  match h.sget n "connecting" with
  | some k => decide (k ≤ 2)
  | none => false

/-- May something come to socket `n` from outside the program?  It listens; or it is a
    datagram socket with a port and without a peer. -/
def Heap.takesForeign (h : Heap) (n : Nat) : Bool :=
  (h.sget n "port").isSome && !(h.sget n "preclosed").isSome &&
    (h.sstate n == some 2 || (h.isDgram n && h.sstate n == some 1 && !(h.sget n "rport").isSome))

/-- Is this an address of the loopback network (127.0.0.0/8, ::1)? -/
def isLoopbackNet (a : List Nat) : Bool :=
  isLoopbackAddr (canonAddr a) || ((canonAddr a).length == 4 && (canonAddr a).headD 0 == 127)

/-- The world outside the program may connect to a socket of the program that listens, and
    send datagrams to a datagram socket: whether somebody does, now, is the environment's
    word, asked whenever the program looks or waits at such a socket.  The environment names the peer (`foreign peer`: the length of an address, the
    address, a port in two bytes; for a datagram, its bytes after that).  A connection from
    outside is a connection to the environment (`Heap.sockToEnv`) that waits to be accepted;
    a socket bound to the loopback address hears only peers on the loopback network. -/
def Heap.foreignArrival (env : Env) (h : Heap) (n : Nat) : Heap :=
  bif !h.takesForeign n then h
  else
    let port := (h.sget n "port").getD 0
    let (x, h1) := h.answer env "foreign arrival" [BitVec.ofNat 64 port, bif h.isDgram n then 1#64 else 0#64]
    bif agrees x then h1
    else
      let own := (h1.saddr n "addr").getD []
      let v6 := h1.sget n "ipv6" == some 1
      match h1.answerText env "foreign peer" [port] with
      | (.ok d, h2) =>
        let alen := d.headD 0
        let src := canonAddr ((d.drop 1).take alen)
        let sport := (d.drop (1 + alen)).headD 0 * 256 + (d.drop (2 + alen)).headD 0
        let ok := (decide (alen = 4) || (decide (alen = 16) && v6)) && decide (alen + 3 ≤ d.length) && d.all (fun x => decide (x < 256)) &&
          !isAnyAddr src && decide (0 < sport) && (isAnyAddr own || isLoopbackNet src)
        bif !ok then h2
        else bif h2.isDgram n then
          let o := h2.newBytes ([src.length] ++ src ++ [sport / 256, sport % 256] ++ d.drop (3 + alen))
          (o.2.ssetQueue n (h2.squeue n ++ [o.1])).sset n "arrived" (h2.arrived n)
        else
          -- (the address of this end: the socket's own; for the wildcard address, the
          -- loopback address towards a peer on the loopback network, and towards another what
          -- the environment says)
          let here : Option (List Nat) × Heap :=
            bif !isAnyAddr own then (some own, h2)
            else bif isLoopbackNet src then (some (bif decide (src.length = 4) then [127, 0, 0, 1] else List.replicate 15 0 ++ [1]), h2)
            else (match h2.answerTextAt env h2.asked "local address towards" src with
                  | (.ok bs, h2') =>
                    (bif decide (bs.length = src.length) && bs.all (fun b => decide (b < 256)) && !isAnyAddr bs then some bs else none, h2')
                  | (.error _, h2') => (none, h2'))
          (match here with
           | (some a, h2') =>
             let o := h2'.ask.sockNew v6
             let h3 := ((o.2.ssetAddr o.1 "addr" a).sset o.1 "port" port).sockToEnv env o.1 src sport
             (h3.ssetQueue n (h2.squeue n ++ [o.1])).sset n "arrived" (h2.arrived n)
           | (none, h2') => h2'.ask)
      | (.error _, h2) => h2

/-- Has socket `n` something for a reader: bytes, the end of the stream, a connection to
    accept — or has it been closed under the reader? -/
def Heap.sockReady (h : Heap) (n : Nat) : Bool :=
  match h.sstate n with
  | some 2 => !(h.squeue n).isEmpty || (h.sget n "preclosed").isSome
  | some 3 | some 4 =>
    (h.sget n "eof").isSome || (h.sget n "preclosed").isSome ||
      (match h.fdState n with | some (_, _, pos, d) => decide (pos < d.size) | none => true)
  -- (a datagram socket: a datagram)
  | some 1 => bif h.isDgram n then !(h.squeue n).isEmpty || (h.sget n "preclosed").isSome else true
  | _ => true

/-- `accept` on the listening socket `n`: 1, and the `FileDescriptor` at `newfd` gets the
    socket of the connection that waited longest; -2 (`IOStatus.UNAVAILABLE`) if none has
    arrived. -/
def sockAccept (P : ClassTable) (h : Heap) (n newfd : Nat) : NativeResult :=
  match h.sstate n, h.squeue n with
  | some 2, m :: rest =>
    bif (h.sget n "preclosed").isSome || decide (h.arrived n = 0) then .ret (some (.int (-2#32))) h
    else .ret (some (.int 1#32)) (((h.ssetQueue n rest).sset n "arrived" (h.arrived n - 1)).setFd P newfd m none)
  | some 2, [] => .ret (some (.int (-2#32))) h
  | _, _ => .fail (.unsupported "accept on a socket that does not listen")

/-- The pieces of memory an array of `count` records `struct iovec` at `addr` names (address
    and length, 8 bytes each, the low byte first). -/
def iovecs (h : Heap) (addr count : Nat) : Option (List (Nat × Nat)) :=
  let le := fun (bs : List Nat) => bs.foldr (fun b acc => b + 256 * acc) 0
  match byteLoc h .null addr with
  | some (a, p) =>
    (List.range count).foldr (fun i acc =>
      match h.readBytes a (p + 16 * i) 16, acc with
      | some bs, some r => some ((le (bs.take 8), le (bs.drop 8)) :: r)
      | _, _ => none) (some [])
  | none => none

/-- Write `bytes` into pieces of memory (address, length), in their order. -/
def Heap.scatter (h : Heap) (bufs : List (Nat × Nat)) (bytes : List Nat) : Option Heap :=
  match bufs with
  | [] => some h
  | b :: rest =>
    bif bytes.isEmpty then some h
    else
      match byteLoc h .null b.1 with
      | some (a, p) => (h.writeBytes a p (bytes.take b.2)).bind fun h1 => h1.scatter rest (bytes.drop b.2)
      | none => none

/-- The bytes of pieces of memory, in their order. -/
def Heap.gather (h : Heap) (bufs : List (Nat × Nat)) : Option (List Nat) :=
  bufs.foldr (fun b acc =>
    match byteLoc h .null b.1, acc with
    | some (a, p), some r => (h.readBytes a p b.2).map (· ++ r)
    | _, _ => none) (some [])

/-- The result of a read or write: an `int`, or (the calls with several pieces of memory) a
    `long`. -/
def ioCount (long : Bool) (v : Int) : Option Value :=
  some (bif long then .long (BitVec.ofInt 64 v) else .int (BitVec.ofInt 32 v))

/-- `read` on the connected socket `n` into the pieces of memory `bufs`: the number of bytes
    (at least one, at most their length together and what has arrived: the environment's
    choice), -1 at the end of the stream (`IOStatus.EOF`), -2 if nothing has arrived
    (`IOStatus.UNAVAILABLE`). -/
def sockReadInto (env : Env) (refl : Meta) (h : Heap) (n : Nat) (bufs : List (Nat × Nat)) (long : Bool) : NativeResult :=
  let len := (bufs.map (·.2)).sum
  -- (the other end was closed with unread data: the system may have reset the connection —
  -- libnio then throws sun.net.ConnectionResetException — or not yet)
  let (reset, h) := bif (h.sget n "reset").isSome then (match h.answer env "connection reset" [] with | (x, h) => (!agrees x, h))
                     else (false, h)
  bif reset then
    throwNet refl "connectionReset" (utf16 "Connection reset") h
  else
    match h.sstate n, h.fdState n with
    | some st, some (pc, _, pos, d) =>
      bif !(decide (st = 3) || decide (st = 4)) then .fail (.unsupported "reading from a socket that is not connected")
      else
        -- (of what was sent, what has arrived: the caller has looked, `Heap.sockArrive`)
        let rest := ((d.toList.take (h.arrived n)).drop pos).map fun b => b.toNat % 256
        bif rest.isEmpty || decide (len = 0) then
          -- (the other end broke the connection off: where the end of the stream would be, the error)
          bif h.sget n "reset" == some 2 && decide (d.size < h.arrived n) && !(h.sget n "preclosed").isSome then
            throwNet refl "connectionReset" (utf16 "Connection reset") h
          else
          .ret (ioCount long (bif ((h.sget n "eof").isSome && decide (d.size < h.arrived n)) ||
                                   (h.sget n "preclosed").isSome then -1 else -2)) h
        else
          let most := min len rest.length
          let (x, h) := h.answer env "bytes read" [BitVec.ofNat 64 most]
          let k := 1 + choice most x
          (match h.scatter bufs (rest.take k) with
           | some h1 => .ret (ioCount long k) (h1.setPosition pc (pos + k))
           | none => .fail .stuck)
    | _, _ => .fail (.unsupported "a descriptor that is no socket of the model")

/-- `read` on the connected socket `n` into memory at `addr`. -/
def sockRead (env : Env) (refl : Meta) (h : Heap) (n addr len : Nat) : NativeResult :=
  sockReadInto env refl h n [(addr, len)] false

/-- How many more bytes socket `n` can write now.  The buffers between the two ends of a
    connection hold so many bytes (`capacity` of the reading end: the system's, so the
    environment's word when the connection is made); what has been written and not read is
    in them.  The other end of a connection to the environment takes so many bytes in all
    (`takes`: the environment's word). -/
def Heap.sockSpace (h : Heap) (n : Nat) : Nat :=
  match h.sstate n with
  | some 3 =>
    (match h.sget n "peer" with
     | some m =>
       (match h.fdState m with
        | some (_, _, pos, d) => (h.sget m "capacity").getD 0 - (d.size - pos)
        | none => 0)
     | none => 0)
  | some 4 => (h.sget n "takes").getD 0 - (h.sget n "taken").getD 0
  | _ => 0

/-- Can a writer on socket `n` go on: there is room — or the write does not wait for room (the
    other end is closed or the connection reset: the bytes are lost; the socket is not
    connected: the write fails)?  (An end that shuts its input down while the connection to
    it is full is outside the model — `Net.shutdown` —: when its writer may go on is the
    system's own.  Otherwise there is room, and stays: what is written from then on is lost.) -/
def Heap.sockWritable (h : Heap) (n : Nat) : Bool :=
  (h.sget n "reset").isSome ||
    (match h.sstate n with
     | some 3 =>
       (match h.sget n "peer" with
        | some m => h.sstate m == some 5 || decide (0 < h.sockSpace n)
        | none => true)
     | some 4 => decide (0 < h.sockSpace n)
     | _ => true)

/-- `write` of `bytes` to the connected socket `n`; the result is the number of bytes taken.

    On a socket that does not block: as many as there is room for — or fewer, but one at
    least: the environment's choice — are on their way to the other end; -2
    (`IOStatus.UNAVAILABLE`) if there is no room.

    On a socket that blocks (`blocking`) the call takes all of them, waiting for room as
    long as it must: what there is room for goes on its way, and how far the call has come
    is recorded (`writing`) — while that record is there the call has not returned: the
    machine with threads lets the thread wait and takes the call up again.  -2 if the socket
    is closed under the writer. -/
def sockWriteBytes (env : Env) (refl : Meta) (h : Heap) (n : Nat) (bytes : List Nat) (long blocking : Bool) : NativeResult :=
  -- What is written to a connection whose other end is closed is lost; whether the write
  -- fails, and how, depends on what the system knows by then: the environment's choice
  -- among success, EPIPE and ECONNRESET (libnio: IOException with the system's text).
  -- (A pipe is no connection: the system knows at once that nobody reads from it, and a
  -- write of bytes to it fails with EPIPE — write(2): "an attempt is made to write to a pipe
  -- that is not open for reading by any process".)
  let lost := fun (h' : Heap) =>
    -- (the JDK asks for no write of no bytes: `IOUtil.write` answers 0 itself)
    bif (h.sget n "pipe").isSome then
      throwNamed refl "ioException" (utf16 "Broken pipe") (h'.sdel n "writing")
    else
    let (x, h') := h'.answer env "write to a closed connection" []
    let x := choice 3 x
    bif decide (x = 0) then NativeResult.ret (ioCount long bytes.length) (h'.sdel n "writing")
    else throwNamed refl "ioException" (utf16 (bif decide (x = 1) then "Broken pipe" else "Connection reset by peer"))
           (h'.sdel n "writing")
  let done := bif blocking then (h.sget n "writing").getD 0 else 0
  let rest := bytes.drop done
  let most := min rest.length (h.sockSpace n)
  -- (how many bytes go now)
  let (k, h0) := bif blocking then (most, h)
           else bif decide (most = 0) then (0, h)
           else (match h.answer env "bytes written" [BitVec.ofNat 64 most] with | (x, h0) => (1 + choice most x, h0))
  -- (the call's result, when `k` bytes have gone and the heap is `h'`)
  let result := fun (h' : Heap) =>
    bif blocking then
      bif decide (done + k = bytes.length) then NativeResult.ret (ioCount long bytes.length) (h'.sdel n "writing")
      else .ret (ioCount long (-2)) (h'.sset n "writing" (done + k))
    else .ret (ioCount long (bif decide (most = 0) then -2 else k)) h'
  bif (h.sget n "reset").isSome then lost h
  else bif blocking && (h.sget n "preclosed").isSome then .ret (ioCount long (-2)) (h.sdel n "writing")
  else
    match h.sstate n with
    | some 4 =>
      bif bytes.isEmpty then .ret (ioCount long 0) h
      else result (h0.sset n "taken" ((h.sget n "taken").getD 0 + k))
    | some 3 =>
      (match h.sget n "peer" with
       | some m =>
         bif h.sstate m == some 5 || (h.sget m "shutrd").isSome then lost h
         else bif bytes.isEmpty then .ret (ioCount long 0) h
         else
           (match h.fdState m with
            | some (_, dc, _, d) =>
              result (bif decide (k = 0) then h0
                      else h0.put dc (.iarr .byte (d ++ ((rest.take k).map byteOf).toArray)))
            | none => .fail .stuck)
       | none => .fail .stuck)
    | some _ => .fail (.unsupported "writing to a socket that is not connected")
    | none => .fail (.unsupported "a descriptor that is no socket of the model")

/-- `write` of the bytes of pieces of memory to the connected socket `n`. -/
def sockWritev (env : Env) (refl : Meta) (h : Heap) (n : Nat) (bufs : List (Nat × Nat)) (long : Bool) : NativeResult :=
  match h.gather bufs with
  | some bytes => sockWriteBytes env refl h n bytes long (!(h.sget n "nonblocking").isSome)
  | none => .fail .stuck

/-- `write` of `len` bytes of memory at `addr` to the connected socket `n`. -/
def sockWrite (env : Env) (refl : Meta) (h : Heap) (n addr len : Nat) : NativeResult :=
  sockWritev env refl h n [(addr, len)] false

/-- The other end of socket `n` learns that nothing more will come. -/
def Heap.sockEnd (h : Heap) (n : Nat) : Heap :=
  match h.sstate n, h.sget n "peer" with
  | some 3, some m => h.sset m "eof" 1
  | _, _ => h

/-- `close` of socket `n`.  The other end reads what was sent and then the end of the stream;
    if this end had not read everything that arrived, the connection may be reset instead —
    and so it may if the program has set an option that makes `close` break the connection
    off (`SO_LINGER` with no time: which option and value that is, in the system's numbering,
    is the environment's to say). -/
def Heap.sockClose (env : Env) (h : Heap) (n : Nat) : Heap :=
  let unreadHere := match h.fdState n with | some (_, _, pos, d) => decide (pos < d.size) | none => false
  let breaksOff := h.anyAt env h.asked "option makes close break off"
    ((h.soptionValues n).map fun o => [BitVec.ofNat 64 o.1, BitVec.ofNat 64 o.2.1, BitVec.ofNat 64 o.2.2]) fun x => !agrees x
  let h1 := breaksOff.2.sockEnd n
  let h2 := match h1.sstate n, h1.sget n "peer" with
    -- (`reset` 2: no end of the stream will come, but the error)
    | some 3, some m => bif breaksOff.1 then h1.sset m "reset" 2 else bif unreadHere then h1.sset m "reset" 1 else h1
    | _, _ => h1
  -- (connections nobody accepted are closed with their listener; the datagrams that wait for
  -- a datagram socket are dropped)
  let h3 := bif h2.isDgram n then h2.ssetQueue n [] else (h2.squeue n).foldl (fun acc m => (acc.sockEnd m).sset m "state" 5) h2
  h3.sset n "state" 5

/-! #### Datagrams -/

/-- The socket address in memory at `addr`: address (an IPv4-mapped one as the IPv4 address)
    and port.  The layout is the one `sun.nio.ch.NativeSocketAddress` is told by its native
    methods (`netCall`): the family in the byte at 1 (2: IPv4, 30: IPv6), the port in the
    bytes at 2 and 3, an IPv4 address in 4 bytes at 4, an IPv6 address in 16 bytes at 8 with
    its scope in 4 bytes at 24.  Nothing but that class looks at this memory. -/
def sockaddrAt (h : Heap) (addr : Nat) : Option (List Nat × Nat) :=
  match byteLoc h .null addr with
  | some (a, p) =>
    (match h.readBytes a p 4 with
     | some [_, fam, p1, p0] =>
       bif decide (fam = 2) then (h.readBytes a (p + 4) 4).map fun b => (b, p1 * 256 + p0)
       else bif decide (fam = 30) then (h.readBytes a (p + 8) 16).map fun b => (canonAddr b, p1 * 256 + p0)
       else none
     | _ => none)
  | none => none

/-- Write a socket address into memory at `addr`, as a socket for IPv6 (`ipv6`) or for IPv4
    gets it. -/
def Heap.putSockaddr (h : Heap) (addr : Nat) (ipv6 : Bool) (ip : List Nat) (port : Nat) : Option Heap :=
  match byteLoc h .null addr with
  | some (a, p) =>
    bif ipv6 then
      h.writeBytes a p ([0, 30, port / 256 % 256, port % 256, 0, 0, 0, 0] ++
        (bif decide (ip.length = 4) then List.replicate 10 0 ++ [255, 255] ++ ip else ip) ++ [0, 0, 0, 0])
    else h.writeBytes a p ([0, 2, port / 256 % 256, port % 256] ++ ip ++ List.replicate 8 0)
  | none => none

/-- A datagram is on its way to socket `m`, if the environment does not lose it: behind those
    that are already, or (the environment's choice) before some of them. -/
def Heap.dgramPush (env : Env) (h : Heap) (m : Nat) (src : List Nat) (sport : Nat) (bytes : List Nat) : Heap :=
  let q := h.squeue m
  let (x, h1) := h.answer env "datagram delivery" [BitVec.ofNat 64 q.length]
  let x := x.toNat
  bif decide (x % 2 = 1) then h1
  else
    let o := h1.newBytes ([src.length] ++ src ++ [sport / 256 % 256, sport % 256] ++ bytes)
    -- (those that have arrived are before it)
    let k := q.length - (x / 2) % (q.length - h.arrived m + 1)
    o.2.ssetQueue m (q.take k ++ [o.1] ++ q.drop k)

/-- Is this the address of a group (224.0.0.0/4, ff00::/8)? -/
def isGroupAddr (a : List Nat) : Bool :=
  let c := canonAddr a
  (c.length == 4 && decide (224 ≤ c.headD 0) && decide (c.headD 0 ≤ 239)) || (c.length == 16 && c.headD 0 == 255)

/-- Four bytes, the first the most significant. -/
def be32 (v : Nat) : List Nat := [v / 16777216 % 256, v / 65536 % 256, v / 256 % 256, v % 256]

/-- A list of numbers kept for socket `n` (as `Heap.squeue` keeps the queue). -/
def Heap.slist (h : Heap) (n : Nat) (what : String) : List Nat :=
  match (h.sget n what).bind h.get? with
  | some (.iarr .int d) => d.toList.map (·.toNat)
  | _ => []

def Heap.ssetList (h : Heap) (n : Nat) (what : String) (q : List Nat) : Heap :=
  (h.alloc (.iarr .int (q.map fun m => BitVec.ofNat 32 m).toArray)).sset n what h.size

/-- The bytes of the array of bytes at `a`. -/
def Heap.bytesAt (h : Heap) (a : Nat) : List Nat :=
  match h.get? a with
  | some (.iarr .byte d) => d.toList.map fun x => x.toNat % 256
  | _ => []

/-- A membership of a group, as the socket's lists `members` and `blocked` keep it: the
    group; the interface as the program named it — by one of its IPv4 addresses (`kind` 4)
    or by its index (`kind` 6) —; and a source, if the membership (or the block) is for the
    datagrams of one sender. -/
def groupRecord (group : List Nat) (kind iface : Nat) (source : List Nat) : List Nat :=
  [group.length] ++ group ++ [kind] ++ be32 iface ++ [source.length] ++ source

/-- `Net.joinOrDrop4/6`, `blockOrUnblock4/6`: add a record to a list of socket `n`, or take
    it away.  Whether the system lets the socket join there — a group for every sender, for
    one source, or without one source — is its own: yes (0); not this kind of membership, with
    a source (-2, `IOStatus.UNAVAILABLE`); or it fails (`unsupported`). -/
def groupChange (env : Env) (h : Heap) (n : Nat) (add : Bool) (list : String) (group : List Nat) (kind iface : Nat)
    (source : List Nat) : NativeResult :=
  let r := groupRecord (canonAddr group) kind iface (canonAddr source)
  let others := (h.slist n list).filter fun a => !(h.bytesAt a == r)
  bif add then
    let (x, h1) := h.answer env "group membership"
                         [BitVec.ofNat 64 kind, BitVec.ofNat 64 iface, BitVec.ofNat 64 source.length]
    let x := choice 3 x
    bif decide (x = 0) then .ret (some (.int 0#32)) ((h1.newBytes r).2.ssetList n list (others ++ [(h1.newBytes r).1]))
    else bif decide (x = 1) && !source.isEmpty then .ret (some (.int (-2#32))) h1
    else .fail (.unsupported "a group membership the system refuses")
  else .ret (some (.int 0#32)) (h.ssetList n list others)

/-- Does socket `m` take the datagrams that `src` sends to `group` out of the interface
    (`kind`, `iface`): it is a member there (for every sender, or for this one) and has not
    blocked the sender? -/
def Heap.takesGroup (h : Heap) (m : Nat) (group : List Nat) (kind iface : Nat) (src : List Nat) : Bool :=
  ((h.slist m "members").any fun a =>
     h.bytesAt a == groupRecord group kind iface [] || h.bytesAt a == groupRecord group kind iface src) &&
    !((h.slist m "blocked").any fun a => h.bytesAt a == groupRecord group kind iface src)

/-- The error a connected datagram socket may have got back for a datagram nobody took (ICMP
    "port unreachable"): whether it has come is the environment's word; if so, the call that
    finds it throws `PortUnreachableException`. -/
def dgramRefused (env : Env) (h : Heap) (n : Nat) : Bool × Heap :=
  bif (h.sget n "unreachable").isSome then
    (match h.answer env "port unreachable" [] with
     | (x, h) => bif agrees x then (false, h) else (true, h.sdel n "unreachable"))
  else (false, h)

/-- `sendto` on the datagram socket `n`: the bytes as one datagram to an address and port.
    The result is their number. -/
def dgramSend (env : Env) (refl : Meta) (h : Heap) (n : Nat) (dst : List Nat) (port : Nat) (bytes : List Nat)
    (long : Bool) (tooLong : List Nat → Heap → NativeResult) : NativeResult :=
  let rf := dgramRefused env h n
  bif rf.1 then throwNet refl "portUnreachable" [] rf.2
  else
    let h := rf.2
    -- a datagram carries 65507 bytes at most; what a system sends in one may be less, but
    -- not less than 508
    let asksLen := decide (508 < bytes.length) && decide (bytes.length ≤ 65507)
    let tooLongHere : Bool × Heap := bif asksLen then
        (match h.answer env "datagram too long" [BitVec.ofNat 64 bytes.length] with | (x, h) => (!agrees x, h))
      else (false, h)
    let refusedLen := decide (65507 < bytes.length) || tooLongHere.1
    let h := tooLongHere.2
    bif refusedLen then tooLong (utf16 "Message too long") h
    else
      let v6 := fun (m : Nat) => h.sget m "ipv6" == some 1
      let h1 := h.sockBound env n (bif v6 n then List.replicate 16 0 else [0, 0, 0, 0])
      let sport := (h1.sget n "port").getD 0
      let own := (h1.saddr n "addr").getD []
      let done := fun (h' : Heap) => NativeResult.ret (ioCount long bytes.length) h'
      -- nobody in the program takes it: it goes to the environment, and a connected socket may
      -- hear that nobody took it
      let away := fun (h' : Heap) => done (bif (h'.sget n "rport").isSome then h'.sset n "unreachable" 1 else h')
      bif isGroupAddr dst then
        -- A datagram to a group leaves by the interface the program has set for such (which
        -- one the system would take otherwise is its own: `unsupported`), and comes back, on
        -- that interface, to the sockets of the program that are members of the group there
        -- and have the port — unless the sender has turned that off (which option does, in
        -- the system's numbering, is the environment's to say).
        let out : Option (Nat × Nat) :=
          bif decide (dst.length = 4) && !v6 n then (h1.sget n "interface4").bind fun a => bif decide (a = 0) then none else some (4, a)
          else (h1.sget n "interface6").bind fun i => bif decide (i = 0) then none else some (6, i)
        (match out with
         | none => .fail (.unsupported "a datagram to a group from a socket without an interface set for groups")
         | some (kind, iface) =>
           let noLoop := h1.anyAt env h1.asked "option keeps group datagrams from coming back"
             ((h1.soptionValues n).map fun o => [BitVec.ofNat 64 o.1, BitVec.ofNat 64 o.2.1, BitVec.ofNat 64 o.2.2])
             fun x => !agrees x
           -- (the sender's address: its own; of a socket at the wildcard address, the
           -- interface's — the one the program named, or what the environment says)
           let src : Option (List Nat) × Heap :=
             bif !isAnyAddr own then (some (canonAddr own), noLoop.2)
             else bif decide (kind = 4) then (some (be32 iface), noLoop.2)
             else (match noLoop.2.answerTextAt env h1.asked "address of interface" [iface, dst.length] with
                   | (.ok bs, h1') =>
                     (bif decide (bs.length = dst.length) && bs.all (fun b => decide (b < 256)) && !isAnyAddr bs then some bs else none, h1')
                   | (.error _, h1') => (none, h1'))
           (match src with
            | (none, _) => .fail (.unsupported "a datagram to a group by an interface of which the environment names no address")
            | (some sa, h1') =>
              let h2 := h1'.ask
              let members := h2.sockets.filter fun m =>
                h2.isDgram m && h2.sstate m == some 1 && h2.sget m "port" == some port && !(h2.sget m "rport").isSome &&
                  (match h2.saddr m "addr" with | some a => isAnyAddr a | none => false) && h2.takesGroup m dst kind iface sa
              done (bif noLoop.1 then h2 else members.foldl (fun (acc : Heap) m => acc.dgramPush env m sa sport bytes) h2)))
      else bif isLoopbackAddr dst then
        bif !isAnyAddr own && !(canonAddr own == dst) then
          .fail (.unsupported "a datagram from the loopback address of one protocol to that of the other")
        else
          let receiver := h1.sockets.find? fun m =>
            h1.isDgram m && h1.sstate m == some 1 && h1.sget m "port" == some port &&
              (match h1.saddr m "addr" with
               | some a => (isAnyAddr a && (v6 m || decide (dst.length = 4))) || canonAddr a == dst
               | none => false)
          (match receiver with
           | some m =>
             -- (a connected socket takes the datagrams of its peer only)
             bif (match h1.sget m "rport" with
                  | some rp => decide (rp = sport) && (h1.saddr m "raddr").map canonAddr == some dst
                  | none => true) then done (h1.dgramPush env m dst sport bytes)
             else away h1
           | none => away h1)
      else bif isAnyAddr dst then .fail (.unsupported "a datagram to the wildcard address")
      else bif (h1.sockets.any fun m => h1.isDgram m && h1.sstate m == some 1 && h1.sget m "port" == some port) then
        .fail (.unsupported "a datagram to another address of a machine on which the program itself receives on that port")
      else done h1

/-- `recvfrom` on the datagram socket `n`: the first datagram, if it has arrived (the caller
    has looked, `Heap.sockArrive`), into the pieces of memory `bufs` — what does not fit is
    dropped — and its sender's address into memory at `sender`, if that is asked for.  The
    result is the number of bytes; -2 if no datagram has arrived (`IOStatus.UNAVAILABLE`).  `emptyIsEnd`: -1 for a datagram without bytes (as
    libnio's `read0` and `readv0` convert the 0 of `recv`). -/
def dgramReceive (env : Env) (refl : Meta) (h : Heap) (n : Nat) (bufs : List (Nat × Nat)) (sender : Option Nat)
    (connected long emptyIsEnd : Bool) : NativeResult :=
  let rf := bif connected then dgramRefused env h n else (false, h)
  bif rf.1 then throwNet refl "portUnreachable" [] rf.2
  else
    let h := rf.2
    match h.squeue n with
    | [] => .ret (ioCount long (-2)) h
    | d :: rest =>
      bif decide (h.arrived n = 0) then .ret (ioCount long (-2)) h else
      (match h.get? d with
       | some (.iarr .byte bs) =>
         let b := bs.toList.map fun x => x.toNat % 256
         let alen := b.headD 0
         let payload := (b.drop (3 + alen)).take ((bufs.map (·.2)).sum)
         let h1 := (h.ssetQueue n rest).sset n "arrived" (h.arrived n - 1)
         (match h1.scatter bufs payload with
          | some h2 =>
            (match (match sender with
                    | some sa => h2.putSockaddr sa (h2.sget n "ipv6" == some 1) ((b.drop 1).take alen)
                                   ((b.drop (1 + alen)).headD 0 * 256 + (b.drop (2 + alen)).headD 0)
                    | none => some h2) with
             | some h3 => .ret (ioCount long (bif emptyIsEnd && payload.isEmpty then -1 else payload.length)) h3
             | none => .fail .stuck)
          | none => .fail .stuck)
       | _ => .fail .stuck)

/-- What `poll` reports for socket `n` of the events asked for: readable 1 (something has
    arrived: the caller has looked, `Heap.sockArrive`), writable 4 (a write would not wait). -/
def sockEvents (h : Heap) (n : Nat) (events : Nat) : Nat :=
  let readable := h.sockHas n
  -- (a socket that is connecting: when the answer has come)
  let writable := match h.sget n "connecting" with
    | some k => decide (2 < k)
    | none => ((h.sstate n == some 3 || h.sstate n == some 4) && h.sockWritable n) || (h.isDgram n && h.sstate n == some 1)
  (bif readable && decide (events % 2 = 1) then 1 else 0) + (bif writable && decide (events / 4 % 2 = 1) then 4 else 0)

/-- May a thread that waits on socket `n` for these events (1: something to read; 4: room to
    write, or the answer to a connection) go on?  For a reader: something is there or on its
    way (`Heap.sockReady`). -/
def Heap.sockWakes (h : Heap) (n events : Nat) : Bool :=
  (decide (events % 2 = 1) && h.sockReady n) ||
    (decide (events / 4 % 2 = 1) && (h.sockWritable n || h.connectPending n || h.isDgram n || (h.sget n "preclosed").isSome))

/-- The look of a `poll` at the sockets `fds` (descriptor and events waited for): what has
    come from outside the program, the answers to connections being made, what has arrived.
    A wait without limit (`untimed`) that finds nothing gets something of what is on its way
    to one of them (which: the environment's choice). -/
def pollLook (env : Env) (fds : List (Nat × Nat)) (untimed : Bool) (h : Heap) : Heap :=
  let h1 := fds.foldl (fun (acc : Heap) x => ((acc.foreignArrival env x.1).connectAnswer env x.1 false).sockArrive env x.1 false) h
  let nothing := fds.all fun x => decide (sockEvents h1 x.1 x.2 = 0)
  let connects := fun (x : Nat × Nat) => decide (x.2 / 4 % 2 = 1) && h1.connectPending x.1
  let pending := fds.filter fun x => (decide (x.2 % 2 = 1) && decide (0 < h1.inFlight x.1)) || connects x
  bif nothing && untimed && !pending.isEmpty then
    (match h1.answer env "which arrives" [BitVec.ofNat 64 pending.length] with
     | (y, h2) =>
       match pending[choice pending.length y]? with
       | some x => bif connects x then h2.connectAnswer env x.1 true else h2.sockArrive env x.1 true
       | none => h2)
  else h1

/-- The registrations of the kqueue `kq` as `poll` looks at them: descriptor and events (1:
    to read, 4: to write).  A registration is kept as 4 × descriptor, + 2 if it is for one
    event only, + 1 if it is for writing. -/
def Heap.kqueueFds (h : Heap) (kq : Nat) : List (Nat × Nat) :=
  (h.slist kq "registered").map fun k => (k / 4, bif decide (k % 2 = 1) then 4 else 1)

/-- The sockets a thread waits for, with the events: an entry with the event 16 stands for a
    kqueue, that is, for the registrations the kqueue has now (another thread may register a
    socket with it while this one waits). -/
def Heap.waitedFds (h : Heap) (fds : List (Nat × Nat)) : List (Nat × Nat) :=
  fds.flatMap fun x => bif decide (x.2 / 16 % 2 = 1) then h.kqueueFds x.1 else [x]

/-- Write the events of a kqueue's registrations that have come, `most` at most, as records
    `struct kevent` into memory at `addr` (32 bytes each: the descriptor in 8 bytes, the low
    byte first; the filter, -1 to read and -2 to write, in 2 bytes at 8; the rest 0); the
    registrations for one event only that are answered are gone.  How many were written. -/
def kqueueAnswer (h : Heap) (kq addr most : Nat) : Option (Nat × Heap) :=
  let regs := h.slist kq "registered"
  let come := (regs.filter fun k => !decide (sockEvents h (k / 4) (bif decide (k % 2 = 1) then 4 else 1) = 0)).take most
  match byteLoc h .null addr with
  | some (a, p) =>
    let written := (come.zipIdx).foldl (fun (acc : Option Heap) x =>
      acc.bind fun h' =>
        h'.writeBytes a (p + 32 * x.2)
          (((List.range 8).map fun i => (x.1 / 4) / 256 ^ i % 256) ++ [bif decide (x.1 % 2 = 1) then 254 else 255, 255] ++ List.replicate 22 0))
      (some h)
    written.map fun h' =>
      (come.length,
       bif come.any (fun k => decide (k / 2 % 2 = 1)) then
         h'.ssetList kq "registered" (regs.filter fun k => !(come.contains k && decide (k / 2 % 2 = 1)))
       else h')
  | none => bif come.isEmpty then some (0, h) else none

/-- Is this a description of network interfaces as `java.net.ModelNet.interfaces` reads it: a
    count; per interface the length of the name and the name, the index, 0 or 1, a count of
    addresses; per address a length (4 or 16) and as many bytes, a scope, a prefix length, and
    the length (0 or 4) and the bytes of a broadcast address? -/
def interfacesOk (d : List Nat) : Bool :=
  let addr := fun (r : Option (List Nat)) (_ : Nat) =>
    r.bind fun xs =>
      match xs with
      | n :: rest =>
        -- (a record that is cut short has no prefix length after the address: the match below)
        bif decide (n = 4) || decide (n = 16) then
          (match (rest.drop n) with
           | _ :: _ :: b :: more =>
             bif (decide (b = 0) || decide (b = 4)) && decide (b ≤ more.length) && (rest.take n).all (fun x => decide (x < 256)) &&
                (more.take b).all (fun x => decide (x < 256)) then some (more.drop b) else none
           | _ => none)
        else none
      | [] => none
  let iface := fun (r : Option (List Nat)) (_ : Nat) =>
    r.bind fun xs =>
      match xs with
      | n :: rest =>
        bif decide (n ≤ 16) && (rest.take n).all (fun x => decide (x < 128)) then
          (match rest.drop n with
           | _ :: v :: count :: more =>
             bif decide (v ≤ 1) && decide (count ≤ 8) then (List.range count).foldl addr (some more) else none
           | _ => none)
        else none
      | [] => none
  match d with
  | count :: rest => decide (count ≤ 8) && (List.range count).foldl iface (some rest) == some []
  | [] => false

/-- A record `struct pollfd` from its first six bytes: the descriptor (four bytes, the low
    one first) and the events asked for (two). -/
def pollRecord (b0 b1 b2 b3 e0 e1 : Nat) : Nat × Nat :=
  (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3, e0 + 256 * e1)

/-- The array of `numfds` records `struct pollfd` (descriptor: 4 bytes; events asked for: 2
    bytes; events found: 2 bytes; the low byte first) in memory at `addr`: descriptors and
    events asked for. -/
def pollFds (h : Heap) (addr numfds : Nat) : Option (List (Nat × Nat)) :=
  match byteLoc h .null addr with
  | some (a, p) =>
    (List.range numfds).foldr (fun i acc =>
      match h.readBytes a (p + 8 * i) 6, acc with
      | some [b0, b1, b2, b3, e0, e1], some r => some (pollRecord b0 b1 b2 b3 e0 e1 :: r)
      | _, _ => none) (some [])
  | none => none

/-- Write the events found (`sockEvents`) into the records; how many records have some. -/
def pollAnswer (h : Heap) (addr : Nat) (fds : List (Nat × Nat)) : Option (Nat × Heap) :=
  match byteLoc h .null addr with
  | some (a, p) =>
    (fds.zipIdx).foldl (fun (acc : Option (Nat × Heap)) x =>
      acc.bind fun (count, h') =>
        let ev := sockEvents h x.1.1 x.1.2
        (h'.writeBytes a (p + 8 * x.2 + 6) [ev % 256, ev / 256]).map fun h'' => (bif decide (ev = 0) then count else count + 1, h''))
      (some (0, h))
  | none => none

/-- The socket natives that never wait.  (`accept`, `read` and `poll` may: they belong to the
    machine with threads, `JVM/Threads.lean`.) -/
def netCall (env : Env) (refl : Meta) (P : ClassTable) (key : String) (args : List Value) (h : Heap) : Option NativeResult :=
  let sock := fun (d : Ref) (k : Nat → NativeResult) =>
    match fdNum P h d with
    | some n =>
      bif h.sstate n == some 6 then .fail (.unsupported "a descriptor whose socket was given to another descriptor")
      else bif (h.sstate n).isSome then k n else .fail (.unsupported "a descriptor that is no socket of the model")
    | none => .fail (.unsupported "a socket operation on a closed descriptor")
  -- (a datagram socket, for the calls that only it has)
  let dgram := fun (d : Ref) (k : Nat → NativeResult) =>
    sock d fun n => bif h.isDgram n then k n else .fail (.unsupported "a datagram operation on a stream socket")
  match key, args with
  | "sun/nio/ch/Net.socket0:(ZZZZ)I", [.int ipv6, .int stream, .int reuse, .int _] =>
    let o := h.sockNew (!decide (ipv6 = 0#32))
    let h1 := bif decide (reuse = 0#32) then o.2 else o.2.sset o.1 "reuse" 1
    some (.ret (some (.int (BitVec.ofNat 32 o.1))) (bif decide (stream = 0#32) then h1.sset o.1 "dgram" 1 else h1))
  | "sun/nio/ch/Net.bind0:(Ljava/io/FileDescriptor;ZZLjava/net/InetAddress;I)V", [.ref d, .int _, .int _, .ref ia, .int port] =>
    some (sock d fun n =>
      match inetBytes P h ia with
      | some addr => sockBind env refl h n addr port.toNat
      | none => .fail .stuck)
  -- Sockets with the name of a file (AF_UNIX).  In the model such a socket is a stream socket
  -- of this machine with a port no other kind of socket has (65536 and the socket's number),
  -- which the name stands for: the name is in the file system from `bind` on, as what is
  -- neither a file nor a directory, and stays when the socket is closed.  A connection is
  -- to a socket of the program's that listens at the name.
  | "sun/nio/ch/UnixDomainSockets.init:()Z", [] => some (.ret (boolVal true) h)
  | "sun/nio/ch/UnixDomainSockets.socket0:()I", [] =>
    some (.ret (some (.int (BitVec.ofNat 32 (h.sockNew false).1))) ((h.sockNew false).2.sset (h.sockNew false).1 "unix" 1))
  | "sun/nio/ch/UnixDomainSockets.bind0:(Ljava/io/FileDescriptor;[B)V", [.ref d, .ref (.addr pa)] =>
    some (sock d fun n =>
      bif unixNameTooLong (h.bytesAt pa) then throwNet refl "socketException" (utf16 "Unix domain path too long") h else
      match (h.fsPath env.volumeFolds (utf16 env.cwd) (utf16OfUtf8 (h.bytesAt pa)) false).toOption with
      | some p =>
        bif (h.sget n "port").isSome then throwNet refl "socketException" (utf16 "Invalid argument") h
        else
          (match h.fsKind env p with
           | (.absent, h1) =>
             (match h1.fsKind env (parentPath p) with
              | (.dir, h2) =>
                .ret none (((((h2.newBytes (h.bytesAt pa)).2.fsRecord p "socket" n).ssetAddr n "addr" [127, 0, 0, 1]).sset n "port" (65536 + n)).sset n
                  "unixpath" (h2.newBytes (h.bytesAt pa)).1)
              | (.absent, h2) => throwNet refl "socketException" (utf16 "No such file or directory") h2
              | (_, h2) => throwNet refl "socketException" (utf16 "Not a directory") h2)
           | (_, h1) => throwNet refl "bindException" (utf16 "Address already in use") h1)
      | none => .fail (.unsupported "a socket at a name the model cannot follow"))
  | "sun/nio/ch/UnixDomainSockets.connect0:(Ljava/io/FileDescriptor;[B)I", [.ref d, .ref (.addr pa)] =>
    some (sock d fun n =>
      bif unixNameTooLong (h.bytesAt pa) then throwNet refl "socketException" (utf16 "Unix domain path too long") h else
      match (h.fsPath env.volumeFolds (utf16 env.cwd) (utf16OfUtf8 (h.bytesAt pa)) true).toOption with
      | some p =>
        (match h.named.lookup (fsKey "socket" p) with
         | some m =>
           bif h.sstate m == some 2 then sockConnect env refl h n [127, 0, 0, 1] (65536 + m)
           else throwNet refl "connectException" (utf16 "Connection refused") h
         | none =>
           (match h.fsKind env p with
            | (.absent, h1) => throwNet refl "socketException" (utf16 "No such file or directory") h1
            | (_, h1) => .fail (.unsupported "a connection to a socket at a name that the program has not bound one to")))
      | none => .fail (.unsupported "a socket at a name the model cannot follow"))
  -- the name an end is bound to (none: the bytes of no name): its own, or — for the end the
  -- program got by `accept` — that of the socket that listens
  | "sun/nio/ch/UnixDomainSockets.localAddress0:(Ljava/io/FileDescriptor;)[B", [.ref d] =>
    some (sock d fun n =>
      let listener := (h.sget n "port").bind fun port => bif decide (65536 ≤ port) then h.sget (port - 65536) "unixpath" else none
      let bytes := match (h.sget n "unixpath").orElse fun _ => listener with | some a => h.bytesAt a | none => []
      .ret (some (.ref (.addr (h.newBytes bytes).1))) (h.newBytes bytes).2)
  | "java/net/ModelNet.unixPathOf:(Ljava/io/FileDescriptor;Z)[B", [.ref d, .int remote] =>
    some (sock d fun n =>
      let of := bif decide (remote = 0#32) then some n else h.sget n "peer"
      let bytes := match of.bind fun m => h.sget m "unixpath" with | some a => h.bytesAt a | none => []
      .ret (some (.ref (.addr (h.newBytes bytes).1))) (h.newBytes bytes).2)
  | "sun/nio/ch/Net.listen:(Ljava/io/FileDescriptor;I)V", [.ref d, .int backlog] =>
    some (sock d fun n =>
      bif h.sstate n == some 1 && (h.sget n "port").isSome && !h.isDgram n then
        .ret none (((h.sset n "state" 2).ssetQueue n []).sset n "backlog" (bif backlog.slt 1#32 then 1 else backlog.toNat))
      else .fail (.unsupported "listen on a socket that is not bound, or is connected"))
  | "sun/nio/ch/Net.connect0:(ZLjava/io/FileDescriptor;Ljava/net/InetAddress;I)I", [.int _, .ref d, .ref ia, .int port] =>
    some (sock d fun n =>
      match inetBytes P h ia with
      | some addr => sockConnect env refl h n addr port.toNat
      | none => .fail .stuck)
  | "sun/nio/ch/Net.shutdown:(Ljava/io/FileDescriptor;I)V", [.ref d, .int how] =>
    some (sock d fun n =>
      let h1 := bif decide (how = 0#32) then h else h.sockEnd n
      -- (input shut down — 0, or 2 with the output —: what the other end has sent and this
      -- end has not read is dropped, and what it writes from now on is lost.  If the
      -- connection to this end is full, its writer waits for room: the system lets it go on
      -- when it likes — at once, after a while —, which the model does not follow.)
      let full := match h.sstate n, h.sget n "peer" with
        | some 3, some m => h.sstate m == some 3 && decide (h.sockSpace m = 0)
        | _, _ => false
      bif decide (how = 1#32) then .ret none h1
      else bif full then .fail (.unsupported "shutting down the input of a connection that is full (when its writer goes on is the system's own)")
      else .ret none (h1.sset n "shutrd" 1))
  | "sun/nio/ch/Net.localPort:(Ljava/io/FileDescriptor;)I", [.ref d] =>
    some (sock d fun n => .ret (some (.int (BitVec.ofNat 32 ((h.sget n "port").getD 0)))) h)
  | "java/net/ModelNet.remotePortOf:(Ljava/io/FileDescriptor;)I", [.ref d] =>
    some (sock d fun n => .ret (some (.int (BitVec.ofNat 32 ((h.sget n "rport").getD 0)))) h)
  -- the address of an end, as bytes: an end without one has the wildcard address of the socket's family
  | "java/net/ModelNet.addressOf:(Ljava/io/FileDescriptor;Z)[B", [.ref d, .int remote] =>
    some (sock d fun n =>
      let any := bif h.sget n "ipv6" == some 1 then List.replicate 16 0 else [0, 0, 0, 0]
      let b := (h.saddr n (bif decide (remote = 0#32) then "addr" else "raddr")).getD any
      .ret (some (.ref (.addr (h.newBytes b).1))) (h.newBytes b).2)
  -- Options.  Which values the system takes is its own (a value it refuses: `unsupported`).
  -- What the program has set is what it gets — as the system keeps it: 0 stays 0, another
  -- value may have been adjusted (the size of a buffer).  Anything else is the system's.
  | "sun/nio/ch/Net.setIntOption0:(Ljava/io/FileDescriptor;ZIIIZ)V", [.ref d, .int _, .int level, .int opt, .int arg, .int _] =>
    some (sock d fun n =>
      let (x, h) := h.answer env "socket option refused" [level.zeroExtend 64, opt.zeroExtend 64, arg.zeroExtend 64]
      bif decide (choice 8 x = 7) then
        .fail (.unsupported "a socket option, or a value for it, that the system refuses")
      else .ret none (h.sset n ("option " ++ toString level.toNat ++ " " ++ toString opt.toNat) arg.toNat))
  | "sun/nio/ch/Net.getIntOption0:(Ljava/io/FileDescriptor;ZII)I", [.ref d, .int _, .int level, .int opt] =>
    some (sock d fun n =>
      match h.sget n ("option " ++ toString level.toNat ++ " " ++ toString opt.toNat) with
      | some v =>
        let (x, h) := h.answer env "socket option kept as" [level.zeroExtend 64, opt.zeroExtend 64, BitVec.ofNat 64 v]
        let x := choice 2147483648 x
        .ret (some (.int (BitVec.ofNat 32 (bif decide (v = 0) || decide (x = 0) then v else x)))) h
      | none =>
        -- (any `int`: an option that is off may read as -1)
        let (x, h) := h.answer env "socket option" [level.zeroExtend 64, opt.zeroExtend 64]
        .ret (some (.int (x.truncate 32))) h)
  -- pollConnect(fd, timeout): has the connection been made (an answer that it was refused:
  -- ConnectException)?  A caller that waits without limit gets the answer; another gets it
  -- if it has come
  | "sun/nio/ch/Net.pollConnect:(Ljava/io/FileDescriptor;J)Z", [.ref d, .long timeout] =>
    some (sock d fun n =>
      let h1 := h.connectAnswer env n (timeout.slt 0#64)
      match h1.sget n "connecting" with
      | some k =>
        bif decide (k = 3) then .ret (boolVal true) (h1.sdel n "connecting")
        else bif decide (k = 4) then throwNet refl "connectException" (utf16 "Connection refused") (h1.sdel n "connecting")
        else .ret (boolVal false) h1
      | none => .ret (boolVal (h1.sstate n == some 3 || h1.sstate n == some 4)) h1)
  -- how many bytes can be read now: those that have arrived (a look)
  | "sun/nio/ch/Net.available:(Ljava/io/FileDescriptor;)I", [.ref d] =>
    some (sock d fun n =>
      let h1 := h.sockArrive env n false
      match h1.fdState n with
      | some (_, _, pos, data) => .ret (some (.int (BitVec.ofNat 32 (min (h1.arrived n) data.size - pos)))) h1
      | none => .fail .stuck)
  -- IOUtil.makePipe(blocking): a pipe; the descriptor to read from in the upper half of the
  -- result, the one to write to in the lower.  (In the model: two ends as of a connection.)
  | "sun/nio/ch/IOUtil.makePipe:(Z)J", [.int blocking] =>
    let r := h.sockNew false
    let w := r.2.sockNew false
    let h1 := ((((((w.2.sset r.1 "state" 3).sset r.1 "peer" w.1).sset w.1 "state" 3).sset w.1 "peer" r.1).sset r.1 "immediate" 1).sset w.1 "immediate" 1).sset w.1
      "pipe" 1
    let h2 := bif decide (blocking = 0#32) then (h1.sset r.1 "nonblocking" 1).sset w.1 "nonblocking" 1 else h1
    -- (what the pipe holds: the system's)
    let c := bufferCapacity env h2
    let h3 := c.2.sset r.1 "capacity" c.1
    some (.ret (some (.long (BitVec.ofNat 64 (r.1 * 4294967296 + w.1)))) h3)
  -- write1(fd, b): one byte into the pipe (-2, `IOStatus.UNAVAILABLE`, if it is full)
  | "sun/nio/ch/IOUtil.write1:(IB)I", [.int fd, .int b] =>
    (match h.sget fd.toNat "peer" with
     | some m =>
       (match h.fdState m with
        | some (_, dc, _, d) =>
          bif decide (h.sockSpace fd.toNat = 0) then some (.ret (some (.int (-2#32))) h)
          else some (.ret (some (.int 1#32)) (h.put dc (.iarr .byte (d.push (b.signExtend 32)))))
        | none => some (.fail .stuck))
     | none => some (.fail (.unsupported "a descriptor that is no socket of the model")))
  -- drain(fd): everything that is in the pipe is read and thrown away; was there anything?
  | "sun/nio/ch/IOUtil.drain:(I)Z", [.int fd] =>
    (match h.fdState fd.toNat with
     | some (pc, _, pos, d) => some (.ret (boolVal (decide (pos < d.size))) (h.setPosition pc d.size))
     | none => some (.fail (.unsupported "a descriptor that is no socket of the model")))
  | "sun/nio/ch/IOUtil.drain1:(I)I", [.int fd] =>
    (match h.fdState fd.toNat with
     | some (pc, _, pos, d) =>
       bif decide (pos < d.size) then some (.ret (some (.int 1#32)) (h.setPosition pc (pos + 1))) else some (.ret (some (.int 0#32)) h)
     | none => some (.fail (.unsupported "a descriptor that is no socket of the model")))
  | "sun/nio/ch/PollSelectorImpl.poll:(JII)I", _ =>
    some (.fail (.unsupported "waiting for sockets (needs the machine with threads)"))
  -- kqueue, the selector of macOS and the BSDs.  How `sun.nio.ch.KQueue` is to read an event
  -- record (see `kqueueAnswer`):
  | "sun/nio/ch/KQueue.keventSize:()I", [] => some (.ret (some (.int 32#32)) h)
  | "sun/nio/ch/KQueue.identOffset:()I", [] => some (.ret (some (.int 0#32)) h)
  | "sun/nio/ch/KQueue.filterOffset:()I", [] => some (.ret (some (.int 8#32)) h)
  | "sun/nio/ch/KQueue.flagsOffset:()I", [] => some (.ret (some (.int 10#32)) h)
  -- create(): a descriptor that is no socket (state 7), with a list of registrations
  | "sun/nio/ch/KQueue.create:()I", [] =>
    some (.ret (some (.int (BitVec.ofNat 32 (h.sockNew false).1))) ((h.sockNew false).2.sset (h.sockNew false).1 "state" 7))
  -- register(kqfd, fd, filter, flags): add (flag 1; with flag 16 for one event only) or
  -- delete (flag 2) the registration of a descriptor for reading (filter -1) or writing
  -- (-2); 0, or the system's number for "no such registration" (2)
  | "sun/nio/ch/KQueue.register:(IIII)I", [.int kq, .int fd, .int filter, .int flags] =>
    bif !(h.sstate kq.toNat == some 7) then some (.fail (.unsupported "a descriptor that is no kqueue of the model"))
    else bif !(decide (filter = -1#32) || decide (filter = -2#32)) || !decide (flags.toNat / 32 = 0) then
      some (.fail (.unsupported "a registration with a kqueue for other events than reading and writing, or with other flags than add, delete and one-shot"))
    else
      let w := bif decide (filter = -2#32) then 1 else 0
      let cur := h.slist kq.toNat "registered"
      let others := cur.filter fun k => !(decide (k / 4 = fd.toNat) && decide (k % 2 = w))
      bif decide (flags.toNat % 2 = 1) then
        some (.ret (some (.int 0#32))
          (h.ssetList kq.toNat "registered" (others ++ [4 * fd.toNat + (bif decide (flags.toNat / 16 % 2 = 1) then 2 else 0) + w])))
      else bif decide (flags.toNat / 2 % 2 = 1) then
        some (.ret (some (.int (bif decide (others.length = cur.length) then 2#32 else 0#32))) (h.ssetList kq.toNat "registered" others))
      else some (.fail (.unsupported "a registration with a kqueue that neither adds nor deletes"))
  | "sun/nio/ch/KQueue.poll:(IJIJ)I", _ =>
    some (.fail (.unsupported "waiting for sockets (needs the machine with threads)"))
  -- checkConnect(fd) of an asynchronous channel, called when the socket has become writable:
  -- the answer to the connection it was making (a refusal: ConnectException)
  | "sun/nio/ch/UnixAsynchronousSocketChannelImpl.checkConnect:(I)V", [.int fd] =>
    bif !(h.sstate fd.toNat).isSome then some (.fail (.unsupported "a descriptor that is no socket of the model"))
    else
      (match (h.connectAnswer env fd.toNat true).sget fd.toNat "connecting" with
       | some k =>
         bif decide (k = 4) then
           some (throwNet refl "connectException" (utf16 "Connection refused") ((h.connectAnswer env fd.toNat true).sdel fd.toNat "connecting"))
         else some (.ret none ((h.connectAnswer env fd.toNat true).sdel fd.toNat "connecting"))
       | none => some (.ret none h))
  -- (accept, read and poll may have to wait for another thread)
  | "java/net/ModelNet.accept0:(Ljava/io/FileDescriptor;Ljava/io/FileDescriptor;)I", _ =>
    some (.fail (.unsupported "accept on a socket (needs the machine with threads)"))
  | "sun/nio/ch/SocketDispatcher.read0:(Ljava/io/FileDescriptor;JI)I", _ =>
    some (.fail (.unsupported "reading from a socket (needs the machine with threads)"))
  | "sun/nio/ch/Net.poll:(Ljava/io/FileDescriptor;IJ)I", _ =>
    some (.fail (.unsupported "waiting for a socket (needs the machine with threads)"))
  -- (a write may have to wait for room, which another thread makes by reading)
  | "sun/nio/ch/SocketDispatcher.write0:(Ljava/io/FileDescriptor;JI)I", _ =>
    some (.fail (.unsupported "writing to a socket (needs the machine with threads)"))
  | "sun/nio/ch/SocketDispatcher.writev0:(Ljava/io/FileDescriptor;JI)J", _ =>
    some (.fail (.unsupported "writing to a socket (needs the machine with threads)"))
  | "sun/nio/ch/Net.sendOOB:(Ljava/io/FileDescriptor;B)I", _ =>
    some (.fail (.unsupported "writing to a socket (needs the machine with threads)"))
  | "sun/nio/ch/SocketDispatcher.readv0:(Ljava/io/FileDescriptor;JI)J", _ =>
    some (.fail (.unsupported "reading from a socket (needs the machine with threads)"))
  -- Datagram sockets.  How `NativeSocketAddress` is to lay out an address in memory (see
  -- `sockaddrAt`):
  | "sun/nio/ch/NativeSocketAddress.AFINET:()I", [] => some (.ret (some (.int 2#32)) h)
  | "sun/nio/ch/NativeSocketAddress.AFINET6:()I", [] => some (.ret (some (.int 30#32)) h)
  | "sun/nio/ch/NativeSocketAddress.sizeofSockAddr4:()I", [] => some (.ret (some (.int 16#32)) h)
  | "sun/nio/ch/NativeSocketAddress.sizeofSockAddr6:()I", [] => some (.ret (some (.int 28#32)) h)
  | "sun/nio/ch/NativeSocketAddress.sizeofFamily:()I", [] => some (.ret (some (.int 1#32)) h)
  | "sun/nio/ch/NativeSocketAddress.offsetFamily:()I", [] => some (.ret (some (.int 1#32)) h)
  | "sun/nio/ch/NativeSocketAddress.offsetSin4Port:()I", [] => some (.ret (some (.int 2#32)) h)
  | "sun/nio/ch/NativeSocketAddress.offsetSin4Addr:()I", [] => some (.ret (some (.int 4#32)) h)
  | "sun/nio/ch/NativeSocketAddress.offsetSin6Port:()I", [] => some (.ret (some (.int 2#32)) h)
  | "sun/nio/ch/NativeSocketAddress.offsetSin6Addr:()I", [] => some (.ret (some (.int 8#32)) h)
  | "sun/nio/ch/NativeSocketAddress.offsetSin6ScopeId:()I", [] => some (.ret (some (.int 24#32)) h)
  | "sun/nio/ch/NativeSocketAddress.offsetSin6FlowInfo:()I", [] => some (.ret (some (.int 4#32)) h)
  -- send0(fd, address, len, targetAddress, targetAddressLen): one datagram to the address in
  -- memory at `targetAddress`
  | "sun/nio/ch/DatagramChannelImpl.send0:(Ljava/io/FileDescriptor;JIJI)I", [.ref d, .long addr, .int len, .long target, .int _] =>
    some (dgram d fun n =>
      match sockaddrAt h target.toNat, h.gather [(addr.toNat, len.toNat)] with
      | some (dst, port), some bytes => dgramSend env refl h n dst port bytes false (throwNet refl "socketException")
      | _, _ => .fail .stuck)
  -- write0, writev0: one datagram to the socket's peer
  | "sun/nio/ch/DatagramDispatcher.write0:(Ljava/io/FileDescriptor;JI)I", [.ref d, .long addr, .int len] =>
    some (dgram d fun n =>
      match h.saddr n "raddr", h.sget n "rport", h.gather [(addr.toNat, len.toNat)] with
      | some dst, some port, some bytes => dgramSend env refl h n (canonAddr dst) port bytes false (throwNamed refl "ioException")
      | none, _, _ | _, none, _ => .fail (.unsupported "writing to a datagram socket that is not connected")
      | _, _, none => .fail .stuck)
  | "sun/nio/ch/DatagramDispatcher.writev0:(Ljava/io/FileDescriptor;JI)J", [.ref d, .long addr, .int len] =>
    some (dgram d fun n =>
      match h.saddr n "raddr", h.sget n "rport", (iovecs h addr.toNat len.toNat).bind h.gather with
      | some dst, some port, some bytes => dgramSend env refl h n (canonAddr dst) port bytes true (throwNamed refl "ioException")
      | none, _, _ | _, none, _ => .fail (.unsupported "writing to a datagram socket that is not connected")
      | _, _, none => .fail .stuck)
  -- (receiving may have to wait for another thread)
  | "sun/nio/ch/DatagramChannelImpl.receive0:(Ljava/io/FileDescriptor;JIJZ)I", _ =>
    some (.fail (.unsupported "receiving a datagram (needs the machine with threads)"))
  | "sun/nio/ch/DatagramDispatcher.read0:(Ljava/io/FileDescriptor;JI)I", _ =>
    some (.fail (.unsupported "receiving a datagram (needs the machine with threads)"))
  | "sun/nio/ch/DatagramDispatcher.readv0:(Ljava/io/FileDescriptor;JI)J", _ =>
    some (.fail (.unsupported "receiving a datagram (needs the machine with threads)"))
  -- disconnect0(fd, isIPv6): the socket has no peer any more.  What local address it has then
  -- is the system's way: the one it had while it was connected (0), the one it had before
  -- (1), or none and no port (2); the JDK looks, and repairs the socket if it has to
  | "sun/nio/ch/DatagramChannelImpl.disconnect0:(Ljava/io/FileDescriptor;Z)V", [.ref d, .int _] =>
    some (dgram d fun n =>
      let h1 := ((h.sdel n "rport").sdel n "raddr").sdel n "unreachable"
      let (x, h2) := h1.answer env "address after disconnect" []
      let x := choice 3 x
      bif decide (x = 0) then .ret none (h2.sdel n "addr before")
      else bif decide (x = 1) then
        .ret none ((match h2.sget n "addr before" with | some a => h2.sset n "addr" a | none => h2).sdel n "addr before")
      else .ret none (((h2.sdel n "addr before").sdel n "addr").sdel n "port"))
  -- dup0(fd1, fd2) (`dup2`): the socket of `fd2` is closed, and `fd2` is from now on a
  -- descriptor of the socket of `fd1` — which, in the model, `fd1` then is no more: the JDK
  -- closes it at once (DatagramChannelImpl.repairSocket)
  | "sun/nio/ch/DatagramDispatcher.dup0:(Ljava/io/FileDescriptor;Ljava/io/FileDescriptor;)V", [.ref d1, .ref d2] =>
    some (dgram d1 fun n1 => dgram d2 fun n2 =>
      bif decide (n1 = n2) then .ret none h
      else
        .ret none ({ h with socks := (n2, h.srec n1) :: h.socks.filter fun e => !decide (e.1 = n2) }.sset n1 "state" 6))
  -- groups: joining and leaving, blocking a sender and letting it in again; the interface by
  -- one of its IPv4 addresses (joinOrDrop4) or by its index (joinOrDrop6)
  | "sun/nio/ch/Net.joinOrDrop4:(ZLjava/io/FileDescriptor;III)I", [.int join, .ref d, .int group, .int interf, .int source] =>
    some (dgram d fun n =>
      groupChange env h n (!decide (join = 0#32)) "members" (be32 group.toNat) 4 interf.toNat
        (bif decide (source = 0#32) then [] else be32 source.toNat))
  | "sun/nio/ch/Net.blockOrUnblock4:(ZLjava/io/FileDescriptor;III)I", [.int block, .ref d, .int group, .int interf, .int source] =>
    some (dgram d fun n =>
      groupChange env h n (!decide (block = 0#32)) "blocked" (be32 group.toNat) 4 interf.toNat (be32 source.toNat))
  | "sun/nio/ch/Net.joinOrDrop6:(ZLjava/io/FileDescriptor;[BI[B)I", [.int join, .ref d, .ref (.addr g), .int index, .ref src] =>
    some (dgram d fun n =>
      groupChange env h n (!decide (join = 0#32)) "members" (h.bytesAt g) 6 index.toNat
        (match src with | .addr sa => h.bytesAt sa | .null => []))
  | "sun/nio/ch/Net.blockOrUnblock6:(ZLjava/io/FileDescriptor;[BI[B)I", [.int block, .ref d, .ref (.addr g), .int index, .ref (.addr sa)] =>
    some (dgram d fun n =>
      groupChange env h n (!decide (block = 0#32)) "blocked" (h.bytesAt g) 6 index.toNat (h.bytesAt sa))
  -- the interface for datagrams to groups: what the program has set; 0 (the system's choice)
  -- if it has set none
  | "sun/nio/ch/Net.setInterface4:(Ljava/io/FileDescriptor;I)V", [.ref d, .int v] =>
    some (dgram d fun n => .ret none (h.sset n "interface4" v.toNat))
  | "sun/nio/ch/Net.getInterface4:(Ljava/io/FileDescriptor;)I", [.ref d] =>
    some (dgram d fun n => .ret (some (.int (BitVec.ofNat 32 ((h.sget n "interface4").getD 0)))) h)
  | "sun/nio/ch/Net.setInterface6:(Ljava/io/FileDescriptor;I)V", [.ref d, .int v] =>
    some (dgram d fun n => .ret none (h.sset n "interface6" v.toNat))
  | "sun/nio/ch/Net.getInterface6:(Ljava/io/FileDescriptor;)I", [.ref d] =>
    some (dgram d fun n => .ret (some (.int (BitVec.ofNat 32 ((h.sget n "interface6").getD 0)))) h)
  | "sun/nio/ch/UnixDispatcher.close0:(Ljava/io/FileDescriptor;)V", [.ref d] =>
    some (match fdNum P h d with
          | some n => .ret none (bif (h.sstate n).isSome then h.sockClose env n else h)
          | none => .ret none h)
  -- preClose0: threads that wait on the socket give up (the JDK then closes it)
  | "sun/nio/ch/UnixDispatcher.preClose0:(Ljava/io/FileDescriptor;)V", [.ref d] =>
    some (match fdNum P h d with
          | some n => .ret none (bif (h.sstate n).isSome then h.sset n "preclosed" 1 else h)
          | none => .ret none h)
  -- the values of poll's events (the same on the systems the JDK runs on)
  | "sun/nio/ch/Net.pollinValue:()S", [] => some (.ret (some (.int 1#32)) h)
  | "sun/nio/ch/Net.polloutValue:()S", [] => some (.ret (some (.int 4#32)) h)
  | "sun/nio/ch/Net.pollerrValue:()S", [] => some (.ret (some (.int 8#32)) h)
  | "sun/nio/ch/Net.pollhupValue:()S", [] => some (.ret (some (.int 16#32)) h)
  | "sun/nio/ch/Net.pollnvalValue:()S", [] => some (.ret (some (.int 32#32)) h)
  | "sun/nio/ch/Net.pollconnValue:()S", [] => some (.ret (some (.int 4#32)) h)
  -- what the system can do: the environment's
  | "sun/nio/ch/Net.isIPv6Available0:()Z", [] =>
    let (x, h) := h.answer env "IPv6 supported" []
    some (.ret (boolVal (agrees x)) h)
  | "sun/nio/ch/Net.isReusePortAvailable0:()Z", [] =>
    let (x, h) := h.answer env "reuse port" []
    some (.ret (boolVal (agrees x)) h)
  | "sun/nio/ch/Net.isExclusiveBindAvailable:()I", [] => some (.ret (some (.int (-1#32))) h)
  | "sun/nio/ch/Net.shouldShutdownWriteBeforeClose0:()Z", [] => some (.ret (boolVal false) h)
  | "sun/nio/ch/Net.shouldSetBothIPv4AndIPv6Options0:()Z", [] =>
    let (x, h) := h.answer env "both IP options" []
    some (.ret (boolVal (!agrees x)) h)
  | "sun/nio/ch/Net.canIPv6SocketJoinIPv4Group0:()Z", [] =>
    let (x, h) := h.answer env "IPv6 socket joins IPv4 group" []
    some (.ret (boolVal (!agrees x)) h)
  | "sun/nio/ch/Net.canJoin6WithIPv4Group0:()Z", [] =>
    let (x, h) := h.answer env "IPv6 join with IPv4 group" []
    some (.ret (boolVal (!agrees x)) h)
  | "sun/nio/ch/Net.canUseIPv6OptionsWithIPv4LocalAddress0:()Z", [] =>
    let (x, h) := h.answer env "IPv6 options with IPv4 address" []
    some (.ret (boolVal (!agrees x)) h)
  -- the fields of the objects the networking code makes, by name (JNI), and a new object
  | "java/net/ModelNet.get:(Ljava/lang/Object;Ljava/lang/String;)Ljava/lang/Object;", [.ref (.addr a), .ref (.addr f)] =>
    (match (h.strUnits? f).bind fun us => h.field? P a (String.ofList (us.map Char.ofNat)) with
     | some (.ref r) => some (.ret (some (.ref r)) h)
     | _ => some (.fail .stuck))
  | "java/net/ModelNet.set:(Ljava/lang/Object;Ljava/lang/String;Ljava/lang/Object;)V", [.ref (.addr a), .ref (.addr f), .ref v] =>
    (match h.strUnits? f with
     | some us => some (.ret none (h.setFieldOf P a (String.ofList (us.map Char.ofNat)) (.ref v)))
     | none => some (.fail .stuck))
  | "java/net/ModelNet.setInt:(Ljava/lang/Object;Ljava/lang/String;I)V", [.ref (.addr a), .ref (.addr f), .int v] =>
    (match h.strUnits? f with
     | some us => some (.ret none (h.setFieldOf P a (String.ofList (us.map Char.ofNat)) (.int v)))
     | none => some (.fail .stuck))
  | "java/net/ModelNet.allocate:(Ljava/lang/Class;)Ljava/lang/Object;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match P c with
        | some C => some (.ret (some (.ref (.addr h.size))) (h.alloc (.obj c C.fields)))
        | none => some (.fail .stuck))
     | _ => some (.fail .stuck))
  -- the machine's network interfaces: the environment's description, if it is well formed
  -- (`ModelNet.interfaces` says how it reads); otherwise none
  | "java/net/ModelNet.interfaces:()[I", [] =>
    let (d, h) := match h.answerText env "network interfaces" [] with | (.ok ds, h) => (ds, h) | (.error _, h) => ([0], h)
    let d := bif interfacesOk d then d else [0]
    some (.ret (some (.ref (.addr h.size))) (h.alloc (.iarr .int (d.map fun x => BitVec.ofNat 32 x).toArray)))
  -- is the address one of an interface of this machine?  is the interface up, the loopback
  -- interface, one that can send to groups, a point-to-point link?  the environment's
  | "java/net/NetworkInterface.boundInetAddress0:(Ljava/net/InetAddress;)Z", [.ref ia] =>
    let (x, h) := h.answer env "address of an interface" (((inetBytes P h ia).getD []).map (BitVec.ofNat 64))
    some (.ret (boolVal (agrees x)) h)
  | "java/net/NetworkInterface.isUp0:(Ljava/lang/String;I)Z", [.ref _, .int i] =>
    let (x, h) := h.answer env "interface is up" [i.zeroExtend 64]
    some (.ret (boolVal (agrees x)) h)
  | "java/net/NetworkInterface.isLoopback0:(Ljava/lang/String;I)Z", [.ref _, .int i] =>
    let (x, h) := h.answer env "interface is loopback" [i.zeroExtend 64]
    some (.ret (boolVal (agrees x)) h)
  | "java/net/NetworkInterface.supportsMulticast0:(Ljava/lang/String;I)Z", [.ref _, .int i] =>
    let (x, h) := h.answer env "interface has multicast" [i.zeroExtend 64]
    some (.ret (boolVal (agrees x)) h)
  | "java/net/NetworkInterface.isP2P0:(Ljava/lang/String;I)Z", [.ref _, .int i] =>
    let (x, h) := h.answer env "interface is point to point" [i.zeroExtend 64]
    some (.ret (boolVal (!agrees x)) h)
  -- the largest packet of an interface, and its hardware address — six bytes that are not all
  -- zero, or none (the loopback interface has none): the environment's
  | "java/net/NetworkInterface.getMTU0:(Ljava/lang/String;I)I", [.ref _, .int i] =>
    let (x, h) := h.answer env "interface MTU" [i.zeroExtend 64]
    some (.ret (some (.int (BitVec.ofNat 32 (choice 2147483648 x)))) h)
  | "java/net/NetworkInterface.getMacAddr0:([BLjava/lang/String;I)[B", [.ref _, .ref _, .int i] =>
    (match h.answerText env "hardware address of interface" [i.toNat] with
     | (.ok bs, h) =>
       bif decide (bs.length = 6) && bs.all (fun b => decide (b < 256)) && !isAnyAddr bs then
         let made := h.newBytes bs
         some (.ret (some (.ref (.addr made.1))) made.2)
       else some (.ret (some (.ref .null)) h)
     | (.error _, h) => some (.ret (some (.ref .null)) h))
  -- the resolver: the addresses of a host, as the environment gives them (lengths and bytes:
  -- 4, b, b, b, b, 16, b, ...), of the families the lookup asks for (1 IPv4, 2 IPv6)
  | "java/net/ModelNet.addressesOf:(Ljava/lang/String;I)[[B", [.ref (.addr host), .int ch] =>
    (match h.strUnits? host with
     | some us =>
       let split := fun (bs : List Nat) =>
         (List.range 8).foldl (fun (acc : List (List Nat) × List Nat) _ =>
           match acc.2 with
           | n :: rest =>
             bif (decide (n = 4) || decide (n = 16)) && decide (n ≤ rest.length) then (acc.1 ++ [rest.take n], rest.drop n) else (acc.1, [])
           | [] => acc) ([], bs)
       let (found, h) := match h.answerText env "host addresses" us with
         | (.ok bs, h) => (((split (bs.map (· % 256))).1).filter fun (a : List Nat) =>
             bif a.length == 4 then decide (ch.toNat % 2 = 1) else decide (ch.toNat / 2 % 2 = 1), h)
         | (.error _, h) => ([], h)
       bif found.isEmpty then
         -- (the message is the resolver's own text)
         (match refl.classNamed "java/net/ModelNet" with
          | some b =>
            (match refl.declared b "unknownHost:(Ljava/lang/String;)V" with
             | some g => some (.call (.static b g) [.ref (.addr h.size)] (h.alloc (.opaque "the resolver's message for a host it does not know")))
             | none => some (.fail (.unsupported "an exception the model cannot throw (unknownHost)")))
          | none => some (.fail (.unsupported "an exception the model cannot throw (unknownHost)")))
       else
         let made := found.foldl (fun (acc : Array Ref × Heap) a => (acc.1.push (.addr (acc.2.newBytes a).1), (acc.2.newBytes a).2)) (#[], h)
         some (.ret (some (.ref (.addr made.2.size))) (made.2.alloc (.rarr (.arr (.prim .byte)) made.1)))
     | none => some (.fail .stuck))
  | _, _ => none

/-- The native methods of `sun.nio.fs` and `sun.nio.ch` for files. -/
def nioCall (env : Env) (refl : Meta) (P : ClassTable) (key : String) (args : List Value) (h : Heap) : Option NativeResult :=
  let cwd := utf16 env.cwd
  -- the path a native method is given (`last`: with a link at its end followed): links without
  -- end are the system's error ELOOP, whatever the call; a name the model cannot resolve
  -- (`Heap.fsSpell`) is said to be one
  let resolved := fun (a : I64) (last : Bool) (k : List Nat → NativeResult) =>
    (cstring h a.toNat).map fun bs =>
      match h.fsPath env.volumeFolds cwd (utf16OfUtf8 bs) last with
      | .ok p => k p
      | .error true => throwUnix refl "ELOOP" h
      | .error false => unclearName
  -- (`stat0` and `access0` answer with the number of the error)
  let resolvedNo := fun (a : I64) (k : List Nat → NativeResult) =>
    (cstring h a.toNat).map fun bs =>
      match h.fsPath env.volumeFolds cwd (utf16OfUtf8 bs) true, unixConst refl "ELOOP" with
      | .ok p, _ => k p
      | .error true, some n => .ret (some (.int (BitVec.ofNat 32 n))) h
      | .error true, none => .fail (.unsupported "an error of the operating system whose number the program does not have")
      | .error false, _ => unclearName
  match key, args with
  -- what the operating system can do (that of the JDK the program has the classes of, macOS):
  -- the calls by an open directory (`openat`: 2), attributes of the user's own (8), the time a
  -- file was made (65536); and `fchmodat` for a link itself
  | "sun/nio/fs/UnixNativeDispatcher.init:()I", [] => some (.ret (some (.int 65546#32)) h)
  | "sun/nio/fs/UnixNativeDispatcher.fchmodatNoFollowSupported0:()Z", [] => some (.ret (boolVal true) h)
  | "sun/nio/fs/UnixNativeDispatcher.getcwd:()[B", [] =>
    some (.ret (some (.ref (.addr (h.newBytes (utf8Of cwd)).1))) (h.newBytes (utf8Of cwd)).2)
  | "sun/nio/fs/UnixNativeDispatcher.strerror:(I)[B", [.int n] =>
    some (.ret (some (.ref (.addr (h.newBytes (utf8Of (utf16 (unixErrorText refl n.toNat)))).1)))
      (h.newBytes (utf8Of (utf16 (unixErrorText refl n.toNat)))).2)
  -- stat0 answers with the error number, 0 for none; lstat0 (which does not follow a link at
  -- the end of the name) and fstat0 throw
  | "sun/nio/fs/UnixNativeDispatcher.stat0:(JLsun/nio/fs/UnixFileAttributes;)I", [.long pa, .ref (.addr attrs)] =>
    resolvedNo pa fun p =>
      match statPath env P h p attrs with
      | .ok h' => .ret (some (.int 0#32)) h'
      | .error (e, h') =>
        (match unixConst refl e with
         | some n => .ret (some (.int (BitVec.ofNat 32 n))) h'
         | none => .fail (.unsupported "an error of the operating system whose number the program does not have"))
  | "sun/nio/fs/UnixNativeDispatcher.lstat0:(JLsun/nio/fs/UnixFileAttributes;)V", [.long pa, .ref (.addr attrs)] =>
    resolved pa false fun p =>
      match h.fsLink p with
      -- (a link of the program's: its size is the length of what it points to)
      | some target => .ret none (h.statInto env P attrs p .other target.length 0 true)
      | none =>
        match statPath env P h p attrs with
        | .ok h' => .ret none h'
        | .error (e, h') => throwUnix refl e h'
  | "sun/nio/fs/UnixNativeDispatcher.fstat0:(ILsun/nio/fs/UnixFileAttributes;)V", [.int fd, .ref (.addr attrs)] =>
    (match h.fdState fd.toNat, h.fdDir fd.toNat with
     -- (a file, under a name the program has for it, if it has one left: permissions go by the name)
     | some (_, dc, _, d), _ => some (.ret none (h.statInto env P attrs ((h.fdName dc).getD []) .file d.size dc))
     | none, some (c :: cs) => some (.ret none (h.statInto env P attrs (c :: cs) .dir 0))
     | none, some [] => some noDirectory
     | none, none => some (.fail (.unsupported "a descriptor the model has no record of")))
  -- fstatat0(dfd, path, flag, attrs): `stat` of a name in an open directory, or `lstat`
  -- (flag `AT_SYMLINK_NOFOLLOW`)
  | "sun/nio/fs/UnixNativeDispatcher.fstatat0:(IJILsun/nio/fs/UnixFileAttributes;)V", [.int dfd, .long pa, .int flag, .ref (.addr attrs)] =>
    (dirPath env.volumeFolds h dfd pa (decide (flag = 0#32))).map fun r =>
      match r with
      | .error e => dirError refl h e
      | .ok p =>
        match (bif decide (flag = 0#32) then none else h.fsLink p) with
        | some target => .ret none (h.statInto env P attrs p .other target.length 0 true)
        | none =>
          match statPath env P h p attrs with
          | .ok h' => .ret none h'
          | .error (e, h') => throwUnix refl e h'
  -- access0(path, mode): the error number, 0 for none.  Whether something is there is the
  -- model's (mode 0); whether the program may read, write or execute it is the environment's.
  | "sun/nio/fs/UnixNativeDispatcher.access0:(JI)I", [.long pa, .int mode] =>
    resolvedNo pa fun p =>
      match h.fsKind env p with
      | (.absent, h1) =>
        (match unixConst refl "ENOENT" with
         | some n => .ret (some (.int (BitVec.ofNat 32 n))) h1
         | none => .fail (.unsupported "an error of the operating system whose number the program does not have"))
      | (_, h1) =>
        let ok := bif decide (mode = 0#32) then (true, h1) else h1.fsAccess env p mode.toNat
        bif ok.1 then
          .ret (some (.int 0#32)) ok.2
        else
          (match unixConst refl "EACCES" with
           | some n => .ret (some (.int (BitVec.ofNat 32 n))) ok.2
           | none => .fail (.unsupported "an error of the operating system whose number the program does not have"))
  -- chmod0(path, mode): the permission bits `stat` reports from now on
  | "sun/nio/fs/UnixNativeDispatcher.chmod0:(JI)V", [.long pa, .int mode] =>
    resolved pa true fun p =>
      match h.fsKind env p with
      | (.absent, h1) => throwUnix refl "ENOENT" h1
      | (_, h1) => .ret none (h1.fsSetMode p mode.toNat)
  -- fchmod0(fd, mode): of an open file — its permissions go by its names — or directory
  | "sun/nio/fs/UnixNativeDispatcher.fchmod0:(II)V", [.int fd, .int mode] =>
    (match h.fdState fd.toNat, h.fdDir fd.toNat with
     | some (_, dc, _, _), _ =>
       (match h.fdName dc with
        | some p => some (.ret none (h.fsSetMode p mode.toNat))
        | none => some (.fail (.unsupported "the permissions of an open file that has no name left")))
     | none, some (c :: cs) => some (.ret none (h.fsSetMode (c :: cs) mode.toNat))
     | none, some [] => some noDirectory
     | none, none => some (.fail (.unsupported "a descriptor the model has no record of")))
  -- fchmodat0(dfd, path, mode, flag): of a name in an open directory; with the flag
  -- `AT_SYMLINK_NOFOLLOW`, of a link itself
  | "sun/nio/fs/UnixNativeDispatcher.fchmodat0:(IJII)V", [.int dfd, .long pa, .int mode, .int flag] =>
    (dirPath env.volumeFolds h dfd pa (decide (flag = 0#32))).map fun r =>
      match r with
      | .error e => dirError refl h e
      | .ok p =>
        match h.fsKind env p with
        | (.absent, h1) => throwUnix refl "ENOENT" h1
        | (_, h1) => .ret none (h1.fsSetMode p mode.toNat)
  -- link0(existing, new): a second name for a file of the program's — the same contents, the
  -- same permissions under both names (which the file has from now on: the environment's, if
  -- the program had set none).  A directory has no second name (EPERM).
  | "sun/nio/fs/UnixNativeDispatcher.link0:(JJ)V", [.long ea, .long na] =>
    (match linkPathAt env h ea, linkPathAt env h na with
     | some e, some p =>
       some (match h.fsKind env e with
        | (.absent, h1) => throwUnix refl "ENOENT" h1
        | (.dir, h1) => throwUnix refl "EPERM" h1
        | (.file, h1) =>
          (match h1.fsData env e with
           | .ok (a, h2) =>
             (match h2.fsKind env p with
              | (.absent, h3) =>
                (match h3.fsKind env (parentPath p) with
                 | (.dir, h4) =>
                   let (m, h4) := match h4.named.lookup (fsKey "mode" e) with
                     | some m => (m, h4)
                     | none =>
                       (match h4.answerAt env h4.asked "file permissions" (BitVec.ofNat 64 32768 :: e.map (BitVec.ofNat 64)) with
                        | (x, h5) => (choice 512 x, h5))
                   .ret none (((h4.fsRecord p "file" a).fsSetMode e m).ask)
                 | (.absent, h4) => throwUnix refl "ENOENT" h4
                 | (_, h4) => throwUnix refl "ENOTDIR" h4)
              | (_, h3) => throwUnix refl "EEXIST" h3)
           | .error _ => .fail (.unsupported "a second name for a file the program cannot read"))
        | (_, h1) => .fail (.unsupported "a second name for what is neither a file nor a directory"))
     | _, _ => none)
  -- chown0(path, uid, gid), lchown0 (the link itself), fchown0(fd, uid, gid)
  | "sun/nio/fs/UnixNativeDispatcher.chown0:(JII)V", [.long pa, .int uid, .int gid] =>
    resolved pa true fun p =>
      match h.fsKind env p with
      | (.absent, h1) => throwUnix refl "ENOENT" h1
      | (.file, h1) =>
        (match h1.fsData env p with
         | .ok (a, h2) => h2.fsChown env refl a p uid gid
         | .error (_, h2) => h2.fsChown env refl 0 p uid gid)
      | (_, h1) => h1.fsChown env refl 0 p uid gid
  | "sun/nio/fs/UnixNativeDispatcher.lchown0:(JII)V", [.long pa, .int uid, .int gid] =>
    resolved pa false fun p =>
      match h.fsKind env p with
      | (.absent, h1) => throwUnix refl "ENOENT" h1
      | (.file, h1) =>
        (match h1.fsData env p with
         | .ok (a, h2) => h2.fsChown env refl a p uid gid
         | .error (_, h2) => h2.fsChown env refl 0 p uid gid)
      | (_, h1) => h1.fsChown env refl 0 p uid gid
  | "sun/nio/fs/UnixNativeDispatcher.fchown0:(III)V", [.int fd, .int uid, .int gid] =>
    (match h.fdState fd.toNat, h.fdDir fd.toNat with
     | some (_, dc, _, _), _ => some (h.fsChown env refl dc [] uid gid)
     | none, some (c :: cs) => some (h.fsChown env refl 0 (c :: cs) uid gid)
     | none, some [] => some noDirectory
     | none, none => some (.fail (.unsupported "the owner of what is no open file of the program's")))
  -- futimens0(fd, access, modification), utimensat0(dirfd, path, access, modification, flags):
  -- the times of a file, in nanoseconds since 1970, as the JDK gives both (before 1970:
  -- negative, a whole second — `stampGiven`)
  | "sun/nio/fs/UnixNativeDispatcher.futimens0:(IJJ)V", [.int fd, .long access, .long modification] =>
    (match stampGiven access, stampGiven modification with
     | some ta, some tm =>
       (match h.fdState fd.toNat, h.fdDir fd.toNat with
        | some (_, dc, _, _), _ => some (.ret none (h.fsStamp dc [] ta tm))
        | none, some (c :: cs) => some (.ret none (h.fsStamp 0 (c :: cs) ta tm))
        | none, some [] => some noDirectory
        | none, none => some (.fail (.unsupported "the times of what is no open file of the program's")))
     | _, _ => some (.fail (.unsupported "a time of a file before 1970 that is no whole second")))
  -- fsetattrlist0(fd, attribute, modification, access, creation, options) (macOS): the JDK
  -- sets the time of creation with it, in nanoseconds since 1970 (`stampGiven`); `stat`
  -- reports its seconds
  | "sun/nio/fs/BsdNativeDispatcher.fsetattrlist0:(IIJJJJ)V", [.int fd, .int attr, .long _, .long _, .long created, .long _] =>
    (bif !(unixConst refl "ATTR_CMN_CRTIME" == some attr.toNat) then
       some (.fail (.unsupported "setting other attributes of a file than the time of its creation (`fsetattrlist`)"))
     else match stampGiven created with
     | none => some (.fail (.unsupported "a time of a file before 1970 that is no whole second"))
     | some ct =>
       match h.fdState fd.toNat, h.fdDir fd.toNat with
       | some (_, dc, _, _), _ => some (.ret none (h.fsKeep (fsAbout "btime" dc []) ct))
       | none, some (c :: cs) => some (.ret none (h.fsKeep (fsAbout "btime" 0 (c :: cs)) ct))
       | none, some [] => some noDirectory
       | none, none => some (.fail (.unsupported "the times of what is no open file of the program's")))
  | "sun/nio/fs/UnixNativeDispatcher.utimensat0:(IJJJI)V", [.int _, .long pa, .long access, .long modification, .int flags] =>
    (bif decide (flags = 0#32) then pathAt env h pa else linkPathAt env h pa).map fun p =>
      match stampGiven access, stampGiven modification with
      | some ta, some tm =>
        (match h.fsKind env p with
        | (.absent, h1) => throwUnix refl "ENOENT" h1
        | (.file, h1) =>
          (match h1.fsData env p with
           | .ok (a, h2) => .ret none (h2.fsStamp a p ta tm)
           | .error (_, h2) => throwUnix refl "EACCES" h2)
        | (.dir, h1) => .ret none (h1.fsStamp 0 p ta tm)
        -- (a link of the program's, when the call is for the link itself: its own times,
        -- which `lstat` reports)
        | (_, h1) =>
          bif (h1.fsLink p).isSome then .ret none (h1.fsStamp 0 p ta tm)
          else .fail (.unsupported "the times of what is neither a file nor a directory"))
      | _, _ => .fail (.unsupported "a time of a file before 1970 that is no whole second")
  -- Attributes of the user's own on an open file (`fsetxattr`, `fgetxattr`, `fremovexattr`,
  -- `flistxattr`): a name and bytes, kept with the file's contents.  The model has those the
  -- program has set; what a system adds of its own it does not have.
  | "sun/nio/fs/UnixNativeDispatcher.fsetxattr0:(IJJI)V", [.int fd, .long na, .long va, .int len] =>
    (match h.xattrOf fd.toNat, cstring h na.toNat with
     | some pre, some name =>
       some (match (bif decide (len = 0#32) then some [] else (byteLoc h .null va.toNat).bind fun l => h.readBytes l.1 l.2 len.toNat) with
        | some value => .ret none ((h.newBytes value).2.fsKeep (xattrKey pre name) (h.newBytes value).1)
        | none => unsafeOutside)
     | _, _ => none)
  | "sun/nio/fs/UnixNativeDispatcher.fgetxattr0:(IJJI)I", [.int fd, .long na, .long va, .int len] =>
    (match h.xattrOf fd.toNat, cstring h na.toNat with
     | some pre, some name =>
       some (match h.named.lookup (xattrKey pre name) with
        | some a =>
          bif decide (len = 0#32) then .ret (some (.int (BitVec.ofNat 32 (h.bytesAt a).length))) h
          else bif decide (len.toNat < (h.bytesAt a).length) then throwUnix refl "ERANGE" h
          else
            (match (byteLoc h .null va.toNat).bind fun l => h.writeBytes l.1 l.2 (h.bytesAt a) with
             | some h' => .ret (some (.int (BitVec.ofNat 32 (h.bytesAt a).length))) h'
             | none => unsafeOutside)
        | none => throwUnix refl "XATTR_NOT_FOUND" h)
     | _, _ => none)
  | "sun/nio/fs/UnixNativeDispatcher.fremovexattr0:(IJ)V", [.int fd, .long na] =>
    (match h.xattrOf fd.toNat, cstring h na.toNat with
     | some pre, some name =>
       some (bif (h.named.lookup (xattrKey pre name)).isSome then .ret none (h.fsForget (xattrKey pre name))
             else throwUnix refl "XATTR_NOT_FOUND" h)
     | _, _ => none)
  -- (the names, each with a NUL after it, in the order in which the program set them)
  | "sun/nio/fs/UnixNativeDispatcher.flistxattr:(IJI)I", [.int fd, .long la, .int size] =>
    (match h.xattrOf fd.toNat with
     | some pre =>
       let names := (h.named.filter fun e => e.1.startsWith pre).reverse.flatMap fun e =>
         ((e.1.drop pre.length).toString.toList.map Char.toNat) ++ [0]
       some (bif decide (size = 0#32) then .ret (some (.int (BitVec.ofNat 32 names.length))) h
             else bif decide (size.toNat < names.length) then throwUnix refl "ERANGE" h
             else
               (match (byteLoc h .null la.toNat).bind fun l => h.writeBytes l.1 l.2 names with
                | some h' => .ret (some (.int (BitVec.ofNat 32 names.length))) h'
                | none => unsafeOutside))
     | none => none)
  -- open0(path, flags, mode): a new descriptor; openat0(dfd, path, flags, mode): the name is
  -- one in the open directory `dfd`
  | "sun/nio/fs/UnixNativeDispatcher.open0:(JII)I", [.long pa, .int flags, .int mode] =>
    -- (links without end: the system's error, with or without O_NOFOLLOW; a name the model
    -- cannot resolve: said to be one)
    bif ((cstring h pa.toNat).map fun bs => match h.fsPath env.volumeFolds cwd (utf16OfUtf8 bs) true with | .error loop => loop | .ok _ => false) == some true then
      some (throwUnix refl "ELOOP" h) else
    bif ((cstring h pa.toNat).map fun bs => match h.fsPath env.volumeFolds cwd (utf16OfUtf8 bs) false with | .error loop => !loop | .ok _ => false) == some true then
      some unclearName else
    openNamed env refl h flags mode.toNat fun last => bif last then pathAt env h pa else linkPathAt env h pa
  | "sun/nio/fs/UnixNativeDispatcher.openat0:(IJII)I", [.int dfd, .long pa, .int flags, .int mode] =>
    (dirPath env.volumeFolds h dfd pa false).bind fun r =>
      match r with
      | .error e => some (dirError refl h e)
      | .ok _ => openNamed env refl h flags mode.toNat fun last => (dirPath env.volumeFolds h dfd pa last).bind fun r' => r'.toOption
  -- (closed, a descriptor on a directory is none of the program's any more)
  | "sun/nio/fs/UnixNativeDispatcher.close0:(I)V", [.int fd] => some (.ret none (h.dirClose fd.toNat))
  | "sun/nio/ch/UnixFileDispatcherImpl.closeIntFD:(I)V", [.int _] => some (.ret none h)
  -- A channel the process was started with (`System.inheritedChannel`: standard input, if it
  -- is a socket — a process that inetd or launchd starts).  The JDK opens /dev/null, looks at
  -- a copy of descriptor 0, and closes the copy if it is no socket: whether it is one is the
  -- environment's, and a process that has one is outside the model.
  | "sun/nio/ch/InheritedChannel.open0:(Ljava/lang/String;I)I", [.ref (.addr name), .int _] =>
    (match h.strUnits? name with
     | some us =>
       bif us == utf16 "/dev/null" then
         some (.ret (some (.int (BitVec.ofNat 32 ((h.alloc (.iarr .byte #[])).fdOpen h.size false false).1)))
           ((h.alloc (.iarr .byte #[])).fdOpen h.size false false).2)
       else some (.fail (.unsupported "InheritedChannel.open0 of another file than /dev/null"))
     | none => some (.fail .stuck))
  | "sun/nio/ch/InheritedChannel.dup:(I)I", [.int fd] =>
    bif decide (fd = 0#32) then
      some (.ret (some (.int (BitVec.ofNat 32 ((h.alloc (.iarr .byte #[])).fdOpen h.size false true).1)))
        ((h.alloc (.iarr .byte #[])).fdOpen h.size false true).2)
    else some (.fail (.unsupported "InheritedChannel.dup of another descriptor than standard input"))
  | "sun/nio/ch/InheritedChannel.soType0:(I)I", [.int _] =>
    let (x, h) := h.answer env "standard input is no socket" []
    some (bif agrees x then .ret (some (.int (-1#32))) h
          else .fail (.unsupported "a process whose standard input is a socket (System.inheritedChannel)"))
  | "sun/nio/ch/InheritedChannel.close0:(I)V", [.int _] => some (.ret none h)
  -- dup(fd): one more descriptor on the same open file (one position for both), or on the
  -- same directory
  | "sun/nio/fs/UnixNativeDispatcher.dup:(I)I", [.int fd] =>
    (match h.fdDir fd.toNat, h.fdState fd.toNat with
     | some p, _ => some (.ret (some (.int (BitVec.ofNat 32 (h.dirOpen p).1))) (h.dirOpen p).2)
     | none, some (pc, dc, _, _) =>
       let key' := "descriptor " ++ toString h.fdNext
       let also := fun (what : String) =>
         bif (h.named.lookup ("descriptor " ++ toString fd.toNat ++ what)).isSome then [(key' ++ what, 0)] else []
       some (.ret (some (.int (BitVec.ofNat 32 h.fdNext)))
         { h with named := (key', pc) :: (key' ++ " data", dc) :: also " append" ++ also " readonly" ++ h.named })
     | none, none => some (.fail (.unsupported "a descriptor the model has no record of")))
  -- mkdir, rmdir, unlink, rename
  -- UTIFileTypeDetector.probe0(extension): the type of content the system (macOS) knows for
  -- the extension of a file's name, or `null`: the environment's
  | "sun/nio/fs/UTIFileTypeDetector.probe0:(Ljava/lang/String;)Ljava/lang/String;", [.ref _, .ref (.addr ext)] =>
    (h.strUnits? ext).map fun us =>
      match h.answerText env "content type of extension" us with
      | (.ok r, h) => .ret (some (.ref (.addr (h.newStringUnits r).1))) (h.newStringUnits r).2
      | (.error _, h) => .ret (some (.ref .null)) h
  -- File stores (BSD, macOS).  getmntonname0(path): where the file system that has the file
  -- is mounted; getfsstat/fsstatEntry/endfsstat: the mounted file systems, one after the
  -- other — the model lists those the program has asked about, each with the device, type and
  -- options the environment gives it; statvfs0: its size.  All of it the environment's.
  | "sun/nio/fs/BsdNativeDispatcher.getmntonname0:(J)[B", [.long pa] =>
    resolved pa true fun p =>
      match h.answerText env "mount point" p with
      | (.ok m, h1) =>
        let h2 := bif (h1.named.lookup (fsKey "mount" m)).isSome then h1 else { h1 with named := h1.named ++ [(fsKey "mount" m, 0)] }
        .ret (some (.ref (.addr (h2.newBytes (utf8Of m)).1))) (h2.newBytes (utf8Of m)).2
      | (.error _, h) => throwUnix refl "ENOENT" h
  | "sun/nio/fs/BsdNativeDispatcher.getfsstat:()J", [] =>
    some (.ret (some (.long (BitVec.ofNat 64 h.size))) (h.alloc (.larr false #[0#64])))
  | "sun/nio/fs/BsdNativeDispatcher.fsstatEntry:(JLsun/nio/fs/UnixMountEntry;)I", [.long it, .ref (.addr entry)] =>
    (match h.get? it.toNat with
     | some (.larr f d) =>
       let mounts := h.named.filterMap fun e =>
         bif e.1.startsWith "mount " then some ((e.1.drop 6).toString.toList.map keyUnit) else none
       (match mounts[(d.getD 0 0#64).toNat]? with
        | some m =>
          let piece := fun (acc : Heap) (x : String × String) =>
            let (bytes, acc) := match acc.answerText env x.2 m with | (.ok r, acc) => (utf8Of r, acc) | (.error _, acc) => ([], acc)
            ((acc.newBytes bytes).2).setFieldOf P entry x.1 (.ref (.addr (acc.newBytes bytes).1))
          let h1 := [("name", "mounted device"), ("fstype", "file system type"), ("opts", "mount options")].foldl piece h
          let h2 := ((h1.newBytes (utf8Of m)).2).setFieldOf P entry "dir" (.ref (.addr (h1.newBytes (utf8Of m)).1))
          let (dev, h2) := h2.answerAt env 0 "file device" []
          let h3 := h2.setFieldOf P entry "dev" (.long (lowBits 32 dev))
          some (.ret (some (.int 0#32)) (h3.put it.toNat (.larr f #[(d.getD 0 0#64) + 1#64])))
        | none => some (.ret (some (.int (-1 : BitVec 32))) h))
     | _ => some (.fail (.unsupported "a list of mounted file systems the model has no record of")))
  | "sun/nio/fs/BsdNativeDispatcher.endfsstat:(J)V", [.long _] => some (.ret none h)
  | "sun/nio/fs/UnixNativeDispatcher.statvfs0:(JLsun/nio/fs/UnixFileStoreAttributes;)V", [.long pa, .ref (.addr attrs)] =>
    resolved pa true fun p =>
      match h.fsKind env p with
      | (.absent, h1) => throwUnix refl "ENOENT" h1
      | (_, h1) =>
        let path := p.map (BitVec.ofNat 64)
        -- (blocks of some size; of them free, and of the free ones available to the program)
        let (x, h2) := h1.answerAt env h1.asked "file store block size" path
        let size := storeBlockSize x
        let (x, h2) := h2.answerAt env h1.asked "file store blocks" path
        let blocks := choice (2 ^ 44) x
        let (x, h2) := h2.answerAt env h1.asked "file store blocks in use" path
        let free := blocks - choice (blocks + 1) x
        let (x, h2) := h2.answerAt env h1.asked "file store blocks kept back" path
        let avail := free - choice (free + 1) x
        .ret none ([("f_frsize", size), ("f_blocks", blocks), ("f_bfree", free), ("f_bavail", avail)].foldl
          (fun (acc : Heap) (x : String × Nat) => acc.setFieldOf P attrs x.1 (.long (BitVec.ofNat 64 x.2))) h2.ask)
  -- getpwuid(uid), getgrgid(gid): the name of a user or a group, which the system knows or not
  | "sun/nio/fs/UnixNativeDispatcher.getpwuid:(I)[B", [.int uid] =>
    some (match h.answerText env "user with id" [uid.toNat] with
          | (.ok r, h) => bif r.isEmpty then throwUnix refl "ENOENT" h
                          else .ret (some (.ref (.addr (h.newBytes (utf8Of r)).1))) (h.newBytes (utf8Of r)).2
          | (.error _, h) => throwUnix refl "ENOENT" h)
  | "sun/nio/fs/UnixNativeDispatcher.getgrgid:(I)[B", [.int gid] =>
    some (match h.answerText env "group with id" [gid.toNat] with
          | (.ok r, h) => bif r.isEmpty then throwUnix refl "ENOENT" h
                          else .ret (some (.ref (.addr (h.newBytes (utf8Of r)).1))) (h.newBytes (utf8Of r)).2
          | (.error _, h) => throwUnix refl "ENOENT" h)
  -- getpwnam0, getgrnam0(name): the number of the user, or of the group, of that name; -1 if
  -- there is none (which the caller may not tell from the number 2^32 - 1): the environment's
  | "sun/nio/fs/UnixNativeDispatcher.getpwnam0:(J)I", [.long na] =>
    (cstring h na.toNat).map fun bs =>
      match h.answerText env "id of user" (utf16OfUtf8 bs) with
      | (.ok [n], h) => .ret (some (.int (BitVec.ofNat 32 (bif decide (n % 2 ^ 32 = 2 ^ 32 - 1) then 2 ^ 32 - 2 else n)))) h
      | (_, h) => .ret (some (.int (-1#32))) h
  | "sun/nio/fs/UnixNativeDispatcher.getgrnam0:(J)I", [.long na] =>
    (cstring h na.toNat).map fun bs =>
      match h.answerText env "id of group" (utf16OfUtf8 bs) with
      | (.ok [n], h) => .ret (some (.int (BitVec.ofNat 32 (bif decide (n % 2 ^ 32 = 2 ^ 32 - 1) then 2 ^ 32 - 2 else n)))) h
      | (_, h) => .ret (some (.int (-1#32))) h
  -- symlink0(target, link): a new symbolic link, which keeps the bytes of `target` as they are
  -- (they are looked at when the link is followed)
  | "sun/nio/fs/UnixNativeDispatcher.symlink0:(JJ)V", [.long ta, .long la] =>
    (match cstring h ta.toNat, linkPathAt env h la with
     | some target, some p =>
       some (match h.fsKind env p with
        | (.absent, h1) =>
          (match h1.fsKind env (parentPath p) with
           | (.dir, h2) => .ret none ((h2.newBytes target).2.fsRecord p "link" (h2.newBytes target).1)
           | (.absent, h2) => throwUnix refl "ENOENT" h2
           | (_, h2) => throwUnix refl "ENOTDIR" h2)
        | (_, h1) => throwUnix refl "EEXIST" h1)
     | _, _ => none)
  -- readlink0(path): what a link points to.  The model knows the links the program made; of
  -- anything else it says what `lstat0` says: no link (EINVAL).
  | "sun/nio/fs/UnixNativeDispatcher.readlink0:(J)[B", [.long pa] =>
    resolved pa false fun p =>
      match h.fsLink p with
      | some target => .ret (some (.ref (.addr (h.newBytes target).1))) (h.newBytes target).2
      | none =>
        match h.fsKind env p with
        | (.absent, h1) => throwUnix refl "ENOENT" h1
        | (_, h1) => throwUnix refl "EINVAL" h1
  | "sun/nio/fs/UnixNativeDispatcher.mkdir0:(JI)V", [.long pa, .int mode] =>
    resolved pa false fun p =>
      match h.fsKind env p with
      | (.absent, h1) =>
        (match h1.fsKind env (parentPath p) with
         | (.dir, h2) => .ret none ((h2.fsRecord p "dir" 0).fsSetMode p (madeMode env mode.toNat))
         | (.absent, h2) => throwUnix refl "ENOENT" h2
         | (_, h2) => throwUnix refl "ENOTDIR" h2)
      | (_, h1) => throwUnix refl "EEXIST" h1
  | "sun/nio/fs/UnixNativeDispatcher.rmdir0:(J)V", [.long pa] =>
    resolved pa false fun p => rmdirPath env refl h p
  | "sun/nio/fs/UnixNativeDispatcher.unlink0:(J)V", [.long pa] =>
    resolved pa false fun p => unlinkPath env refl h p
  | "sun/nio/fs/UnixNativeDispatcher.rename0:(JJ)V", [.long fa, .long ta] =>
    (match linkPathAt env h fa, linkPathAt env h ta with
     | some p, some q => some (renamePath env refl h p q)
     | _, _ => none)
  -- unlinkat0(dfd, path, flag): `unlink` of a name in an open directory, or `rmdir` (flag
  -- `AT_REMOVEDIR`); renameat0(fromfd, from, tofd, to): `rename` between open directories
  | "sun/nio/fs/UnixNativeDispatcher.unlinkat0:(IJI)V", [.int dfd, .long pa, .int flag] =>
    (dirPath env.volumeFolds h dfd pa false).map fun r =>
      match r with
      | .error e => dirError refl h e
      | .ok p => bif decide (flag = 0#32) then unlinkPath env refl h p else rmdirPath env refl h p
  | "sun/nio/fs/UnixNativeDispatcher.renameat0:(IJIJ)V", [.int ffd, .long fa, .int tfd, .long ta] =>
    (match dirPath env.volumeFolds h ffd fa false, dirPath env.volumeFolds h tfd ta false with
     | some (.ok p), some (.ok q) => some (renamePath env refl h p q)
     | some (.error e), some _ => some (dirError refl h e)
     | some _, some (.error e) => some (dirError refl h e)
     | _, _ => none)
  -- realpath0: the path must exist; `.` and `..` are resolved in the name, links by the environment
  | "sun/nio/fs/UnixNativeDispatcher.realpath0:(J)[B", [.long pa] =>
    resolved pa true fun p =>
      match h.fsKind env p with
      | (.absent, h1) => throwUnix refl "ENOENT" h1
      | (_, h1) =>
        (match h1.answerText env "canonical path" p with
         | (.ok r, h1) => .ret (some (.ref (.addr (h1.newBytes (utf8Of r)).1))) (h1.newBytes (utf8Of r)).2
         | (.error _, h1) => throwUnix refl "EACCES" h1)
  -- directories: the stream is an array of the names, with a cell that says how far it has
  -- been read (the handle is the address of the array)
  | "sun/nio/fs/UnixNativeDispatcher.opendir0:(J)J", [.long pa] =>
    resolved pa true fun p =>
      match h.fsKind env p with
      | (.absent, h1) => throwUnix refl "ENOENT" h1
      | (.dir, h1) => dirStream env h1 p
      | (_, h1) => throwUnix refl "ENOTDIR" h1
  -- fdopendir(fd): the stream of the directory that the descriptor is on; it has the
  -- descriptor from now on (`closedir` closes it)
  | "sun/nio/fs/UnixNativeDispatcher.fdopendir:(I)J", [.int fd] =>
    (match h.fdDir fd.toNat with
     | some (c :: cs) => some (dirStream env (h.dirClose fd.toNat) (c :: cs))
     | some [] => some noDirectory
     | none =>
       bif (h.fdState fd.toNat).isSome then some (throwUnix refl "ENOTDIR" h)
       else some (.fail (.unsupported "a descriptor the model has no record of")))
  | "sun/nio/fs/UnixNativeDispatcher.readdir0:(J)[B", [.long dir] =>
    (match h.get? dir.toNat, h.get? (dir.toNat + 1) with
     | some (.rarr _ names), some (.larr _ pos) =>
       let i := (pos.getD 0 0#64).toNat
       some (.ret (some (.ref (names.getD i .null))) (h.put (dir.toNat + 1) (.larr false #[BitVec.ofNat 64 (i + 1)])))
     | _, _ => some (.fail (.unsupported "a directory stream the model has no record of")))
  | "sun/nio/fs/UnixNativeDispatcher.closedir:(J)V", [.long _] => some (.ret none h)
  -- copying: the bytes of the open file `src` from its position to its end go to `dst`
  | "sun/nio/fs/UnixFileSystem.bufferedCopy0:(IIJIJ)V", [.int dst, .int src, .long _, .int _, .long _] =>
    (match h.fdState src.toNat with
     | some (pc, dc, pos, d) =>
       (match ((h.setPosition pc d.size).fsForget ("atime@" ++ toString dc)).fdWrite dst.toNat ((d.toList.drop pos).map fun b => b.toNat % 256) with
        | some h' => some (.ret none h')
        | none => some (.fail (.unsupported "a descriptor the model has no record of")))
     | none => some (.fail (.unsupported "a descriptor the model has no record of")))
  -- copying inside the operating system (macOS `fcopyfile`): the same bytes
  | "sun/nio/fs/BsdFileSystem.directCopy0:(IIJ)I", [.int dst, .int src, .long _] =>
    (match h.fdState src.toNat with
     | some (pc, dc, pos, d) =>
       (((h.setPosition pc d.size).fsForget ("atime@" ++ toString dc)).fdWrite dst.toNat ((d.toList.drop pos).map fun b => b.toNat % 256)).map fun h' =>
         .ret (some (.int 0#32)) h'
     | none => none)
  -- macOS: clonefile makes `dst` (which must not exist) a copy of the file `src`, with its
  -- permissions (which the file has from now on: the environment's, if the program had set
  -- none), the times the program has set and the attributes of the user's own
  | "sun/nio/fs/BsdNativeDispatcher.clonefile0:(JJI)I", [.long sa, .long da, .int _] =>
    (match pathAt env h sa, pathAt env h da, unixConst refl "ENOENT", unixConst refl "EEXIST", unixConst refl "ENOTSUP" with
     | some p, some q, some enoent, some eexist, some enotsup =>
       some (match h.fsKind env p with
        | (.file, h1) =>
          (match h1.fsKind env q, (h1.fsKind env q).2.fsData env p with
           | (.absent, _), .ok (a, h2) =>
             (match h2.fsKind env (parentPath q), h2.get? a with
              | (.dir, h3), some (.iarr _ d) =>
                let (m, h3) := match h3.named.lookup (fsKey "mode" p) with
                  | some m => (m, h3)
                  | none =>
                    (match h3.answerAt env h3.asked "file permissions" (BitVec.ofNat 64 32768 :: p.map (BitVec.ofNat 64)) with
                     | (x, h4) => (choice 512 x, h4))
                .ret (some (.int 0#32))
                  (((((h3.alloc (.iarr .byte d)).fsRecord q "file" h3.size).fsSetMode p m).fsCloneAbout a h3.size q m).ask)
              | (_, h3), _ => .ret (some (.int (BitVec.ofNat 32 enoent))) h3)
           | (.absent, _), .error (_, h2) => .ret (some (.int (BitVec.ofNat 32 enotsup))) h2
           | (_, h2), _ => .ret (some (.int (BitVec.ofNat 32 eexist))) h2)
        | (.absent, h1) => .ret (some (.int (BitVec.ofNat 32 enoent))) h1
        | (_, h1) => .ret (some (.int (BitVec.ofNat 32 enotsup))) h1)
     | _, _, _, _, _ => none)
  -- file channels: descriptors by their `FileDescriptor` objects, buffers outside the heap
  | "sun/nio/ch/IOUtil.fdVal:(Ljava/io/FileDescriptor;)I", [.ref (.addr d)] =>
    some (.ret (some ((h.field? P d "fd").getD (.int (-1#32)))) h)
  | "sun/nio/ch/IOUtil.setfdVal:(Ljava/io/FileDescriptor;I)V", [.ref (.addr d), .int n] =>
    some (.ret none (h.setFieldOf P d "fd" (.int n)))
  | "sun/nio/ch/IOUtil.iovMax:()I", [] => some (.ret (some (.int 1024#32)) h)
  | "sun/nio/ch/IOUtil.writevMax:()J", [] => some (.ret (some (.long 2147483647#64)) h)
  | "sun/nio/ch/IOUtil.configureBlocking:(Ljava/io/FileDescriptor;Z)V", [.ref d, .int blocking] =>
    some (match fdNum P h d with
          | some n =>
            bif (h.sstate n).isSome then
              .ret none (bif decide (blocking = 0#32) then h.sset n "nonblocking" 1
                         else h.sdel n "nonblocking")
            else .ret none h
          | none => .ret none h)
  | "sun/nio/ch/NativeThread.init:()V", [] => some (.ret none h)
  | "sun/nio/ch/NativeThread.supportPendingSignals0:()Z", [] => some (.ret (boolVal false) h)
  | "sun/nio/ch/NativeThread.current0:()J", [] =>
    some (.ret (some (.long (BitVec.ofNat 64 (1 + h.thread.getD 0)))) h)
  | "sun/nio/ch/NativeThread.signal0:(J)V", [.long _] => some (.ret none h)
  | "sun/nio/ch/UnixFileDispatcherImpl.allocationGranularity0:()J", [] =>
    let (x, h) := h.answer env "page size" []
    some (.ret (some (.long (BitVec.ofNat 64 (4096 * 2 ^ (choice 5 x))))) h)
  | "sun/nio/ch/UnixFileDispatcherImpl.isOther0:(Ljava/io/FileDescriptor;)Z", [.ref _] => some (.ret (boolVal false) h)
  | "sun/nio/ch/FileDispatcherImpl.force0:(Ljava/io/FileDescriptor;Z)I", [.ref _, .int _] => some (.ret (some (.int 0#32)) h)
  -- map0(fd, prot, position, length, isSync): the file's bytes from `position` on as memory.
  -- A shared mapping (read-only 0, read-write 1) is the contents of the file themselves: the
  -- model keeps them as one block of bytes, and the mapping is that block from `position`
  -- on, so what is written through the mapping is in the file and the other way round.  A
  -- private mapping (2) is a copy.  (`FileChannelImpl.map` extends the file first if it is
  -- shorter than the mapping.)
  | "sun/nio/ch/UnixFileDispatcherImpl.map0:(Ljava/io/FileDescriptor;IJJZ)J", [.ref d, .int prot, .long pos, .long len, .int sync] =>
    ((fdNum P h d).bind h.fdState).map fun (_, dc, _, data) =>
      bif !decide (sync = 0#32) then .fail (.unsupported "a mapping of a file in synchronous mode")
      else bif decide (data.size < pos.toNat + len.toNat) then .fail (.unsupported "a mapping beyond the end of the file")
      -- (from now on the times of the file's last access and modification are the system's:
      -- `Heap.fsStampOf`)
      else bif decide (prot = 2#32) then
        .ret (some (.long (BitVec.ofNat 64 (memBase + 2 ^ 32 * h.size))))
          ((h.alloc (.iarr .byte ((data.toList.drop pos.toNat).take len.toNat).toArray)).fsKeep ("mapped@" ++ toString dc) 0)
      else .ret (some (.long (BitVec.ofNat 64 (memBase + 2 ^ 32 * dc + pos.toNat)))) (h.fsKeep ("mapped@" ++ toString dc) 0)
  | "sun/nio/ch/UnixFileDispatcherImpl.unmap0:(JJ)I", [.long _, .long _] => some (.ret (some (.int 0#32)) h)
  -- a mapping is the file: nothing to write back; whether its pages are in memory is the system's business
  | "java/nio/MappedMemoryUtils.force0:(Ljava/io/FileDescriptor;JJ)V", [.ref _, .long _, .long _] => some (.ret none h)
  | "java/nio/MappedMemoryUtils.load0:(JJ)V", [.long _, .long _] => some (.ret none h)
  | "java/nio/MappedMemoryUtils.unload0:(JJ)V", [.long _, .long _] => some (.ret none h)
  | "java/nio/MappedMemoryUtils.isLoaded0:(JJJ)Z", [.long _, .long _, .long _] =>
    let (x, h) := h.answer env "mapping in memory" []
    some (.ret (boolVal (!agrees x)) h)
  -- lock0(fd, blocking, position, size, shared): a lock on a region of the file (`fcntl`),
  -- against other processes — within the JVM the JDK itself keeps the locks apart
  -- (OverlappingFileLockException).  Whether another process holds a lock in the way is the
  -- environment's: 0 (LOCKED), or -1 (NO_LOCK) when the program does not want to wait; how
  -- long a wait would take the model does not know.  release0 gives the region back.
  | "sun/nio/ch/UnixFileDispatcherImpl.lock0:(Ljava/io/FileDescriptor;ZJJZ)I", [.ref d, .int blocking, .long pos, .long size, .int shared] =>
    (match fdNum P h d with
     | some n =>
       (match h.fdState n with
        | some (_, dc, _, _) =>
          let (x, h) := h.answer env "file lock held elsewhere" [BitVec.ofNat 64 dc, pos, size, shared.zeroExtend 64]
          some (bif agrees x then
                  .ret (some (.int 0#32)) h
                else bif decide (blocking = 0#32) then .ret (some (.int (-1 : BitVec 32))) h
                else .fail (.unsupported "waiting for a lock on a file that another process holds"))
        | none => some (.fail (.unsupported "a descriptor the model has no record of")))
     | none => some (.fail (.unsupported "a descriptor the model has no record of")))
  | "sun/nio/ch/UnixFileDispatcherImpl.release0:(Ljava/io/FileDescriptor;JJ)V", [.ref d, .long _, .long _] =>
    (match fdNum P h d with
     | some _ => some (.ret none h)
     | none => some (.fail (.unsupported "a descriptor the model has no record of")))
  | "sun/nio/ch/UnixFileDispatcherImpl.size0:(Ljava/io/FileDescriptor;)J", [.ref d] =>
    (match (fdNum P h d).bind h.fdDir with
     -- (a directory, opened as a file: its size is the file system's business, as `stat` has it)
     | some (c :: cs) =>
       let (x, h) := h.answer env "file length" ((c :: cs).map (BitVec.ofNat 64))
       some (.ret (some (.long (lowBits 47 x))) h)
     | some [] => some noDirectory
     | none => ((fdNum P h d).bind h.fdState).map fun (_, _, _, data) => .ret (some (.long (BitVec.ofNat 64 data.size))) h)
  | "sun/nio/ch/UnixFileDispatcherImpl.available0:(Ljava/io/FileDescriptor;)I", [.ref d] =>
    ((fdNum P h d).bind h.fdState).map fun (_, _, pos, data) => .ret (some (.int (BitVec.ofNat 32 (min (data.size - pos) 2147483647)))) h
  -- seek0(fd, offset): a negative offset asks for the position
  | "sun/nio/ch/UnixFileDispatcherImpl.seek0:(Ljava/io/FileDescriptor;J)J", [.ref d, .long off] =>
    ((fdNum P h d).bind h.fdState).map fun (pc, _, pos, _) =>
      bif off.slt 0#64 then .ret (some (.long (BitVec.ofNat 64 pos))) h
      else .ret (some (.long off)) (h.setPosition pc off.toNat)
  | "sun/nio/ch/UnixFileDispatcherImpl.truncate0:(Ljava/io/FileDescriptor;J)I", [.ref d, .long n] =>
    ((fdNum P h d).bind h.fdState).map fun (_, dc, _, data) =>
      bif tooLong n.toNat then .fail (.unsupported "a file made very long")
      else
      .ret (some (.int 0#32))
        ((h.put dc (.iarr .byte ((data.toList.take n.toNat ++ List.replicate (n.toNat - data.size) 0#32).toArray))).fsForget
          ("mtime@" ++ toString dc))
  | "sun/nio/ch/UnixFileDispatcherImpl.read0:(Ljava/io/FileDescriptor;JI)I", [.ref d, .long addr, .int len] =>
    -- (a directory, opened as a file, cannot be read: EISDIR, "Read failed" with the system's text)
    bif ((fdNum P h d).bind h.fdDir).isSome then
      some (bif (fdNum P h d).bind h.fdDir == some [] then noDirectory
            else throwNamed refl "ioException" (utf16 "Is a directory") h)
    else
    ((fdNum P h d).bind h.fdState).map fun (pc, dc, pos, data) =>
      -- (reading is an access: a time of access the program had set is no longer the file's)
      match h.fdReadInto data pos addr.toNat len.toNat with
      | some (n, h') =>
        .ret (some (.int (BitVec.ofInt 32 n)))
          ((bif decide (0 < n) then h'.setPosition pc (pos + n.toNat) else h').fsForget ("atime@" ++ toString dc))
      | none => unsafeOutside
  | "sun/nio/ch/UnixFileDispatcherImpl.pread0:(Ljava/io/FileDescriptor;JIJ)I", [.ref d, .long addr, .int len, .long posn] =>
    bif ((fdNum P h d).bind h.fdDir).isSome then
      some (bif (fdNum P h d).bind h.fdDir == some [] then noDirectory
            else throwNamed refl "ioException" (utf16 "Is a directory") h)
    else
    ((fdNum P h d).bind h.fdState).map fun (_, dc, _, data) =>
      match h.fdReadInto data posn.toNat addr.toNat len.toNat with
      | some (n, h') => .ret (some (.int (BitVec.ofInt 32 n))) (h'.fsForget ("atime@" ++ toString dc))
      | none => unsafeOutside
  | "sun/nio/ch/UnixFileDispatcherImpl.write0:(Ljava/io/FileDescriptor;JI)I", [.ref d, .long addr, .int len] =>
    (match fdNum P h d, (byteLoc h .null addr.toNat).bind fun (a, p) => h.readBytes a p len.toNat with
     | some n, some bytes =>
       bif isOutFd n then some (.ret (some (.int len)) { h with out := (n, bytes) :: h.out })
       else bif (h.named.lookup ("descriptor " ++ toString n ++ " readonly")).isSome then some (throwNamed refl "ioException" (utf16 "Bad file descriptor") h)
       else (h.fdWrite n bytes).map fun h' => .ret (some (.int len)) h'
     | _, _ => none)
  -- writev0, readv0(descriptor, address of the pieces, their number): the pieces of memory one
  -- after the other, as one write or one read
  | "sun/nio/ch/UnixFileDispatcherImpl.writev0:(Ljava/io/FileDescriptor;JI)J", [.ref d, .long addr, .int count] =>
    (match fdNum P h d, (iovecs h addr.toNat count.toNat).bind h.gather with
     | some n, some bytes =>
       bif isOutFd n then
         some (.ret (some (.long (BitVec.ofNat 64 bytes.length))) { h with out := (n, bytes) :: h.out })
       else bif (h.named.lookup ("descriptor " ++ toString n ++ " readonly")).isSome then some (throwNamed refl "ioException" (utf16 "Bad file descriptor") h)
       else (h.fdWrite n bytes).map fun h' => .ret (some (.long (BitVec.ofNat 64 bytes.length))) h'
     | _, _ => none)
  | "sun/nio/ch/UnixFileDispatcherImpl.readv0:(Ljava/io/FileDescriptor;JI)J", [.ref d, .long addr, .int count] =>
    (match (fdNum P h d).bind h.fdState, iovecs h addr.toNat count.toNat with
     | some (pc, dc, pos, data), some bufs =>
       let want := bufs.foldl (fun (acc : Nat) b => acc + b.2) 0
       let chunk := ((data.toList.drop pos).take want).map fun (b : I32) => b.toNat % 256
       -- (nothing left where something was asked for: the end of the file, -1)
       bif chunk.isEmpty && !decide (want = 0) then some (.ret (some (.long (-1#64))) h)
       else (h.scatter bufs chunk).map fun h' =>
         .ret (some (.long (BitVec.ofNat 64 chunk.length))) ((h'.setPosition pc (pos + chunk.length)).fsForget ("atime@" ++ toString dc))
     | _, _ => none)
  | "sun/nio/ch/UnixFileDispatcherImpl.pwrite0:(Ljava/io/FileDescriptor;JIJ)I", [.ref d, .long addr, .int len, .long posn] =>
    (match (fdNum P h d).bind h.fdState, (byteLoc h .null addr.toNat).bind fun (a, p) => h.readBytes a p len.toNat with
     | some (_, dc, _, data), some bytes =>
       -- (no bytes: nothing is written, and the file is as it was)
       some (.ret (some (.int len)) (bif bytes.isEmpty then h
         else (h.put dc (.iarr .byte (spliceBytes data posn.toNat bytes))).fsForget ("mtime@" ++ toString dc)))
     | _, _ => none)
  -- transferTo0(src, position, count, dst, append) (sendfile): bytes of `src` from `position` go to `dst`
  | "sun/nio/ch/FileDispatcherImpl.transferTo0:(Ljava/io/FileDescriptor;JJLjava/io/FileDescriptor;Z)J",
      [.ref s, .long posn, .long count, .ref d, .int _] =>
    (match (fdNum P h s).bind h.fdState, fdNum P h d with
     | some (_, dc, _, data), some n =>
       let bytes := ((data.toList.drop posn.toNat).take count.toNat).map fun b => b.toNat % 256
       ((h.fsForget ("atime@" ++ toString dc)).fdWrite n bytes).map fun h' => .ret (some (.long (BitVec.ofNat 64 bytes.length))) h'
     | _, _ => none)
  -- the identity of the open file, for the table of file locks: device and inode, as `fstat0`
  -- gives them (the same for every descriptor of the file, whenever it is asked for)
  | "sun/nio/ch/FileKey.init:(Ljava/io/FileDescriptor;[J)V", [.ref d, .ref (.addr a)] =>
    (match (fdNum P h d).bind h.fdState with
     | some (_, dc, _, _) =>
       let (dev, h1) := h.answerAt env 0 "file device" []
       let (ino, h1) := h1.answerAt env 0 "file inode" [BitVec.ofNat 64 dc]
       some (.ret none (h1.put a (.larr false #[lowBits 32 dev, lowBits 63 ino])))
     | none => some (.fail (.unsupported "a descriptor the model has no record of")))
  | _, _ => none

/-! ### Threads

With one thread (`JVM.run`) the operations that need another thread to act are outside the
model; the machine of `JVM/Threads.lean` carries them out itself, before a native method is
looked up here. -/

/-- Record in the `Thread` object at `t` the JVM's code for its state
    (`Thread.FieldHolder.threadStatus`; HotSpot's `JavaThreadStatus`: 5 is RUNNABLE). -/
def Heap.setThreadStatusCode (h : Heap) (P : ClassTable) (t : Nat) (code : Nat) : Heap :=
  match h.field? P t "holder" with
  | some (.ref (.addr hd)) => h.setFieldOf P hd "threadStatus" (.int (BitVec.ofNat 32 code))
  | _ => h

/-! #### Stack traces

`Throwable.fillInStackTrace` makes the JVM record the stack; `JVM.run` has none, and the
record it stores is an object of which only the identity is known.  The machine with threads
knows the stack of each thread and keeps the record itself; these are the pieces it turns a
record into `StackTraceElement`s with. -/

/-- The bytecode index of the instruction `pc` in a table of `Meta.bcis`. -/
def bciAt : List Nat → Nat → Option Nat
  | i :: b :: rest, pc => bif decide (i = pc) then some b else bciAt rest pc
  | _, _ => none

/-- The line of the instruction at index `pc`, by a table `index, line, index, line, ...`
    (−1 without one): that of the last entry at or before `pc`, as HotSpot reads a
    `LineNumberTable`. -/
def lineAt : List Nat → Nat → Int
  | i :: l :: rest, pc => bif decide (i ≤ pc) then (match lineAt rest pc with | -1 => (l : Int) | x => x) else -1
  | _, _ => -1

/-- The part of a list of characters before the first occurrence of `pat`. -/
def beforeInfix : List Char → List Char → List Char
  | [], _ => []
  | c :: cs, pat => bif pat.isPrefixOf (c :: cs) then [] else c :: beforeInfix cs pat

/-- The class of a method key `owner.name:descriptor`. -/
def keyOwner (key : String) : String := String.ofList (key.toList.takeWhile (· != '.'))

/-- `name:descriptor` of a method key. -/
def keyMember (key : String) : String := String.ofList ((key.toList.dropWhile (· != '.')).drop 1)

/-- The method name of a method key, as the class file has it: the translator's copy of a
    caller-sensitive method for one calling class (`name$from$Caller`) is that method. -/
def keyName (key : String) : String :=
  String.ofList (beforeInfix ((keyMember key).toList.takeWhile (· != ':')) "$from$".toList)

/-- The instruction index that stands for "in a native method" in a stack frame. -/
def nativeSite : Nat := 65536

/-- A new or interned string, or `null`. -/
def Heap.internOpt (h : Heap) (s : Option String) : Ref × Heap :=
  match s with
  | some s => (.addr (h.intern s).1, (h.intern s).2)
  | none => (.null, h)

/-- The version of the named module `name` as the JVM was told when the module was defined
    (`Module.defineModule0`): that of its descriptor. -/
def Heap.moduleVersion? (h : Heap) (P : ClassTable) (name : String) : Option String :=
  match h.named.lookup ("module " ++ name) with
  | some m =>
    (match h.field? P m "descriptor" with
     | some (.ref (.addr d)) =>
       (match h.field? P d "version" with
        | some (.ref (.addr v)) =>
          (match h.field? P v "version" with
           | some (.ref (.addr s)) => (h.strUnits? s).map fun u => String.ofList (u.map Char.ofNat)
           | _ => none)
        | _ => none)
     | _ => none)
  | none => none

/-- Fill in the `StackTraceElement` at `e` (what `java_lang_StackTraceElement::fill_in` of
    HotSpot sets; the strings are interned). -/
def Heap.fillElement (h : Heap) (P : ClassTable) (e : Nat) (clsObj : Ref) (loader moduleName version : Option String)
    (cls method : String) (file : Option String) (line : Int) : Heap :=
  let l := h.internOpt loader
  let m := l.2.internOpt moduleName
  let v := m.2.internOpt version
  let c := v.2.intern cls
  let n := c.2.intern method
  let f := n.2.internOpt file
  (((((((f.2.setFieldOf P e "declaringClassObject" (.ref clsObj)).setFieldOf P e "classLoaderName" (.ref l.1)).setFieldOf P e
    "moduleName" (.ref m.1)).setFieldOf P e "moduleVersion" (.ref v.1)).setFieldOf P e "declaringClass" (.ref (.addr c.1))).setFieldOf P e
    "methodName" (.ref (.addr n.1))).setFieldOf P e "fileName" (.ref f.1)).setFieldOf P e "lineNumber" (.int (BitVec.ofInt 32 line))

/-- The class a frame's method is declared in, by its name `owner`: a class of the program —
    or one the program defined at run time: the one of that name that it has defined, if
    there is one and no other. -/
def Heap.frameClass (h : Heap) (refl : Meta) (P : ClassTable) (owner : String) : Option Nat :=
  match refl.classNamed owner with
  | some c => some c
  | none =>
    (match refl.definable.filter fun (p : Nat × List (List Nat)) =>
             (match P p.1 with | some C => C.name == owner | none => false) && (h.runtimeName? p.1).isSome with
     | [p] => some p.1
     | _ => none)

/-- Fill in the element at `e` for the frame of method `key` at instruction `pc`.  `none`: the
    method's class is not part of the program, or it is one of several classes of its name
    that the program has defined at run time (which of them, the frame does not say). -/
def Heap.fillFrame (h : Heap) (refl : Meta) (P : ClassTable) (e : Nat) (key : String) (pc : Nat) : Option Heap :=
  match h.frameClass refl P (keyOwner key) with
  | some c =>
    let mir := h.mirror P (.cls c)
    let moduleName := P.moduleOf (.cls c)
    some (mir.2.fillElement P e (.addr mir.1)
      (bif P.isRuntimeTy (.cls c) then
         -- (the name of the loader the class was defined with, if that has one)
         (match h.field? P mir.1 "classLoader" with
          | some (.ref (.addr l)) =>
            (match h.field? P l "name" with
             | some (.ref (.addr n)) => (h.strUnits? n).map fun (us : List Nat) => String.ofList (us.map Char.ofNat)
             | _ => none)
          | _ => none)
       else (match P.loaderOf (.cls c) with | 0 => none | 1 => some "platform" | _ => some "app"))
      (bif moduleName == "" then none else some moduleName)
      (bif moduleName == "" then none else mir.2.moduleVersion? P moduleName)
      ((h.typeName? P (.cls c)).getD "?") (keyName key) (refl.sourceFile c)
      (bif decide (pc = nativeSite) || refl.nativeFrame c (keyMember key) then -2
       else lineAt (refl.lines c (keyMember key)) pc))
  | none => none

/-- Fill in the element at `e` for a frame of the program's caller.  The class object the JDK
    computes `format` from is that of a class with the same answer: `standIn` for a class of
    the application, `Object` for one of `java.base`. -/
def Heap.fillCaller (h : Heap) (P : ClassTable) (e : Nat) (f : CallerFrame) (standIn : Nat) : Heap :=
  let mir := h.mirror P (.cls (bif decide (f.format = 2) then Cls.object else standIn))
  mir.2.fillElement P e (.addr mir.1) f.classLoaderName f.moduleName f.moduleVersion f.declaringClass f.methodName
    f.fileName f.lineNumber

/-- The native methods the machine with threads carries out itself (by key). -/
def callStackWalkKey : String :=
  "java/lang/StackStreamFactory$AbstractStackWalker.callStackWalk:(IILjdk/internal/vm/ContinuationScope;Ljdk/internal/vm/Continuation;II[Ljava/lang/Object;)Ljava/lang/Object;"
def fetchStackFramesKey : String :=
  "java/lang/StackStreamFactory$AbstractStackWalker.fetchStackFrames:(IJIII[Ljava/lang/Object;)I"

def acceptKey : String := "java/net/ModelNet.accept0:(Ljava/io/FileDescriptor;Ljava/io/FileDescriptor;)I"
def socketReadKey : String := "sun/nio/ch/SocketDispatcher.read0:(Ljava/io/FileDescriptor;JI)I"
def socketPollKey : String := "sun/nio/ch/Net.poll:(Ljava/io/FileDescriptor;IJ)I"
def selectorPollKey : String := "sun/nio/ch/PollSelectorImpl.poll:(JII)I"
def socketReadvKey : String := "sun/nio/ch/SocketDispatcher.readv0:(Ljava/io/FileDescriptor;JI)J"
def socketWriteKey : String := "sun/nio/ch/SocketDispatcher.write0:(Ljava/io/FileDescriptor;JI)I"
def sendOOBKey : String := "sun/nio/ch/Net.sendOOB:(Ljava/io/FileDescriptor;B)I"
def kqueuePollKey : String := "sun/nio/ch/KQueue.poll:(IJIJ)I"
def socketWritevKey : String := "sun/nio/ch/SocketDispatcher.writev0:(Ljava/io/FileDescriptor;JI)J"
def dgramReceiveKey : String := "sun/nio/ch/DatagramChannelImpl.receive0:(Ljava/io/FileDescriptor;JIJZ)I"
def dgramReadKey : String := "sun/nio/ch/DatagramDispatcher.read0:(Ljava/io/FileDescriptor;JI)I"
def dgramReadvKey : String := "sun/nio/ch/DatagramDispatcher.readv0:(Ljava/io/FileDescriptor;JI)J"

/-- `ScopedMemoryAccess.closeScope0(session, error)`: the JVM's handshake before a shared
    memory session is closed — every other thread that is inside an access of the session
    (a method marked `@Scoped`) gets `error` when it goes on. -/
def closeScopeKey : String := "jdk/internal/misc/ScopedMemoryAccess.closeScope0:(Ljdk/internal/foreign/MemorySessionImpl;Ljdk/internal/misc/ScopedMemoryAccess$ScopedAccessError;)V"

def isThreadNative (key : String) : Bool :=
  key == closeScopeKey ||
  key == "java/lang/Thread.start0:()V" || key == "java/lang/Thread.yield0:()V" || key == "java/lang/Runtime.gc:()V" ||
  key == "java/lang/Thread.sleepNanos0:(J)V" || key == "java/lang/Object.wait0:(J)V" ||
  key == "java/lang/Object.notify:()V" || key == "java/lang/Object.notifyAll:()V" ||
  key == "jdk/internal/misc/Unsafe.park:(ZJ)V" || key == "jdk/internal/misc/Unsafe.unpark:(Ljava/lang/Object;)V" ||
  key == "java/lang/Thread.interrupt0:()V" || key == "java/lang/Thread.getStackTrace0:()Ljava/lang/Object;" ||
  key == "java/lang/Thread.getThreads:()[Ljava/lang/Thread;" ||
  key == "jdk/internal/reflect/Reflection.getCallerClass:()Ljava/lang/Class;" ||
  key == "sun/management/ThreadImpl.getThreadInfo1:([JI[Ljava/lang/management/ThreadInfo;)V" ||
  key == "sun/management/ThreadImpl.getThreads:()[Ljava/lang/Thread;" ||
  key == "sun/management/ThreadImpl.dumpThreads0:([JZZI)[Ljava/lang/management/ThreadInfo;" ||
  key == "sun/management/ThreadImpl.findMonitorDeadlockedThreads0:()[Ljava/lang/Thread;" ||
  key == "sun/management/ThreadImpl.findDeadlockedThreads0:()[Ljava/lang/Thread;" ||
  key == "sun/management/ThreadImpl.getThreadTotalCpuTime0:(J)J" || key == "sun/management/ThreadImpl.getThreadUserCpuTime0:(J)J" ||
  key == "sun/management/ThreadImpl.getThreadAllocatedMemory0:(J)J" ||
  key == "sun/management/ThreadImpl.getThreadTotalCpuTime1:([J[J)V" || key == "sun/management/ThreadImpl.getThreadUserCpuTime1:([J[J)V" ||
  key == "sun/management/ThreadImpl.getThreadAllocatedMemory1:([J[J)V" ||
  key == "java/lang/Thread.dumpThreads:([Ljava/lang/Thread;)[[Ljava/lang/StackTraceElement;" ||
  key == "java/lang/Thread.scopedValueCache:()[Ljava/lang/Object;" ||
  key == "java/lang/Thread.setScopedValueCache:([Ljava/lang/Object;)V" ||
  -- (the stack is the machine's)
  key == "java/lang/StackTraceElement.initStackTraceElements:([Ljava/lang/StackTraceElement;Ljava/lang/Object;I)V" ||
  key == "jdk/internal/misc/VM.latestUserDefinedLoader0:()Ljava/lang/ClassLoader;" ||
  key == callStackWalkKey || key == fetchStackFramesKey ||
  -- (socket operations that may have to wait)
  key == acceptKey || key == socketReadKey || key == socketPollKey || key == selectorPollKey ||
  key == socketReadvKey || key == dgramReceiveKey || key == dgramReadKey || key == dgramReadvKey ||
  key == socketWriteKey || key == socketWritevKey || key == kqueuePollKey || key == sendOOBKey

/-- The numbers of the JVM's account of itself (java.lang.management): the native methods
    without parameters, of the classes that read the JVM's counters and the system's, which
    give a number or yes or no. -/
def isManagementNumber (key : String) : Bool :=
  (key.startsWith "sun/management/VMManagementImpl." || key.startsWith "sun/management/GarbageCollectorImpl." ||
   key.startsWith "com/sun/management/internal/OperatingSystemImpl." || key.startsWith "sun/management/HotspotThread.") &&
  (key.endsWith ":()Z" || key.endsWith ":()I" || key.endsWith ":()J" || key.endsWith ":()D")

/-- Such a number: the environment's — a count or a time is not negative, a share (a load) is
    a number of type `double`, of which nothing is assumed. -/
def managementCall (env : Env) (key : String) (h : Heap) : NativeResult :=
  let (a, h) := h.answer env ("management: " ++ (key.takeWhile fun c => c != ':').toString) []
  bif key.endsWith ":()Z" then .ret (boolVal (decide (a.toNat % 2 = 0))) h
  else bif key.endsWith ":()I" then .ret (some (.int (BitVec.ofNat 32 (a.toNat % 2147483648)))) h
  else bif key.endsWith ":()J" then .ret (some (.long (lowBits 63 a))) h
  else .ret (some (.double (F64.canon a))) h

/-- What `JVM.run` answers when one of them needs another thread. -/
def needsThreads (what : String) : NativeResult :=
  .fail (.unsupported ("thread operation " ++ what ++ " (needs the machine with threads)"))

/-- A number of the JVM's about a thread (`kind` 0: its processor time; 1: that in the
    program's own code; 2: the memory it has asked for), for the thread with the identifier
    `id` (0: the one that asks): the environment's (and the heap that asked for it). -/
def threadNumberOf (env : Env) (h : Heap) (kind : Nat) (id : I64) : I64 × Heap :=
  let (x, h) := h.answer env "number of a thread" [BitVec.ofNat 64 kind, id]
  (lowBits 62 x, h)

/-- ... as `JVM.run` has it: of the thread that asks; whether another thread is alive only
    the machine with threads knows. -/
def threadNumberAlone (env : Env) (h : Heap) (kind : Nat) (id : I64) : NativeResult :=
  bif decide (id = 0#64) then
    let (v, h) := threadNumberOf env h kind id
    .ret (some (.long v)) h
  else needsThreads "ThreadMXBean, for another thread"

/-- The address `Thread.getNextThreadIdOffset()` returns: where the JVM keeps the next thread
    identifier (the JDK reads and advances it through `Unsafe`, with a null base). -/
def tidAddress : I64 := 0x7F0000000000#64

/-- `Unsafe` access to the JVM's thread-identifier counter.  Its value when a program first
    looks is the environment's (the JVM has started threads of its own), and so is how far
    it has advanced between two looks (it may start more). -/
def tidAccess (env : Env) (key : String) (args : List Value) (h : Heap) : Option NativeResult :=
  let cell := (h.named.lookup "next thread id").bind fun a =>
    match h.get? a with
    | some (.larr _ d) => (d[0]?).map fun v => (a, v)
    | _ => none
  match args with
  | [_, .ref .null, .long off] =>
    bif decide (off = tidAddress) && (key == "jdk/internal/misc/Unsafe.getLongVolatile:(Ljava/lang/Object;J)J" ||
        key == "jdk/internal/misc/Unsafe.getLong:(Ljava/lang/Object;J)J") then
      (match cell with
       | some (a, v) =>
         let (x, h) := h.answer env "thread id gap" []
         let v' := v + BitVec.ofNat 64 (choice 4 x)
         some (.ret (some (.long v')) (h.put a (.larr false #[v'])))
       | none =>
         let (x, h1) := h.answer env "first thread id" []
         let v := BitVec.ofNat 64 (4 + choice 1000 x)
         let h1 := h1.alloc (.larr false #[v])
         some (.ret (some (.long v)) { h1 with named := ("next thread id", h.size) :: h1.named }))
    else none
  | [_, .ref .null, .long off, .long expected, .long x] =>
    bif decide (off = tidAddress) && key == "jdk/internal/misc/Unsafe.compareAndSetLong:(Ljava/lang/Object;JJJ)Z" then
      (match cell with
       | some (a, v) =>
         bif decide (v = expected) then some (.ret (boolVal true) (h.put a (.larr false #[x])))
         else some (.ret (boolVal false) h)
       | none => some (.ret (boolVal false) h))
    else none
  | _ => none

/-- The constructor of `java.lang.Object`. -/
def objectInit : String := "java/lang/Object.<init>:()V"

/-- `Object`'s constructor in a program with finalizers (in any other it is the bytecode of the
    class file, a `return`).  When it returns for an object of a class with a finalizer, a JVM
    makes the object known to `java.lang.ref.Finalizer` (HotSpot: `register_finalizer`, which
    calls `Finalizer.register(Object)`; here ModelRefs.created, tools/rt, does): from then on
    the object waits for its finalizer, which runs once a collection has found that nothing
    else holds the object. -/
def created (refl : Meta) (h : Heap) (args : List Value) : NativeResult :=
  match args with
  | [.ref (.addr a)] =>
    (match h.get? a with
     | some (.obj c _) =>
       bif refl.finalizes c then
         (match refl.classNamed "java/lang/ref/ModelRefs" with
          | some mr =>
            (match refl.declared mr "created:(Ljava/lang/Object;)V" with
             | some g => .call (.static mr g) [.ref (.addr a)] h
             | none => .fail (.unsupported "an object with a finalizer (the model's class for it is not part of the program)"))
          | none => .fail (.unsupported "an object with a finalizer (the model's class for it is not part of the program)"))
       else .ret none h
     | _ => .ret none h)
  | _ => .fail .stuck

/-- A keep-alive option of the connection socket `fd` is set to `v` (`TCP_KEEPALIVE`,
    `TCP_KEEPINTVL`, `TCP_KEEPCNT`).  Which values a system takes is its own: the model has
    those from 1 to 32767 and nothing else. -/
def keepAliveSet (h : Heap) (fd : I32) (what : String) (v : I32) : NativeResult :=
  match h.sstate fd.toNat with
  | some _ =>
    bif h.isDgram fd.toNat then .fail (.unsupported "a keep-alive option of a socket that is no connection socket")
    else bif !v.slt 1#32 && v.slt 32768#32 then .ret none (h.sset fd.toNat what v.toNat)
    else .fail (.unsupported "a keep-alive value that a system may refuse")
  | none => .fail (.unsupported "a descriptor that is no socket of the model")

/-- A keep-alive option is read: what the program has set; if it has set nothing, the
    system's own value, which is the environment's. -/
def keepAliveGet (env : Env) (h : Heap) (fd : I32) (what : String) : NativeResult :=
  match h.sstate fd.toNat, h.sget fd.toNat what with
  | some _, some v => .ret (some (.int (BitVec.ofNat 32 v))) h
  | some _, none =>
    bif h.isDgram fd.toNat then .fail (.unsupported "a keep-alive option of a socket that is no connection socket")
    else
      let (x, h) := h.answer env what []
      .ret (some (.int (BitVec.ofNat 32 (choice 2147483648 x)))) h
  | none, _ => .fail (.unsupported "a descriptor that is no socket of the model")

/-- `Unsafe.getLoadAverage0(loads, n)`: how busy the system was of late — up to three numbers,
    none negative, into the `double[]` at `a` —, or that it does not say (-1): the
    environment's, the numbers each at a question of its own. -/
def loadAverage (env : Env) (h : Heap) (a : Nat) (n : I32) : NativeResult :=
  match h.get? a with
  | some (.larr true d) =>
    let (x, h0) := h.answerAt env h.asked "load average" [n.zeroExtend 64]
    bif !agrees x then .ret (some (.int (-1#32))) h0.ask
    else
      let count := min (min n.toNat 3) d.size
      -- (a number that is not negative and not infinite: the sign taken away, and of the
      -- largest exponent one bit)
      let load := fun (acc : Heap) (i : Nat) =>
        let (x, acc) := acc.answerAt env (h.asked + 1 + i) "load" [BitVec.ofNat 64 i]
        let x := x.toNat % 2 ^ 63
        (BitVec.ofNat 64 (bif decide (x / 2 ^ 52 = 2047) then x - 2 ^ 52 else x), acc)
      let r := (List.range count).foldl (fun (acc : Array I64 × Heap) i =>
        match load acc.2 i with | (v, h') => (acc.1.setIfInBounds i v, h')) (d, h0)
      .ret (some (.int (BitVec.ofNat 32 count)))
        ((r.2.asks (1 + count)).put a (.larr true r.1))
  | o => .fail (badObj o)

/-- `getProcessPids0(pid, pids, ppids, starttimes)`: the processes there are (pid 0), or the
    children of one: how many, and into the arrays — as far as they reach — which, with their
    parents and when they started: the environment's.  The questions have the numbers that
    follow the one about how many, a block of 1 + n (JVM/Props.lean: `processPids_numbers`). -/
def processPids (env : Env) (h : Heap) (pid : I64) (pa : Nat) (ppr str : Ref) : NativeResult :=
  (match h.get? pa with
   | some (.larr _ d) =>
     let (x, h0) := h.answerAt env h.asked "processes" [pid]
     let n := choice 8 x
     let ks := List.range (min n d.size)
     let col := fun (acc : Heap) (what : String) => ks.foldl (fun (q : List I64 × Heap) i =>
       match q.2.answerAt env (h.asked + 1 + i) what [pid, BitVec.ofNat 64 i] with | (v, acc) => (q.1 ++ [v], acc)) ([], acc)
     let fill := fun (h' : Heap) (r : Ref) (vs : List I64) =>
       match r with
       | .addr a => (match h'.get? a with
                     | some (.larr f old) => h'.put a (.larr f ((vs ++ old.toList.drop vs.length).take old.size).toArray)
                     | _ => h')
       | .null => h'
     let c := col h0 "process listed"
     let h1 := fill c.2 (.addr pa) (c.1.map fun v => BitVec.ofNat 64 (1 + choice 4194304 v))
     let c := col h1 "parent of process listed"
     let h2 := fill c.2 ppr (c.1.map fun v => BitVec.ofNat 64 (choice 4194305 v))
     let c := col h2 "start of process listed"
     let h3 := fill c.2 str (c.1.map (lowBits 47))
     .ret (some (.int (BitVec.ofNat 32 n))) (h3.asks (1 + n))
   | o => .fail (badObj o))

/-- Behaviour of the method `key` (`owner.name:descriptor`) on `args` (receiver first), but for
    the record of completed initialisations (`nativeCall`). -/
def nativeBody (env : Env) (refl : Meta) (P : ClassTable) (key : String) (args : List Value) (h : Heap) : NativeResult :=
  bif key == objectInit then created refl h args else
  bif isLinkageOnly key then .ret none h else
  bif key.startsWith "java/lang/invoke/MethodHandle.linkToStatic:" then callMember refl P args false h else
  bif key.startsWith "java/lang/invoke/MethodHandle.linkToVirtual:" then linkCall refl P h 5 args else
  bif key.startsWith "java/lang/invoke/MethodHandle.linkToSpecial:" then linkCall refl P h 7 args else
  bif key.startsWith "java/lang/invoke/MethodHandle.linkToInterface:" then linkCall refl P h 9 args else
  bif key.startsWith "java/lang/invoke/MethodHandle.invokeBasic:" then invokeBasic refl P key args h else
  bif key.startsWith "java/lang/invoke/ModelHandles.call" then
    (match args with
     | [.ref mn, .int kind, .ref a] => handleCall refl P h mn kind.toNat a
     | _ => .fail .stuck) else
  bif isLinkedSite key then callMember refl P args true h else
  bif (tidAccess env key args h).isSome then (tidAccess env key args h).getD (.fail .stuck) else
  bif isManagementNumber key then managementCall env key h else
  -- (a thread that parks, or lets one go on: the machine with threads; also where one thread
  -- parks alone — for a time, or with the permit it gave itself)
  bif key == "jdk/internal/misc/Unsafe.park:(ZJ)V" then needsThreads "Unsafe.park" else
  bif key == "jdk/internal/misc/Unsafe.unpark:(Ljava/lang/Object;)V" then needsThreads "Unsafe.unpark" else
  bif key == "jdk/internal/misc/Unsafe.getLoadAverage0:([DI)I" then
    (match args with
     | [_, .ref (.addr a), .int n] => loadAverage env h a n
     | _ => .fail .stuck) else
  -- (on `JVM.run` there is one thread: no other thread is inside an access of the session)
  bif key == closeScopeKey then .ret none h else
  bif key.startsWith "jdk/internal/misc/Unsafe." then
    (match unsafeCall refl P (String.ofList ((key.toList.drop 25).takeWhile fun c => c != ':')) args h with
     | some r => r
     | none => .fail (.unsupported ("native method " ++ key)))
  else bif key.startsWith "sun/nio/" || key.startsWith "java/nio/MappedMemoryUtils." || key.startsWith "java/net/ModelNet." ||
          key.startsWith "java/net/NetworkInterface." then
    (match netCall env refl P key args h with
     | some r => r
     | none =>
       (match nioCall env refl P key args h with
        | some r => r
        | none => .fail (.unsupported ("native method " ++ key))))
  else bif key.startsWith "java/util/zip/Inflater." || key.startsWith "java/util/zip/Deflater." then
    (match zipCall env refl P key args h with
     | some r => r
     | none => .fail (.unsupported ("native method " ++ key)))
  else
  match key, args with
  -- java.lang.Float / java.lang.Double: conversions between a value and its bit pattern.
  -- The bits of a NaN are the hardware's choice (JLS §4.2.3): the environment picks a NaN
  -- pattern; in the other direction every NaN pattern denotes the model's single NaN.
  | "java/lang/Float.floatToRawIntBits:(F)I", [.float v] =>
    bif F32.isNaN v then
      let (x, h) := h.answer env "NaN bits" []
      .ret (some (.int (BitVec.ofNat 32 (nanBits x 32 23)))) h
    else .ret (some (.int v)) h
  | "java/lang/Float.intBitsToFloat:(I)F", [.int v] => .ret (some (.float (F32.canon v))) h
  | "java/lang/Double.doubleToRawLongBits:(D)J", [.double v] =>
    bif F64.isNaN v then
      let (x, h) := h.answer env "NaN bits" []
      .ret (some (.long (BitVec.ofNat 64 (nanBits x 64 52)))) h
    else .ret (some (.long v)) h
  | "java/lang/Double.longBitsToDouble:(J)D", [.long v] => .ret (some (.double (F64.canon v))) h
  -- Math.abs (intrinsic): "the argument with its sign bit cleared"; a NaN stays the NaN.
  | "java/lang/Math.abs:(F)F", [.float v] => .ret (some (.float (F32.canon (v &&& 2147483647#32)))) h
  | "java/lang/Math.abs:(D)D", [.double v] =>
    .ret (some (.double (F64.canon (v &&& 9223372036854775807#64)))) h
  -- java.lang.Math functions whose result the Javadoc fixes exactly (intrinsics; their bytecode
  -- inspects bit patterns, which is unsupported for a NaN)
  | "java/lang/Math.sqrt:(D)D", [.double v] => .ret (some (.double (F64.sqrt v))) h
  | "java/lang/Math.floor:(D)D", [.double v] => .ret (some (.double (F64.toIntegral 0 v))) h
  | "java/lang/Math.ceil:(D)D", [.double v] => .ret (some (.double (F64.toIntegral 1 v))) h
  | "java/lang/Math.rint:(D)D", [.double v] => .ret (some (.double (F64.toIntegral 2 v))) h
  | "java/lang/Math.round:(D)J", [.double v] => .ret (some (.long (F64.round v))) h
  | "java/lang/Math.round:(F)I", [.float v] => .ret (some (.int (F32.round v))) h
  | "java/lang/Math.fma:(DDD)D", [.double a, .double b, .double c] => .ret (some (.double (F64.fma a b c))) h
  | "java/lang/Math.fma:(FFF)F", [.float a, .float b, .float c] => .ret (some (.float (F32.fma a b c))) h
  | "java/lang/Math.pow:(DD)D", [.double a, .double b] =>
    (match F64.pow? a b with
     | some r => .ret (some (.double r)) h
     | none => askDouble env "Math.pow" [a, b] h)
  -- Throwable.fillInStackTrace(int): the JVM stores its record of the stack in the field
  -- `backtrace`. The model has no such record: the field gets an object of which only the
  -- identity is known, and turning it into `StackTraceElement`s is another native method,
  -- which is unsupported.  Returns `this`.
  | "java/lang/Throwable.fillInStackTrace:(I)Ljava/lang/Throwable;", [.ref (.addr a), .int _] =>
    (match h.get? a with
     | some (.obj c fs) =>
       (match P.fieldIdx? c "backtrace" with
        | some i =>
          .ret (some (.ref (.addr a)))
            ((h.alloc (.opaque "the JVM's record of a stack trace")).put a (.obj c (fs.setIfInBounds i (.ref (.addr h.size)))))
        | none => .fail .stuck)
     | o => .fail (badObj o))
  -- Shutdown.halt0(status): the JVM ends.  (`Runtime.halt` calls it directly; `Runtime.exit` and
  -- `System.exit` after the shutdown hooks, which are Java code.)
  | "java/lang/Shutdown.halt0:(I)V", [.int status] => .fail (.exited status h)
  -- Shutdown.beforeHalt(): a notification for the JVM's own event recording
  | "java/lang/Shutdown.beforeHalt:()V", [] => .ret none h
  -- java.lang.ModelInit: the natives of the model's code for a failed class initialisation
  -- (tools/rt).  message(e): the field `detailMessage` of `e`.
  | "java/lang/ModelInit.message:(Ljava/lang/Throwable;)Ljava/lang/String;", [.ref (.addr a)] =>
    (match h.get? a with
     | some (.obj c fs) =>
       (match (P.fieldIdx? c "detailMessage").bind fun i => fs[i]? with
        | some (.ref r) => .ret (some (.ref r)) h
        | _ => .fail .stuck)
     | o => .fail (badObj o))
  -- setTrace(saved, trace): the field `stackTrace` becomes `trace`, the field `backtrace` null
  | "java/lang/ModelInit.setTrace:(Ljava/lang/Throwable;[Ljava/lang/StackTraceElement;)V", [.ref (.addr a), .ref t] =>
    (match h.get? a with
     | some (.obj c fs) =>
       (match P.fieldIdx? c "stackTrace", P.fieldIdx? c "backtrace" with
        | some i, some j => .ret none (h.put a (.obj c ((fs.setIfInBounds i (.ref t)).setIfInBounds j (.ref .null))))
        | _, _ => .fail .stuck)
     | o => .fail (badObj o))
  -- record(c, saved): the class is erroneous from now on (`Heap.initFailed`; it no longer
  -- counts as started), and the JVM keeps `saved` for later attempts (without one, the
  -- record is the `Class` object itself)
  | "java/lang/ModelInit.record:(Ljava/lang/Class;Ljava/lang/Throwable;)V", [.ref (.addr m), .ref saved] =>
    (match h.mirrorOf? m with
     | some (.cls c) =>
       .ret none { h with failed := (c, (match saved with | .addr s => s | .null => m)) ::
                                      h.failed.filter (fun p => !decide (p.1 = c)),
                          statics := h.statics.filter (fun p => !decide (p.1 = c)) }
     | _ => .fail .stuck)
  | "java/lang/ModelInit.recorded:(Ljava/lang/Class;)Ljava/lang/Throwable;", [.ref (.addr m)] =>
    (match h.mirrorOf? m with
     | some (.cls c) =>
       (match h.failed.lookup c with
        | some s => .ret (some (.ref (bif decide (s = m) then .null else .addr s))) h
        | none => .ret (some (.ref .null)) h)
     | _ => .fail .stuck)
  -- java.lang.Object
  | "java/lang/Object.getClass:()Ljava/lang/Class;", [.ref (.addr a)] =>
    (match h.tyOf? a with
     | some t => .ret (some (.ref (.addr (h.mirror P t).1))) (h.mirror P t).2
     | none => .fail (badObj (h.get? a)))
  | "java/lang/Object.clone:()Ljava/lang/Object;", [.ref (.addr a)] =>
    -- arrays are cloneable; an object only if its class implements Cloneable (a shallow copy)
    (match h.get? a with
     | some (.iarr k d) => .ret (some (.ref (.addr h.size))) (h.alloc (.iarr k d))
     | some (.larr b d) => .ret (some (.ref (.addr h.size))) (h.alloc (.larr b d))
     | some (.rarr e d) => .ret (some (.ref (.addr h.size))) (h.alloc (.rarr e d))
     | some (.obj c fs) =>
       bif P.isSub c Cls.cloneable then
         -- (the copy of an object that waits for a finalizer waits for one too — HotSpot,
         -- JVM_Clone: `register_finalizer` —: ModelRefs.cloned, tools/rt, returns it)
         bif refl.finalizes c then
           (match refl.classNamed "java/lang/ref/ModelRefs" with
            | some mr =>
              (match refl.declared mr "cloned:(Ljava/lang/Object;)Ljava/lang/Object;" with
               | some g => .call (.static mr g) [.ref (.addr h.size)] (h.alloc (.obj c fs))
               | none => .fail (.unsupported "a copy of an object with a finalizer (the model's class for it is not part of the program)"))
            | none => .fail (.unsupported "a copy of an object with a finalizer (the model's class for it is not part of the program)"))
         else .ret (some (.ref (.addr h.size))) (h.alloc (.obj c fs))
       -- (HotSpot, JVM_Clone: the message is the name of the object's class)
       else .sys .cloneNotSupported (P.storeMsg (.cls c)) h
     | o => .fail (badObj o))
  -- java.lang.Class (natives, and intrinsics for what the JDK reads from fields of the object)
  | "java/lang/Class.desiredAssertionStatus:()Z", [.ref (.addr _)] =>
    -- assertions are disabled, the JVM's default
    .ret (some (.int 0#32)) h
  | "java/lang/Class.getPrimitiveClass:(Ljava/lang/String;)Ljava/lang/Class;", [.ref (.addr a)] =>
    (match (h.strUnits? a).bind primNamed with
     | some t => .ret (some (.ref (.addr (h.mirror P t).1))) (h.mirror P t).2
     | none => .fail .stuck)
  | "java/lang/Class.isHidden:()Z", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (boolVal (match P c with | some C => C.hidden | none => false)) h
     | some _ => .ret (boolVal false) h
     | none => .fail (h.notMirror r))
  | "java/lang/Class.getSuperclass:()Ljava/lang/Class;", [.ref r] =>
    -- null for Object, interfaces, primitive types and void; Object for arrays
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match (P c).bind (·.super) with
        | some s => .ret (some (.ref (.addr (h.mirror P (.cls s)).1))) (h.mirror P (.cls s)).2
        | none => .ret (some (.ref .null)) h)
     | some (.arr _) => .ret (some (.ref (.addr (h.mirror P (.cls Cls.object)).1))) (h.mirror P (.cls Cls.object)).2
     | some _ => .ret (some (.ref .null)) h
     | none => .fail (h.notMirror r))
  | "java/lang/Class.isInstance:(Ljava/lang/Object;)Z", [.ref r, .ref o] =>
    (match h.mirrorTy? r with
     | some t =>
       (match o with
        | .null => .ret (boolVal false) h
        | .addr b =>
          (match h.tyOf? b with
           | some s => .ret (boolVal (P.subTy s t)) h
           | none => .fail (badObj (h.get? b))))
     | none => .fail (h.notMirror r))
  | "java/lang/Class.isAssignableFrom:(Ljava/lang/Class;)Z", [.ref r, .ref o] =>
    (match h.mirrorTy? r, o with
     | some _, .null => .sys .nullPointer .none h
     | some t, o =>
       (match h.mirrorTy? o with
        | some s => .ret (boolVal (P.assignable s t)) h
        | none => .fail (h.notMirror o))
     | none, _ => .fail (h.notMirror r))
  -- What the class file says about nesting (HotSpot: JVM_GetDeclaringClass,
  -- JVM_GetSimpleBinaryName, JVM_GetEnclosingMethodInfo); the strings are new objects
  | "java/lang/Class.getDeclaringClass0:()Ljava/lang/Class;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match refl.declaring c with
        | some d => .ret (some (.ref (.addr (h.mirror P (.cls d)).1))) (h.mirror P (.cls d)).2
        | none => .ret (some (.ref .null)) h)
     | some _ => .ret (some (.ref .null)) h
     | none => .fail (h.notMirror r))
  | "java/lang/Class.getSimpleBinaryName0:()Ljava/lang/String;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match refl.simpleName c with
        | some n => .ret (some (.ref (.addr (h.newString n).1))) (h.newString n).2
        | none => .ret (some (.ref .null)) h)
     | some _ => .ret (some (.ref .null)) h
     | none => .fail (h.notMirror r))
  | "java/lang/Class.getEnclosingMethod0:()[Ljava/lang/Object;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match refl.enclosing c with
        | some (ec, md) =>
          let m := h.mirror P (.cls ec)
          let strs : Ref × Ref × Heap :=
            match md with
            | some (name, desc) =>
              (.addr (m.2.newString name).1, .addr ((m.2.newString name).2.newString desc).1, ((m.2.newString name).2.newString desc).2)
            | none => (.null, .null, m.2)
          .ret (some (.ref (.addr strs.2.2.size)))
            (strs.2.2.alloc (.rarr (.cls Cls.object) #[.addr m.1, strs.1, strs.2.1]))
        | none => .ret (some (.ref .null)) h)
     | some _ => .ret (some (.ref .null)) h
     | none => .fail (h.notMirror r))
  -- Reflection.getClassAccessFlags: the access flags as written in the class file
  -- (HotSpot: JVM_GetClassAccessFlags; `public final abstract` for a primitive type)
  | "jdk/internal/reflect/Reflection.getClassAccessFlags:(Ljava/lang/Class;)I", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (some (.int (BitVec.ofNat 32 (refl.classFlags c)))) h
     | some (.arr _) => .fail (.unsupported "Reflection.getClassAccessFlags of an array class")
     | some _ => .ret (some (.int 0x411#32)) h
     | none => .fail (h.notMirror r))
  -- Reference.refersTo0: is this the referent? (the model has no garbage collector: a
  -- reference keeps its referent until the program clears it)
  | "java/lang/ref/Reference.refersTo0:(Ljava/lang/Object;)Z", [.ref (.addr a), .ref o] =>
    (match h.get? a with
     | some (.obj c fs) =>
       (match (P.fieldIdx? c "referent").bind fun i => fs[i]? with
        | some (.ref x) => .ret (boolVal (decide (x = o))) h
        | _ => .fail .stuck)
     | other => .fail (badObj other))
  -- Reference.clear0: the reference no longer refers to anything
  | "java/lang/ref/Reference.clear0:()V", [.ref (.addr a)] =>
    (match h.get? a with
     | some (.obj c fs) => .ret none (h.put a (.obj c (P.setField c fs "referent" (.ref .null))))
     | other => .fail (badObj other))
  | "java/lang/ref/PhantomReference.clear0:()V", [.ref (.addr a)] =>
    (match h.get? a with
     | some (.obj c fs) => .ret none (h.put a (.obj c (P.setField c fs "referent" (.ref .null))))
     | other => .fail (badObj other))
  | "java/lang/ref/PhantomReference.refersTo0:(Ljava/lang/Object;)Z", [.ref (.addr a), .ref o] =>
    (match h.get? a with
     | some (.obj c fs) =>
       (match (P.fieldIdx? c "referent").bind fun i => fs[i]? with
        | some (.ref x) => .ret (boolVal (decide (x = o))) h
        | _ => .fail .stuck)
     | other => .fail (badObj other))
  -- Method handles
  -- MethodHandleNatives.setCallSiteTargetNormal, setCallSiteTargetVolatile: the JVM gives a
  -- call site that can change (MutableCallSite, VolatileCallSite) its new target — the field
  -- `target`, which an invoker of the site reads at every call — and forgets what it had
  -- compiled for the old one
  | "java/lang/invoke/MethodHandleNatives.setCallSiteTargetNormal:(Ljava/lang/invoke/CallSite;Ljava/lang/invoke/MethodHandle;)V",
      [.ref (.addr cs), .ref t] => .ret none (h.setFieldOf P cs "target" (.ref t))
  | "java/lang/invoke/MethodHandleNatives.setCallSiteTargetVolatile:(Ljava/lang/invoke/CallSite;Ljava/lang/invoke/MethodHandle;)V",
      [.ref (.addr cs), .ref t] => .ret none (h.setFieldOf P cs "target" (.ref t))
  | "java/lang/invoke/MethodHandleNatives.resolve:(Ljava/lang/invoke/MemberName;Ljava/lang/Class;IZ)Ljava/lang/invoke/MemberName;",
      [.ref m, .ref caller, .int _, .int speculative] =>
    (match m with
     | .addr mn => resolveMember refl P mn caller (decide (speculative ≠ 0#32)) h
     | .null => .fail (.unsupported "MethodHandleNatives.resolve(null) (InternalError)"))
  -- Reflection.areNestMates (`JVM_AreNestMates`): do the two classes have the same nest host?
  | "jdk/internal/reflect/Reflection.areNestMates:(Ljava/lang/Class;Ljava/lang/Class;)Z", [.ref a, .ref b] =>
    (match h.mirrorTy? a, h.mirrorTy? b with
     | some (.cls ca), some (.cls cb) =>
       (match refl.nestHost ca, refl.nestHost cb with
        | some x, some y => .ret (boolVal (decide (x = y))) h
        | _, _ => .fail (.unsupported "the nest host of a class is not part of the translated program"))
     | some _, some _ => .ret (boolVal false) h
     | _, _ => .fail .stuck)
  | "java/lang/invoke/MethodHandleNatives.init:(Ljava/lang/invoke/MemberName;Ljava/lang/Object;)V", [.ref (.addr mn), .ref r] =>
    initMember refl P h mn r
  | "java/lang/invoke/MethodHandleNatives.objectFieldOffset:(Ljava/lang/invoke/MemberName;)J", [.ref (.addr mn)] =>
    (match memberOf P h mn with
     | some (c, name, _, _) =>
       (match fieldOffset? P c name with
        | some off => .ret (some (.long (BitVec.ofNat 64 off))) h
        | none => .fail (.unsupported "MethodHandleNatives.objectFieldOffset of a member that is not an instance field (InternalError)"))
     | none => .fail .stuck)
  | "java/lang/invoke/MethodHandleNatives.staticFieldOffset:(Ljava/lang/invoke/MemberName;)J", [.ref (.addr mn)] =>
    (match memberOf P h mn with
     | some (c, name, _, _) =>
       (match P.staticIdx? c name with
        | some i => .ret (some (.long (BitVec.ofNat 64 (staticBase + 8 * i)))) h
        | none => .fail (.unsupported "MethodHandleNatives.staticFieldOffset of a member that is not a static field (InternalError)"))
     | none => .fail .stuck)
  | "java/lang/invoke/MethodHandleNatives.staticFieldBase:(Ljava/lang/invoke/MemberName;)Ljava/lang/Object;", [.ref (.addr mn)] =>
    (match memberOf P h mn with
     | some (c, _, _, _) => .ret (some (.ref (.addr (h.mirror P (.cls c)).1))) (h.mirror P (.cls c)).2
     | none => .fail .stuck)
  -- Reflection on constructors and methods
  | "java/lang/Class.getDeclaredConstructors0:(Z)[Ljava/lang/reflect/Constructor;", [.ref r, .int publicOnly] =>
    (match refl.classNamed "java/lang/reflect/Constructor", h.mirrorTy? r with
     | some ec, some (.cls c) =>
       (match declaredExecs env P (refl.rawAttr c) ec c (refl.execs c) false (!decide (publicOnly = 0#32)) h with
        | some q => .ret (some (.ref (.addr q.1))) q.2
        | none => .fail (.unsupported "reflection on a constructor with a type that is not part of the program"))
     | some ec, some _ => .ret (some (.ref (.addr h.size))) (h.alloc (.rarr (.cls ec) #[]))
     | none, _ => .fail (.unsupported "reflection (java.lang.reflect.Constructor is not part of the program)")
     | _, none => .fail .stuck)
  | "java/lang/Class.getDeclaredMethods0:(Z)[Ljava/lang/reflect/Method;", [.ref r, .int publicOnly] =>
    (match refl.classNamed "java/lang/reflect/Method", h.mirrorTy? r with
     | some ec, some (.cls c) =>
       (match declaredExecs env P (refl.rawAttr c) ec c (refl.execs c) true (!decide (publicOnly = 0#32)) h with
        | some q => .ret (some (.ref (.addr q.1))) q.2
        | none => .fail (.unsupported "reflection on a method with a type that is not part of the program"))
     | some ec, some _ => .ret (some (.ref (.addr h.size))) (h.alloc (.rarr (.cls ec) #[]))
     | none, _ => .fail (.unsupported "reflection (java.lang.reflect.Method is not part of the program)")
     | _, none => .fail .stuck)
  -- Reflective invocation, as the model's bodies of NativeAccessor.invoke0 / newInstance0 use
  -- it (Boot.java): initialise the declaring class; check receiver and arguments; call.
  | "jvm2lean/Boot.reflInit:(Ljava/lang/reflect/Executable;)V", [.ref e] =>
    (match execOf refl P h e with
     | some (c, _) => .init c h
     | none => .fail .stuck)
  | "jvm2lean/Boot.reflAllocate:(Ljava/lang/reflect/Constructor;)Ljava/lang/Object;", [.ref e] =>
    (match execOf refl P h e with
     | some (c, _) =>
       (match P c with
        | some C =>
          bif C.isInterface || decide ((C.modifiers / 1024) % 2 = 1) then
            .fail (.unsupported "reflective instantiation of an abstract class (InstantiationException)")
          else .ret (some (.ref (.addr h.size))) (h.alloc (.obj c C.fields))
        | none => .fail .stuck)
     | none => .fail .stuck)
  | "jvm2lean/Boot.reflCheck:(Ljava/lang/reflect/Executable;Ljava/lang/Object;[Ljava/lang/Object;)V", [.ref e, .ref obj, .ref args] =>
    (match execOf refl P h e with
     | some (c, m) =>
       bif !m.isStatic && decide (obj = .null) then .sys .nullPointer .none h
       else bif !m.isStatic && !(match obj with
                                  | .addr a => (match h.tyOf? a with | some s => P.subTy s (.cls c) | none => false)
                                  | .null => false) then
         throwNamed refl "illegalArgument" (utf16 "object is not an instance of declaring class") h
       else
         (match reflArgs refl P h args m, reflMisfit refl P h args m with
          | some _, _ => .ret none h
          -- (the JVM's own words: TRUST.md, "The model's JVM")
          | none, some (some why) => throwNamed refl "illegalArgument" (utf16 why) h
          | none, some none => throwNamed refl "illegalArgumentBare" [] h
          | none, none => .fail (.unsupported "reflective call with a type that is not part of the program"))
     | none => .fail .stuck)
  | "jvm2lean/Boot.reflReturnKind:(Ljava/lang/reflect/Method;)I", [.ref e] =>
    (match execOf refl P h e with
     | some (_, m) =>
       .ret (some (.int (match m.ret with
         | some .void => 0#32 | some (.prim .bool) => 1#32 | some (.prim .byte) => 2#32 | some (.prim .char) => 3#32
         | some (.prim .short) => 4#32 | some (.prim .int) => 5#32 | some .long => 6#32 | some (.prim .float) => 7#32
         | some .double => 8#32 | _ => 9#32))) h
     | none => .fail .stuck)
  | "java/lang/Class.getDeclaredFields0:(Z)[Ljava/lang/reflect/Field;", [.ref r, .int publicOnly] =>
    (match refl.classNamed "java/lang/reflect/Field", h.mirrorTy? r with
     | some fc, some (.cls c) =>
       (match declaredFields P (refl.rawAttr c) fc c (refl.fields c) (!decide (publicOnly = 0#32)) h with
        | some q => .ret (some (.ref (.addr q.1))) q.2
        | none => .fail (.unsupported "reflection on a field whose type is not part of the program"))
     | some fc, some _ => .ret (some (.ref (.addr h.size))) (h.alloc (.rarr (.cls fc) #[]))
     | none, _ => .fail (.unsupported "reflection (java.lang.reflect.Field is not part of the program)")
     | _, none => .fail .stuck)
  | "java/lang/Class.initClassName:()Ljava/lang/String;", [.ref (.addr a)] =>
    -- the name, interned (as HotSpot does), which the method also stores in the field `name`;
    -- the name of a class generated at run time is not specified
    (match h.mirrorOf? a with
     | some t =>
       bif P.isHiddenTy t && !P.isRuntimeTy t then .fail (.unsupported "the name of a class the JVM generates at run time (a lambda)")
       else
         (match h.typeName? P t with
          | some name =>
            (match (h.intern name).2.get? a with
             | some (.obj c fs) =>
               .ret (some (.ref (.addr (h.intern name).1)))
                 ((h.intern name).2.put a (.obj c (P.setField Cls.class_ fs "name" (.ref (.addr (h.intern name).1)))))
             | _ => .fail .stuck)
          | none => .fail .stuck)
     | none => .fail .stuck)
  -- java.lang.reflect.Array.newArray(componentType, length)
  -- Array.newArray (HotSpot's `Reflection::reflect_new_array`): the checks in its order
  | "java/lang/reflect/Array.newArray:(Ljava/lang/Class;I)Ljava/lang/Object;", [.ref r, .int n] =>
    (match r with
     | .null => .sys .nullPointer .none h
     | r =>
       bif n.slt 0#32 then .sys .negativeArraySize (nasMsg n) h
       else
         (match h.mirrorTy? r with
          | some .void => throwNamed refl "illegalArgumentBare" [] h
          | some e =>
            bif decide (255 ≤ tyDims e) then throwNamed refl "illegalArgumentBare" [] h
            else
              (match newArrayOf e n.toNat with
               | some o => .ret (some (.ref (.addr h.size))) (h.alloc o)
               | none => .fail .stuck)
          | none => .fail (h.notMirror r)))
  -- Array.multiNewArray (`Reflection::reflect_new_multi_array`)
  | "java/lang/reflect/Array.multiNewArray:(Ljava/lang/Class;[I)Ljava/lang/Object;", [.ref r, .ref dims] =>
    (match dims with
     | .null => .sys .nullPointer .none h
     | .addr da =>
       (match h.get? da with
        | some (.iarr .int ds) =>
          (match r with
           | .null => .sys .nullPointer .none h
           | r =>
             bif ds.isEmpty || decide (255 < ds.size) then throwNamed refl "illegalArgumentBare" [] h
             else
               (match ds.toList.find? (fun d => d.slt 0#32) with
                | some d => .sys .negativeArraySize (nasMsg d) h
                | none =>
                  (match h.mirrorTy? r with
                   | some .void => throwNamed refl "illegalArgumentBare" [] h
                   | some e =>
                     bif decide (255 < tyDims e + ds.size) then throwNamed refl "illegalArgumentBare" [] h
                     else
                       .ret (some (.ref (h.allocMulti (arrTimes ds.size e) (ds.toList.map (·.toNat))).1))
                         (h.allocMulti (arrTimes ds.size e) (ds.toList.map (·.toNat))).2
                   | none => .fail (h.notMirror r))))
        | _ => .fail .stuck))
  -- NullPointerException.getExtendedNPEMessage (`JVM_GetExtendedNPEMessage`): the "helpful"
  -- message computed from the bytecode.  The model's JVM is HotSpot started with
  -- -XX:-ShowCodeDetailsInExceptionMessages (TRUST.md), which answers `null`.
  | "java/lang/NullPointerException.getExtendedNPEMessage:()Ljava/lang/String;", [.ref _] => .ret (some (.ref .null)) h
  -- System.mapLibraryName (libjava's System.c): the platform's name for a native library
  -- (`Meta.platformConst`: 0 `lib<name>.so`, 1 `lib<name>.dylib`, 2 `<name>.dll`)
  | "java/lang/System.mapLibraryName:(Ljava/lang/String;)Ljava/lang/String;", [.ref r] =>
    (match r with
     | .null => .sys .nullPointer .none h
     | .addr a =>
       (match h.strUnits? a, refl.platformConst "java/lang/System.mapLibraryName" with
        | some us, some k =>
          bif decide (240 < us.length) then throwNamed refl "illegalArgument" (utf16 "name too long") h
          else
            let name := (bif k == 2 then [] else utf16 "lib") ++ us ++ utf16 (bif k == 0 then ".so" else bif k == 1 then ".dylib" else ".dll")
            .ret (some (.ref (.addr (h.newStringUnits name).1))) (h.newStringUnits name).2
        | some _, none => .fail (.unsupported "System.mapLibraryName (the platform is not recorded)")
        | none, _ => .fail .stuck))
  | "java/lang/reflect/Array.getLength:(Ljava/lang/Object;)I", [.ref r] =>
    reflArray refl h r false fun _ _ n => .ret (some (.int (BitVec.ofNat 32 n))) h
  -- Array.get (`JVM_GetArrayElement`): a primitive value comes in a new wrapper object
  | "java/lang/reflect/Array.get:(Ljava/lang/Object;I)Ljava/lang/Object;", [.ref r, .int i] =>
    reflArray refl h r false fun _ o n =>
      bif decide (n ≤ i.toNat) then .sys .arrayIndex .none h
      else
        (match o with
         | .rarr _ d => .ret (some (.ref (d.getD i.toNat .null))) h
         | o =>
           (match primArrayKind? o, primElem? o i.toNat with
            | some k, some v =>
              (match h.box refl P k v with
               | some q => .ret (some (.ref (.addr q.1))) q.2
               | none => .fail (.unsupported "a wrapper class that is not part of the translated program"))
            | _, _ => .fail .stuck))
  | "java/lang/reflect/Array.getBoolean:(Ljava/lang/Object;I)Z", [.ref r, .int i] => reflArrayGet refl h r i .bool
  | "java/lang/reflect/Array.getByte:(Ljava/lang/Object;I)B", [.ref r, .int i] => reflArrayGet refl h r i .byte
  | "java/lang/reflect/Array.getChar:(Ljava/lang/Object;I)C", [.ref r, .int i] => reflArrayGet refl h r i .char
  | "java/lang/reflect/Array.getShort:(Ljava/lang/Object;I)S", [.ref r, .int i] => reflArrayGet refl h r i .short
  | "java/lang/reflect/Array.getInt:(Ljava/lang/Object;I)I", [.ref r, .int i] => reflArrayGet refl h r i .int
  | "java/lang/reflect/Array.getLong:(Ljava/lang/Object;I)J", [.ref r, .int i] => reflArrayGet refl h r i .long
  | "java/lang/reflect/Array.getFloat:(Ljava/lang/Object;I)F", [.ref r, .int i] => reflArrayGet refl h r i .float
  | "java/lang/reflect/Array.getDouble:(Ljava/lang/Object;I)D", [.ref r, .int i] => reflArrayGet refl h r i .double
  -- Array.set (`JVM_SetArrayElement`): into an array of references, a reference of the
  -- elements' type; into an array of a primitive type, what a wrapper object boxes (`null`
  -- is refused before the index is looked at)
  | "java/lang/reflect/Array.set:(Ljava/lang/Object;ILjava/lang/Object;)V", [.ref r, .int i, .ref v] =>
    reflArray refl h r false fun a o n =>
      (match o with
       | .rarr e d =>
         bif decide (n ≤ i.toNat) then .sys .arrayIndex .none h
         else
           (match v with
            | .null => .ret none (h.put a (.rarr e (d.setIfInBounds i.toNat .null)))
            | .addr b =>
              (match h.tyOf? b with
               | some s =>
                 bif P.subTy s e then .ret none (h.put a (.rarr e (d.setIfInBounds i.toNat (.addr b))))
                 else throwNamed refl "illegalArgument" (utf16 "array element type mismatch") h
               | none => .fail .stuck))
       | o =>
         (match v with
          | .null => throwNamed refl "illegalArgumentBare" [] h
          | .addr b => reflArrayPut refl h a o n i (unbox? refl P h b)))
  | "java/lang/reflect/Array.setBoolean:(Ljava/lang/Object;IZ)V", [.ref r, .int i, .int v] =>
    reflArray refl h r true fun a o n => reflArrayPut refl h a o n i (some (.bool, .int v))
  | "java/lang/reflect/Array.setByte:(Ljava/lang/Object;IB)V", [.ref r, .int i, .int v] =>
    reflArray refl h r true fun a o n => reflArrayPut refl h a o n i (some (.byte, .int v))
  | "java/lang/reflect/Array.setChar:(Ljava/lang/Object;IC)V", [.ref r, .int i, .int v] =>
    reflArray refl h r true fun a o n => reflArrayPut refl h a o n i (some (.char, .int v))
  | "java/lang/reflect/Array.setShort:(Ljava/lang/Object;IS)V", [.ref r, .int i, .int v] =>
    reflArray refl h r true fun a o n => reflArrayPut refl h a o n i (some (.short, .int v))
  | "java/lang/reflect/Array.setInt:(Ljava/lang/Object;II)V", [.ref r, .int i, .int v] =>
    reflArray refl h r true fun a o n => reflArrayPut refl h a o n i (some (.int, .int v))
  | "java/lang/reflect/Array.setLong:(Ljava/lang/Object;IJ)V", [.ref r, .int i, .long v] =>
    reflArray refl h r true fun a o n => reflArrayPut refl h a o n i (some (.long, .long v))
  | "java/lang/reflect/Array.setFloat:(Ljava/lang/Object;IF)V", [.ref r, .int i, .float v] =>
    reflArray refl h r true fun a o n => reflArrayPut refl h a o n i (some (.float, .float v))
  | "java/lang/reflect/Array.setDouble:(Ljava/lang/Object;ID)V", [.ref r, .int i, .double v] =>
    reflArray refl h r true fun a o n => reflArrayPut refl h a o n i (some (.double, .double v))
  -- Class.getRawAnnotations / getRawTypeAnnotations (`JVM_GetClassAnnotations`,
  -- `JVM_GetClassTypeAnnotations`): the bytes of the attribute in a new array, or `null`
  | "java/lang/Class.getRawAnnotations:()[B", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (some (.ref (optBytes h (refl.rawAttr c "class")).1)) (optBytes h (refl.rawAttr c "class")).2
     | some _ => .ret (some (.ref .null)) h
     | none => .fail (h.notMirror r))
  | "java/lang/Class.getRawTypeAnnotations:()[B", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (some (.ref (optBytes h (refl.rawAttr c "class type")).1)) (optBytes h (refl.rawAttr c "class type")).2
     | some _ => .ret (some (.ref .null)) h
     | none => .fail (h.notMirror r))
  | "java/lang/reflect/Field.getTypeAnnotationBytes0:()[B", [.ref f] =>
    (match memberSlot? P h f with
     | some (c, n) =>
       .ret (some (.ref (optBytes h (refl.rawAttr c ("field " ++ toString n ++ " type"))).1))
         (optBytes h (refl.rawAttr c ("field " ++ toString n ++ " type"))).2
     | none => .fail .stuck)
  | "java/lang/reflect/Executable.getTypeAnnotationBytes0:()[B", [.ref e] =>
    (match memberSlot? P h e with
     | some (c, n) =>
       .ret (some (.ref (optBytes h (refl.rawAttr c ("exec " ++ toString n ++ " type"))).1))
         (optBytes h (refl.rawAttr c ("exec " ++ toString n ++ " type"))).2
     | none => .fail .stuck)
  -- Executable.getParameters0 (`JVM_GetMethodParameters`): `null` without a MethodParameters
  -- attribute; else a `Parameter` per entry (a new string for its name, or `null`)
  | "java/lang/reflect/Executable.getParameters0:()[Ljava/lang/reflect/Parameter;", [.ref e] =>
    (match memberSlot? P h e with
     | some (c, n) =>
       (match refl.methodParameters c n, refl.classNamed "java/lang/reflect/Parameter" with
        | none, _ => .ret (some (.ref .null)) h
        | some ps, some pc =>
          let r := ps.zipIdx.foldl (fun (acc : Array Ref × Heap) (p : (Option String × Nat) × Nat) =>
            let nm : Ref × Heap :=
              match p.1.1 with
              | some s => (.addr (acc.2.newString s).1, (acc.2.newString s).2)
              | none => (.null, acc.2)
            let fs := P.fieldsOf pc
            let fs := P.setField pc fs "name" (.ref nm.1)
            let fs := P.setField pc fs "modifiers" (.int (BitVec.ofNat 32 p.1.2))
            let fs := P.setField pc fs "executable" (.ref e)
            let fs := P.setField pc fs "index" (.int (BitVec.ofNat 32 p.2))
            (acc.1.push (.addr nm.2.size), nm.2.alloc (.obj pc fs))) (#[], h)
          .ret (some (.ref (.addr r.2.size))) (r.2.alloc (.rarr (.cls pc) r.1))
        | some _, none => .fail (.unsupported "reflection (java.lang.reflect.Parameter is not part of the program)"))
     | none => .fail .stuck)
  -- Class.getConstantPool (`JVM_GetClassConstantPool`): an object that names the class
  | "java/lang/Class.getConstantPool:()Ljdk/internal/reflect/ConstantPool;", [.ref r] =>
    (match h.mirrorTy? r, refl.classNamed "jdk/internal/reflect/ConstantPool" with
     | some (.cls _), some pc =>
       .ret (some (.ref (.addr h.size))) (h.alloc (.obj pc (P.setField pc (P.fieldsOf pc) "constantPoolOop" (.ref r))))
     | some (.cls _), none => .fail (.unsupported "reflection (jdk.internal.reflect.ConstantPool is not part of the program)")
     | some _, _ => .ret (some (.ref .null)) h
     | none, _ => .fail .stuck)
  -- the entries of a constant pool (`JVM_ConstantPoolGetUTF8At` and its like): the model has
  -- the entries annotations refer to; an entry of another kind is an IllegalArgumentException
  | "jdk/internal/reflect/ConstantPool.getUTF8At0:(Ljava/lang/Object;I)Ljava/lang/String;", [.ref _, .ref cp, .int i] =>
    (match (h.mirrorTy? cp).bind fun t => match t with | .cls c => refl.cpEntry c i.toNat | _ => none with
     | some (.utf8 s) => .ret (some (.ref (.addr (h.newString s).1))) (h.newString s).2
     | some _ => throwNamed refl "illegalArgument" (utf16 "Wrong type at constant pool index") h
     | none => .fail (.unsupported "a constant-pool entry the model has no record of"))
  | "jdk/internal/reflect/ConstantPool.getIntAt0:(Ljava/lang/Object;I)I", [.ref _, .ref cp, .int i] =>
    (match (h.mirrorTy? cp).bind fun t => match t with | .cls c => refl.cpEntry c i.toNat | _ => none with
     | some (.int v) => .ret (some (.int (BitVec.ofInt 32 v))) h
     | some _ => throwNamed refl "illegalArgument" (utf16 "Wrong type at constant pool index") h
     | none => .fail (.unsupported "a constant-pool entry the model has no record of"))
  | "jdk/internal/reflect/ConstantPool.getLongAt0:(Ljava/lang/Object;I)J", [.ref _, .ref cp, .int i] =>
    (match (h.mirrorTy? cp).bind fun t => match t with | .cls c => refl.cpEntry c i.toNat | _ => none with
     | some (.long v) => .ret (some (.long (BitVec.ofInt 64 v))) h
     | some _ => throwNamed refl "illegalArgument" (utf16 "Wrong type at constant pool index") h
     | none => .fail (.unsupported "a constant-pool entry the model has no record of"))
  | "jdk/internal/reflect/ConstantPool.getFloatAt0:(Ljava/lang/Object;I)F", [.ref _, .ref cp, .int i] =>
    (match (h.mirrorTy? cp).bind fun t => match t with | .cls c => refl.cpEntry c i.toNat | _ => none with
     | some (.float v) => .ret (some (.float (BitVec.ofNat 32 v))) h
     | some _ => throwNamed refl "illegalArgument" (utf16 "Wrong type at constant pool index") h
     | none => .fail (.unsupported "a constant-pool entry the model has no record of"))
  | "jdk/internal/reflect/ConstantPool.getDoubleAt0:(Ljava/lang/Object;I)D", [.ref _, .ref cp, .int i] =>
    (match (h.mirrorTy? cp).bind fun t => match t with | .cls c => refl.cpEntry c i.toNat | _ => none with
     | some (.double v) => .ret (some (.double (BitVec.ofNat 64 v))) h
     | some _ => throwNamed refl "illegalArgument" (utf16 "Wrong type at constant pool index") h
     | none => .fail (.unsupported "a constant-pool entry the model has no record of"))
  -- Class.getInterfaces0 (`JVM_GetClassInterfaces`): the direct superinterfaces in the class
  -- file's order; `Cloneable` and `Serializable` for an array type; none for a primitive type
  | "java/lang/Class.getInterfaces0:()[Ljava/lang/Class;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       .ret (some (.ref (.addr (classArray P h ((refl.interfaces c).map .cls)).1))) (classArray P h ((refl.interfaces c).map .cls)).2
     | some (.arr _) =>
       .ret (some (.ref (.addr (classArray P h [.cls Cls.cloneable, .cls Cls.serializable]).1)))
         (classArray P h [.cls Cls.cloneable, .cls Cls.serializable]).2
     | some _ => .ret (some (.ref (.addr (classArray P h []).1))) (classArray P h []).2
     | none => .fail (h.notMirror r))
  | "java/lang/Class.isRecord0:()Z", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (some (.int (bif (refl.recordComponents c).isSome then 1#32 else 0#32))) h
     | some _ => .ret (some (.int 0#32)) h
     | none => .fail (h.notMirror r))
  -- Class.getRecordComponents0 (`JVM_GetRecordComponents`): `null` for a class that is not a record
  | "java/lang/Class.getRecordComponents0:()[Ljava/lang/reflect/RecordComponent;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match refl.recordComponents c, refl.classNamed "java/lang/reflect/RecordComponent" with
        | none, _ => .ret (some (.ref .null)) h
        | some ms, some rc =>
          (match ms.zipIdx.foldl (fun (acc : Option (Array Ref × Heap)) m =>
                   acc.bind fun p => (newRecordComponent P refl rc c m.2 m.1 p.2).map fun q => (p.1.push (.addr q.1), q.2))
                 (some (#[], h)) with
           | some q => .ret (some (.ref (.addr q.2.size))) (q.2.alloc (.rarr (.cls rc) q.1))
           | none => .fail (.unsupported "reflection on a record component with a type that is not part of the program"))
        | some _, none => .fail (.unsupported "reflection (java.lang.reflect.RecordComponent is not part of the program)"))
     | some _ => .ret (some (.ref .null)) h
     | none => .fail (h.notMirror r))
  -- Class.getPermittedSubclasses0 (`JVM_GetPermittedSubclasses`): `null` for a class that is not sealed
  | "java/lang/Class.getPermittedSubclasses0:()[Ljava/lang/Class;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match refl.permitted c with
        | none => .ret (some (.ref .null)) h
        | some ps =>
          (match allSome ps with
           | some cs => .ret (some (.ref (.addr (classArray P h (cs.map .cls)).1))) (classArray P h (cs.map .cls)).2
           | none => .fail (.unsupported "a permitted subclass that is not part of the translated program")))
     | some _ => .ret (some (.ref .null)) h
     | none => .fail (h.notMirror r))
  | "java/lang/Class.getNestHost0:()Ljava/lang/Class;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match refl.nestHost c with
        | some hc => .ret (some (.ref (.addr (h.mirror P (.cls hc)).1))) (h.mirror P (.cls hc)).2
        | none => .fail (.unsupported "the nest host of a class is not part of the translated program"))
     | some _ => .ret (some (.ref r)) h
     | none => .fail (h.notMirror r))
  -- Class.getNestMembers0 (`JVM_GetNestMembers`): the host, then its members
  | "java/lang/Class.getNestMembers0:()[Ljava/lang/Class;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match refl.nestHost c with
        | some hc =>
          (match allSome (refl.nestMembers hc) with
           | some ms =>
             .ret (some (.ref (.addr (classArray P h ((hc :: ms).map .cls)).1))) (classArray P h ((hc :: ms).map .cls)).2
           | none => .fail (.unsupported "a nest member that is not part of the translated program"))
        | none => .fail (.unsupported "the nest host of a class is not part of the translated program"))
     | _ => .fail .stuck)
  -- Class.getDeclaredClasses0 (`JVM_GetDeclaredClasses`)
  | "java/lang/Class.getDeclaredClasses0:()[Ljava/lang/Class;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match allSome (refl.memberClasses c) with
        | some ms => .ret (some (.ref (.addr (classArray P h (ms.map .cls)).1))) (classArray P h (ms.map .cls)).2
        | none => .fail (.unsupported "a member class that is not part of the translated program"))
     | some _ => .ret (some (.ref (.addr (classArray P h []).1))) (classArray P h []).2
     | none => .fail (h.notMirror r))
  -- Class.getGenericSignature0 (`JVM_GetClassSignature`): a new string, or `null`
  | "java/lang/Class.getGenericSignature0:()Ljava/lang/String;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match refl.classSignature c with
        | some s => .ret (some (.ref (.addr (h.newString s).1))) (h.newString s).2
        | none => .ret (some (.ref .null)) h)
     | some _ => .ret (some (.ref .null)) h
     | none => .fail (h.notMirror r))
  -- Class.getClassFileVersion0 (`JVM_GetClassFileVersion`): for a primitive type the latest
  -- version, which is that of the class file of `java.lang.Object` in this JVM's library
  | "java/lang/Class.getClassFileVersion0:()I", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (some (.int (BitVec.ofNat 32 (refl.classVersion c)))) h
     | some (.arr _) => .fail .stuck
     | some _ => .ret (some (.int (BitVec.ofNat 32 (refl.classVersion Cls.object % 65536)))) h
     | none => .fail (h.notMirror r))
  -- Class.getClassAccessFlagsRaw0 (`JVM_GetClassAccessFlags`)
  | "java/lang/Class.getClassAccessFlagsRaw0:()I", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (some (.int (BitVec.ofNat 32 (refl.classFlags c)))) h
     | some (.arr _) => .fail .stuck
     | some _ => .ret (some (.int 0x411#32)) h
     | none => .fail (h.notMirror r))
  -- java.lang.String.intern: the canonical object with these contents (this one, if there is none yet)
  | "java/lang/String.intern:()Ljava/lang/String;", [.ref (.addr a)] =>
    (match h.strUnits? a with
     | some us =>
       (match h.strings.lookup us with
        | some b => .ret (some (.ref (.addr b))) h
        | none => .ret (some (.ref (.addr a))) { h with strings := (us, a) :: h.strings })
     | none => .fail (badObj (h.get? a)))
  -- Thread.currentThread: the object the JVM created for the thread when it started
  -- (the model's boot method does that; see `tools/src/jvm2lean/Boot.java`)
  | "java/lang/Thread.currentThread:()Ljava/lang/Thread;", [] =>
    (match h.thread with
     | some a => .ret (some (.ref (.addr a))) h
     | none => .fail (.unsupported "Thread.currentThread in a state the JVM's start-up has not set up"))
  -- Thread.currentCarrierThread: the platform thread that runs the current thread: itself
  -- (there are no virtual threads in the model)
  | "java/lang/Thread.currentCarrierThread:()Ljava/lang/Thread;", [] =>
    (match h.thread with
     | some a => .ret (some (.ref (.addr a))) h
     | none => .fail (.unsupported "Thread.currentCarrierThread in a state the JVM's start-up has not set up"))
  | "java/lang/Thread.getNextThreadIdOffset:()J", [] => .ret (some (.long tidAddress)) h
  -- ContinuationSupport.isSupported0: does the JVM have continuations?  The model's JVM does
  -- not (HotSpot started with -XX:-VMContinuations, TRUST.md): the JDK then runs each virtual
  -- thread on a platform thread of its own (java.lang.ThreadBuilders.BoundVirtualThread).
  | "jdk/internal/vm/ContinuationSupport.isSupported0:()Z", [] => .ret (boolVal false) h
  -- The vector API (jdk.incubator.vector) computes in Java what a JVM may compute with the
  -- processor's vector instructions; what the JVM tells it of the processor is the
  -- environment's.  getMaxLaneCount(type): how many values of a primitive type a vector
  -- register has — a register of 8, 16, 32 or 64 bytes —, or -1 (a JVM without the compiler
  -- that uses them; and for any other type).  getCPUFeatures(): the names of what the
  -- processor can do.
  | "jdk/internal/vm/vector/VectorSupport.registerNatives:()I", [] => .ret (some (.int 0#32)) h
  | "jdk/internal/vm/vector/VectorSupport.getMaxLaneCount:(Ljava/lang/Class;)I", [.ref m] =>
    let bytes : Option Nat := match h.mirrorTy? m with
      | some (.prim .bool) => some 1
      | some (.prim .byte) => some 1
      | some (.prim .char) => some 2
      | some (.prim .short) => some 2
      | some (.prim .int) => some 4
      | some (.prim .float) => some 4
      | some .long => some 8
      | some .double => some 8
      | _ => none
    (match bytes with
     | some b =>
       let (x, h) := h.answer env "bytes of a vector register" []
       let k := choice 5 x
       .ret (some (.int (bif decide (k = 0) then (-1 : I32) else BitVec.ofNat 32 (4 * 2 ^ k / b)))) h
     | none => .ret (some (.int (-1 : I32))) h)
  | "jdk/internal/vm/vector/VectorSupport.getCPUFeatures:()Ljava/lang/String;", [] =>
    (match h.answerText env "processor features" [] with
     | (.ok r, h) => .ret (some (.ref (.addr (h.newStringUnits r).1))) (h.newStringUnits r).2
     | (.error _, h) => .ret (some (.ref (.addr (h.newStringUnits []).1))) (h.newStringUnits []).2)
  -- ForeignLinkerSupport.isSupported0: does the JVM have the linker for native code?  The
  -- model's has it for the functions of the C library that it has itself (ModelNative, tools/rt)
  | "jdk/internal/vm/ForeignLinkerSupport.isSupported0:()Z", [] => .ret (boolVal true) h
  -- with one thread: giving up the processor changes nothing; an interrupt wakes nobody
  | "java/lang/Thread.yield0:()V", [] => .ret none h
  | "java/lang/Thread.interrupt0:()V", [.ref _] => .ret none h
  -- Thread.sleepNanos0: InterruptedException("sleep interrupted") if the interrupt status is
  -- set (it is cleared); otherwise the time passes (the JVM marks the thread as sleeping
  -- and, when it goes on, as runnable)
  | "java/lang/Thread.sleepNanos0:(J)V", [.long n] =>
    (match h.thread with
     | some t =>
       (match h.field? P t "interrupted", h.get? t with
        | some (.int v), some (.obj c fs) =>
          bif decide (v = 0#32) then
            .ret none (((h.setThreadStatusCode P t 225).setThreadStatusCode P t 5).waitedTo (h.waited + sleepNanos n))
          else throwNamed refl "interruptedException" (utf16 "sleep interrupted")
                 (h.put t (.obj c (P.setField c fs "interrupted" (.int 0#32))))
        | _, _ => .fail .stuck)
     | none => .fail (.unsupported "Thread.sleep in a state the JVM's start-up has not set up"))
  | "java/lang/Thread.start0:()V", [.ref _] => needsThreads "Thread.start"
  | "java/lang/Thread.getStackTrace0:()Ljava/lang/Object;", [.ref _] => needsThreads "Thread.getStackTrace"
  | "java/lang/Thread.getThreads:()[Ljava/lang/Thread;", [] => needsThreads "Thread.getThreads"
  -- Reflection.getCallerClass(): who called the method that asks.  Where the call names its
  -- target, the translator has put the answer (a copy of the method for each calling class);
  -- any other call — through an interface, by reflection — is answered from the stack
  | "jdk/internal/reflect/Reflection.getCallerClass:()Ljava/lang/Class;", [] => needsThreads "Reflection.getCallerClass"
  | "sun/management/ThreadImpl.getThreadInfo1:([JI[Ljava/lang/management/ThreadInfo;)V", [_, _, _] =>
    needsThreads "ThreadMXBean.getThreadInfo"
  | "sun/management/ThreadImpl.getThreads:()[Ljava/lang/Thread;", [] => needsThreads "ThreadMXBean.getAllThreadIds"
  | "sun/management/ThreadImpl.dumpThreads0:([JZZI)[Ljava/lang/management/ThreadInfo;", [_, _, _, _] =>
    needsThreads "ThreadMXBean.dumpAllThreads"
  | "sun/management/ThreadImpl.findMonitorDeadlockedThreads0:()[Ljava/lang/Thread;", [] =>
    needsThreads "ThreadMXBean.findMonitorDeadlockedThreads"
  | "sun/management/ThreadImpl.findDeadlockedThreads0:()[Ljava/lang/Thread;", [] => needsThreads "ThreadMXBean.findDeadlockedThreads"
  | "sun/management/ThreadImpl.getThreadTotalCpuTime0:(J)J", [.long id] => threadNumberAlone env h 0 id
  | "sun/management/ThreadImpl.getThreadUserCpuTime0:(J)J", [.long id] => threadNumberAlone env h 1 id
  | "sun/management/ThreadImpl.getThreadAllocatedMemory0:(J)J", [.long id] => threadNumberAlone env h 2 id
  | "sun/management/ThreadImpl.getThreadTotalCpuTime1:([J[J)V", [_, _] => needsThreads "ThreadMXBean, for several threads"
  | "sun/management/ThreadImpl.getThreadUserCpuTime1:([J[J)V", [_, _] => needsThreads "ThreadMXBean, for several threads"
  | "sun/management/ThreadImpl.getThreadAllocatedMemory1:([J[J)V", [_, _] => needsThreads "ThreadMXBean, for several threads"
  -- (the memory all threads together have asked for: the JVM's own are among them)
  | "sun/management/ThreadImpl.getTotalThreadAllocatedMemory:()J", [] =>
    let (x, h) := h.answer env "memory all threads have asked for" []
    .ret (some (.long (lowBits 62 x))) h
  -- what the JVM is told to measure: the JDK remembers it and asks for no number that is
  -- not measured; the model's numbers are the environment's either way
  | "sun/management/ThreadImpl.setThreadCpuTimeEnabled0:(Z)V", [_] => .ret none h
  | "sun/management/ThreadImpl.setThreadAllocatedMemoryEnabled0:(Z)V", [_] => .ret none h
  | "sun/management/ThreadImpl.setThreadContentionMonitoringEnabled0:(Z)V", [_] => .ret none h
  -- (the largest number of threads so far, and the times threads were blocked, begin anew:
  -- both are numbers the environment gives whenever asked)
  | "sun/management/ThreadImpl.resetPeakThreadCount0:()V", [] => .ret none h
  | "sun/management/ThreadImpl.resetContentionTimes0:(J)V", [_] => .ret none h
  | "java/lang/Thread.dumpThreads:([Ljava/lang/Thread;)[[Ljava/lang/StackTraceElement;", [.ref _] => needsThreads "Thread.dumpThreads"
  -- the JVM's record of a stack as `StackTraceElement`s: `JVM.run` keeps no stack
  | "java/lang/StackTraceElement.initStackTraceElements:([Ljava/lang/StackTraceElement;Ljava/lang/Object;I)V", _ =>
    .fail (.unsupported "a stack trace (needs the machine with threads)")
  | "jdk/internal/misc/VM.latestUserDefinedLoader0:()Ljava/lang/ClassLoader;", _ =>
    .fail (.unsupported "the class loaders on the stack (needs the machine with threads)")
  | "java/lang/StackStreamFactory$AbstractStackWalker.callStackWalk:(IILjdk/internal/vm/ContinuationScope;Ljdk/internal/vm/Continuation;II[Ljava/lang/Object;)Ljava/lang/Object;", _ =>
    .fail (.unsupported "a stack walk (needs the machine with threads)")
  | "java/lang/StackStreamFactory$AbstractStackWalker.fetchStackFrames:(IJIII[Ljava/lang/Object;)I", _ =>
    .fail (.unsupported "a stack walk (needs the machine with threads)")
  -- StackStreamFactory.checkStackWalkModes: do the JDK's constants for the modes of a stack
  -- walk agree with the JVM's?  (They are the JDK's own.)
  | "java/lang/StackStreamFactory.checkStackWalkModes:()Z", [] => .ret (boolVal true) h
  -- StackTraceElement.initStackTraceElement(element, frame) (`JVM_InitStackTraceElement`): the
  -- element for a frame a stack walk has filled in — its class (in the frame's
  -- `ResolvedMethodName`), the method's name and descriptor, and where it is in the method
  -- (the machine put its instruction number where the JVM has the bytecode index)
  | "java/lang/StackTraceElement.initStackTraceElement:(Ljava/lang/StackTraceElement;Ljava/lang/StackFrameInfo;)V",
      [.ref (.addr e), .ref (.addr f)] =>
    (match h.field? P f "classOrMemberName", h.field? P f "name", h.field? P f "type", h.field? P f "bci" with
     | some (.ref (.addr rm)), some (.ref (.addr na)), some (.ref (.addr ta)), some (.int pc) =>
       let desc : Option String :=
         match h.strUnits? ta with
         | some us => some (String.ofList (us.map Char.ofNat))
         | none => (methodTypeOf P h (.addr ta)).map fun p => "(" ++ String.join (p.1.map P.descOf) ++ ")" ++ P.descOf p.2
       (match h.field? P rm "vmholder", h.strUnits? na, desc with
        | some (.ref cr), some nus, some d =>
          (match h.mirrorTy? cr with
           | some (.cls c) =>
             (match (P c).bind fun C => h.fillFrame refl P e (C.name ++ "." ++ String.ofList (nus.map Char.ofNat) ++ ":" ++ d) pc.toNat with
              | some h' => .ret none h'
              | none => .fail .stuck)
           | some _ => .fail .stuck
           | none => .fail (h.notMirror cr))
        | _, _, _ => .fail (.unsupported "a frame of a stack walk the model cannot read (a frame of the program's caller)"))
     | _, _, _, _ => .fail (.unsupported "a frame of a stack walk the model cannot read (a frame of the program's caller)"))
  -- Boot.bytecodeIndex(frame) (StackFrameInfo.getByteCodeIndex of a frame not of a native
  -- method): the bytecode index of the instruction the frame is at — the machine put its own
  -- instruction number in the frame (`bci`), and the converter's table of the method gives the
  -- bytecode index of the instruction it transcribes.  Frames of the JDK's methods have no
  -- table: outside the model.
  | "jvm2lean/Boot.bytecodeIndex:(Ljava/lang/StackFrameInfo;)I", [.ref (.addr f)] =>
    (match h.field? P f "classOrMemberName", h.field? P f "name", h.field? P f "type", h.field? P f "bci" with
     | some (.ref (.addr rm)), some (.ref (.addr na)), some (.ref (.addr ta)), some (.int pc) =>
       let desc : Option String :=
         match h.strUnits? ta with
         | some us => some (String.ofList (us.map Char.ofNat))
         | none => (methodTypeOf P h (.addr ta)).map fun p => "(" ++ String.join (p.1.map P.descOf) ++ ")" ++ P.descOf p.2
       (match h.field? P rm "vmholder", h.strUnits? na, desc with
        | some (.ref cr), some nus, some d =>
          (match h.mirrorTy? cr with
           | some (.cls c) =>
             (match bciAt (refl.bcis c (String.ofList (nus.map Char.ofNat) ++ ":" ++ d)) pc.toNat with
              | some b => .ret (some (.int (BitVec.ofNat 32 b))) h
              | none => .fail (.unsupported "the bytecode index of a frame of a method without the converter's table (a method of the JDK)"))
           | some _ => .fail .stuck
           | none => .fail (h.notMirror cr))
        | _, _, _ => .fail (.unsupported "a frame of a stack walk the model cannot read (a frame of the program's caller)"))
     | _, _, _, _ => .fail (.unsupported "a frame of a stack walk the model cannot read (a frame of the program's caller)"))
  -- Finalizer.isFinalizationEnabled (`JVM_IsFinalizationEnabled`): yes, unless the JVM is
  -- started with --finalization=disabled
  | "java/lang/ref/Finalizer.isFinalizationEnabled:()Z", [] => .ret (boolVal true) h
  -- Finalizer.reportComplete (`JVM_ReportFinalizationComplete`): the JVM counts the finalizers
  -- that have run, for its own statistics
  | "java/lang/ref/Finalizer.reportComplete:(Ljava/lang/Object;)V", [_] => .ret none h
  -- which Internet protocols the machine has: the environment's
  | "java/net/InetAddress.isIPv4Available:()Z", [] =>
    let (x, h) := h.answer env "IPv4 available" []
    .ret (boolVal (agrees x)) h
  | "java/net/InetAddress.isIPv6Supported:()Z", [] =>
    let (x, h) := h.answer env "IPv6 supported" []
    .ret (boolVal (agrees x)) h
  -- BootLoader.getSystemPackageLocation(name) (`JVM_GetSystemPackage`): where the boot loader
  -- has the package from — `jrt:/<module>` — or null if it has loaded no class of it.  The
  -- program's classes are loaded from the start (TRUST.md); a package the program has no
  -- class of is not loaded.
  | "jdk/internal/loader/BootLoader.getSystemPackageLocation:(Ljava/lang/String;)Ljava/lang/String;", [.ref (.addr na)] =>
    (match h.strUnits? na with
     | some us =>
       (match refl.bootPackage (String.ofList (us.map fun u => if u == 47 then '.' else Char.ofNat u)) with
        | some m => .ret (some (.ref (.addr (h.newString ("jrt:/" ++ m)).1))) (h.newString ("jrt:/" ++ m)).2
        | none => .ret (some (.ref .null)) h)
     | none => .fail (badObj (h.get? na)))
  -- ObjectStreamClass.hasStaticInitializer (the JDK's ObjectStreamClass.c): does the class
  -- itself declare a static initialiser?
  | "java/io/ObjectStreamClass.hasStaticInitializer:(Ljava/lang/Class;)Z", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (boolVal ((refl.execs c).any fun e => e.name == "<clinit>")) h
     | some _ => .ret (boolVal false) h
     | none => .fail (h.notMirror r))
  | "java/lang/Object.wait0:(J)V", [.ref _, .long _] => needsThreads "Object.wait"
  | "java/lang/Thread.scopedValueCache:()[Ljava/lang/Object;", [] => needsThreads "Thread.scopedValueCache"
  | "java/lang/Thread.setScopedValueCache:([Ljava/lang/Object;)V", [.ref _] => needsThreads "Thread.setScopedValueCache"
  | "jvm2lean/Boot.setCurrentThread:(Ljava/lang/Thread;)V", [.ref (.addr a)] =>
    .ret none { h with thread := some a }
  | "jvm2lean/Boot.registerLoaders:(Ljava/lang/ClassLoader;Ljava/lang/ClassLoader;)V", [.ref (.addr pl), .ref (.addr al)] =>
    registerLoaders P pl al h
  -- UnixFileSystem.canonicalize0: the canonical form of a path name (File.getCanonicalPath:
  -- "the precise definition of canonical form is system-dependent"; it resolves symbolic
  -- links by asking the file system)
  | "java/io/UnixFileSystem.canonicalize0:(Ljava/lang/String;)Ljava/lang/String;", [.ref _, .ref (.addr a)] =>
    -- (`.`, `..` and repeated slashes are resolved in the name; what else the canonical form
    -- of that path is — symbolic links — the environment says)
    (match h.strUnits? a with
     | some us =>
       (h.ioPath env us true).elim unclearName fun p =>
       bif !plainName p then composedNames
       else
       (match h.answerText env "canonical path" p with
        | (.ok r, h) => .ret (some (.ref (.addr (h.newStringUnits r).1))) (h.newStringUnits r).2
        | (.error msg, h) => throwIO refl msg h)
     | none => .fail (badObj (h.get? a)))
  -- UnixFileSystem.getBooleanAttributes0 (stat): 0 if there is no such file; otherwise
  -- BA_EXISTS (1), with BA_REGULAR (2) for a regular file or BA_DIRECTORY (4) for a directory
  | "java/io/UnixFileSystem.getBooleanAttributes0:(Ljava/io/File;)I", [.ref _, .ref (.addr f)] =>
    (match filePath? P h f with
     | some name =>
       bif (match h.fsPath env.volumeFolds (utf16 env.cwd) name true with | .error true => true | _ => false) then .ret (some (.int 0#32)) h else
       (h.ioPath env name true).elim unclearName fun p =>
       (match h.fsKind env p with
        | (.absent, h1) => .ret (some (.int 0#32)) h1
        | (.other, h1) => .ret (some (.int 1#32)) h1
        | (.file, h1) => .ret (some (.int 3#32)) h1
        | (.dir, h1) => .ret (some (.int 5#32)) h1)
     | none => .fail (badObj (h.get? f)))
  -- Class loading.  The classes of the program are there from the start (the JVM is free to
  -- load eagerly, JVMS §5.4): each has been loaded by its defining loader.
  -- ClassLoader.findLoadedClass0(name): "the class with the given binary name if this loader
  -- has been recorded by the Java virtual machine as an initiating loader of a class with that
  -- binary name. Otherwise null".  A loader the program creates itself has loaded nothing.
  | "java/lang/ClassLoader.findLoadedClass0:(Ljava/lang/String;)Ljava/lang/Class;", [.ref l, .ref n] =>
    (match n with
     | .null => .ret (some (.ref .null)) h
     | .addr na =>
       (match h.strUnits? na with
        | some us =>
          let cs := us.map Char.ofNat
          bif cs.head? == some '[' then .fail (.unsupported "ClassLoader.findLoadedClass of an array class")
          -- (a class the program has defined with this loader, unless it is hidden)
          else match (h.definedBy P l).find? fun x => x.2 == us && !P.isHiddenTy (.cls x.1) with
          | some (c, _) => .ret (some (.ref (.addr (h.mirror P (.cls c)).1))) (h.mirror P (.cls c)).2
          | none =>
            -- (... or one a loader of the program's has answered a JVM with before)
            match (match l with
                   | .addr la => h.named.lookup ("initiated " ++ toString la ++ " " ++ String.ofList (us.map keyChar))
                   | .null => none) with
            | some m => .ret (some (.ref (.addr m))) h
            | none =>
            (match loaderKind h l, refl.classNamed (String.ofList (cs.map fun c => if c == '.' then '/' else c)) with
             | some k, some c =>
               -- (a class the program defines at run time is there once it has been defined)
               bif decide (P.loaderOf (.cls c) = k) && !P.isHiddenTy (.cls c) && !cs.contains '/' &&
                  (!P.isRuntimeTy (.cls c) || (h.runtimeName? c).isSome) then
                 .ret (some (.ref (.addr (h.mirror P (.cls c)).1))) (h.mirror P (.cls c)).2
               else .ret (some (.ref .null)) h
             | _, _ => .ret (some (.ref .null)) h)
        | none => .fail (badObj (h.get? na))))
  -- ClassLoader.findBootstrapClass(name): the class the bootstrap loader finds under the name,
  -- or null.  For a name outside the program the model cannot tell whether the run-time image
  -- has such a class.
  | "java/lang/ClassLoader.findBootstrapClass:(Ljava/lang/String;)Ljava/lang/Class;", [.ref (.addr na)] =>
    (match h.strUnits? na with
     | some us =>
       let cs := us.map Char.ofNat
       (match refl.classNamed (String.ofList (cs.map fun c => if c == '.' then '/' else c)) with
        | some c =>
          bif decide (P.loaderOf (.cls c) = 0) && !P.isHiddenTy (.cls c) && !cs.contains '/' &&
             (!P.isRuntimeTy (.cls c) || (h.runtimeName? c).isSome) then
            .ret (some (.ref (.addr (h.mirror P (.cls c)).1))) (h.mirror P (.cls c)).2
          else .ret (some (.ref .null)) h
        | none =>
          (match refl.otherClass (String.ofList (cs.map fun c => if c == '.' then '/' else c)) with
           | some 0 =>
             .fail (.unsupported ("class " ++ String.ofList cs ++ " of the run-time image is not part of the translated program"))
           | _ => .ret (some (.ref .null)) h))
     | none => .fail (badObj (h.get? na)))
  -- the size of a page of memory (a power of two; 4096 and 16384 are common)
  | "jvm2lean/Boot.pageSize:()I", [] =>
    let (x, h) := h.answer env "page size" []
    .ret (some (.int (BitVec.ofNat 32 (4096 * 2 ^ (choice 5 x))))) h
  | "jvm2lean/Boot.imageHas:(Ljava/lang/String;Ljava/lang/String;)Z", [.ref (.addr ma), .ref (.addr na)] =>
    (match h.strUnits? ma, h.strUnits? na with
     | some ms, some ns =>
       let name := String.ofList (ns.map Char.ofNat)
       let m := String.ofList (ms.map Char.ofNat)
       -- (a class file: the model has those a run has asked for before — scripts/learn.py —,
       -- with their bytes, or as not there: "-")
       bif imageClassFile refl name then
         (match refl.imageData m name with
          | some hex => .ret (boolVal (hex != "-")) h
          | none => .fail (.unsupported ("a class file of the run-time image as a resource: " ++ name ++ " of module " ++ m)))
       else .ret (boolVal (refl.imageHas m name)) h
     | _, _ => .fail .stuck)
  | "jvm2lean/Boot.imageBytes:(Ljava/lang/String;Ljava/lang/String;)[B", [.ref (.addr ma), .ref (.addr na)] =>
    (match h.strUnits? ma, h.strUnits? na with
     | some ms, some ns =>
       let m := String.ofList (ms.map Char.ofNat)
       let name := String.ofList (ns.map Char.ofNat)
       bif imageClassFile refl name && !(refl.imageData m name).isSome then
         .fail (.unsupported ("a class file of the run-time image as a resource: " ++ name ++ " of module " ++ m))
       else
         (match refl.imageData m name with
          | some hex =>
            bif hex == "-" then .ret (some (.ref .null)) h
            else
            .ret (some (.ref (.addr h.size)))
              (h.alloc (.iarr .byte ((bytesOfHex hex.toList).map byteOf).toArray))
          | none =>
            bif refl.imageHas m name then
              .fail (.unsupported ("the contents of resource " ++ name ++ " of module " ++ m ++ " of the run-time image"))
            else .ret (some (.ref .null)) h)
     | _, _ => .fail .stuck)
  | "java/lang/Module.defineModule0:(Ljava/lang/Module;ZLjava/lang/String;Ljava/lang/String;[Ljava/lang/Object;)V",
      [.ref (.addr m), .int _, .ref _, .ref _, .ref pkgs] => defineModule P m pkgs h
  -- the model's body of ProxyGenerator.generateProxyClass (Boot.java): the class file of the
  -- proxy class generated for these interfaces and access flags when the program was
  -- translated, with `name` in place of the name it was generated with
  | "jvm2lean/Boot.proxyClassFile:(Ljava/lang/String;[Ljava/lang/Object;I)[B", [.ref name, .ref ifs, .int flags] =>
    (match name, ifs with
     | .addr na, .addr ia =>
       (match h.strUnits? na, h.get? ia with
        | some us, some (.rarr _ d) =>
          (match allSome (d.toList.map fun r => match h.mirrorTy? r with | some (.cls c) => some c | _ => none) with
           | some cs =>
             (match refl.proxies.find? (fun p => p.1 == cs && p.2.1 == flags.toNat) with
              | some (_, _, c) =>
                (match refl.definable.lookup c with
                 | some pieces =>
                   let internal := us.map fun u => if u == 46 then 47 else u
                   let entry := 1 :: internal.length / 256 :: internal.length % 256 :: internal
                   bif us.any (fun u => decide (u = 0) || decide (127 < u)) then
                     .fail (.unsupported "a proxy class with a name that is not in ASCII")
                   else
                     .ret (some (.ref (.addr (h.newBytes (List.intercalate entry pieces)).1))) (h.newBytes (List.intercalate entry pieces)).2
                 | none => .fail .stuck)
              | none =>
                .fail (.unsupported ("a proxy class for interfaces for which none was generated when the program was translated: "
                  ++ String.intercalate ", " (cs.map fun c => P.typeName (.cls c)))))
           | none => .fail (.unsupported "a proxy class for a type that is not a class of the program"))
        | _, _ => .fail .stuck)
     | _, _ => .sys .nullPointer .none h)
  -- ClassLoader.defineClass0 (`JVM_LookupDefineClass`): a class defined through a `Lookup`.
  -- The model has the ones that are ordinary classes (flags without HIDDEN_CLASS = 2) and are
  -- not to be initialised at once; a hidden class is made of bytes generated for the occasion.
  | "jvm2lean/Boot.define0:(Ljava/lang/ClassLoader;Ljava/lang/Class;Ljava/lang/String;[BIILjava/security/ProtectionDomain;ZILjava/lang/Object;)Ljava/lang/Class;",
      [.ref loader, .ref lookup, .ref name, .ref bytes, .int off, .int len, .ref pd, .int _, .int flags, .ref classData] =>
    -- (flags: 1 a nestmate of the lookup class, 2 a hidden class; whether it is initialised at
    -- once is the caller's business: Boot.java, the body of ClassLoader.defineClass0)
    let hidden := decide ((flags.toNat / 2) % 2 = 1)
    bif decide (flags.toNat % 2 = 1) then
      (match h.mirrorTy? lookup with
       | some (.cls lc) =>
         (match refl.nestHost lc with
          | some host =>
            let e := earlyAsked env refl P h loader
            defineClass env refl P e.2 loader name bytes off len pd hidden (some host) classData lookup e.1
          | none => .fail (.unsupported "the nest host of a class is not part of the translated program"))
       | _ => .fail .stuck)
    else
      let e := earlyAsked env refl P h loader
      defineClass env refl P e.2 loader name bytes off len pd hidden none classData lookup e.1
  -- ModelDomains (tools/rt): what the JVM has for `Class.getProtectionDomain` — whether one of
  -- the JVM's loaders has loaded the class from somewhere (not: a class of the boot loader, a
  -- class the program defined, an array or a primitive type), and the field of its `Class` object
  | "java/security/ModelDomains.loaded:(Ljava/lang/Class;)Z", [.ref r] =>
    (match r with
     | .null => .sys .nullPointer .none h
     | .addr a =>
       (match h.mirrorOf? a with
        | some (.cls c) => .ret (boolVal (!P.isRuntimeTy (.cls c) && !decide (P.loaderOf (.cls c) = 0))) h
        | some _ => .ret (boolVal false) h
        | none => .fail (h.notMirror r)))
  | "java/security/ModelDomains.recorded:(Ljava/lang/Class;)Ljava/security/ProtectionDomain;", [.ref (.addr a)] =>
    (match h.field? P a "protectionDomain" with
     | some v => .ret (some v) h
     | none => .fail .stuck)
  | "java/security/ModelDomains.defaultOf:(Ljava/lang/ClassLoader;)Ljava/security/ProtectionDomain;", [.ref r] =>
    (match r with
     | .null => .ret (some (.ref .null)) h
     | .addr a =>
       (match h.field? P a "defaultDomain" with
        | some v => .ret (some v) h
        | none => .fail .stuck))
  | "java/security/ModelDomains.record:(Ljava/lang/Class;Ljava/security/ProtectionDomain;)V", [.ref (.addr a), .ref pd] =>
    .ret none (h.setFieldOf P a "protectionDomain" (.ref pd))
  -- Boot.allocate (the model's body of Unsafe.allocateInstance): a new object of the class
  | "jvm2lean/Boot.allocate:(Ljava/lang/Class;)Ljava/lang/Object;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match P c with
        | some C =>
          -- (HotSpot, `InstanceKlass::check_valid_for_instantiation`: `java.lang.Class` is
          -- IllegalAccessException, an interface or an abstract class InstantiationException,
          -- each with the name of the class)
          bif decide (c = Cls.class_) then throwNamed refl "illegalAccess" (utf16 (P.typeName (.cls c))) h
          else bif C.isInterface || decide ((C.modifiers / 1024) % 2 = 1) then
            throwNamed refl "instantiation" (utf16 (P.typeName (.cls c))) h
          else .ret (some (.ref (.addr h.size))) (h.alloc (.obj c C.fields))
        | none => .fail .stuck)
     -- (an array class: InstantiationException with its name; a primitive type: without one)
     | some (.arr e) => throwNamed refl "instantiation" (utf16 (P.typeName (.arr e))) h
     | some _ => throwNamed refl "instantiationBare" [] h
     | none => .sys .nullPointer .none h)
  | "jvm2lean/Boot.define1:(Ljava/lang/ClassLoader;Ljava/lang/String;[BIILjava/security/ProtectionDomain;Ljava/lang/String;)Ljava/lang/Class;",
      [.ref loader, .ref name, .ref bytes, .int off, .int len, .ref pd, .ref _] =>
    let e := earlyAsked env refl P h loader
    defineClass env refl P e.2 loader name bytes off len pd false none .null .null e.1
  -- Class lookup by name (see the model's body of Class.forName0 in Boot.java).  The built-in
  -- loaders delegate upwards: a loader sees the classes of the loaders before it.
  | "jvm2lean/Boot.findClass:(Ljava/lang/String;Ljava/lang/ClassLoader;)Ljava/lang/Class;", [.ref n, .ref l] =>
    (match n with
     | .null => .sys .nullPointer .none h
     | .addr na =>
       (match h.strUnits? na, loaderKind h l with
        | some us, some k =>
          -- (a class the program has defined with this loader, unless it is hidden; the classes
          -- it may define are not found by the names they were translated under)
          match (h.definedBy P l).find? fun x => x.2 == us && !P.isHiddenTy (.cls x.1) with
          | some (c, _) => .ret (some (.ref (.addr (h.mirror P (.cls c)).1))) (h.mirror P (.cls c)).2
          | none =>
          (match (forNameTy refl (us.map Char.ofNat)).bind fun t => bif P.isRuntimeTy t then none else some t with
           | some t =>
             bif decide (P.loaderOf t ≤ k) && !P.isHiddenTy t then .ret (some (.ref (.addr (h.mirror P t).1))) (h.mirror P t).2
             -- (the boot loader has the classes of its own modules and no others: the JVM itself
             -- says so, with the name as it has it — slashes for dots.  What a loader above it
             -- sees of the classes of the loaders below is more than its own: the platform
             -- loader finds the classes of the application loader's modules.)
             else bif decide (k = 0) && !P.isHiddenTy t then
               throwNamed refl "classNotFound" (us.map fun u => if u == 46 then 47 else u) h
             else .fail (.unsupported "Class.forName of a class the loader may not see")
           | none =>
             -- not a class of the program: one that exists and the loader sees is outside the
             -- model; otherwise there is no such class (ClassNotFoundException with the name)
             -- (for an array type `[Lp.C;` the class looked up, and named by the exception, is `p.C`)
             let cs := us.map Char.ofNat
             let body := cs.dropWhile (· == '[')
             let isArr := cs.head? == some '[' && body.head? == some 'L' && body.getLast? == some ';'
             let elem := bif isArr then (body.drop 1).dropLast else cs
             -- (the boot loader's answer is the JVM's own, with the whole name as the JVM has
             -- it; another loader's is its Java code's, with the name of the class it looked for)
             let missing := bif decide (k = 0) then us.map (fun u => if u == 46 then 47 else u) else elem.map Char.toNat
             (match refl.otherClass (String.ofList (elem.map fun c => if c == '.' then '/' else c)) with
              | some l =>
                -- (a name with a slash is no name of a class; the boot loader has its own
                -- classes only; whether another loader sees a class that is there is more than
                -- the order of the loaders says)
                bif cs.contains '/' || (decide (k = 0) && !decide (l = 0)) then throwNamed refl "classNotFound" missing h
                else .fail (.unsupported ("Class.forName(\"" ++ String.ofList cs ++ "\"): the class is not part of the translated program"))
              | none => throwNamed refl "classNotFound" missing h))
        | some _, none => .fail (.unsupported "Class.forName with a class loader the model does not know")
        | none, _ => .fail (badObj (h.get? na))))
  -- ModelLoading (tools/rt): the JVM's records of which class a loader of the program's has
  -- for a name — one it defined, or one it answered with before —, and the check that the
  -- loader's answer for a name is the class the translation of a class has under it
  | "java/lang/ModelLoading.known:(Ljava/lang/ClassLoader;)Z", [.ref l] => .ret (boolVal (loaderKind h l).isSome) h
  | "java/lang/ModelLoading.initiated:(Ljava/lang/ClassLoader;Ljava/lang/String;)Ljava/lang/Class;", [.ref l, .ref (.addr na)] =>
    (match h.strUnits? na, l with
     | some us, .addr la =>
       (match (h.definedBy P l).find? fun x => x.2 == us && !P.isHiddenTy (.cls x.1) with
        | some (c, _) => .ret (some (.ref (.addr (h.mirror P (.cls c)).1))) (h.mirror P (.cls c)).2
        | none =>
          (match h.named.lookup ("initiated " ++ toString la ++ " " ++ String.ofList (us.map keyChar)) with
           | some m => .ret (some (.ref (.addr m))) h
           | none => .ret (some (.ref .null)) h))
     | _, _ => .fail .stuck)
  | "java/lang/ModelLoading.record:(Ljava/lang/ClassLoader;Ljava/lang/String;Ljava/lang/Class;)V", [.ref (.addr la), .ref (.addr na), .ref (.addr m)] =>
    (match h.strUnits? na with
     | some us => .ret none { h with named := ("initiated " ++ toString la ++ " " ++ String.ofList (us.map keyChar), m) :: h.named }
     | none => .fail .stuck)
  | "java/lang/ModelLoading.linked:(Ljava/lang/Class;Ljava/lang/String;Ljava/lang/Class;)V", [.ref self, .ref (.addr na), .ref answer] =>
    (match h.mirrorTy? self, h.strUnits? na with
     | some (.cls c), some us =>
       -- (the class of the program that the class file of `self` names by this name)
       (match ((refl.refs.lookup c).getD []).find? fun r => (h.typeName? P (.cls r)).map utf16 == some us with
        | some r =>
          bif h.mirrorTy? answer == some (.cls r) then .ret none h
          else .fail (.unsupported ("a class loader of the program's whose class for a name (" ++ String.ofList (us.map Char.ofNat)
                 ++ ") is not the one the program was translated with"))
        | none => .ret none h)
     | _, _ => .fail .stuck)
  | "java/lang/ModelLoading.refuse:(Ljava/lang/String;)V", [.ref (.addr wa)] =>
    (match h.strUnits? wa with
     | some us => .fail (.unsupported (String.ofList (us.map Char.ofNat)))
     | none => .fail .stuck)
  -- is the loader one of the JVM's own (or none)?  For any other, the JVM asks the loader
  -- itself for the class (Boot.java: the body of Class.forName0)
  | "jvm2lean/Boot.knownLoader:(Ljava/lang/ClassLoader;)Z", [.ref l] => .ret (boolVal (loaderKind h l).isSome) h
  | "jvm2lean/Boot.init:(Ljava/lang/Class;)V", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .init c h
     | some _ => .ret none h          -- array and primitive types have nothing to initialise
     | none => .fail (h.notMirror r))
  | "java/lang/Thread.holdsLock:(Ljava/lang/Object;)Z", [.ref r] =>
    (match r with
     | .null => .sys .nullPointer .none h
     | .addr a => .ret (boolVal (decide (0 < h.lockCount a))) h)
  -- Object.notify / notifyAll: no other thread is waiting; the caller must own the monitor
  | "java/lang/Object.notify:()V", [.ref (.addr a)] =>
    bif decide (0 < h.lockCount a) then .ret none h else .sys .illegalMonitorState (.text "current thread is not owner") h
  | "java/lang/Object.notifyAll:()V", [.ref (.addr a)] =>
    bif decide (0 < h.lockCount a) then .ret none h else .sys .illegalMonitorState (.text "current thread is not owner") h
  -- CDS: the class-data archive. The model's JVM has none: static initialisers compute the
  -- values an archive would have restored, and nothing is being dumped.
  | "jdk/internal/misc/CDS.initializeFromArchive:(Ljava/lang/Class;)V", [.ref _] => .ret none h
  | "jdk/internal/misc/CDS.getCDSConfigStatus:()I", [] => .ret (some (.int 0#32)) h
  | "jdk/internal/misc/CDS.getRandomSeedForDumping:()J", [] => .ret (some (.long 0#64)) h
  -- The clock
  -- (the environment's, which is told how long the program's threads have waited for time to pass)
  | "java/lang/System.nanoTime:()J", [] =>
    let (x, h) := h.answer env "nanoTime" [u64 h.waited]
    .ret (some (.long x)) h
  | "java/lang/System.currentTimeMillis:()J", [] =>
    let (x, h) := h.answer env "currentTimeMillis" [u64 h.waited]
    .ret (some (.long x)) h
  -- Identity hash codes: the same for an object every time, otherwise unspecified
  | "java/lang/Object.hashCode:()I", [.ref (.addr a)] => .ret (some (.int (env.hash a))) h.ask
  | "java/lang/System.identityHashCode:(Ljava/lang/Object;)I", [.ref r] =>
    (match r with
     | .null => .ret (some (.int 0#32)) h
     | .addr a => .ret (some (.int (env.hash a))) h.ask)
  -- The machine
  | "java/lang/Runtime.availableProcessors:()I", [_] =>
    let (x, h) := h.answer env "availableProcessors" []
    .ret (some (.int (BitVec.ofNat 32 (choice 2147483647 x + 1)))) h
  | "java/lang/Runtime.maxMemory:()J", [_] =>
    let (x, h) := h.answer env "maxMemory" []
    .ret (some (.long (lowBits 63 x))) h
  | "java/lang/Runtime.totalMemory:()J", [_] =>
    let (x, h) := h.answer env "totalMemory" []
    .ret (some (.long (lowBits 63 x))) h
  -- the time zone of the system, by its identifier (`null`: unknown, the JDK then uses GMT)
  | "java/util/TimeZone.getSystemTimeZoneID:(Ljava/lang/String;)Ljava/lang/String;", [.ref _] =>
    (match h.answerText env "time zone" [] with
     | (.ok r, h) => .ret (some (.ref (.addr (h.newStringUnits r).1))) (h.newStringUnits r).2
     | (.error _, h) => .ret (some (.ref .null)) h)
  | "java/util/TimeZone.getSystemGMTOffsetID:()Ljava/lang/String;", [] =>
    (match h.answerText env "GMT offset" [] with
     | (.ok r, h) => .ret (some (.ref (.addr (h.newStringUnits r).1))) (h.newStringUnits r).2
     | (.error _, h) => .ret (some (.ref .null)) h)
  -- VM.getNanoTimeAdjustment(offset): the nanoseconds between `offset` seconds after the epoch
  -- and now, or -1 if that is more than 2^32 seconds
  | "jdk/internal/misc/VM.getNanoTimeAdjustment:(J)J", [.long offset] =>
    let (x, h) := h.answer env "nanoseconds since the epoch" [u64 h.waited]
    let now := choice (2 ^ 62) x
    let secs : Int := (now / 1000000000 : Nat) - offset.toInt
    .ret (some (.long (bif decide (secs < -4294967296) || decide (4294967296 < secs) then (-1 : BitVec 64)
                       else BitVec.ofInt 64 (secs * 1000000000 + (now % 1000000000 : Nat))))) h
  -- ProcessHandleImpl.isAlive0(pid): when the process started (milliseconds since the epoch),
  -- or -1 if there is no such process
  | "java/lang/ProcessHandleImpl.isAlive0:(J)J", [.long pid] =>
    let (x, h) := h.answer env "process start time" [pid]
    .ret (some (.long (lowBits 47 x))) h
  -- processes (see `forkAndExec`)
  | "java/lang/ProcessImpl.forkAndExec:(I[B[B[BI[BI[B[IZ)I",
      [.ref _, .int _, .ref _, .ref prog, .ref _, .int _, .ref _, .int _, .ref _, .ref (.addr fa), .int redirect] =>
    forkAndExec env refl h prog fa redirect
  -- waitForProcessExit0(pid, reap): the exit status of the process (0 to 255: its exit value, or
  -- 128 plus the number of the signal that ended it), when it has ended
  | "java/lang/ProcessHandleImpl.waitForProcessExit0:(JZ)I", [.long pid, .int _] =>
    let (x, h) := h.answer env "process exit status" [pid]
    .ret (some (.int (BitVec.ofNat 32 (choice 256 x)))) h
  -- destroy0(pid, startTime, forcibly): was the request to end the process delivered?
  | "java/lang/ProcessHandleImpl.destroy0:(JJZ)Z", [.long pid, .long _, .int _] =>
    let (x, h) := h.answer env "process signalled" [pid]
    .ret (boolVal (!agrees x)) h
  -- the name of this machine (`gethostname`), and the name of an address (a reverse lookup
  -- that may find none: UnknownHostException without a message): the environment's
  -- isReachable0(address, [scope,] timeout, interface address, ttl[, scope]): does the host
  -- answer?  the environment's
  | "java/net/Inet4AddressImpl.isReachable0:([BI[BI)Z", [.ref _, .ref (.addr a), .int _, .ref _, .int _] =>
    let (x, h) := h.answer env "host reachable" ((h.bytesAt a).map (BitVec.ofNat 64))
    .ret (boolVal (agrees x)) h
  | "java/net/Inet6AddressImpl.isReachable0:([BII[BII)Z", [.ref _, .ref (.addr a), .int _, .int _, .ref _, .int _, .int _] =>
    let (x, h) := h.answer env "host reachable" ((h.bytesAt a).map (BitVec.ofNat 64))
    .ret (boolVal (agrees x)) h
  | "java/net/Inet6AddressImpl.getLocalHostName:()Ljava/lang/String;", [.ref _] =>
    (match h.answerText env "host name" [] with
     | (.ok r, h) => .ret (some (.ref (.addr (h.newStringUnits r).1))) (h.newStringUnits r).2
     | (.error _, h) => .ret (some (.ref (.addr (h.newStringUnits (utf16 "localhost")).1))) (h.newStringUnits (utf16 "localhost")).2)
  | "java/net/Inet4AddressImpl.getLocalHostName:()Ljava/lang/String;", [.ref _] =>
    (match h.answerText env "host name" [] with
     | (.ok r, h) => .ret (some (.ref (.addr (h.newStringUnits r).1))) (h.newStringUnits r).2
     | (.error _, h) => .ret (some (.ref (.addr (h.newStringUnits (utf16 "localhost")).1))) (h.newStringUnits (utf16 "localhost")).2)
  | "java/net/Inet6AddressImpl.getHostByAddr:([B)Ljava/lang/String;", [.ref _, .ref (.addr b)] =>
    (match h.get? b with
     | some (.iarr .byte d) =>
       (match h.answerText env "host of address" (d.toList.map fun x => x.toNat % 256) with
        | (.ok r, h) => .ret (some (.ref (.addr (h.newStringUnits r).1))) (h.newStringUnits r).2
        | (.error _, h) => throwNet refl "unknownHostBare" [] h)
     | o => .fail (badObj o))
  | "java/net/Inet4AddressImpl.getHostByAddr:([B)Ljava/lang/String;", [.ref _, .ref (.addr b)] =>
    (match h.get? b with
     | some (.iarr .byte d) =>
       (match h.answerText env "host of address" (d.toList.map fun x => x.toNat % 256) with
        | (.ok r, h) => .ret (some (.ref (.addr (h.newStringUnits r).1))) (h.newStringUnits r).2
        | (.error _, h) => throwNet refl "unknownHostBare" [] h)
     | o => .fail (badObj o))
  -- Native libraries.  findBuiltinLib(name): no library is linked into the JVM itself (a JDK
  -- that is not built statically).  load(lib, path, isBuiltin, throwExceptionIfFail): the
  -- model knows the libraries of the JDK whose loading does nothing a program can see (no
  -- JNI_OnLoad, or one that only keeps what it needs for itself); their native methods are
  -- the model's.  The handle is the system's (the environment's); a library without
  -- JNI_OnLoad has JNI version 1.1.
  | "jdk/internal/loader/NativeLibraries.findBuiltinLib:(Ljava/lang/String;)Ljava/lang/String;", [.ref _] =>
    .ret (some (.ref .null)) h
  | "jdk/internal/loader/NativeLibraries.load:(Ljdk/internal/loader/NativeLibraries$NativeLibraryImpl;Ljava/lang/String;ZZ)Z",
      [.ref (.addr lib), .ref (.addr na), .int _, .int _] =>
    (match h.strUnits? na with
     | some us =>
       let name := String.ofList (us.map Char.ofNat)
       bif knownLibrary name then
         let (x, h) := h.answer env "library handle" []
         .ret (boolVal true)
           ((h.setFieldOf P lib "handle" (.long (x ||| 1#64))).setFieldOf P lib "jniVersion" (.int 65537#32))
       else .fail (.unsupported ("loading the native library " ++ name))
     | none => .fail .stuck)
  -- the extended socket options (module jdk.net): what the system has of them is the environment's
  | "jdk/net/MacOSXSocketOptions.keepAliveOptionsSupported0:()Z", [] =>
    let (x, h) := h.answer env "keep-alive options" []
    .ret (boolVal (agrees x)) h
  | "jdk/net/MacOSXSocketOptions.ipDontFragmentSupported0:()Z", [] =>
    let (x, h) := h.answer env "don't-fragment option" []
    .ret (boolVal (agrees x)) h
  -- the keep-alive options of a connection: how long it is idle before the first probe, the
  -- time between probes (seconds), the number of probes
  | "jdk/net/MacOSXSocketOptions.setTcpKeepAliveTime0:(II)V", [.int fd, .int v] => keepAliveSet h fd "keep-alive idle" v
  | "jdk/net/MacOSXSocketOptions.setTcpKeepAliveIntvl0:(II)V", [.int fd, .int v] => keepAliveSet h fd "keep-alive interval" v
  | "jdk/net/MacOSXSocketOptions.setTcpKeepAliveProbes0:(II)V", [.int fd, .int v] => keepAliveSet h fd "keep-alive probes" v
  | "jdk/net/MacOSXSocketOptions.getTcpKeepAliveTime0:(I)I", [.int fd] => keepAliveGet env h fd "keep-alive idle"
  | "jdk/net/MacOSXSocketOptions.getTcpKeepAliveIntvl0:(I)I", [.int fd] => keepAliveGet env h fd "keep-alive interval"
  | "jdk/net/MacOSXSocketOptions.getTcpKeepAliveProbes0:(I)I", [.int fd] => keepAliveGet env h fd "keep-alive probes"
  -- the ports the system gives to sockets that ask for none (`Heap.sockBound`)
  | "sun/net/PortConfig.getLower0:()I", [] => .ret (some (.int 49152#32)) h
  | "sun/net/PortConfig.getUpper0:()I", [] => .ret (some (.int 65535#32)) h
  -- "don't fragment": what the program has set; the system's, if it has set nothing
  | "jdk/net/MacOSXSocketOptions.setIpDontFragment0:(IZZ)V", [.int fd, .int v, .int _] =>
    bif (h.sstate fd.toNat).isSome then .ret none (h.sset fd.toNat "don't fragment" v.toNat)
    else .fail (.unsupported "a descriptor that is no socket of the model")
  | "jdk/net/MacOSXSocketOptions.getIpDontFragment0:(IZ)Z", [.int fd, .int _] =>
    (match h.sstate fd.toNat, h.sget fd.toNat "don't fragment" with
     | some _, some v => .ret (boolVal (!decide (v = 0))) h
     | some _, none =>
       let (x, h) := h.answer env "socket option" [0#64, 0#64]
       .ret (boolVal (!agrees x)) h
     | none, _ => .fail (.unsupported "a descriptor that is no socket of the model"))
  -- Console.istty(): are standard input and standard output a terminal?
  | "java/io/Console.istty:()Z", [] =>
    let (x, h) := h.answer env "terminal" []
    .ret (boolVal (!agrees x)) h
  -- ProcessHandleImpl.parent0(pid, startTime): the parent's process id, or -1 if the process
  -- is not there (any more)
  -- ProcessHandleImpl.Info.info0(pid): what the system says of a process — the program it
  -- runs, who runs it, since when and for how much processor time: the environment's, each
  -- known or not (the arguments of the command the model leaves unknown).
  | "java/lang/ProcessHandleImpl$Info.info0:(J)V", [.ref (.addr info), .long pid] =>
    let (x, h1) := h.answer env "process start time" [pid]
    let h1 := h1.setFieldOf P info "startTime" (.long (lowBits 47 x))
    let (cpu, h2) := h1.answer env "process processor time" [pid]
    let h2 := h2.setFieldOf P info "totalTime" (.long (knownOrNot cpu))
    let h3 := match h2.answerText env "process command" [pid.toNat] with
      | (.ok r, h3) => ((h3.newStringUnits r).2).setFieldOf P info "command" (.ref (.addr (h3.newStringUnits r).1))
      | (.error _, h3) => h3
    let h4 := match h3.answerText env "process user" [pid.toNat] with
      | (.ok r, h4) => ((h4.newStringUnits r).2).setFieldOf P info "user" (.ref (.addr (h4.newStringUnits r).1))
      | (.error _, h4) => h4
    .ret none h4
  -- getProcessPids0(pid, pids, ppids, starttimes): `processPids`
  | "java/lang/ProcessHandleImpl.getProcessPids0:(J[J[J[J)I", [.long pid, .ref (.addr pa), .ref ppr, .ref str] =>
    processPids env h pid pa ppr str
  | "java/lang/ProcessHandleImpl.parent0:(JJ)J", [.long pid, .long _] =>
    let (x, h) := h.answer env "parent process id" [pid]
    .ret (some (.long (BitVec.ofInt 64 ((choice 4194305 x : Nat) - 1)))) h
  | "java/lang/ProcessHandleImpl.getCurrentPid0:()J", [] =>
    let (x, h) := h.answer env "process id" []
    .ret (some (.long (BitVec.ofNat 64 (1 + choice 4194304 x)))) h
  -- GC.maxObjectInspectionAge() (RMI's distributed collector asks, to collect when the JVM
  -- has not for long): the milliseconds since the collector last looked at the object it
  -- has not looked at for longest — the JVM's own account
  | "sun/rmi/transport/GC.maxObjectInspectionAge:()J", [] =>
    let (x, h) := h.answer env "time since the collector looked at every object" []
    .ret (some (.long (lowBits 63 x))) h
  -- Runtime.gc(): a collection, of what no frame of a thread holds either — the machine
  -- with threads has the frames (JVM/Threads.lean)
  | "java/lang/Runtime.gc:()V", [_] => needsThreads "Runtime.gc"
  -- ModelEnv (tools/rt): the questions that the model's Java code for the system's
  -- libraries asks the environment — a number about a number, a text about a text (`null`:
  -- the environment has none)
  | "jdk/internal/misc/ModelEnv.ask:(Ljava/lang/String;J)J", [.ref (.addr w), .long about] =>
    (match h.strUnits? w with
     | some us =>
       let (x, h) := h.answer env (String.ofList (us.map Char.ofNat)) [about]
       .ret (some (.long x)) h
     | none => .fail .stuck)
  | "jdk/internal/misc/ModelEnv.outside:(Ljava/lang/String;)V", [.ref (.addr w)] =>
    (match h.strUnits? w with
     | some us => .fail (.unsupported (String.ofList (us.map Char.ofNat)))
     | none => .fail .stuck)
  | "jdk/internal/misc/ModelEnv.text:(Ljava/lang/String;Ljava/lang/String;)Ljava/lang/String;", [.ref (.addr w), .ref (.addr about)] =>
    (match h.strUnits? w, h.strUnits? about with
     | some us, some arg =>
       (match h.answerText env (String.ofList (us.map Char.ofNat)) arg with
        | (.ok r, h) => .ret (some (.ref (.addr (h.newStringUnits r).1))) (h.newStringUnits r).2
        | (.error _, h) => .ret (some (.ref .null)) h)
     | _, _ => .fail .stuck)
  -- is the process in a session with the window system (macOS)?  If it is not, the JDK is
  -- headless by default: the environment's
  | "sun/awt/PlatformGraphicsInfo.isInAquaSession:()Z", [] =>
    let (x, h) := h.answer env "session with the window system" []
    .ret (boolVal (agrees x)) h
  -- the environment variables: name, value, name, value, ... as byte arrays
  | "java/lang/ProcessEnvironment.environ:()[[B", [] =>
    let r := env.environ.foldl (fun (acc : Array Ref × Heap) nv =>
      let a := acc.2.newBytes (utf8Of (utf16 nv.1))
      let b := a.2.newBytes (utf8Of (utf16 nv.2))
      ((acc.1.push (.addr a.1)).push (.addr b.1), b.2)) (#[], h)
    .ret (some (.ref (.addr r.2.size))) (r.2.alloc (.rarr (.arr (.prim .byte)) r.1))
  -- checksums
  | "java/util/zip/CRC32.update:(II)I", [.int crc, .int b] =>
    .ret (some (.int (BitVec.ofNat 32 (crc32Update crc.toNat [b.toNat % 256])))) h
  | "java/util/zip/CRC32.updateBytes0:(I[BII)I", [.int crc, .ref (.addr b), .int off, .int len] =>
    (match h.readBytes b off.toNat len.toNat with
     | some bytes => .ret (some (.int (BitVec.ofNat 32 (crc32Update crc.toNat bytes)))) h
     | none => .fail .stuck)
  | "java/util/zip/CRC32.updateByteBuffer0:(IJII)I", [.int crc, .long addr, .int off, .int len] =>
    (match (byteLoc h .null (addr.toNat + off.toNat)).bind fun (a, p) => h.readBytes a p len.toNat with
     | some bytes => .ret (some (.int (BitVec.ofNat 32 (crc32Update crc.toNat bytes)))) h
     | none => unsafeOutside)
  | "java/util/zip/Adler32.update:(II)I", [.int ad, .int b] =>
    .ret (some (.int (BitVec.ofNat 32 (adler32Update ad.toNat [b.toNat % 256])))) h
  | "java/util/zip/Adler32.updateBytes:(I[BII)I", [.int ad, .ref (.addr b), .int off, .int len] =>
    (match h.readBytes b off.toNat len.toNat with
     | some bytes => .ret (some (.int (BitVec.ofNat 32 (adler32Update ad.toNat bytes)))) h
     | none => .fail .stuck)
  | "java/util/zip/Adler32.updateByteBuffer:(IJII)I", [.int ad, .long addr, .int off, .int len] =>
    (match (byteLoc h .null (addr.toNat + off.toNat)).bind fun (a, p) => h.readBytes a p len.toNat with
     | some bytes => .ret (some (.int (BitVec.ofNat 32 (adler32Update ad.toNat bytes)))) h
     | none => unsafeOutside)
  | "java/lang/Runtime.freeMemory:()J", [_] =>
    let (x, h) := h.answer env "freeMemory" []
    .ret (some (.long (lowBits 63 x))) h
  -- System properties as the JVM hands them to the library at start-up
  | "jdk/internal/util/SystemProps$Raw.vmProperties:()[Ljava/lang/String;", [] =>
    .ret (some (.ref (.addr (h.newStrings (env.vmProps.map some)).1))) (h.newStrings (env.vmProps.map some)).2
  | "jdk/internal/util/SystemProps$Raw.platformProperties:()[Ljava/lang/String;", [] =>
    .ret (some (.ref (.addr (h.newStrings env.platformProps).1))) (h.newStrings env.platformProps).2
  -- java.io.FileDescriptor (Unix): no handle; whether a standard stream was opened for
  -- appending is the launcher's business
  | "java/io/FileDescriptor.getHandle:(I)J", [.int _] => .ret (some (.long (-1 : BitVec 64))) h
  | "java/io/FileDescriptor.getAppend:(I)Z", [.int _] =>
    let (x, h) := h.answer env "append mode" []
    .ret (some (.int (BitVec.ofNat 32 (choice 2 x)))) h
  -- java.io.FileOutputStream: the bytes written to standard output and standard error
  -- FileInputStream.open0(name): open the file for reading.  The environment gives its bytes,
  -- or the reason why it cannot be opened (FileNotFoundException: "name (reason)").
  -- Descriptors are numbered from 3 in the order they are opened.
  | "java/io/FileInputStream.open0:(Ljava/lang/String;)V", [.ref (.addr s), .ref (.addr na)] =>
    (match h.strUnits? na, streamFd P h s with
     | some name, some (d, _) => (h.ioPath env name true).elim unclearName fun p => openFile env refl P h d name p false false false false
     | _, _ => .fail .stuck)
  -- FileInputStream.readBytes(b, off, len) (libjava `readBytes`): NullPointerException for a
  -- null array, IndexOutOfBoundsException for a bad range, 0 for len = 0, IOException
  -- "Stream Closed" for a closed stream; otherwise the number of bytes read, or -1 at the end
  | "java/io/FileInputStream.readBytes:([BII)I", [.ref (.addr s), .ref b, .int off, .int len] =>
    readInto env refl P h s b off len
  -- FileInputStream.read0(): one byte (0..255), or -1 at the end
  | "java/io/FileInputStream.read0:()I", [.ref (.addr s)] => readOne env refl P h s
  -- FileInputStream.available0(): how many bytes can be read without blocking: for a file
  -- the model opened, what is left of it; for standard input the environment's answer, at
  -- most what is left
  | "java/io/FileInputStream.available0:()I", [.ref (.addr s)] =>
    (match streamFd P h s with
     | some (_, fd) =>
       bif decide (fd = -1#32) then throwNamed refl "ioException" (utf16 "Stream Closed") h
       else
         (match unread env h fd.toNat with
          | some (rest, _, _, h1) =>
            bif decide (fd = 0#32) || h1.isPipe fd.toNat then
              let (x, h1) := h1.answer env "bytes available" [BitVec.ofNat 64 rest.length]
              .ret (some (.int (BitVec.ofNat 32 (choice (rest.length + 1) x)))) h1
            else .ret (some (.int (BitVec.ofNat 32 (min rest.length 2147483647)))) h1
          | none => .fail (.unsupported "a descriptor the model has no record of"))
     | none => .fail .stuck)
  -- FileDescriptor.close0() (libjava `fileDescriptorClose`): the field `fd` becomes -1
  | "java/io/FileDescriptor.close0:()V", [.ref (.addr d)] =>
    (match h.get? d with
     | some (.obj dc dfs) => .ret none (h.put d (.obj dc (P.setField dc dfs "fd" (.int (-1#32)))))
     | o => .fail (badObj o))
  | "java/io/FileOutputStream.writeBytes:([BIIZ)V", [.ref s, .ref (.addr b), .int off, .int len, .int _] =>
    (match h.get? b with
     | some (.iarr .byte d) =>
       bif !off.slt 0#32 && !len.slt 0#32 && decide (off.toNat + len.toNat ≤ d.size) then
         (match writeOut P h s (((d.toList.drop off.toNat).take len.toNat).map fun x => x.toNat % 256) with
          | .ok r => r
          | .error msg => throwNamed refl "ioException" (utf16 msg) h)
       else throwNamed refl "indexOutOfBounds" [] h
     | o => .fail (badObj o))
  | "java/io/FileOutputStream.write:(IZ)V", [.ref s, .int b, .int _] =>
    (match writeOut P h s [b.toNat % 256] with
          | .ok r => r
          | .error msg => throwNamed refl "ioException" (utf16 msg) h)
  -- FileOutputStream.open0(name, append) (libjava `fileOpen` with O_WRONLY | O_CREAT and
  -- O_APPEND or O_TRUNC): the file is made if it is not there, and emptied unless it is opened
  -- for appending.  FileNotFoundException "name (reason)" for a directory, or if the
  -- directory the file would be in does not exist.
  | "java/io/FileOutputStream.open0:(Ljava/lang/String;Z)V", [.ref (.addr s), .ref (.addr na), .int append] =>
    (match h.strUnits? na, streamFd P h s with
     | some name, some (d, _) => (h.ioPath env name true).elim unclearName fun p => openFile env refl P h d name p true true (decide (append = 0#32)) (decide (append ≠ 0#32))
     | _, _ => .fail .stuck)
  -- RandomAccessFile.open0(name, mode): mode 1 is read-only (the file must exist), with 2
  -- (read-write) the file is made if it is not there; it is never emptied
  | "java/io/RandomAccessFile.open0:(Ljava/lang/String;I)V", [.ref (.addr s), .ref (.addr na), .int mode] =>
    (match h.strUnits? na, streamFd P h s with
     | some name, some (d, _) => (h.ioPath env name true).elim unclearName fun p => openFile env refl P h d name p (decide ((mode.toNat / 2) % 2 = 1)) (decide ((mode.toNat / 2) % 2 = 1)) false false
     | _, _ => .fail .stuck)
  | "java/io/RandomAccessFile.readBytes0:([BII)I", [.ref (.addr s), .ref b, .int off, .int len] =>
    readInto env refl P h s b off len
  | "java/io/RandomAccessFile.read0:()I", [.ref (.addr s)] => readOne env refl P h s
  | "java/io/RandomAccessFile.writeBytes0:([BII)V", [.ref s, .ref (.addr b), .int off, .int len] =>
    (match h.get? b with
     | some (.iarr .byte d) =>
       bif !off.slt 0#32 && !len.slt 0#32 && decide (off.toNat + len.toNat ≤ d.size) then
         (match writeOut P h s (((d.toList.drop off.toNat).take len.toNat).map fun x => x.toNat % 256) with
          | .ok r => r
          | .error msg => throwNamed refl "ioException" (utf16 msg) h)
       else throwNamed refl "indexOutOfBounds" [] h
     | o => .fail (badObj o))
  | "java/io/RandomAccessFile.write0:(I)V", [.ref s, .int b] =>
    (match writeOut P h s [b.toNat % 256] with
          | .ok r => r
          | .error msg => throwNamed refl "ioException" (utf16 msg) h)
  -- the position of an open file, its length, moving the position, cutting or extending it
  | "java/io/RandomAccessFile.getFilePointer:()J", [.ref (.addr s)] =>
    withFile refl P h s fun _ _ pos _ => .ret (some (.long (BitVec.ofNat 64 pos))) h
  | "java/io/FileInputStream.position0:()J", [.ref (.addr s)] =>
    withFile refl P h s fun _ _ pos _ => .ret (some (.long (BitVec.ofNat 64 pos))) h
  | "java/io/RandomAccessFile.length0:()J", [.ref (.addr s)] =>
    withFile refl P h s fun _ _ _ d => .ret (some (.long (BitVec.ofNat 64 d.size))) h
  | "java/io/FileInputStream.length0:()J", [.ref (.addr s)] =>
    withFile refl P h s fun _ _ _ d => .ret (some (.long (BitVec.ofNat 64 d.size))) h
  | "java/io/RandomAccessFile.seek0:(J)V", [.ref (.addr s), .long pos] =>
    withFile refl P h s fun pc _ _ _ => .ret none (h.setPosition pc pos.toNat)
  -- FileInputStream.skip0(n) (lseek SEEK_CUR): the position may go past the end, not before
  -- the start; the answer is how far it moved
  | "java/io/FileInputStream.skip0:(J)J", [.ref (.addr s), .long n] =>
    withFile refl P h s fun pc _ pos _ =>
      bif (BitVec.ofNat 64 pos + n).slt 0#64 then throwNamed refl "ioException" (utf16 "Invalid argument") h
      else .ret (some (.long n)) (h.setPosition pc (BitVec.ofNat 64 pos + n).toNat)
  -- RandomAccessFile.setLength0(n) (ftruncate): cut, or extended with zeros; a position past
  -- the new end moves to it
  -- setLength0: a length that is no length is the system's error (`ftruncate`: EINVAL); a file
  -- of more bytes than the model would hold one by one is outside it
  | "java/io/RandomAccessFile.setLength0:(J)V", [.ref (.addr s), .long n] =>
    withFile refl P h s fun pc dc pos d =>
      bif n.slt 0#64 then throwNamed refl "ioException" (utf16 "Invalid argument") h
      else bif tooLong n.toNat then .fail (.unsupported "a very long file")
      else
      .ret none ((((h.put dc (.iarr .byte ((d.toList.take n.toNat ++ List.replicate (n.toNat - d.size) 0#32).toArray))).setPosition pc
        (min pos n.toNat))).fsForget ("mtime@" ++ toString dc))
  -- is the descriptor open on a regular file?  One the model opened is; for standard input
  -- the environment knows
  | "java/io/FileInputStream.isRegularFile0:(Ljava/io/FileDescriptor;)Z", [.ref _, .ref (.addr d)] =>
    (match h.field? P d "fd" with
     | some (.int n) =>
       bif (h.named.lookup ("descriptor " ++ toString n.toNat ++ " data")).isSome && !decide (n = 0#32) then .ret (boolVal true) h
       else
         let (x, h) := h.answer env "regular file" [n.zeroExtend 64]
         .ret (boolVal (!agrees x)) h
     | _ => .fail .stuck)
  | "java/io/FileDescriptor.sync0:()V", [.ref _] => .ret none h
  -- java.io.File on Unix: questions about a path, and changes to the file system
  | "java/io/UnixFileSystem.getLength0:(Ljava/io/File;)J", [.ref _, .ref (.addr f)] =>
    (match filePath? P h f with
     | some name =>
       (h.ioPath env name true).elim unclearName fun p =>
       (match h.fsKind env p with
        | (.file, h1) =>
          (match h1.fsData env p with
           | .ok (a, h2) => .ret (some (.long (BitVec.ofNat 64 (match h2.get? a with | some (.iarr _ d) => d.size | _ => 0)))) h2
           | .error (_, h2) => .ret (some (.long 0#64)) h2)
        | (.absent, h1) => .ret (some (.long 0#64)) h1
        -- (the size of a directory or a device is the file system's business)
        | (_, h1) => (match h1.answer env "file length" (p.map (BitVec.ofNat 64)) with | (x, h2) => .ret (some (.long x)) h2))
     | none => .fail (badObj (h.get? f)))
  | "java/io/UnixFileSystem.getLastModifiedTime0:(Ljava/io/File;)J", [.ref _, .ref (.addr f)] =>
    (match filePath? P h f with
     | some name =>
       (h.ioPath env name true).elim unclearName fun p =>
       (match h.fsKind env p with
        | (.absent, h1) => .ret (some (.long 0#64)) h1
        -- (in milliseconds; the time the program has set — `setLastModified`, `futimens` —, or
        -- the environment's, as `stat` gives it)
        | (k, h1) =>
          let (ident, h1) := match k with
            | .file => (match h1.fsData env p with | .ok (a, h') => (a, h') | .error (_, h') => (0, h'))
            | _ => (0, h1)
          (match h1.fsStampOf "mtime" ident p with
           | some ns => .ret (some (.long (BitVec.ofInt 64 ((stampTime ns).fdiv 1000000)))) h1
           | none =>
             -- (the time the environment gives is the file's from now on, as for `stat` —
             -- `Heap.statInto` —: of a file whose contents the heap has, and of what is no file)
             let (t, h2) := h1.fileTimeAt env h1.asked 1 (p.map (BitVec.ofNat 64))
             let known := h1.keepsTime (k == .file) ident p
             .ret (some (.long (1000#64 * t.1 + BitVec.ofNat 64 (t.2.toNat / 1000000))))
               (bif known then h2.ask.fsKeep (fsAbout "mtime" ident p) (stampNat (t.1.toNat * 1000000000 + t.2.toNat)) else h2.ask)))
     | none => .fail (badObj (h.get? f)))
  -- (no permissions: what exists can be read, written and executed)
  -- checkAccess0(file, access) (`access`): false if nothing is there; otherwise whether the
  -- program may read (4), write (2) or execute (1) it is the environment's
  | "java/io/UnixFileSystem.checkAccess0:(Ljava/io/File;I)Z", [.ref _, .ref (.addr f), .int mode] =>
    (match filePath? P h f with
     | some name =>
       (h.ioPath env name true).elim unclearName fun p =>
       (match h.fsKind env p with
        | (.absent, h1) => .ret (boolVal false) h1
        | (_, h1) => (match h1.fsAccess env p mode.toNat with | (b, h2) => .ret (boolVal b) h2))
     | none => .fail (badObj (h.get? f)))
  -- createFileExclusively0(path) (open with O_CREAT | O_EXCL): false if something is there;
  -- IOException if the directory is not
  | "java/io/UnixFileSystem.createFileExclusively0:(Ljava/lang/String;)Z", [.ref _, .ref (.addr na)] =>
    (match h.strUnits? na with
     | some name =>
       (h.ioPath env name false).elim unclearName fun p =>
       (match h.fsKind env p with
        | (.absent, h1) =>
          (match h1.fsKind env (parentPath p) with
           | (.dir, h2) => .ret (boolVal true) ((h2.fsCreate p).2.fsSetMode p (madeMode env 438))
           | (.absent, h2) => throwNamed refl "ioException" (utf16 "No such file or directory") h2
           | (_, h2) => throwNamed refl "ioException" (utf16 "Not a directory") h2)
        | (_, h1) => .ret (boolVal false) h1)
     | none => .fail (badObj (h.get? na)))
  -- delete0 (remove): a file, or a directory with nothing in it
  | "java/io/UnixFileSystem.delete0:(Ljava/io/File;)Z", [.ref _, .ref (.addr f)] =>
    (match filePath? P h f with
     | some name =>
       (h.ioPath env name false).elim unclearName fun p =>
       (match h.fsKind env p with
        | (.absent, h1) => .ret (boolVal false) h1
        | (.dir, h1) =>
          (match h1.fsEntries env p with
           | ([], h2) => .ret (boolVal true) (h2.fsRecord p "gone" 0)
           | (_, h2) => .ret (boolVal false) h2)
        | (_, h1) => .ret (boolVal true) (h1.fsRecord p "gone" 0))
     | none => .fail (badObj (h.get? f)))
  -- createDirectory0 (mkdir): true if the directory was made
  | "java/io/UnixFileSystem.createDirectory0:(Ljava/io/File;)Z", [.ref _, .ref (.addr f)] =>
    (match filePath? P h f with
     | some name =>
       (h.ioPath env name false).elim unclearName fun p =>
       (match h.fsKind env p with
        | (.absent, h1) =>
          (match h1.fsKind env (parentPath p) with
           | (.dir, h2) => .ret (boolVal true) ((h2.fsRecord p "dir" 0).fsSetMode p (madeMode env 511))
           | (_, h2) => .ret (boolVal false) h2)
        | (_, h1) => .ret (boolVal false) h1)
     | none => .fail (badObj (h.get? f)))
  -- list0 (readdir): the names in a directory, `null` if it is not one.  Their order is the
  -- file system's ("there is no guarantee that the name strings in the resulting array will
  -- appear in any specific order"): the environment says where the list starts.
  | "java/io/UnixFileSystem.list0:(Ljava/io/File;)[Ljava/lang/String;", [.ref _, .ref (.addr f)] =>
    (match filePath? P h f with
     | some name =>
       (h.ioPath env name true).elim unclearName fun p =>
       (match h.fsKind env p with
        | (.dir, h1) =>
          -- (the directory is read: a time of access the program had set for it is the system's again)
          (match (h1.fsForget (fsKey "atime" p)).fsEntries env p with
           | (names, h2) =>
             bif names.any (fun n => !plainName n) then composedNames else
             let l := h2.listedAt env h2.asked names
             let h3 := bif decide (names.length ≤ 1) then l.2 else l.2.ask
             let r := l.1.foldl (fun (acc : Array Ref × Heap) n =>
               (acc.1.push (.addr (acc.2.newStringUnits n).1), (acc.2.newStringUnits n).2)) (#[], h3)
             .ret (some (.ref (.addr r.2.size))) (r.2.alloc (.rarr (.cls Cls.string) r.1)))
        | (_, h1) => .ret (some (.ref .null)) h1)
     | none => .fail (badObj (h.get? f)))
  -- rename0: a regular file moves (onto another regular file, which it replaces); other
  -- cases are outside the model
  | "java/io/UnixFileSystem.rename0:(Ljava/io/File;Ljava/io/File;)Z", [.ref _, .ref (.addr f), .ref (.addr g)] =>
    (match filePath? P h f, filePath? P h g with
     | some from_, some to_ =>
       (h.ioPath env from_ false).elim unclearName fun p =>
       (h.ioPath env to_ false).elim unclearName fun q =>
       -- (a file renamed to another spelling of its own name: what the name is then is the volume's)
       bif decide (p = q) && !((pathParts (utf16 env.cwd) to_).getLast? == (pathParts [] q).getLast?) then
         .fail (.unsupported "renaming a file to another spelling of its own name")
       else
       (match h.fsKind env p with
        | (.absent, h1) => .ret (boolVal false) h1
        | (.file, h1) =>
          (match h1.fsKind env q with
           | (.dir, h2) => .ret (boolVal false) h2
           | (.other, _) => .fail (.unsupported "renaming a file onto something that is not a file")
           | (_, h2) =>
             (match h2.fsData env p with
              | .error _ => .fail (.unsupported "renaming a file the environment does not give the contents of")
              | .ok (a, h3) =>
                (match h3.fsKind env (parentPath q) with
                 | (.dir, h4) => .ret (boolVal true) ((h4.fsRecord p "gone" 0).fsRecord q "file" a)
                 | (_, h4) => .ret (boolVal false) h4)))
        | (.dir, h1) =>
          (match renameDir env h1 p q with
           | some (.ok h2) => .ret (boolVal true) h2
           | some (.error (_, h2)) => .ret (boolVal false) h2
           | none => .fail (.unsupported "renaming a directory that the program did not make, or onto one"))
        | (_, _) => .fail (.unsupported "renaming something that is neither a file nor a directory"))
     | _, _ => .fail .stuck)
  -- setLastModifiedTime0(file, milliseconds): false if nothing is there (libjava: the time of
  -- the last access stays what it is — the environment's, unless the program has set it)
  | "java/io/UnixFileSystem.setLastModifiedTime0:(Ljava/io/File;J)Z", [.ref _, .ref (.addr f), .long ms] =>
    (match filePath? P h f with
     | some name =>
       (h.ioPath env name true).elim unclearName fun p =>
       bif ms.slt 0#64 then .fail (.unsupported "a time of a file before 1970")
       else
         (match h.fsKind env p with
          | (.absent, h1) => .ret (boolVal false) h1
          | (.file, h1) =>
            (match h1.fsData env p with
             | .ok (a, h2) =>
               .ret (boolVal true) (h2.fsModifiedAt a p (stampNat (ms.toNat * 1000000)))
             | .error (_, h2) => .ret (boolVal false) h2)
          | (.dir, h1) =>
            .ret (boolVal true) (h1.fsModifiedAt 0 p (stampNat (ms.toNat * 1000000)))
          | (_, h1) => .fail (.unsupported "the times of what is neither a file nor a directory"))
     | none => .fail (badObj (h.get? f)))
  -- setReadOnly0(file), setPermission0(file, access, enable, ownerOnly) (libjava: `stat`, then
  -- `chmod` with the bits taken away or changed — for the owner, or for the owner, the group
  -- and the others; access: 4 read, 2 write, 1 execute): false if nothing is there
  | "java/io/UnixFileSystem.setReadOnly0:(Ljava/io/File;)Z", [.ref _, .ref (.addr f)] =>
    (match filePath? P h f with
     | some name =>
       (h.ioPath env name true).elim unclearName fun p =>
       h.fsChmod env p fun m => m - m / 128 % 2 * 128 - m / 16 % 2 * 16 - m / 2 % 2 * 2
     | none => .fail (badObj (h.get? f)))
  | "java/io/UnixFileSystem.setPermission0:(Ljava/io/File;IZZ)Z", [.ref _, .ref (.addr f), .int access, .int enable, .int ownerOnly] =>
    (match filePath? P h f with
     | some name =>
       -- (the bits of the three kinds of access, for the owner alone or for all three)
       let who : Nat := bif decide (ownerOnly = 0#32) then 73 else 64
       let bits := (bif decide (access.toNat / 4 % 2 = 1) then 4 * who else 0) + (bif decide (access.toNat / 2 % 2 = 1) then 2 * who else 0) +
                   (bif decide (access.toNat % 2 = 1) then who else 0)
       (h.ioPath env name true).elim unclearName fun p =>
       h.fsChmod env p fun m =>
         (List.range 12).foldl (fun acc i =>
           let had := m / 2 ^ i % 2
           let now := bif decide (bits / 2 ^ i % 2 = 1) then (bif decide (enable = 0#32) then 0 else 1) else had
           acc + now * 2 ^ i) 0
     | none => .fail (badObj (h.get? f)))
  | "java/io/UnixFileSystem.getSpace0:(Ljava/io/File;I)J", [.ref _, .ref _, .int t] =>
    let (x, h) := h.answer env "disk space" [t.zeroExtend 64]
    .ret (some (.long (lowBits 63 x))) h
  | "java/io/UnixFileSystem.getNameMax0:(Ljava/lang/String;)J", [.ref _, .ref _] =>
    let (x, h) := h.answer env "longest file name" []
    .ret (some (.long (BitVec.ofNat 64 (1 + choice 4096 x)))) h
  -- Enum constants (called from the model's version of Class.getEnumConstantsShared, which
  -- in the JDK finds and calls the method `values()` by reflection)
  | "jvm2lean/Boot.enumValues:(Ljava/lang/Class;)[Ljava/lang/Object;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match P c with
        | some C =>
          (match refl.declared c ("values:()[L" ++ C.name ++ ";") with
           | some g => .call (.static c g) [] h
           | none => .fail (.unsupported "an enum class without the method values() that javac generates"))
        | none => .fail .stuck)
     | _ => .fail .stuck)
  -- System.arraycopy
  | "java/lang/System.arraycopy:(Ljava/lang/Object;ILjava/lang/Object;II)V",
      [.ref src, .int srcPos, .ref dst, .int dstPos, .int len] =>
    (match src, dst with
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
       | _, _ => .fail .stuck)
  | _, [.ref e, .ref obj, .ref args] =>
    -- Boot.reflCallV / I / J / F / D / A: the call itself (after Boot.reflCheck)
    bif key.startsWith "jvm2lean/Boot.reflCall" then
      (match execOf refl P h e with
       | some (c, m) =>
         (match m.id, reflArgs refl P h args m with
          | some g, some vs => .call (reflTarget P c m g) (bif m.isStatic then vs else .ref obj :: vs) h
          | none, _ => .fail (.unsupported ("reflective call of a method that is not part of the translated program: " ++
                                           P.typeName (.cls c) ++ "." ++ m.name))
          | _, none => .fail .stuck)
       | none => .fail .stuck)
    else .fail (.unsupported ("native method " ++ key))
  | _, [.double v] =>
    (match mathName key with
     | some name =>
       bif inexactMath.contains name then
         (match libmExact name v with
          | some r => .ret (some (.double r)) h
          | none => askDouble env ("Math." ++ name) [v] h)
       else .fail (.unsupported ("native method " ++ key))
     | none => .fail (.unsupported ("native method " ++ key)))
  | _, [.double a, .double b] =>
    (match mathName key with
     | some name =>
       bif inexactMath.contains name then
         (match libmExact2 name a b with
          | some r => .ret (some (.double r)) h
          | none => askDouble env ("Math." ++ name) [a, b] h)
       else .fail (.unsupported ("native method " ++ key))
     | none => .fail (.unsupported ("native method " ++ key)))
  | _, _ => .fail (.unsupported ("native method " ++ key))

/-- Behaviour of the method `key` (`owner.name:descriptor`) on `args` (receiver first): the
    record of completed initialisations is the one it was called with (`NativeResult.keepDone`). -/
def nativeCall (env : Env) (refl : Meta) (P : ClassTable) (key : String) (args : List Value) (h : Heap) : NativeResult :=
  (nativeBody env refl P key args h).keepDone h

end JVM
