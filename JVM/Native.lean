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

namespace JVM

/-! ### The environment

What a run depends on although neither the program nor the specifications of the JVM and
the JDK determine it: the clock, identity hash codes, results the JDK specifies only up to
an error bound, the bit pattern of a NaN, the settings the launcher passes in.  Nothing is
assumed about it, so a statement proved for every `Env` holds on every machine.  Each
question the program asks is counted in `Heap.asked`, and gets its own answer. -/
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
deriving Inhabited

def ExecMeta.isStatic (e : ExecMeta) : Bool := decide ((e.modifiers / 8) % 2 = 1)
def ExecMeta.isPrivate (e : ExecMeta) : Bool := decide ((e.modifiers / 2) % 2 = 1)
def ExecMeta.isPublic (e : ExecMeta) : Bool := decide (e.modifiers % 2 = 1)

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
  /-- The id of the class with this internal name (`java/lang/reflect/Field`), if it is part of the program. -/
  classNamed : String → Option Nat

/-- One more question has been asked. -/
def Heap.ask (h : Heap) : Heap := { h with asked := h.asked + 1 }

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

def boolVal (b : Bool) : Option Value := some (.int (bif b then 1#32 else 0#32))

namespace ClassTable

/-- Name of a type as `Class.getName` gives it (JLS §13.1 binary name; arrays as descriptors). -/
def elemDesc (P : ClassTable) : Ty → String
  | .prim .bool => "Z" | .prim .byte => "B" | .prim .char => "C" | .prim .short => "S"
  | .prim .int => "I" | .prim .float => "F" | .long => "J" | .double => "D" | .void => "V"
  | .cls c => "L" ++ (match P c with | some C => C.name.replace "/" "." | none => "?") ++ ";"
  | .arr e => "[" ++ P.elemDesc e

def typeName (P : ClassTable) : Ty → String
  | .prim .bool => "boolean" | .prim .byte => "byte" | .prim .char => "char" | .prim .short => "short"
  | .prim .int => "int" | .prim .float => "float" | .long => "long" | .double => "double" | .void => "void"
  | .cls c => (match P c with | some C => C.name.replace "/" "." | none => "?")
  | .arr e => "[" ++ P.elemDesc e

/-- Is `t` (or its innermost element type) a class generated at run time? -/
def isHiddenTy (P : ClassTable) : Ty → Bool
  | .cls c => (match P c with | some C => C.hidden | none => false)
  | .arr e => P.isHiddenTy e
  | _ => false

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
  | "atan" => bif v.isZero then some v else none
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
  .ret (some (.double (F64.canon (env.answer h.asked what args)))) h.ask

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
  key == "jdk/internal/misc/VM.initialize:()V" ||
  -- tells the JVM which Module object stands for the boot loader's unnamed module
  key == "jdk/internal/loader/BootLoader.setBootLoaderUnnamedModule0:(Ljava/lang/Module;)V"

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

/-- Byte `p` of the contents of a primitive array (elements little-endian). -/
def HeapObj.byteAt? : HeapObj → Nat → Option Nat
  | .iarr k d, p => (d[p / k.bytes]?).map fun v => (v.toNat / 256 ^ (p % k.bytes)) % 256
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

/-- `Unsafe.get<K>(o, offset)`. -/
def unsafeGet (h : Heap) (k : UKind) (o : Ref) (off : I64) : Except NativeResult Value :=
  match o with
  | .null => .error (.fail (.unsupported "Unsafe access to memory outside the Java heap"))
  | .addr a =>
    match h.get? a with
    | some (.obj _ fs) =>
      bif decide (staticBase ≤ off.toNat) then
        -- a static field of the class this `Class` object stands for
        (match (h.mirrorOf? a).bind fun t => match t with | .cls c => h.staticsOf? c | _ => none with
         | some vs =>
           (match vs[(off.toNat - staticBase) / 8]? with
            | some v => bif decide (off.toNat % 8 = 0) && k.fits v then .ok v else .error unsafeOut
            | none => .error unsafeOut)
         | none => .error unsafeOut)
      else
      (match fs[off.toNat / 8 - 2]? with
       | some v => bif decide (off.toNat % 8 = 0) && decide (16 ≤ off.toNat) && k.fits v then .ok v else .error unsafeOut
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
def unsafePut (h : Heap) (k : UKind) (o : Ref) (off : I64) (v : Value) : Except NativeResult Heap :=
  match o with
  | .null => .error (.fail (.unsupported "Unsafe access to memory outside the Java heap"))
  | .addr a =>
    match h.get? a with
    | some (.obj c fs) =>
      bif decide (staticBase ≤ off.toNat) then
        (match (h.mirrorOf? a).bind fun t => match t with | .cls sc => (h.staticsOf? sc).map fun vs => (sc, vs) | _ => none with
         | some (sc, vs) =>
           (match vs[(off.toNat - staticBase) / 8]? with
            | some old =>
              bif decide (off.toNat % 8 = 0) && k.fits old && k.fits v then
                .ok (h.setStatics sc (vs.setIfInBounds ((off.toNat - staticBase) / 8) v))
              else .error unsafeOut
            | none => .error unsafeOut)
         | none => .error unsafeOut)
      else
      (match fs[off.toNat / 8 - 2]? with
       | some old =>
         bif decide (off.toNat % 8 = 0) && decide (16 ≤ off.toNat) && k.fits old && k.fits v then
           .ok (h.put a (.obj c (fs.setIfInBounds (off.toNat / 8 - 2) v)))
         else .error unsafeOut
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
def unsafeCall (P : ClassTable) (name : String) (args : List Value) (h : Heap) : Option NativeResult :=
  match name, args with
  | "ensureClassInitialized0", [_, .ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => some (.init c h)
     | some _ => some (.ret none h)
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
  | "addressSize0", [_] => some (.ret (some (.int 8#32)) h)
  | "isBigEndian0", [_] => some (.ret (some (.int 0#32)) h)
  | "unalignedAccess0", [_] => some (.ret (some (.int 1#32)) h)
  | "fullFence", [_] => some (.ret none h)
  | "loadFence", [_] => some (.ret none h)
  | "storeFence", [_] => some (.ret none h)
  | "allocateUninitializedArray0", [_, .ref r, .int n] =>
    (match (h.mirrorTy? r).bind fun e => newArrayOf e n.toNat with
     | some o => bif n.slt 0#32 then some (.fail .stuck) else some (.ret (some (.ref (.addr h.size))) (h.alloc o))
     | none => some (.fail .stuck))
  | _, [_, .ref o, .long off] =>
    (match unsafeAccessor name with
     | some (false, k) =>
       (match unsafeGet h k o off with
        | .ok v => some (.ret (some v) h)
        | .error e => some e)
     | _ => none)
  | _, [_, .ref o, .long off, v] =>
    (match unsafeAccessor name with
     | some (true, k) =>
       (match unsafePut h k o off v with
        | .ok h' => some (.ret none h')
        | .error e => some e)
     | _ => none)
  | _, [_, .ref o, .long off, expected, v] =>
    (match unsafeCas name with
     | some (exchange, k) =>
       (match unsafeGet h k o off with
        | .ok cur =>
          bif decide (cur = expected) then
            (match unsafePut h k o off v with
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

/-- Writing `bytes` to the stream: recorded for the standard output and error streams (file
    descriptors 1 and 2), which the model assumes writable; other files are outside the model. -/
def writeOut (P : ClassTable) (h : Heap) (stream : Ref) (bytes : List Nat) : NativeResult :=
  match fdOf P h stream with
  | some n =>
    bif decide (n = 1#32) || decide (n = 2#32) then .ret none { h with out := (n.toNat, bytes) :: h.out }
    else .fail (.unsupported "writing to a file")
  | none => .fail (.unsupported "writing to a stream without a file descriptor")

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

/-- A new `java.lang.reflect.Field` for field number `slot` of class `c`, with the fields
    HotSpot's `Reflection::new_field` sets: the declaring class, the slot, the interned name,
    the type, the modifiers, the signature and the annotation bytes. -/
def newField (P : ClassTable) (fieldCls c slot : Nat) (f : FieldMeta) (h : Heap) : Option (Nat × Heap) :=
  match f.ty with
  | none => none
  | some t =>
    let nm := h.intern f.name
    let ty := nm.2.mirror P t
    let cl := ty.2.mirror P (.cls c)
    let sg : Ref × Heap :=
      match f.signature with
      | some s => (.addr (cl.2.newString s).1, (cl.2.newString s).2)
      | none => (.null, cl.2)
    let an : Ref × Heap :=
      bif f.annotated then (.addr sg.2.size, sg.2.alloc (.opaque "the annotations of a field (they refer to the class file's constant pool)"))
      else (.null, sg.2)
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
def newExec (P : ClassTable) (ec c slot : Nat) (e : ExecMeta) (isMethod : Bool) (h : Heap) : Option (Nat × Heap) :=
  match allSome e.params, allSome e.exceptions, e.ret with
  | some ps, some xs, some rt =>
    let cl := h.mirror P (.cls c)
    let pa := classArray P cl.2 ps
    let xa := classArray P pa.2 xs
    let sg : Ref × Heap :=
      match e.signature with
      | some s => (.addr (xa.2.newString s).1, (xa.2.newString s).2)
      | none => (.null, xa.2)
    let an := optOpaque sg.2 e.annotated "the annotations of a method (they refer to the class file's constant pool)"
    let pn := optOpaque an.2 e.paramAnnotated "the parameter annotations of a method"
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
      let rm := nm.2.mirror P rt
      let ad := optOpaque rm.2 e.hasDefault "the default value of an annotation method"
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
    acc.swapIfInBounds i ((env.answer k ("order " ++ toString t) []).toNat % (i + 1))) xs

/-- `Class.getDeclaredConstructors0` / `getDeclaredMethods0`: a new array with a new object
    per declared constructor (method), in an order the environment chooses. -/
def declaredExecs (env : Env) (P : ClassTable) (ec c : Nat) (execs : List ExecMeta) (isMethod publicOnly : Bool)
    (h : Heap) : Option (Nat × Heap) :=
  let sel := (execs.zipIdx.filter fun p =>
    (bif isMethod then p.1.name != "<init>" && p.1.name != "<clinit>" else p.1.name == "<init>") &&
    (!publicOnly || p.1.isPublic)).toArray
  let r := (envOrder env h.asked sel).foldl (fun (acc : Option (Array Ref × Heap)) (p : ExecMeta × Nat) =>
    match acc with
    | some (refs, h') => (newExec P ec c p.2 p.1 isMethod h').map fun q => (refs.push (.addr q.1), q.2)
    | none => none) (some (#[], h.ask))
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
  | .byte, .long, .int x => some (.long (x.signExtend 64)) | .char, .long, .int x => some (.long (x.signExtend 64))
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

/-- What a reflective call calls (`Reflection::invoke`): the method itself if it is static,
    private or a constructor; otherwise the method the receiver's class selects. -/
def reflTarget (P : ClassTable) (c : Nat) (e : ExecMeta) (g : Nat) : Target :=
  bif e.isStatic then .static c g
  else bif e.isPrivate || e.name == "<init>" then .special g
  else bif (match P c with | some C => C.isInterface | none => false) then .interface c g
  else .virtual g

/-- `Class.getDeclaredFields0(publicOnly)`: a new `Field[]` with a new `Field` per declared
    field, in class-file order (HotSpot's `JVM_GetClassDeclaredFields`). -/
def declaredFields (P : ClassTable) (fieldCls c : Nat) (fields : List FieldMeta) (publicOnly : Bool) (h : Heap) :
    Option (Nat × Heap) :=
  let r := (fields.zipIdx).foldl (fun (acc : Option (Array Ref × Heap)) (p : FieldMeta × Nat) =>
    match acc with
    | some (refs, h') =>
      bif publicOnly && decide (p.1.modifiers % 2 = 0) then some (refs, h')
      else (newField P fieldCls c p.2 p.1 h').map fun q => (refs.push (.addr q.1), q.2)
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

/-- Behaviour of the method `key` (`owner.name:descriptor`) on `args` (receiver first). -/
def nativeCall (env : Env) (refl : Meta) (P : ClassTable) (key : String) (args : List Value) (h : Heap) : NativeResult :=
  bif isLinkageOnly key then .ret none h else
  bif key.startsWith "jdk/internal/misc/Unsafe." then
    (match unsafeCall P (String.ofList ((key.toList.drop 25).takeWhile fun c => c != ':')) args h with
     | some r => r
     | none => .fail (.unsupported ("native method " ++ key)))
  else
  match key, args with
  -- java.lang.Float / java.lang.Double: conversions between a value and its bit pattern.
  -- The bits of a NaN are the hardware's choice (JLS §4.2.3): the environment picks a NaN
  -- pattern; in the other direction every NaN pattern denotes the model's single NaN.
  | "java/lang/Float.floatToRawIntBits:(F)I", [.float v] =>
    bif F32.isNaN v then .ret (some (.int (BitVec.ofNat 32 (nanBits (env.answer h.asked "NaN bits" []) 32 23)))) h.ask
    else .ret (some (.int v)) h
  | "java/lang/Float.intBitsToFloat:(I)F", [.int v] => .ret (some (.float (F32.canon v))) h
  | "java/lang/Double.doubleToRawLongBits:(D)J", [.double v] =>
    bif F64.isNaN v then .ret (some (.long (BitVec.ofNat 64 (nanBits (env.answer h.asked "NaN bits" []) 64 52)))) h.ask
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
       bif P.isSub c Cls.cloneable then .ret (some (.ref (.addr h.size))) (h.alloc (.obj c fs))
       else .sys .cloneNotSupported .opaque h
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
     | none => .fail .stuck)
  | "java/lang/Class.getSuperclass:()Ljava/lang/Class;", [.ref r] =>
    -- null for Object, interfaces, primitive types and void; Object for arrays
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match (P c).bind (·.super) with
        | some s => .ret (some (.ref (.addr (h.mirror P (.cls s)).1))) (h.mirror P (.cls s)).2
        | none => .ret (some (.ref .null)) h)
     | some (.arr _) => .ret (some (.ref (.addr (h.mirror P (.cls Cls.object)).1))) (h.mirror P (.cls Cls.object)).2
     | some _ => .ret (some (.ref .null)) h
     | none => .fail .stuck)
  | "java/lang/Class.isInstance:(Ljava/lang/Object;)Z", [.ref r, .ref o] =>
    (match h.mirrorTy? r with
     | some t =>
       (match o with
        | .null => .ret (boolVal false) h
        | .addr b =>
          (match h.tyOf? b with
           | some s => .ret (boolVal (P.subTy s t)) h
           | none => .fail (badObj (h.get? b))))
     | none => .fail .stuck)
  | "java/lang/Class.isAssignableFrom:(Ljava/lang/Class;)Z", [.ref r, .ref o] =>
    (match h.mirrorTy? r, o with
     | some _, .null => .sys .nullPointer .none h
     | some t, o =>
       (match h.mirrorTy? o with
        | some s => .ret (boolVal (P.assignable s t)) h
        | none => .fail .stuck)
     | none, _ => .fail .stuck)
  -- What the class file says about nesting (HotSpot: JVM_GetDeclaringClass,
  -- JVM_GetSimpleBinaryName, JVM_GetEnclosingMethodInfo); the strings are new objects
  | "java/lang/Class.getDeclaringClass0:()Ljava/lang/Class;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match refl.declaring c with
        | some d => .ret (some (.ref (.addr (h.mirror P (.cls d)).1))) (h.mirror P (.cls d)).2
        | none => .ret (some (.ref .null)) h)
     | some _ => .ret (some (.ref .null)) h
     | none => .fail .stuck)
  | "java/lang/Class.getSimpleBinaryName0:()Ljava/lang/String;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match refl.simpleName c with
        | some n => .ret (some (.ref (.addr (h.newString n).1))) (h.newString n).2
        | none => .ret (some (.ref .null)) h)
     | some _ => .ret (some (.ref .null)) h
     | none => .fail .stuck)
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
     | none => .fail .stuck)
  -- Reflection.getClassAccessFlags: the access flags as written in the class file
  -- (HotSpot: JVM_GetClassAccessFlags; `public final abstract` for a primitive type)
  | "jdk/internal/reflect/Reflection.getClassAccessFlags:(Ljava/lang/Class;)I", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (some (.int (BitVec.ofNat 32 (refl.classFlags c)))) h
     | some (.arr _) => .fail (.unsupported "Reflection.getClassAccessFlags of an array class")
     | some _ => .ret (some (.int 0x411#32)) h
     | none => .fail .stuck)
  -- Reference.refersTo0: is this the referent? (the model has no garbage collector: a
  -- reference keeps its referent until the program clears it)
  | "java/lang/ref/Reference.refersTo0:(Ljava/lang/Object;)Z", [.ref (.addr a), .ref o] =>
    (match h.get? a with
     | some (.obj c fs) =>
       (match (P.fieldIdx? c "referent").bind fun i => fs[i]? with
        | some (.ref x) => .ret (boolVal (decide (x = o))) h
        | _ => .fail .stuck)
     | other => .fail (badObj other))
  | "java/lang/ref/PhantomReference.refersTo0:(Ljava/lang/Object;)Z", [.ref (.addr a), .ref o] =>
    (match h.get? a with
     | some (.obj c fs) =>
       (match (P.fieldIdx? c "referent").bind fun i => fs[i]? with
        | some (.ref x) => .ret (boolVal (decide (x = o))) h
        | _ => .fail .stuck)
     | other => .fail (badObj other))
  -- Reflection on constructors and methods
  | "java/lang/Class.getDeclaredConstructors0:(Z)[Ljava/lang/reflect/Constructor;", [.ref r, .int publicOnly] =>
    (match refl.classNamed "java/lang/reflect/Constructor", h.mirrorTy? r with
     | some ec, some (.cls c) =>
       (match declaredExecs env P ec c (refl.execs c) false (!decide (publicOnly = 0#32)) h with
        | some q => .ret (some (.ref (.addr q.1))) q.2
        | none => .fail (.unsupported "reflection on a constructor with a type that is not part of the program"))
     | some ec, some _ => .ret (some (.ref (.addr h.size))) (h.alloc (.rarr (.cls ec) #[]))
     | none, _ => .fail (.unsupported "reflection (java.lang.reflect.Constructor is not part of the program)")
     | _, none => .fail .stuck)
  | "java/lang/Class.getDeclaredMethods0:(Z)[Ljava/lang/reflect/Method;", [.ref r, .int publicOnly] =>
    (match refl.classNamed "java/lang/reflect/Method", h.mirrorTy? r with
     | some ec, some (.cls c) =>
       (match declaredExecs env P ec c (refl.execs c) true (!decide (publicOnly = 0#32)) h with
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
         .fail (.unsupported "reflective call on an object that is not an instance of the declaring class (IllegalArgumentException)")
       else
         (match reflArgs refl P h args m with
          | some _ => .ret none h
          | none => .fail (.unsupported "reflective call with arguments that do not fit the parameters (IllegalArgumentException), or with a type that is not part of the program"))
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
       (match declaredFields P fc c (refl.fields c) (!decide (publicOnly = 0#32)) h with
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
       bif P.isHiddenTy t then .fail (.unsupported "the name of a class the JVM generates at run time (a lambda)")
       else
         (match (h.intern (P.typeName t)).2.get? a with
          | some (.obj c fs) =>
            .ret (some (.ref (.addr (h.intern (P.typeName t)).1)))
              ((h.intern (P.typeName t)).2.put a
                (.obj c (P.setField Cls.class_ fs "name" (.ref (.addr (h.intern (P.typeName t)).1)))))
          | _ => .fail .stuck)
     | none => .fail .stuck)
  -- java.lang.reflect.Array.newArray(componentType, length)
  | "java/lang/reflect/Array.newArray:(Ljava/lang/Class;I)Ljava/lang/Object;", [.ref r, .int n] =>
    (match (h.mirrorTy? r).bind fun e => newArrayOf e n.toNat with
     | some o =>
       bif n.slt 0#32 then .sys .negativeArraySize (nasMsg n) h
       else .ret (some (.ref (.addr h.size))) (h.alloc o)
     | none => .fail .stuck)
  -- java.lang.String.intern: the canonical object with these contents (this one, if there is none yet)
  | "java/lang/String.intern:()Ljava/lang/String;", [.ref (.addr a)] =>
    (match h.strUnits? a with
     | some us =>
       (match h.strings.lookup us with
        | some b => .ret (some (.ref (.addr b))) h
        | none => .ret (some (.ref (.addr a))) { h with strings := (us, a) :: h.strings })
     | none => .fail (badObj (h.get? a)))
  -- StringUTF16.isBigEndian: the byte order of `strBytes`
  | "java/lang/StringUTF16.isBigEndian:()Z", [] => .ret (some (.int 0#32)) h
  -- Thread.currentThread: the object the JVM created for the thread when it started
  -- (the model's boot method does that; see `tools/src/jvm2lean/Boot.java`)
  | "java/lang/Thread.currentThread:()Ljava/lang/Thread;", [] =>
    (match h.named.lookup "thread" with
     | some a => .ret (some (.ref (.addr a))) h
     | none => .fail (.unsupported "Thread.currentThread in a state the JVM's start-up has not set up"))
  | "jvm2lean/Boot.setCurrentThread:(Ljava/lang/Thread;)V", [.ref (.addr a)] =>
    .ret none { h with named := ("thread", a) :: h.named }
  | "jvm2lean/Boot.appLoader:()Ljava/lang/ClassLoader;", [] => .ret (some (.ref (h.loaderObj 2).1)) (h.loaderObj 2).2
  | "jvm2lean/Boot.platformLoader:()Ljava/lang/ClassLoader;", [] => .ret (some (.ref (h.loaderObj 1).1)) (h.loaderObj 1).2
  -- Class lookup by name (see the model's body of Class.forName0 in Boot.java).  The built-in
  -- loaders delegate upwards: a loader sees the classes of the loaders before it.
  | "jvm2lean/Boot.findClass:(Ljava/lang/String;Ljava/lang/ClassLoader;)Ljava/lang/Class;", [.ref n, .ref l] =>
    (match n with
     | .null => .sys .nullPointer .none h
     | .addr na =>
       (match h.strUnits? na, loaderKind h l with
        | some us, some k =>
          (match forNameTy refl (us.map Char.ofNat) with
           | some t =>
             bif decide (P.loaderOf t ≤ k) && !P.isHiddenTy t then .ret (some (.ref (.addr (h.mirror P t).1))) (h.mirror P t).2
             else .fail (.unsupported "Class.forName of a class the loader does not see (ClassNotFoundException)")
           | none =>
             .fail (.unsupported ("Class.forName(\"" ++ String.ofList (us.map Char.ofNat) ++
               "\"): no class of the translated program has this name")))
        | some _, none => .fail (.unsupported "Class.forName with a class loader the model does not know")
        | none, _ => .fail (badObj (h.get? na))))
  | "jvm2lean/Boot.init:(Ljava/lang/Class;)V", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .init c h
     | some _ => .ret none h          -- array and primitive types have nothing to initialise
     | none => .fail .stuck)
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
  | "java/lang/System.nanoTime:()J", [] => .ret (some (.long (env.answer h.asked "nanoTime" []))) h.ask
  | "java/lang/System.currentTimeMillis:()J", [] => .ret (some (.long (env.answer h.asked "currentTimeMillis" []))) h.ask
  -- Identity hash codes: the same for an object every time, otherwise unspecified
  | "java/lang/Object.hashCode:()I", [.ref (.addr a)] => .ret (some (.int (env.hash a))) h.ask
  | "java/lang/System.identityHashCode:(Ljava/lang/Object;)I", [.ref r] =>
    (match r with
     | .null => .ret (some (.int 0#32)) h
     | .addr a => .ret (some (.int (env.hash a))) h.ask)
  -- The machine
  | "java/lang/Runtime.availableProcessors:()I", [_] =>
    .ret (some (.int (BitVec.ofNat 32 ((env.answer h.asked "availableProcessors" []).toNat % 2147483647 + 1)))) h.ask
  | "java/lang/Runtime.maxMemory:()J", [_] =>
    .ret (some (.long (env.answer h.asked "maxMemory" [] &&& 0x7FFFFFFFFFFFFFFF#64))) h.ask
  | "java/lang/Runtime.totalMemory:()J", [_] =>
    .ret (some (.long (env.answer h.asked "totalMemory" [] &&& 0x7FFFFFFFFFFFFFFF#64))) h.ask
  | "java/lang/Runtime.freeMemory:()J", [_] =>
    .ret (some (.long (env.answer h.asked "freeMemory" [] &&& 0x7FFFFFFFFFFFFFFF#64))) h.ask
  -- System properties as the JVM hands them to the library at start-up
  | "jdk/internal/util/SystemProps$Raw.vmProperties:()[Ljava/lang/String;", [] =>
    .ret (some (.ref (.addr (h.newStrings (env.vmProps.map some)).1))) (h.newStrings (env.vmProps.map some)).2
  | "jdk/internal/util/SystemProps$Raw.platformProperties:()[Ljava/lang/String;", [] =>
    .ret (some (.ref (.addr (h.newStrings env.platformProps).1))) (h.newStrings env.platformProps).2
  -- java.io.FileDescriptor (Unix): no handle; whether a standard stream was opened for
  -- appending is the launcher's business
  | "java/io/FileDescriptor.getHandle:(I)J", [.int _] => .ret (some (.long (-1 : BitVec 64))) h
  | "java/io/FileDescriptor.getAppend:(I)Z", [.int _] =>
    .ret (some (.int (BitVec.ofNat 32 ((env.answer h.asked "append mode" []).toNat % 2)))) h.ask
  -- java.io.FileOutputStream: the bytes written to standard output and standard error
  | "java/io/FileOutputStream.writeBytes:([BIIZ)V", [.ref s, .ref (.addr b), .int off, .int len, .int _] =>
    (match h.get? b with
     | some (.iarr .byte d) =>
       bif !off.slt 0#32 && !len.slt 0#32 && decide (off.toNat + len.toNat ≤ d.size) then
         writeOut P h s (((d.toList.drop off.toNat).take len.toNat).map fun x => x.toNat % 256)
       else .fail (.unsupported "FileOutputStream.writeBytes outside the array")
     | o => .fail (badObj o))
  | "java/io/FileOutputStream.write:(IZ)V", [.ref s, .int b, .int _] => writeOut P h s [b.toNat % 256]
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
         bif !decide (k1 = k2) then .sys .arrayStore .opaque h
         else bif copyInRange srcPos dstPos len a1.size a2.size then
           .ret none (h.put d (.iarr k2 (copyWithin a1 srcPos.toNat a2 dstPos.toNat len.toNat)))
         else .sys .arrayIndex .opaque h
       | some (.larr b1 a1), some (.larr b2 a2) =>
         bif !decide (b1 = b2) then .sys .arrayStore .opaque h
         else bif copyInRange srcPos dstPos len a1.size a2.size then
           .ret none (h.put d (.larr b2 (copyWithin a1 srcPos.toNat a2 dstPos.toNat len.toNat)))
         else .sys .arrayIndex .opaque h
       | some (.rarr e1 a1), some (.rarr e2 a2) =>
         -- only the case that needs no check per element: every element of the source is
         -- assignable to the destination's component type
         bif copyInRange srcPos dstPos len a1.size a2.size then
           bif P.subTy e1 e2 then
             .ret none (h.put d (.rarr e2 (copyWithin a1 srcPos.toNat a2 dstPos.toNat len.toNat)))
           else
             (match copyChecked P h e2 a1 srcPos.toNat a2 dstPos.toNat len.toNat with
              | some (a2', true) => .ret none (h.put d (.rarr e2 a2'))
              | some (a2', false) => .sys .arrayStore .opaque (h.put d (.rarr e2 a2'))
              | none => .fail .stuck)
         else .sys .arrayIndex .opaque h
       | some (.opaque w), _ => .fail (.unsupported ("use of " ++ w))
       | _, some (.opaque w) => .fail (.unsupported ("use of " ++ w))
       | some _, some _ => .sys .arrayStore .opaque h
       | _, _ => .fail .stuck)
  | _, [.ref e, .ref obj, .ref args] =>
    -- Boot.reflCallV / I / J / F / D / A: the call itself (after Boot.reflCheck)
    bif key.startsWith "jvm2lean/Boot.reflCall" then
      (match execOf refl P h e with
       | some (c, m) =>
         (match m.id, reflArgs refl P h args m with
          | some g, some vs => .call (reflTarget P c m g) (bif m.isStatic then vs else .ref obj :: vs) h
          | none, _ => .fail (.unsupported ("reflective call of a method that is not part of the translated program: " ++ m.name))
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
         bif F64.isNaN a && F64.isNaN b then .ret (some (.double f64NaN)) h
         else askDouble env ("Math." ++ name) [a, b] h
       else .fail (.unsupported ("native method " ++ key))
     | none => .fail (.unsupported ("native method " ++ key)))
  | _, _ => .fail (.unsupported ("native method " ++ key))

end JVM
