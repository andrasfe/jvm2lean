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
  | .addr a => (match h.get? a with | some (.mirror t) => some t | _ => none)
  | .null => none

/-- A new array with component type `e` and `n` elements, each the zero of the type. -/
def newArrayOf (e : Ty) (n : Nat) : Option HeapObj :=
  match e with
  | .prim k => some (.iarr k (Array.replicate n 0#32))
  | .long => some (.larr false (Array.replicate n 0#64))
  | .double => some (.larr true (Array.replicate n 0#64))
  | .void => none
  | e => some (.rarr e (Array.replicate n .null))

/-- System properties that only tune the JDK and exist only if the user sets them. The model's
    JVM runs with default settings, so they are absent; every other property (the platform's
    `os.name`, `user.dir`, ...) is outside the model. -/
def unsetProperties : List String :=
  ["java.lang.Integer.IntegerCache.high", "java.util.Arrays.useLegacyMergeSort", "java.security.debug"]

/-- The value of system property `key` (a `String` object), if the model knows it: `null`. -/
def propertyOf (h : Heap) (key : Ref) : NativeResult :=
  match key with
  | .addr a =>
    (match h.strUnits? a with
     | some us =>
       bif unsetProperties.any (fun k => decide (utf16 k = us)) then .ret (some (.ref .null)) h
       else .fail (.unsupported ("the system property " ++ String.ofList (us.map Char.ofNat) ++
         " (it depends on the platform or the user's settings)"))
     | none => .fail (badObj (h.get? a)))
  | .null => .fail (.unsupported "a system property lookup with a null key")

/-- Methods named `registerNatives` and `initIDs` (and `VM.initialize`, which does the same for
    `jdk.internal.misc.VM`) only prepare the JVM's own linkage of other native methods: nothing
    a Java program can observe. -/
def isLinkageOnly (key : String) : Bool :=
  key.endsWith ".registerNatives:()V" || key.endsWith ".initIDs:()V" ||
  key == "jdk/internal/misc/VM.initialize:()V"

/-! ### `jdk.internal.misc.Unsafe`: memory access by offset

The JDK's own classes read and write array elements and fields through `Unsafe`, addressing
them by an offset they obtain from `Unsafe` itself (`arrayBaseOffset`, `arrayIndexScale`,
`objectFieldOffset`) and treat as opaque, apart from adding element positions to an array's
base offset.  The model fixes a layout in the style of 64-bit HotSpot: array elements start
at offset 16 and are stored little-endian with their natural size (references: 4 bytes);
the field at layout position `i` of an object has offset `8 * (i + 2)`.  Access outside an
object, or to a field with another type than the accessor's, is unsupported. -/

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

/-- The methods of `jdk.internal.misc.Unsafe` the model implements; `name` is the method name. -/
def unsafeCall (P : ClassTable) (name : String) (args : List Value) (h : Heap) : Option NativeResult :=
  match name, args with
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

/-- Behaviour of the method `key` (`owner.name:descriptor`) on `args` (receiver first). -/
def nativeCall (P : ClassTable) (key : String) (args : List Value) (h : Heap) : NativeResult :=
  bif isLinkageOnly key then .ret none h else
  bif key.startsWith "jdk/internal/misc/Unsafe." then
    (match unsafeCall P (String.ofList ((key.toList.drop 25).takeWhile fun c => c != ':')) args h with
     | some r => r
     | none => .fail (.unsupported ("native method " ++ key)))
  else
  match key, args with
  -- java.lang.Float / java.lang.Double: conversions between a value and its bit pattern.
  -- The bits of a NaN are the hardware's choice (JLS §4.2.3), so asking for them is unsupported;
  -- in the other direction every NaN pattern denotes the model's single NaN.
  | "java/lang/Float.floatToRawIntBits:(F)I", [.float v] =>
    bif F32.isNaN v then .fail (.unsupported "floatToRawIntBits of a NaN (its bit pattern is not specified)")
    else .ret (some (.int v)) h
  | "java/lang/Float.intBitsToFloat:(I)F", [.int v] => .ret (some (.float (F32.canon v))) h
  | "java/lang/Double.doubleToRawLongBits:(D)J", [.double v] =>
    bif F64.isNaN v then .fail (.unsupported "doubleToRawLongBits of a NaN (its bit pattern is not specified)")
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
     | none => .fail (.unsupported "Math.pow of these arguments (the JDK specifies the result only to within 1 ulp)"))
  -- Throwable.fillInStackTrace(int): records the stack trace, which the model does not have
  -- (reading it back goes through other native methods, all unsupported); returns `this`.
  | "java/lang/Throwable.fillInStackTrace:(I)Ljava/lang/Throwable;", [.ref r, .int _] => .ret (some (.ref r)) h
  -- java.lang.Object
  | "java/lang/Object.getClass:()Ljava/lang/Class;", [.ref (.addr a)] =>
    (match h.tyOf? a with
     | some t => .ret (some (.ref (.addr (h.mirror t).1))) (h.mirror t).2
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
     | some t => .ret (some (.ref (.addr (h.mirror t).1))) (h.mirror t).2
     | none => .fail .stuck)
  | "java/lang/Class.isArray:()Z", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.arr _) => .ret (boolVal true) h
     | some _ => .ret (boolVal false) h
     | none => .fail .stuck)
  | "java/lang/Class.isPrimitive:()Z", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls _) => .ret (boolVal false) h
     | some (.arr _) => .ret (boolVal false) h
     | some _ => .ret (boolVal true) h
     | none => .fail .stuck)
  | "java/lang/Class.isInterface:()Z", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (boolVal (match P c with | some C => C.isInterface | none => false)) h
     | some _ => .ret (boolVal false) h
     | none => .fail .stuck)
  | "java/lang/Class.isHidden:()Z", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (boolVal (match P c with | some C => C.hidden | none => false)) h
     | some _ => .ret (boolVal false) h
     | none => .fail .stuck)
  | "java/lang/Class.getComponentType:()Ljava/lang/Class;", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.arr e) => .ret (some (.ref (.addr (h.mirror e).1))) (h.mirror e).2
     | some _ => .ret (some (.ref .null)) h
     | none => .fail .stuck)
  | "java/lang/Class.getSuperclass:()Ljava/lang/Class;", [.ref r] =>
    -- null for Object, interfaces, primitive types and void; Object for arrays
    (match h.mirrorTy? r with
     | some (.cls c) =>
       (match (P c).bind (·.super) with
        | some s => .ret (some (.ref (.addr (h.mirror (.cls s)).1))) (h.mirror (.cls s)).2
        | none => .ret (some (.ref .null)) h)
     | some (.arr _) => .ret (some (.ref (.addr (h.mirror (.cls Cls.object)).1))) (h.mirror (.cls Cls.object)).2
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
  | "java/lang/Class.getName:()Ljava/lang/String;", [.ref r] =>
    -- HotSpot interns the name; the name of a class generated at run time is not specified
    (match h.mirrorTy? r with
     | some t =>
       bif P.isHiddenTy t then .fail (.unsupported "the name of a class the JVM generates at run time (a lambda)")
       else .ret (some (.ref (.addr (h.intern (P.typeName t)).1))) (h.intern (P.typeName t)).2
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
  -- Thread.currentThread: one object per run, of which the model knows only the identity
  | "java/lang/Thread.currentThread:()Ljava/lang/Thread;", [] =>
    (match h.thread with
     | some a => .ret (some (.ref (.addr a))) h
     | none =>
       .ret (some (.ref (.addr h.size)))
         { h.alloc (.opaque "the current java.lang.Thread object") with thread := some h.size })
  -- CDS.initializeFromArchive: restores static fields from the class-data archive if the JVM
  -- has one; without it (the model's case) the initialiser computes the same values itself
  | "jdk/internal/misc/CDS.initializeFromArchive:(Ljava/lang/Class;)V", [.ref _] => .ret none h
  | "jdk/internal/misc/CDS.getCDSConfigStatus:()I", [] => .ret (some (.int 0#32)) h
  -- System properties (intrinsics): see `unsetProperties`
  | "java/lang/System.getProperty:(Ljava/lang/String;)Ljava/lang/String;", [.ref k] => propertyOf h k
  | "jdk/internal/misc/VM.getSavedProperty:(Ljava/lang/String;)Ljava/lang/String;", [.ref k] => propertyOf h k
  | "java/lang/System.getProperty:(Ljava/lang/String;Ljava/lang/String;)Ljava/lang/String;", [.ref k, .ref d] =>
    (match propertyOf h k with
     | .ret _ h' => .ret (some (.ref d)) h'
     | r => r)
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
           else .fail (.unsupported "System.arraycopy between reference arrays that needs a check per element")
         else .sys .arrayIndex .opaque h
       | some (.opaque w), _ => .fail (.unsupported ("use of " ++ w))
       | _, some (.opaque w) => .fail (.unsupported ("use of " ++ w))
       | some _, some _ => .sys .arrayStore .opaque h
       | _, _ => .fail .stuck)
  | _, _ => .fail (.unsupported ("native method " ++ key))

end JVM
