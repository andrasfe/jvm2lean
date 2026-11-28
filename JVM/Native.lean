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

/-- What a directly implemented method does. -/
inductive NativeResult where
  | ret (v : Option Value) (h : Heap)
  /-- It makes the JVM raise an exception. -/
  | sys (e : SysExn) (msg : SysMsg) (h : Heap)
  /-- Outside the model (`unsupported`) or ill-typed (`stuck`). -/
  | fail (o : Outcome)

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

namespace Program

/-- Name of a type as `Class.getName` gives it (JLS §13.1 binary name; arrays as descriptors). -/
def elemDesc (P : Program) : Ty → String
  | .prim .bool => "Z" | .prim .byte => "B" | .prim .char => "C" | .prim .short => "S"
  | .prim .int => "I" | .prim .float => "F" | .long => "J" | .double => "D" | .void => "V"
  | .cls c => "L" ++ (match P.classes c with | some C => C.name.replace "/" "." | none => "?") ++ ";"
  | .arr e => "[" ++ P.elemDesc e

def typeName (P : Program) : Ty → String
  | .prim .bool => "boolean" | .prim .byte => "byte" | .prim .char => "char" | .prim .short => "short"
  | .prim .int => "int" | .prim .float => "float" | .long => "long" | .double => "double" | .void => "void"
  | .cls c => (match P.classes c with | some C => C.name.replace "/" "." | none => "?")
  | .arr e => "[" ++ P.elemDesc e

/-- Is `t` (or its innermost element type) a class generated at run time? -/
def isHiddenTy (P : Program) : Ty → Bool
  | .cls c => (match P.classes c with | some C => C.hidden | none => false)
  | .arr e => P.isHiddenTy e
  | _ => false

/-- `Class.isAssignableFrom`: identical types, or reference types related by subtyping. -/
def assignable (P : Program) (s t : Ty) : Bool := decide (s = t) || P.subTy s t

end Program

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

/-- Methods named `registerNatives` and `initIDs` only prepare the JVM's own linkage of other
    native methods: nothing a Java program can observe. -/
def isLinkageOnly (key : String) : Bool :=
  key.endsWith ".registerNatives:()V" || key.endsWith ".initIDs:()V"

/-- Behaviour of the method `key` (`owner.name:descriptor`) on `args` (receiver first). -/
def nativeCall (P : Program) (key : String) (args : List Value) (h : Heap) : NativeResult :=
  bif isLinkageOnly key then .ret none h else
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
     | some (.cls c) => .ret (boolVal (match P.classes c with | some C => C.isInterface | none => false)) h
     | some _ => .ret (boolVal false) h
     | none => .fail .stuck)
  | "java/lang/Class.isHidden:()Z", [.ref r] =>
    (match h.mirrorTy? r with
     | some (.cls c) => .ret (boolVal (match P.classes c with | some C => C.hidden | none => false)) h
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
       (match (P.classes c).bind (·.super) with
        | some s => .ret (some (.ref (.addr (h.mirror (.cls s)).1))) (h.mirror (.cls s)).2
        | none => .ret (some (.ref .null)) h)
     | some (.arr _) => .ret (some (.ref (.addr (h.mirror (.cls Cls.object)).1))) (h.mirror (.cls Cls.object)).2
     | some _ => .ret (some (.ref .null)) h
     | none => .fail .stuck)
  | "java/lang/Class.isInstance:(Ljava/lang/Object;)Z", [.ref r, .ref o] =>
    (match h.mirrorTy? r with
     | some t => h.withAssignable P o t false (fun x => .fail x) fun ok => .ret (boolVal ok) h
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
