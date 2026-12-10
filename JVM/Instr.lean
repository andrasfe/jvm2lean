/-
  JVM/Instr.lean — the instruction set and the static structure of a program.

  TRUSTED.  One constructor per JVM mnemonic (JVMS §6.5), with these normalisations
  performed by the transcriber when it reads a class file (all of them are link-time
  facts, fixed by the class files alone):
    * operands are resolved (`iconst_3`, `bipush 3`, `sipush 3`, `ldc 3` all become `iconst 3`);
      `fconst`/`dconst` carry the constant's bit pattern (a NaN constant: the canonical NaN);
    * branch targets and exception-table ranges are instruction indices instead of byte offsets;
    * `tableswitch` is given as explicit (key, target) pairs;
    * `ireturn` carries the declared return type of its method (`boolean`, `byte`, `char`,
      `short` or `int`), because JVMS §6.5 makes the returned value depend on it;
    * `newarray` is split by storage: `newarray k` (32-bit kinds), `newarray_long`, `newarray_double`;
    * field references are resolved (JVMS §5.4.3.2) to a position: an instance field to its
      index in the object layout, a static field to (declaring class, index);
    * method references are resolved (JVMS §5.4.3.3, §5.4.3.4): `invokestatic` and
      `invokespecial` name the method that will run; `invokevirtual` and `invokeinterface`
      name the resolved method, and the class table says which method is selected for each
      receiver class (JVMS §5.4.6);
    * `jsr`/`ret` do not exist in class files of version 51 or later and stay unsupported.
  Every instruction the model does not cover is transcribed as `unsupported` and executing
  it yields `Outcome.unsupported`.
-/
import JVM.Basic

namespace JVM

/-- The value of a hexadecimal digit. -/
def hexDigit (c : Char) : Nat :=
  bif decide ('0' ≤ c) && decide (c ≤ '9') then c.toNat - '0'.toNat
  else bif decide ('a' ≤ c) && decide (c ≤ 'f') then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

/-- UTF-16 code units written as four hexadecimal digits each.  (Programs write the code units
    of a constant this way: a string literal, where a list of thousands of numbers would be a
    term too deep to elaborate.) -/
def unitsOfHex : List Char → List Nat
  | a :: b :: c :: d :: rest =>
    (4096 * hexDigit a + 256 * hexDigit b + 16 * hexDigit c + hexDigit d) :: unitsOfHex rest
  | _ => []

inductive Instr where
  | nop
  | aconst_null
  | iconst (v : I32)
  | lconst (v : I64)
  | fconst (v : F32)
  | dconst (v : F64)
  | ldc_str (s : String)
  /-- A string constant by its UTF-16 code units: one that is not well-formed UTF-16 (it has an
      unpaired surrogate) and so is no Lean `String`. -/
  | ldc_units (units : List Nat)
  | ldc_class (t : Ty)
  | iload (n : Nat) | lload (n : Nat) | fload (n : Nat) | dload (n : Nat) | aload (n : Nat)
  | istore (n : Nat) | lstore (n : Nat) | fstore (n : Nat) | dstore (n : Nat) | astore (n : Nat)
  | iinc (n : Nat) (c : I32)
  | pop | pop2 | dup | dup_x1 | dup_x2 | dup2 | dup2_x1 | dup2_x2 | swap
  | iadd | isub | imul | idiv | irem | ineg
  | ishl | ishr | iushr | iand | ior | ixor
  | ladd | lsub | lmul | ldiv | lrem | lneg
  | lshl | lshr | lushr | land | lor | lxor
  | fadd | fsub | fmul | fdiv | frem | fneg
  | dadd | dsub | dmul | ddiv | drem | dneg
  | i2l | l2i | i2b | i2c | i2s
  | i2f | i2d | l2f | l2d | f2i | f2l | f2d | d2i | d2l | d2f
  | lcmp | fcmpl | fcmpg | dcmpl | dcmpg
  | if_ (c : Cond) (target : Nat)
  | if_icmp (c : Cond) (target : Nat)
  | if_acmp (eq : Bool) (target : Nat)
  | ifnull (target : Nat) | ifnonnull (target : Nat)
  | goto (target : Nat)
  | tableswitch (cases : List (I32 × Nat)) (default : Nat)
  | lookupswitch (cases : List (I32 × Nat)) (default : Nat)
  | ireturn (k : ElemKind) | lreturn | freturn | dreturn | areturn | return_
  /-- Static field `idx` of class `c` (the class that declares it). -/
  | getstatic (c idx : Nat) (t : RetTy)
  | putstatic (c idx : Nat) (t : FTy)
  /-- Instance field at position `idx` of the object layout. -/
  | getfield (idx : Nat) (t : RetTy)
  | putfield (idx : Nat) (t : FTy)
  /-- Method `g`, declared by class `c`; `nargs` arguments. -/
  | invokestatic (c g : Nat) (nargs : Nat) (ret : RetTy)
  /-- Method `g` on a receiver plus `nargs` arguments, without dynamic dispatch. -/
  | invokespecial (g : Nat) (nargs : Nat) (ret : RetTy)
  /-- Resolved method `g`; the method that runs is selected by the receiver's class. -/
  | invokevirtual (g : Nat) (nargs : Nat) (ret : RetTy)
  /-- Like `invokevirtual`, for a method of interface `iface`. -/
  | invokeinterface (iface g : Nat) (nargs : Nat) (ret : RetTy)
  | new (c : Nat)
  | newarray (k : ElemKind) | newarray_long | newarray_double
  | anewarray (elem : Ty)
  /-- `t` is the type of the array created; `dims ≥ 1` counts are popped. -/
  | multianewarray (t : Ty) (dims : Nat)
  | arraylength
  | iaload | laload | faload | daload | aaload | baload | caload | saload
  | iastore | lastore | fastore | dastore | aastore | bastore | castore | sastore
  | athrow
  | checkcast (t : Ty)
  | instanceof (t : Ty)
  | monitorenter | monitorexit
  | unsupported (what : String)
deriving DecidableEq, Repr, Inhabited

/-- One row of a method's exception table (JVMS §4.7.3): instructions `start ≤ pc < stop` are
    protected; an exception of class `catchType` (any exception if `none`) continues at `target`. -/
structure Handler where
  start : Nat
  stop : Nat
  target : Nat
  catchType : Option Nat
deriving DecidableEq, Repr, Inhabited

/-- A method. -/
structure Method where
  /-- `owner.name:descriptor`. Identifies a native method; otherwise for diagnostics only. -/
  name : String
  maxLocals : Nat
  code : Array Instr
  /-- The exception table, in class-file order (the first matching row wins). -/
  handlers : List Handler := []
  /-- The method's behaviour is `JVM.nativeCall name` instead of `code` (see `JVM/Native.lean`). -/
  native : Bool := false
deriving Repr, Inhabited

/-- A class or interface, as far as execution needs it. -/
structure Class where
  /-- Internal name, e.g. `java/lang/Object` (diagnostics and native methods). -/
  name : String
  /-- The direct superclass (none for `Object` and for interfaces... which name `Object`: none there too). -/
  super : Option Nat := none
  isInterface : Bool := false
  /-- A class the JVM would generate at run time (for a lambda): its name is not specified. -/
  hidden : Bool := false
  /-- A class the program defines at run time (`ClassLoader.defineClass`; the classes of
      `java.lang.reflect.Proxy`): it exists from then on, under the name, with the loader and in
      the module it is defined with. -/
  runtime : Bool := false
  /-- All proper supertypes: superclasses and (transitively) implemented interfaces. -/
  supers : List Nat
  /-- Values of the instance fields of a new object (zero of each field's type), inherited
      fields first: the object layout that `getfield`/`putfield` positions refer to. -/
  fields : Array Value
  /-- Names of those fields (not used by the semantics; for rendering states). -/
  fieldNames : List String := []
  /-- Method selection (JVMS §5.4.6) for receivers of exactly this class:
      resolved method ↦ selected method. -/
  vtable : List (Nat × Nat) := []
  /-- The static initialiser `<clinit>`, if any. -/
  clinit : Option Nat := none
  /-- Initial values of the static fields this class declares: the `ConstantValue` attribute
      of the field (JVMS §5.5 step 6), else the zero of its type. -/
  statics : Array Value := #[]
  /-- Static fields whose `ConstantValue` is a string: (index, contents). They start out as
      the interned `String` object. -/
  staticStrings : List (Nat × String) := []
  /-- Such fields whose string is not well-formed UTF-16 (it has an unpaired surrogate):
      (index, UTF-16 code units). -/
  staticUnits : List (Nat × List Nat) := []
  /-- What JVMS §5.5 step 7 initialises before this class, in order: the superclass, then the
      superinterfaces that declare a non-abstract, non-static method. -/
  initFirst : List Nat := []
  /-- Names of the static fields (for native methods that set one, and for rendering states). -/
  staticNames : List String := []
  /-- What the JVM stores in the field `modifiers` of the class's `java.lang.Class` object:
      the access flags of the class (those of its `InnerClasses` entry for a member class). -/
  modifiers : Nat := 0
  /-- The defining class loader: 0 the bootstrap loader (`null` in Java), 1 the platform
      class loader, 2 the application class loader. -/
  loader : Nat := 0
  /-- Name of the module of the class; empty for the unnamed module of the application. -/
  module : String := "java.base"
deriving Repr, Inhabited

/-- Class, `<init>()V` and `<init>(Ljava/lang/String;)V` of an exception the JVM raises by itself. -/
structure SysInfo where
  cls : Nat
  init0 : Nat
  init1 : Nat
deriving Repr, Inhabited

/-- The classes of a program, by id. -/
abbrev ClassTable := Nat → Option Class

/-- What an `invoke*` instruction names, after resolution: the class to initialise and the
    method for `invokestatic`; the method to run for `invokespecial`; the resolved method,
    from which the receiver's class selects, for `invokevirtual` and `invokeinterface`. -/
inductive Target where
  | static (c g : Nat)
  | special (g : Nat)
  | virtual (g : Nat)
  | interface (iface g : Nat)
deriving DecidableEq, Repr, Inhabited

/-- What a method implemented directly by the model does (see `JVM/Native.lean`). -/
inductive NativeResult where
  | ret (v : Option Value) (h : Heap)
  /-- It makes the JVM raise an exception. -/
  | sys (e : SysExn) (msg : SysMsg) (h : Heap)
  /-- It behaves as this call does (and returns what it returns). -/
  | call (t : Target) (args : List Value) (h : Heap)
  /-- It initialises class `c` (JVMS §5.5) and returns nothing. -/
  | init (c : Nat) (h : Heap)
  /-- Outside the model (`unsupported`) or ill-typed (`stuck`). -/
  | fail (o : Outcome)

/-- The result with the record of completed initialisations (`Heap.done`) of `h`, the heap the
    native method was called with: a native method does not initialise a class (it asks the
    machine to, `init`) nor make one uninitialised.  (Of an outcome it ends with too: the JVM
    halts, `exited`.) -/
def NativeResult.keepDone (r : NativeResult) (h : Heap) : NativeResult :=
  match r with
  | .ret v h2 => .ret v { h2 with done := h.done }
  | .sys e msg h2 => .sys e msg { h2 with done := h.done }
  | .call t args h2 => .call t args { h2 with done := h.done }
  | .init c h2 => .init c { h2 with done := h.done }
  | .fail (.returned v h2) => .fail (.returned v { h2 with done := h.done })
  | .fail (.threw a h2) => .fail (.threw a { h2 with done := h.done })
  | .fail (.exited s h2) => .fail (.exited s { h2 with done := h.done })
  | .fail o => .fail o

/-- The model's Java code for what the JVM does when the initialisation of a class fails
    (`java.lang.ModelInit`, tools/rt): its class, and its static methods
    `failed(Class, Throwable)`, `superFailed(Class, Throwable)` and `erroneous(Class)`. -/
structure InitFail where
  cls : Nat
  failed : Nat
  superFailed : Nat
  erroneous : Nat
deriving Repr, Inhabited

/-- A program: the methods and classes by id, where the JVM finds the exception classes it
    instantiates itself, the behaviour of native methods (by method name; the programs
    this project generates use `JVM.nativeCall`), and the code for a failed class
    initialisation (without it, that is unsupported). -/
structure Program where
  methods : Nat → Option Method
  classes : ClassTable
  sys : SysExn → Option SysInfo
  native : ClassTable → String → List Value → Heap → NativeResult
  initFail : Option InitFail := none

/-! Classes the JVM itself must know have fixed ids in every program. -/
namespace Cls
def object : Nat := 0
def string : Nat := 1
def class_ : Nat := 2
def cloneable : Nat := 3
def serializable : Nat := 4
end Cls

/-- Entry `i` of a table stored in rows of 64 (how generated programs store their methods
    and classes). -/
def tableGet {α : Type} (t : Array (Array (Option α))) (i : Nat) : Option α :=
  match t[i / 64]? with
  | some row =>
    (match row[i % 64]? with
     | some x => x
     | none => none)
  | none => none

namespace ClassTable

/-- Field values of a new instance of class `c`. -/
def fieldsOf (T : ClassTable) (c : Nat) : Array Value :=
  match T c with
  | some C => C.fields
  | none => #[]

/-- `c` is `d` or a subclass / subinterface / implementation of `d`. -/
def isSub (T : ClassTable) (c d : Nat) : Bool :=
  decide (c = d) ||
  match T c with
  | some C => C.supers.any fun s => decide (s = d)
  | none => false

/-- Can the initialisation of class `c` fail?  Not if neither the class nor anything that is
    initialised before it (JVMS §5.5 step 7; looked at to depth `fuel`) has a static
    initialiser or static fields: then no code runs.  (For a class that is not in the table,
    or when the depth is used up: yes.) -/
def canFail (T : ClassTable) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, c =>
    match T c with
    | some C => C.clinit.isSome || !C.statics.isEmpty || C.initFirst.any (T.canFail fuel)
    | none => true

/-- Assignability of a value of run-time type `s` to type `t` (JVMS §6.5 `instanceof`). -/
def subTy (T : ClassTable) : Ty → Ty → Bool
  | .cls c, .cls d => T.isSub c d
  | .arr _, .cls d => decide (d = Cls.object) || decide (d = Cls.cloneable) || decide (d = Cls.serializable)
  | .arr (.cls c), .arr (.cls d) => T.isSub c d
  | .arr (.arr s), .arr t => T.subTy (.arr s) t
  | .arr s, .arr t => decide (s = t)
  | _, _ => false

/-- The method selected for a receiver of class `c` when the resolved method is `g`. -/
def select (T : ClassTable) (c g : Nat) : Option Nat :=
  match T c with
  | some C => C.vtable.lookup g
  | none => none

/-- The field values `fs` of an instance of class `c`, with field `name` set to `v`. -/
def setField (T : ClassTable) (c : Nat) (fs : Array Value) (name : String) (v : Value) : Array Value :=
  match (match T c with | some C => C.fieldNames.idxOf? name | none => none) with
  | some i => fs.setIfInBounds i v
  | none => fs

/-- What the JVM stores in the field `modifiers` of the `java.lang.Class` object of a type:
    a class's own modifiers; `public final abstract` for a primitive type; for an array type,
    `final abstract` with the visibility of its innermost element type. -/
def modifiersOf (T : ClassTable) : Ty → Nat
  | .cls c => (match T c with | some C => C.modifiers | none => 0)
  | .arr e => T.modifiersOf e % 8 + 0x410
  | _ => 0x411

/-- Number of the defining loader of a type (an array type has the loader of its element type). -/
def loaderOf (T : ClassTable) : Ty → Nat
  | .cls c => (match T c with | some C => C.loader | none => 0)
  | .arr e => T.loaderOf e
  | _ => 0

/-- Name of the module of a type (an array type is in the module of its element type). -/
def moduleOf (T : ClassTable) : Ty → String
  | .cls c => (match T c with | some C => C.module | none => "java.base")
  | .arr e => T.moduleOf e
  | _ => "java.base"

/-- Position of the instance field `name` in the layout of class `c`. -/
def fieldIdx? (T : ClassTable) (c : Nat) (name : String) : Option Nat :=
  match T c with
  | some C => C.fieldNames.idxOf? name
  | none => none

/-- Position of the static field `name` among the static fields class `c` declares. -/
def staticIdx? (T : ClassTable) (c : Nat) (name : String) : Option Nat :=
  match T c with
  | some C => C.staticNames.idxOf? name
  | none => none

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

/-- Is `t` (or its innermost element type) a class the program defines at run time? -/
def isRuntimeTy (P : ClassTable) : Ty → Bool
  | .cls c => (match P c with | some C => C.runtime | none => false)
  | .arr e => P.isRuntimeTy e
  | _ => false

/-! ### The texts HotSpot puts in the exceptions it raises for a failed cast or store

`SharedRuntime::generate_class_cast_message`, `Klass::class_in_module_of_loader`,
`InterpreterRuntime::create_klass_exception`.  They are not specified; they are what the
reference JVM of the differential tests produces, and the tests compare them. -/

/-- The module and the defining loader of the classes of type `t` (for an array: of its
    innermost element type; arrays of primitives are in `java.base`).  None for a class whose
    name or module is only known at run time. -/
def placeOf (P : ClassTable) : Ty → Option (String × Nat)
  | .cls c => (P c).bind fun C => bif C.hidden || C.runtime then none else some (C.module, C.loader)
  | .arr e => P.placeOf e
  | .void => none
  | _ => some ("java.base", 0)

/-- "module java.base of loader 'bootstrap'", "unnamed module of loader 'app'": a module of
    the run-time image (HotSpot shows no version for those) with its built-in loader, or the
    unnamed module of the application loader.  None for anything else. -/
def placeText (w : String × Nat) : Option String :=
  let loader := bif w.2 == 0 then "'bootstrap'" else bif w.2 == 1 then "'platform'" else "'app'"
  bif w.1.isEmpty then (bif w.2 == 2 then some "unnamed module of loader 'app'" else none)
  else bif (w.1.startsWith "java." && decide (w.2 ≤ 1)) || (w.1.startsWith "jdk." && decide (w.2 ≤ 2)) then
    some ("module " ++ w.1 ++ " of loader " ++ loader)
  else none

/-- The detail message of the `ClassCastException` for an object of type `s` cast to `t`. -/
def castMsg (P : ClassTable) (s t : Ty) : SysMsg :=
  match P.placeOf s, P.placeOf t with
  | some ws, some wt =>
    (match placeText ws, placeText wt with
     | some ds, some dt =>
       .text ("class " ++ P.typeName s ++ " cannot be cast to class " ++ P.typeName t ++ " (" ++
         (bif ws == wt then P.typeName s ++ " and " ++ P.typeName t ++ " are in " ++ dt
          else P.typeName s ++ " is in " ++ ds ++ "; " ++ P.typeName t ++ " is in " ++ dt) ++ ")")
     | _, _ => .opaque)
  | _, _ => .opaque

/-- The detail message of the `ArrayStoreException` for storing an object of type `s`: the
    name of its class. -/
def storeMsg (P : ClassTable) (s : Ty) : SysMsg :=
  bif P.isHiddenTy s || P.isRuntimeTy s then .opaque else .text (P.typeName s)

end ClassTable

namespace Program
def fieldsOf (P : Program) (c : Nat) : Array Value := P.classes.fieldsOf c
def isSub (P : Program) (c d : Nat) : Bool := P.classes.isSub c d
def subTy (P : Program) (s t : Ty) : Bool := P.classes.subTy s t
def select (P : Program) (c g : Nat) : Option Nat := P.classes.select c g
end Program

end JVM
