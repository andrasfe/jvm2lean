/-
  Run/Text.lean — text format for programs and test cases, read by the differential tester.

  NOT part of the proof chain.  It lets the *same* `JVM.run` that the theorems are
  about be executed on (a) randomly generated programs and (b) the transcribed subject
  methods, without recompiling Lean.  The format is written by `tools/` (Java).
-/
import JVM.Exec
import JVM.Native
import Run.Fast
import JVM.Threads
import Std.Data.HashMap
import Std.Data.HashSet

namespace JVM.Text

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Hex of the UTF-8 encoding. The empty string is written as `-`. -/
def hex (s : String) : String :=
  if s.isEmpty then "-" else
  s.toUTF8.foldl (fun acc b => (acc.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))) ""

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

def unhex (s : String) : Option String :=
  if s == "-" then some "" else
  let rec go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | [_], _ => none
    | a :: b :: rest, acc => do
      let x ← hexVal a
      let y ← hexVal b
      go rest (acc.push (UInt8.ofNat (x * 16 + y)))
  do
    let bytes ← go s.toList ByteArray.empty
    String.fromUTF8? bytes

/-- The bytes written in hexadecimal. -/
def unhexBytes (s : String) : Option (List Nat) :=
  let rec go : List Char → Array Nat → Option (Array Nat)
    | [], acc => some acc
    | [_], _ => none
    | a :: b :: rest, acc => do
      let x ← hexVal a
      let y ← hexVal b
      go rest (acc.push (x * 16 + y))
  (go s.toList #[]).map (·.toList)

def parseCond : String → Option Cond
  | "eq" => some .eq | "ne" => some .ne | "lt" => some .lt
  | "ge" => some .ge | "gt" => some .gt | "le" => some .le
  | _ => none

def parseKind : String → Option ElemKind
  | "bool" => some .bool | "byte" => some .byte | "char" => some .char
  | "short" => some .short | "int" => some .int | "float" => some .float
  | _ => none

def kindName : ElemKind → String
  | .bool => "bool" | .byte => "byte" | .char => "char" | .short => "short" | .int => "int"
  | .float => "float"

def parseRet : String → Option RetTy
  | "V" => some .void | "I" => some .int | "J" => some .long | "A" => some .ref
  | "F" => some .float | "D" => some .double
  | _ => none

def parseFTy : String → Option FTy
  | "Z" => some .bool | "B" => some .byte | "C" => some .char | "S" => some .short | "I" => some .int
  | "J" => some .long | "F" => some .float | "D" => some .double | "A" => some .ref
  | _ => none

/-- A type: `[` prefixes, then a primitive letter or `L<class id>`. -/
def parseTyChars : List Char → Option Ty
  | '[' :: rest => (parseTyChars rest).map .arr
  | ['Z'] => some (.prim .bool) | ['B'] => some (.prim .byte) | ['C'] => some (.prim .char)
  | ['S'] => some (.prim .short) | ['I'] => some (.prim .int) | ['F'] => some (.prim .float)
  | ['J'] => some .long | ['D'] => some .double | ['V'] => some .void
  | 'L' :: rest => (String.ofList rest).toNat?.map .cls
  | _ => none

def parseTy (s : String) : Option Ty := parseTyChars s.toList

def i32? (s : String) : Option I32 := s.toInt?.map (BitVec.ofInt 32)
def i64? (s : String) : Option I64 := s.toInt?.map (BitVec.ofInt 64)

def parseCases (toks : List String) : Option (List (I32 × Nat)) :=
  toks.mapM fun t =>
    match t.splitOn ":" with
    | [k, tgt] => do
      let k ← i32? k
      let tgt ← tgt.toNat?
      pure (k, tgt)
    | _ => none

def parseInstr (toks : List String) : Option Instr :=
  match toks with
  | ["nop"] => some .nop
  | ["aconst_null"] => some .aconst_null
  | ["iconst", v] => (i32? v).map .iconst
  | ["lconst", v] => (i64? v).map .lconst
  | ["fconst", v] => (i32? v).map .fconst
  | ["dconst", v] => (i64? v).map .dconst
  | ["ldc_str", s] => (unhex s).map .ldc_str
  | ["ldc_units", us] => some (.ldc_units (unitsOfHex us.toList))
  | ["ldc_class", t] => (parseTy t).map .ldc_class
  | ["iload", n] => n.toNat?.map .iload
  | ["lload", n] => n.toNat?.map .lload
  | ["fload", n] => n.toNat?.map .fload
  | ["dload", n] => n.toNat?.map .dload
  | ["aload", n] => n.toNat?.map .aload
  | ["istore", n] => n.toNat?.map .istore
  | ["lstore", n] => n.toNat?.map .lstore
  | ["fstore", n] => n.toNat?.map .fstore
  | ["dstore", n] => n.toNat?.map .dstore
  | ["astore", n] => n.toNat?.map .astore
  | ["iinc", n, c] => do pure (.iinc (← n.toNat?) (← i32? c))
  | ["pop"] => some .pop | ["pop2"] => some .pop2
  | ["dup"] => some .dup | ["dup_x1"] => some .dup_x1 | ["dup_x2"] => some .dup_x2
  | ["dup2"] => some .dup2 | ["dup2_x1"] => some .dup2_x1 | ["dup2_x2"] => some .dup2_x2
  | ["swap"] => some .swap
  | ["iadd"] => some .iadd | ["isub"] => some .isub | ["imul"] => some .imul
  | ["idiv"] => some .idiv | ["irem"] => some .irem | ["ineg"] => some .ineg
  | ["ishl"] => some .ishl | ["ishr"] => some .ishr | ["iushr"] => some .iushr
  | ["iand"] => some .iand | ["ior"] => some .ior | ["ixor"] => some .ixor
  | ["ladd"] => some .ladd | ["lsub"] => some .lsub | ["lmul"] => some .lmul
  | ["ldiv"] => some .ldiv | ["lrem"] => some .lrem | ["lneg"] => some .lneg
  | ["lshl"] => some .lshl | ["lshr"] => some .lshr | ["lushr"] => some .lushr
  | ["land"] => some .land | ["lor"] => some .lor | ["lxor"] => some .lxor
  | ["fadd"] => some .fadd | ["fsub"] => some .fsub | ["fmul"] => some .fmul
  | ["fdiv"] => some .fdiv | ["frem"] => some .frem | ["fneg"] => some .fneg
  | ["dadd"] => some .dadd | ["dsub"] => some .dsub | ["dmul"] => some .dmul
  | ["ddiv"] => some .ddiv | ["drem"] => some .drem | ["dneg"] => some .dneg
  | ["i2l"] => some .i2l | ["l2i"] => some .l2i | ["i2b"] => some .i2b
  | ["i2c"] => some .i2c | ["i2s"] => some .i2s
  | ["i2f"] => some .i2f | ["i2d"] => some .i2d | ["l2f"] => some .l2f | ["l2d"] => some .l2d
  | ["f2i"] => some .f2i | ["f2l"] => some .f2l | ["f2d"] => some .f2d
  | ["d2i"] => some .d2i | ["d2l"] => some .d2l | ["d2f"] => some .d2f
  | ["lcmp"] => some .lcmp
  | ["fcmpl"] => some .fcmpl | ["fcmpg"] => some .fcmpg
  | ["dcmpl"] => some .dcmpl | ["dcmpg"] => some .dcmpg
  | ["if_", c, t] => do pure (.if_ (← parseCond c) (← t.toNat?))
  | ["if_icmp", c, t] => do pure (.if_icmp (← parseCond c) (← t.toNat?))
  | ["if_acmp", "eq", t] => t.toNat?.map (.if_acmp true)
  | ["if_acmp", "ne", t] => t.toNat?.map (.if_acmp false)
  | ["ifnull", t] => t.toNat?.map .ifnull
  | ["ifnonnull", t] => t.toNat?.map .ifnonnull
  | ["goto", t] => t.toNat?.map .goto
  | "tableswitch" :: d :: cs => do pure (.tableswitch (← parseCases cs) (← d.toNat?))
  | "lookupswitch" :: d :: cs => do pure (.lookupswitch (← parseCases cs) (← d.toNat?))
  | ["ireturn", k] => (parseKind k).map .ireturn
  | ["lreturn"] => some .lreturn
  | ["freturn"] => some .freturn | ["dreturn"] => some .dreturn
  | ["areturn"] => some .areturn | ["return_"] => some .return_
  | ["getstatic", c, i, t] => do pure (.getstatic (← c.toNat?) (← i.toNat?) (← parseRet t))
  | ["putstatic", c, i, t] => do pure (.putstatic (← c.toNat?) (← i.toNat?) (← parseFTy t))
  | ["getfield", i, t] => do pure (.getfield (← i.toNat?) (← parseRet t))
  | ["putfield", i, t] => do pure (.putfield (← i.toNat?) (← parseFTy t))
  | ["invokestatic", c, m, n, r] => do pure (.invokestatic (← c.toNat?) (← m.toNat?) (← n.toNat?) (← parseRet r))
  | ["invokespecial", m, n, r] => do pure (.invokespecial (← m.toNat?) (← n.toNat?) (← parseRet r))
  | ["invokevirtual", m, n, r] => do pure (.invokevirtual (← m.toNat?) (← n.toNat?) (← parseRet r))
  | ["invokeinterface", c, m, n, r] =>
    do pure (.invokeinterface (← c.toNat?) (← m.toNat?) (← n.toNat?) (← parseRet r))
  | ["new", c] => c.toNat?.map .new
  | ["newarray", k] => (parseKind k).map .newarray
  | ["newarray_long"] => some .newarray_long
  | ["newarray_double"] => some .newarray_double
  | ["anewarray", t] => (parseTy t).map .anewarray
  | ["multianewarray", t, d] => do pure (.multianewarray (← parseTy t) (← d.toNat?))
  | ["arraylength"] => some .arraylength
  | ["iaload"] => some .iaload | ["laload"] => some .laload | ["baload"] => some .baload
  | ["caload"] => some .caload | ["saload"] => some .saload
  | ["faload"] => some .faload | ["daload"] => some .daload | ["aaload"] => some .aaload
  | ["iastore"] => some .iastore | ["lastore"] => some .lastore | ["bastore"] => some .bastore
  | ["castore"] => some .castore | ["sastore"] => some .sastore
  | ["fastore"] => some .fastore | ["dastore"] => some .dastore | ["aastore"] => some .aastore
  | ["athrow"] => some .athrow
  | ["checkcast", t] => (parseTy t).map .checkcast
  | ["instanceof", t] => (parseTy t).map .instanceof
  | ["monitorenter"] => some .monitorenter | ["monitorexit"] => some .monitorexit
  | ["unsupported", w] => (unhex w).map .unsupported
  | _ => none

def tokens (line : String) : List String :=
  (line.splitOn " ").filter (· ≠ "")

def zeroOf : String → Option Value
  | "I" => some (.int 0#32) | "J" => some (.long 0#64) | "F" => some (.float 0#32)
  | "D" => some (.double 0#64) | "A" => some (.ref .null)
  | _ => none

/-- Initial value of a static field: a zero (`I`, `J`, `F`, `D`, `A`) or `<kind>:<number>`. -/
def parseStatic (t : String) : Option Value :=
  match t.splitOn ":" with
  | [k] => zeroOf k
  | ["I", v] => (i32? v).map .int
  | ["J", v] => (i64? v).map .long
  | ["F", v] => (i32? v).map .float
  | ["D", v] => (i64? v).map .double
  | _ => none

def parseSysExn : String → Option SysExn
  | "arithmetic" => some .arithmetic | "nullPointer" => some .nullPointer
  | "arrayIndex" => some .arrayIndex | "negativeArraySize" => some .negativeArraySize
  | "classCast" => some .classCast | "arrayStore" => some .arrayStore
  | "illegalMonitorState" => some .illegalMonitorState | "cloneNotSupported" => some .cloneNotSupported
  | _ => none

def setAt {α : Type} (a : Array (Option α)) (i : Nat) (x : α) : Array (Option α) :=
  let a := if a.size ≤ i then a ++ Array.replicate (i + 1 - a.size) none else a
  a.setIfInBounds i (some x)

structure Loaded where
  methods : Array (Option Method) := #[]
  classes : Array (Option Class) := #[]
  sys : List (SysExn × SysInfo) := []
  initFail : Option InitFail := none
  /-- Class and method that replay the JVM's start-up. -/
  boot : Option (Nat × Nat) := none
  /-- Method ids by `owner.name:descriptor`. -/
  byKey : Std.HashMap String Nat := {}
  declaring : Std.HashMap Nat Nat := {}
  simpleName : Std.HashMap Nat String := {}
  enclosing : Std.HashMap Nat (Nat × Option (String × String)) := {}
  fields : Std.HashMap Nat (Array FieldMeta) := {}
  execs : Std.HashMap Nat (Array ExecMeta) := {}
  classFlags : Std.HashMap Nat Nat := {}
  nestHost : Std.HashMap Nat (Option Nat) := {}
  interfaces : Std.HashMap Nat (List Nat) := {}
  permitted : Std.HashMap Nat (List (Option Nat)) := {}
  records : Std.HashMap Nat (Array RecordMeta) := {}
  classSig : Std.HashMap Nat String := {}
  memberClasses : Std.HashMap Nat (List (Option Nat)) := {}
  nestMembers : Std.HashMap Nat (List (Option Nat)) := {}
  classVersion : Std.HashMap Nat Nat := {}
  definable : Array (Nat × List (List Nat)) := #[]
  refs : Array (Nat × List Nat) := #[]
  group : Array (Nat × Nat) := #[]
  learnedKey : Array (Nat × String) := #[]
  proxies : Array (List Nat × Nat × Nat) := #[]
  rawAttr : Std.HashMap (Nat × String) (List Nat) := {}
  cpEntries : Std.HashMap (Nat × Nat) CpEntry := {}
  methodParams : Std.HashMap (Nat × Nat) (List (Option String × Nat)) := {}
  imageResources : Std.HashSet (String × String) := {}
  otherClasses : Std.HashMap String Nat := {}
  imageData : Std.HashMap (String × String) String := {}
  byName : Std.HashMap String Nat := {}
  sourceFile : Std.HashMap Nat String := {}
  hiddenFrames : Std.HashSet (Nat × String) := {}
  finalizers : Std.HashSet Nat := {}
  nativeFrames : Std.HashSet (Nat × String) := {}
  platformConsts : Std.HashMap String Int := {}
  exports : Std.HashMap (String × String) (List String) := {}
  bootPackages : Std.HashMap String String := {}
  reads : Std.HashMap String (List String) := {}
  /-- Line tables by class and `name:descriptor`. -/
  lines : Std.HashMap (Nat × String) (List Nat) := {}
  /-- Bytecode-index tables by class and `name:descriptor` (classes that are not the JDK's). -/
  bcis : Std.HashMap (Nat × String) (List Nat) := {}

def Loaded.refl (l : Loaded) : Meta where
  declared := fun c s =>
    match (l.classes[c]?).join with
    | some C => l.byKey.get? (C.name ++ "." ++ s)
    | none => none
  declaring := fun c => l.declaring.get? c
  simpleName := fun c => l.simpleName.get? c
  enclosing := fun c => l.enclosing.get? c
  fields := fun c => ((l.fields.get? c).getD #[]).toList
  execs := fun c => ((l.execs.get? c).getD #[]).toList
  classFlags := fun c => (l.classFlags.get? c).getD 0
  nestHost := fun c => (l.nestHost.get? c).getD (some c)
  imageHas := fun m n => l.imageResources.contains (m, n)
  otherClass := fun n => l.otherClasses.get? n
  imageData := fun m n => l.imageData.get? (m, n)
  classNamed := fun n => l.byName.get? n
  sourceFile := fun c => l.sourceFile.get? c
  hiddenFrame := fun c s => l.hiddenFrames.contains (c, s)
  finalizes := fun c => l.finalizers.contains c
  nativeFrame := fun c s => l.nativeFrames.contains (c, s)
  platformConst := fun n => l.platformConsts.get? n
  exports := fun m p => l.exports.get? (m, p)
  bootPackage := fun p => l.bootPackages.get? p
  reads := fun m => (l.reads.get? m).getD []
  interfaces := fun c => (l.interfaces.get? c).getD []
  permitted := fun c => l.permitted.get? c
  recordComponents := fun c => (l.records.get? c).map (·.toList)
  classSignature := fun c => l.classSig.get? c
  memberClasses := fun c => (l.memberClasses.get? c).getD []
  nestMembers := fun c => (l.nestMembers.get? c).getD []
  classVersion := fun c => (l.classVersion.get? c).getD 0
  definable := l.definable.toList
  refs := l.refs.toList
  group := l.group.toList
  learnedKey := l.learnedKey.toList
  proxies := l.proxies.toList
  rawAttr := fun c k => l.rawAttr.get? (c, k)
  cpEntry := fun c i => l.cpEntries.get? (c, i)
  methodParameters := fun c n => l.methodParams.get? (c, n)
  lines := fun c s => (l.lines.get? (c, s)).getD []
  bcis := fun c s => (l.bcis.get? (c, s)).getD []

def Loaded.program (l : Loaded) (env : Env) : Program where
  methods := fun i => (l.methods[i]?).join
  classes := fun i => (l.classes[i]?).join
  sys := fun e => (l.sys.find? fun p => decide (p.1 = e)).map (·.2)
  native := nativeCall env l.refl
  initFail := l.initFail

/-- Bits (least significant first) as bytes, the last one filled up with zeros. -/
def packBits (bs : List Nat) : List Nat :=
  let rec go : Nat → List Nat → Array Nat → List Nat
    | 0, _, acc => acc.toList
    | fuel + 1, bs, acc =>
      if bs.isEmpty then acc.toList
      else go fuel (bs.drop 8) (acc.push (((bs.take 8).zipIdx).foldl (fun v p => v + p.1 * 2 ^ p.2) 0))
  go (bs.length + 1) bs #[]

/-- A number as `n` bits, most significant first (how Huffman codes are packed). -/
def msbBits (v n : Nat) : List Nat := (List.range n).map fun i => (v / 2 ^ (n - 1 - i)) % 2

/-- Bytes as stored blocks (RFC 1951 §3.2.4), the last one marked final if asked. -/
def storedBlocks (raw : List Nat) (final : Bool) : List Nat :=
  let rec go : Nat → List Nat → Array Nat → List Nat
    | 0, _, acc => acc.toList
    | fuel + 1, raw, acc =>
      let chunk := raw.take 65535
      let rest := raw.drop 65535
      let n := chunk.length
      let acc := (acc ++ #[if final && rest.isEmpty then 1 else 0, n % 256, n / 256, (65535 - n) % 256, (65535 - n) / 256]) ++ chunk.toArray
      if rest.isEmpty then acc.toList else go fuel rest acc
  if raw.isEmpty then (if final then [1, 0, 0, 255, 255] else []) else go (raw.length + 1) raw #[]

/-- Bytes as one block of literals in the fixed Huffman code (RFC 1951 §3.2.6); if it is not
    the final block, an empty stored block follows (which ends on a byte boundary). -/
def fixedBlock (raw : List Nat) (final : Bool) : List Nat :=
  let lits := raw.flatMap fun b => if b < 144 then msbBits (0x30 + b) 8 else msbBits (0x190 + (b - 144)) 9
  let bitsOf := [if final then 1 else 0, 1, 0] ++ lits ++ List.replicate 7 0
  if final then packBits bitsOf else packBits (bitsOf ++ [0, 0, 0]) ++ [0, 0, 255, 255]

/-- What a test environment gives as the output of a deflater.  `arg`: `nowrap`, level,
    strategy, the flush mode (0 none, 2 sync, 3 full, 4 finish), the length of the output so
    far, whether that ends with the mark of a flush, the Adler-32 checksum of all the input,
    whether there is a preset dictionary and its checksum; then the input not yet covered. -/
def deflateAnswer (storedOnly eager : Bool) (arg : List Nat) : List Nat :=
  match arg with
  | nowrap :: _ :: _ :: flush :: outSize :: synced :: adler :: hasDict :: dictAdler :: raw =>
    let be32 := fun (v : Nat) => [v / 16777216 % 256, v / 65536 % 256, v / 256 % 256, v % 256]
    let header := if nowrap == 0 && outSize == 0 then (if hasDict == 1 then [0x78, 0xBB] ++ be32 dictAdler else [0x78, 0x9C]) else []
    let block := fun (final : Bool) => if storedOnly then storedBlocks raw final else if raw.isEmpty && !final then [] else fixedBlock raw final
    if flush == 4 then header ++ (if storedOnly || !raw.isEmpty then block true else fixedBlock [] true) ++ (if nowrap == 0 then be32 adler else [])
    else if flush == 2 || flush == 3 then
      (if raw.isEmpty && synced == 1 then header
       else header ++ block false ++ (if storedOnly || raw.isEmpty then [0, 0, 0, 255, 255] else []))
    else if eager && !raw.isEmpty then header ++ block false
    else []
  | _ => []

/-- The settings a JVM started with, as recorded by the harness: lines `vmprop <hex>` (the
    array `SystemProps.Raw.vmProperties()` in order) and `platprop <hex>` / `platprop null`. -/
structure Settings where
  vmProps : Array String := #[]
  platformProps : Array (Option String) := #[]
  /-- The bytes on standard input (line `stdin <hex>`). -/
  stdin : List Nat := []
  /-- The frames below the methods the harness runs (lines `caller ...`), innermost first. -/
  callers : Array CallerFrame := #[]
  /-- The working directory of the JVM (line `cwd <hex>`). -/
  cwd : String := "/"
  /-- A directory that is empty when a run starts (line `sandbox <hex>`): the harness
      clears it before every run, so every test environment knows what is in it. -/
  sandbox : Option String := none
  /-- The size of a page of memory on the harness's machine (line `pagesize <n>`). -/
  pageSize : Option Nat := none
  /-- The time zone of the harness's machine (line `tz <hex>`). -/
  timeZone : Option String := none
  /-- Files of the harness JVM's own installation (lines `file <path> <bytes>`): its
      configuration, its time zone data.  Every test environment has them. -/
  files : Std.HashMap String (List Nat) := {}
  /-- Directories of which the harness recorded every file (lines `closed <dir>`: the
      directories of its class path), and their files without recorded contents (`have <path>`). -/
  closed : Array String := #[]
  have_ : Std.HashSet String := {}
  /-- Classes of the JDK to initialise before the cases run (line `warm <hex name>`): in the
      JVM that the outcomes are compared with they are initialised once, not in every run. -/
  warm : Array String := #[]
  /-- Recorded exchanges with other machines (jvm2lean.Recording): the addresses of a host
      (lines `host <hex name> <bytes>`, the answer to `"host addresses"`), and what comes back
      on a connection to an address and port (lines `peer <a,b,c,d,port> <bytes>`). -/
  hosts : Std.HashMap String (List Nat) := {}
  peers : Std.HashMap String (List Nat) := {}

/-- SplitMix64's output function: the pseudo-random answers of the test environments. -/
def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- The C library's value of a `java.lang.Math` function with an error bound (the model
    leaves the choice among the permitted results to its environment). -/
def libm (name : String) (args : List (BitVec 64)) : Option Float :=
  let f (b : BitVec 64) : Float := Float.ofBits (UInt64.ofNat b.toNat)
  match name, args with
  | "Math.sin", [x] => some (f x).sin | "Math.cos", [x] => some (f x).cos | "Math.tan", [x] => some (f x).tan
  | "Math.asin", [x] => some (f x).asin | "Math.acos", [x] => some (f x).acos | "Math.atan", [x] => some (f x).atan
  | "Math.exp", [x] => some (f x).exp | "Math.log", [x] => some (f x).log | "Math.log10", [x] => some (f x).log10
  | "Math.cbrt", [x] => some (f x).cbrt | "Math.sinh", [x] => some (f x).sinh | "Math.cosh", [x] => some (f x).cosh
  | "Math.tanh", [x] => some (f x).tanh
  | "Math.atan2", [y, x] => some (Float.atan2 (f y) (f x)) | "Math.pow", [x, y] => some (Float.pow (f x) (f y))
  -- not in Lean's `Float`: computed from `log`, `exp` and `sqrt` in the usual accurate way
  | "Math.log1p", [x] =>
    let u := 1.0 + f x
    some (if u == 1.0 then f x else if u.isInf || u.isNaN then Float.log u else Float.log u * (f x / (u - 1.0)))
  | "Math.expm1", [x] =>
    let u := Float.exp (f x)
    some (if u == 1.0 then f x else if u.isInf || u.isNaN then u else if u - 1.0 == -1.0 then -1.0
          else (u - 1.0) * (f x / Float.log u))
  | "Math.hypot", [x, y] =>
    let a := Float.abs (f x)
    let b := Float.abs (f y)
    let hi := if a < b then b else a
    let lo := if a < b then a else b
    some (if hi == 0.0 || hi.isInf then hi else hi * Float.sqrt (1.0 + (lo / hi) * (lo / hi)))
  | _, _ => none

/-- What the harness recorded about the path: 2 one of the files of the JVM's installation, 3 a
    directory one of them is in, 0 nothing. -/
def Settings.known (s : Settings) (path : List Nat) : Nat :=
  let p := String.ofList (path.map Char.ofNat)
  if s.files.contains p || s.have_.contains p then 2
  else if s.files.any (fun f _ => f.startsWith (p ++ "/")) || s.have_.any (fun f => f.startsWith (p ++ "/")) || s.closed.contains p then 3
  else 0

/-- The names in a directory of which the harness recorded files: those of its recorded files
    and of the directories they are in. -/
def Settings.entries (s : Settings) (path : List Nat) : List String :=
  let p := String.ofList (path.map Char.ofNat) ++ "/"
  let under := (s.files.fold (fun acc f _ => if f.startsWith p then f :: acc else acc) []) ++
               (s.have_.fold (fun acc f => if f.startsWith p then f :: acc else acc) [])
  let names := under.map fun f => String.ofList (((f.toList.drop p.length).takeWhile (· != '/')))
  (names.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) []).mergeSort (fun a b => a ≤ b)

/-- Is the path inside a directory of which every file is recorded? -/
def Settings.inClosed (s : Settings) (path : List Nat) : Bool :=
  let p := String.ofList (path.map Char.ofNat)
  s.closed.any fun d => p.startsWith (d ++ "/")

/-- Where a path is with respect to the directory the harness keeps empty: 0 elsewhere (or
    there is no such directory), 1 the directory itself or one it is in, 2 inside it. -/
def Settings.place (s : Settings) (path : List Nat) : Nat :=
  match s.sandbox with
  | none => 0
  | some d =>
    let sb := utf16 d
    if path == sb || path == [47] || (path ++ [47]).isPrefixOf sb then 1
    else if (sb ++ [47]).isPrefixOf path then 2
    else 0

/-- An environment with the recorded settings.  Three kinds, so that an outcome that
    depends on the environment shows up as a difference between runs:
    * `seed = 1`: what a JVM typically answers — the C library's value for a `Math` function
      with an error bound, a clock that advances, positive hash codes, 8 processors;
    * `seed = 2`: the same kind of answers with other values (the neighbouring double, another
      clock, other hash codes, 1 processor);
    * other seeds: arbitrary answers (pseudo-random bits), all the specification allows —
      except for the `Math` functions, where every test environment stays within one unit
      in the last place of the C library's value (a JVM's value is that close too; an answer
      far away would only show that the outcome depends on it). -/
def Settings.env (s : Settings) (seed : Nat) : Env where
  answer := fun k what args =>
    -- a recorded endpoint (jvm2lean.Recording) takes the connection, in every environment
    -- (the arguments: the port, then the address)
    if what == "connection" && s.peers.contains (",".intercalate ((args.drop 1 ++ args.take 1).map (toString ·.toNat))) then 1
    else
    -- (the scheduler's question comes at every step of a program with several threads: first,
    -- and before anything is computed that it does not need)
    if what == "schedule" then
      (let ready := (args.getD 0 0).toNat
       let timed := (args.getD 1 0).toNat
       let spurious := (args.getD 2 0).toNat
       let pos := (args.getD 3 0).toNat
       if seed ≤ 2 then
         (if ready == 0 then u64 (if timed == 0 then spurious else 0)
          else if seed == 1 then u64 (if pos < ready then (if k % 1048576 == 0 then (pos + 1) % ready else pos) else 0)
          else u64 ((pos + 1) % ready))
       else
         -- (Elsewhere any thread that can go on may be the next, and at any step time may pass
         -- or a wait end without a reason.  Here: fifteen times in sixteen one of the threads
         -- that are ready, otherwise any of the candidates — so that a program with many
         -- waiting threads gets somewhere.)
         let r := (mix (mix (UInt64.ofNat (seed * 0x9E3779B97F4A7C15) + UInt64.ofNat k) + 77)).toNat
         if ready > 0 && r % 16 != 0 then u64 ((r / 16) % ready) else u64 (r / 16))
    else
    -- (a number that depends on the environment, on when it is asked, and on the question; in
    -- 64-bit arithmetic it is `mix (mix (seed * 0x9E3779B97F4A7C15 + k) + hash what)`)
    let random : Nat := (mix (mix (UInt64.ofNat (seed * 0x9E3779B97F4A7C15) + UInt64.ofNat k) + UInt64.ofNat (hash what).toNat)).toNat
    -- the directory the harness keeps empty: it and the directories it is in are directories,
    -- nothing is in it (in every environment)
    -- the system's sources of random bytes are devices
    if what == "file attributes" && (args.map (·.toNat) == utf16 "/dev/urandom" || args.map (·.toNat) == utf16 "/dev/random") then 1
    else if what == "file attributes" && s.known (args.map (·.toNat)) != 0 then
      BitVec.ofNat 64 (s.known (args.map (·.toNat)))
    -- (in a directory of which every file is recorded, there is nothing else)
    else if what == "file attributes" && s.inClosed (args.map (·.toNat)) then 0
    else if what == "file attributes" && s.place (args.map (·.toNat)) != 0 then
      BitVec.ofNat 64 (if s.place (args.map (·.toNat)) == 1 then 3 else 0)
    -- which file a file is: a number that depends on the file, not on when it is asked for
    else if what == "file inode" then
      BitVec.ofNat 64 (mix (args.foldl (fun acc a => mix (acc + UInt64.ofNat a.toNat + 1)) (UInt64.ofNat (seed * 0x9E3779B97F4A7C15)))).toNat
    -- the machine's page size, if the harness recorded it (the answer is the exponent over 4096)
    else if what == "page size" && s.pageSize.isSome then
      BitVec.ofNat 64 (Nat.log2 ((s.pageSize.getD 4096) / 4096))
    -- a file the program makes can be read and written by its owner and read by all (umask 022)
    else if what == "file permissions" && seed ≤ 2 then
      BitVec.ofNat 64 (if (args.headD 0).toNat == 16384 then 493 else 420)
    else
    match libm what args with
    | some r =>
      let b := r.toBits.toNat
      -- the C library's value (seed 1) or a neighbouring double (seed 2: the next bit pattern,
      -- seed 3: the previous, further seeds: one of the three), unless the value is a zero, an
      -- infinity or a NaN
      let off : Int := if seed == 1 then 0 else if seed == 2 then 1 else if seed == 3 then -1 else (random % 3 : Nat) - 1
      BitVec.ofNat 64 (if b % 2 ^ 63 == 0 || (b / 2 ^ 52) % 2048 == 2047 then b else (b + off).toNat)
    | none =>
      -- threads: which thread runs (`args`: how many are ready, how many wait for a time-out,
      -- how many could wake up without a reason, and the position of the running one among the
      -- ready, or their number if it is not ready; the answer is a position in that order).
      -- Seed 1: the running thread as long as it can run, for a slice of 2^20 questions (a
      -- thread that never waits — a task repeated at a rate it cannot keep — does not keep
      -- the others from running for ever); seed 2: the next ready one after every step; both
      -- let a time-out pass only when no thread is ready, and never wake a thread without a
      -- reason.  Other seeds: any thread that can go on.
      if what == "schedule" && seed ≤ 2 then
        (let ready := (args.getD 0 0).toNat
         let timed := (args.getD 1 0).toNat
         let spurious := (args.getD 2 0).toNat
         let pos := (args.getD 3 0).toNat
         -- no thread is ready: the first that waits for a time-out; if there is none, nothing
         -- happens (the position after the last candidate)
         if ready == 0 then BitVec.ofNat 64 (if timed == 0 then spurious else 0)
         else if seed == 1 then BitVec.ofNat 64 (if pos < ready then (if k % 1048576 == 0 then (pos + 1) % ready else pos) else 0)
         else BitVec.ofNat 64 ((pos + 1) % ready))
      else if what == "notify" && seed ≤ 2 then BitVec.ofNat 64 (seed - 1)
      -- (a list of all threads: in the first environment the program's only; in the second
      -- the JVM's own are among them, which the model does not have)
      else if what == "threads of the JVM's own listed" && seed ≤ 2 then BitVec.ofNat 64 (seed - 1)
      -- (a JVM asks a class loader of the program's for a class when the program needs it: in
      -- the first environment; in the second also before, which the model does not follow)
      else if what == "a JVM asks class loaders early" && seed ≤ 2 then BitVec.ofNat 64 (seed - 1)
      -- (no other processes, no locks of other processes on the program's files)
      -- (a process is the same process whenever it is asked about: it started when it started)
      else if what == "process start time" && seed ≤ 2 then BitVec.ofNat 64 (1700000000000 * seed + (args.getD 0 0).toNat)
      else if what == "session with the window system" && seed ≤ 2 then BitVec.ofNat 64 (seed - 1)
      else if what == "processes" && seed ≤ 2 then 0
      else if what == "file lock held elsewhere" && seed ≤ 2 then 0
      else if what == "first thread id" && seed ≤ 2 then BitVec.ofNat 64 (16 + 10 * seed)
      -- (a processor with vector registers of 16 bytes, or of 32)
      else if what == "bytes of a vector register" && seed ≤ 2 then BitVec.ofNat 64 (1 + seed)
      -- (a JVM that can tell all that its management interface has names for — the time a
      -- thread was blocked, its processor time, its memory, the monitors and locks it has —,
      -- and measures processor time and memory, but not for how long threads are blocked)
      else if what == "management supports" && seed ≤ 2 then 0
      else if (what == "management: sun/management/VMManagementImpl.isThreadCpuTimeEnabled" ||
               what == "management: sun/management/VMManagementImpl.isThreadAllocatedMemoryEnabled") && seed ≤ 2 then 0
      else if what == "management: sun/management/VMManagementImpl.isThreadContentionMonitoringEnabled" && seed ≤ 2 then 1
      else if what == "thread id gap" && seed ≤ 2 then 0
      -- zlib: a deflater takes all the input it is given; an inflater whose output buffer is
      -- full has read as little as it had to, as much as there is, or something in between
      else if what == "deflater input taken" then args.getD 0 0
      else if what == "inflater input taken" && seed % 3 == 1 then 0
      else if what == "inflater input taken" && seed % 3 == 2 then (args.getD 1 0) - (args.getD 0 0)
      -- in every test environment the program may read, write and execute what is there (the
      -- tests run as the owner of their files)
      -- (... as far as the permission bits allow that the program itself has set: the owner's)
      else if what == "file access" then
        (let mode := (args.getD 0 0).toNat % 8
         let bits := (args.getD 1 0).toNat
         if bits == 0 || (((bits - 1) / 64) % 8) &&& mode == mode then 0 else 1)
      -- the wall clock is one clock in every test environment: `currentTimeMillis` and the
      -- JVM's high-resolution time read the same clock (elsewhere: any start, any pace)
      else if seed > 2 && what == "currentTimeMillis" then
        BitVec.ofNat 64 (((mix (UInt64.ofNat (seed * 0x9E3779B97F4A7C15 + 5))).toNat % 4000000000000000000 +
          (1 + (mix (UInt64.ofNat (seed * 0x9E3779B97F4A7C15 + 6))).toNat % 10000000000) * k + (args.getD 0 0).toNat) / 1000000)
      else if seed > 2 && what == "nanoseconds since the epoch" then
        BitVec.ofNat 64 ((mix (UInt64.ofNat (seed * 0x9E3779B97F4A7C15 + 5))).toNat % 4000000000000000000 +
          (1 + (mix (UInt64.ofNat (seed * 0x9E3779B97F4A7C15 + 6))).toNat % 10000000000) * k + (args.getD 0 0).toNat)
      -- (elsewhere any number of processors — here up to four, so that the pools of threads
      -- sized by it stay small)
      else if seed > 2 && what == "availableProcessors" then BitVec.ofNat 64 (random % 4)
      -- (elsewhere somebody from outside may come at any time — here once in eight)
      else if seed > 2 && what == "foreign arrival" then (if random % 8 == 0 then 1 else 0)
      -- (elsewhere any capacity — here one that a test can fill: at most 256 KiB)
      else if seed > 2 && what == "buffer capacity" then BitVec.ofNat 64 (random % 262144)
      else if seed > 2 then BitVec.ofNat 64 random else
      match what with
      -- (the clocks go on with every question, and by the time the program's threads have
      -- waited for time to pass: the first argument)
      | "nanoTime" => BitVec.ofNat 64 (seed * 1000000000000000 + 1000 * seed * k + 12345 + (args.getD 0 0).toNat)
      | "currentTimeMillis" => BitVec.ofNat 64 (1800000000000 * seed + seed * k + (args.getD 0 0).toNat / 1000000)
      | "nanoseconds since the epoch" => BitVec.ofNat 64 (1800000000000000000 * seed + 1000 * seed * k + 777 + (args.getD 0 0).toNat)
      | "process id" => BitVec.ofNat 64 (4000 * seed + 21)
      -- (both protocols, as on the machines the tests run on)
      | "IPv4 available" => 0
      | "IPv6 supported" => 0
      -- (as on macOS: a socket for IPv6 joins a group of IPv4, by the index of the interface)
      | "IPv6 socket joins IPv4 group" => 1
      | "IPv6 join with IPv4 group" => 1
      | "both IP options" => 0
      | "IPv6 options with IPv4 address" => 0
      -- (the JVM's answer is this number plus one: eight processors, or one)
      | "availableProcessors" => BitVec.ofNat 64 (if seed == 1 then 7 else 0)
      -- the loopback interface is up, is the loopback, can send to groups, is no point-to-point link
      | "address of an interface" => 0
      | "interface is up" => 0
      | "interface is loopback" => 0
      | "interface has multicast" => 0
      | "interface is point to point" => 0
      -- sockets: a port the program asks for is free; where nobody of the program listens, a
      -- connection is refused; the reuse-port option exists
      | "port in use" => 0
      | "connection to port 0 has no address" => (seed - 1)
      -- (a connection is not reset before the program has read what was sent, and a write to
      -- a connection the other end has closed does not fail yet)
      | "connection reset" => 0
      | "write to a closed connection" => 0
      -- datagrams: none is lost, they arrive in the order sent; one of more than 9216 bytes is
      -- too long (macOS, where the tests run); a connected socket hears of a datagram nobody
      -- took; after a disconnect the socket still has the address it had while connected (as
      -- on macOS and Linux: the JDK repairs it)
      -- what is sent has arrived when the other end looks (all of it: the first argument is
      -- how much is on its way; a reader that waited — the second argument 1 — gets one more
      -- than the answer)
      -- the system takes the options the program sets, and keeps their values
      | "socket option refused" => 0
      | "socket option kept as" => 0
      -- an option the program has not set: 0 — but 1 for the number of hops of datagrams to
      -- groups and for their coming back to the sender, and -1 (off) for SO_LINGER (the
      -- numbers of these options on macOS and on Linux, for IPv4 and for IPv6)
      | "socket option" =>
        (if args == [0, 10] || args == [0, 11] || args == [41, 10] || args == [41, 11] ||
            args == [0, 33] || args == [0, 34] || args == [41, 18] || args == [41, 19] then 1
         else if args == [0xffff, 0x80] || args == [0xffff, 0x1080] || args == [1, 13] then 0xFFFFFFFF else 0)
      -- a listening socket takes more connections than it asked room for; SO_LINGER with no
      -- time (macOS: SO_LINGER_SEC and SO_LINGER; Linux) makes close break the connection off
      -- groups: a socket may join; datagrams to a group come back unless the sender has set
      -- IP_MULTICAST_LOOP or IPV6_MULTICAST_LOOP (macOS, Linux) to 0
      -- (the machine of the tests, macOS, has no membership for one source and no blocking
      -- of a source — libnio, Net.c: "no IPv4 include-mode filtering for now")
      | "group membership" => (if args.getD 2 0 != 0 then 1 else 0)
      -- a collection the program asks for takes what nothing holds but weak and phantom
      -- references; what soft references hold it keeps (HotSpot, while memory is not short)
      | "collector reclaims" => (if args.getD 0 0 == 1 then 1 else 0)
      -- one user owns what the program sees — an ordinary one, who cannot give a file to
      -- another, or the administrator, who can
      | "file owner" => (if seed == 1 then 501 + 65536 * 20 else 0)
      -- (what a file system says of the size of a directory: a few entries' worth — macOS has
      -- 64 for an empty one)
      | "file length" => BitVec.ofNat 64 (64 * seed)
      -- (`File.getTotalSpace`, `getFreeSpace`, `getUsableSpace` — 0, 1, 2 —: less is free than
      -- there is, and less can be used than is free)
      | "disk space" => BitVec.ofNat 64 (1000000000 * seed * (4 - (args.getD 0 0).toNat))
      -- (a file store is what it is whenever it is asked about: blocks of 4096 bytes, of
      -- which some are in use and a few kept back)
      | "file store block size" => 3
      | "file store blocks" => BitVec.ofNat 64 (100000000 * seed)
      | "file store blocks in use" => 30000000
      | "file store blocks kept back" => 5000000
      | "change of owner allowed" => (if seed == 1 then 1 else 0)
      -- (the system's own keep-alive values, and the largest packet of the loopback interface,
      -- as on the machine of the tests)
      | "keep-alive options" => 0
      | "keep-alive idle" => 7200
      | "keep-alive interval" => 75
      | "keep-alive probes" => 8
      | "interface MTU" => 16384
      -- (the system says how busy it was: once and a half as busy as one processor can be)
      -- (no process of the tests is started with a socket as its standard input)
      | "standard input is no socket" => 0
      | "load average" => 0
      | "load" => 0x3FF8000000000000
      | "time since the collector looked at every object" => 0
      | "option keeps group datagrams from coming back" =>
        (if args == [0, 11, 0] || args == [41, 11, 0] || args == [0, 34, 0] || args == [41, 19, 0] then 1 else 0)
      -- this machine answers (127.0.0.1, ::1 and the IPv4 loopback address as an IPv6 one);
      -- nobody else does
      | "host reachable" =>
        (if args == [127, 0, 0, 1] || args == [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ||
            args == [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 127, 0, 0, 1] then 0 else 1)
      -- nobody outside the program connects to its sockets or sends them datagrams
      | "foreign arrival" => 0
      | "connection beyond the backlog" => 0
      | "option makes close break off" =>
        (if args == [0xffff, 0x1080, 0] || args == [0xffff, 0x80, 0] || args == [1, 13, 0] then 1 else 0)
      -- the buffers of a connection hold 64 KiB, or 1 KiB; a write that does not block takes
      -- all there is room for; the other end of a connection to another machine takes
      -- whatever is written
      | "buffer capacity" => (if seed == 1 then 65535 else 1023)
      | "bytes written" => (args.headD 0) - 1
      | "peer takes" => 4611686018427387904
      | "arrived" => (args.headD 0) - (args.getD 1 0)
      -- a connection made without blocking is not made at once (so the real JVM, on the
      -- machine the tests run on); the answer is there when the program looks
      | "connect at once" => 1
      | "connection answered" => 0
      | "which arrives" => 0
      | "datagram delivery" => 0
      | "datagram too long" => (if (args.headD 0).toNat > 9216 then 1 else 0)
      | "port unreachable" => 1
      | "address after disconnect" => 0
      -- SO_REUSEADDR and SO_REUSEPORT in the numbering of macOS and of Linux
      | "option allows reuse of addresses" =>
        (if args == [0xffff, 4] || args == [1, 2] then 1 else 0)
      | "option lets sockets share a port" =>
        (if args == [0xffff, 0x200] || args == [1, 15] then 1 else 0)
      -- SO_OOBINLINE, likewise
      | "option puts urgent data inline" =>
        (if args == [0xffff, 0x100] || args == [1, 10] then 1 else 0)
      | "connection" => 0
      | "reuse port" => 0
      | "ephemeral port" => BitVec.ofNat 64 (1000 * seed + k % 1000)
      -- a process starts, ends with status 0 and can be told to end
      | "process start" => 0
      | "child process id" => BitVec.ofNat 64 (5000 * seed + 7)
      | "process exit status" => 0
      | "process signalled" => 1
      -- (the tests do not run on a terminal)
      | "terminal" => 0
      | "parent process id" => BitVec.ofNat 64 (4000 * seed + 20)
      | "maxMemory" => BitVec.ofNat 64 (4294967296 * seed)
      | "totalMemory" => BitVec.ofNat 64 (268435456 * seed)
      | "freeMemory" => BitVec.ofNat 64 (134217728 * seed)
      | "NaN bits" => 0
      -- a read delivers everything asked for, or half of it
      | "bytes read" => (if seed == 1 then (args.headD 1) - 1 else ((args.headD 1) - 1) / 2)
      | "bytes available" => (if seed == 1 then args.headD 0 else 0)
      | "append mode" => 0
      -- no such file in one environment, a directory in the other
      | "file attributes" => BitVec.ofNat 64 (if seed == 1 then 0 else 3)
      | _ => BitVec.ofNat 64 random
  hash := fun a =>
    let x := (mix (UInt64.ofNat (seed * 0x9E3779B97F4A7C15 + 7919 * a + 13)) >>> 16).toNat
    if seed > 2 then BitVec.ofNat 32 x else BitVec.ofNat 32 (x % 2147483647 + 1)
  vmProps := s.vmProps.toList
  platformProps := s.platformProps.toList
  stdin := s.stdin
  callers := s.callers.toList
  cwd := s.cwd
  -- (the volume of the machine of the tests takes `a` and `A` for one name, as the volumes of
  -- macOS do by default; the third environment's does not)
  volumeFolds := decide (seed ≤ 2)
  -- (the mask of a process as it is started on the machine of the tests; the third
  -- environment's takes other permissions away)
  umask := if seed ≤ 2 then 18 else (mix (UInt64.ofNat (seed * 0x9E3779B97F4A7C15 + 77))).toNat % 512
  -- environment variables: a few in one environment, others in the other, none otherwise
  environ := if seed == 1 then [("PATH", "/usr/bin:/bin"), ("HOME", "/home/user"), ("LANG", "en_US.UTF-8")]
             else if seed == 2 then [("PATH", "/bin"), ("USER", "someone")] else []
  -- text answers: the text itself; with a prefix; or an I/O error / scrambled text
  text := fun k what arg =>
    let random : Nat := (mix (mix (UInt64.ofNat (seed * 0x9E3779B97F4A7C15 + k)) + UInt64.ofNat (hash what).toNat)).toNat
    -- in and above the directory the harness keeps empty: no links (a path is its own
    -- canonical form), no files, no entries
    -- what a deflater produces: a valid compression of the bytes it has not yet covered (zlib's
    -- own choice among the valid ones depends on its version; these are two simple ones)
    if what == "deflate" then .ok (deflateAnswer (seed % 2 == 1) (seed % 3 != 0) arg)
    else
    -- what a device gives: bytes that depend on the environment and on when they are asked for
    if what == "device bytes" || (what == "file contents" && (arg == utf16 "/dev/urandom" || arg == utf16 "/dev/random")) then
      .ok ((List.range 64).map fun i => (mix (UInt64.ofNat (random + 31 * i + seed))).toNat % 256)
    else
    -- the machine has its loopback interface (typically), or another one too
    if what == "network interfaces" then
      -- (lo0 with its address of IPv4 and its address of IPv6, as the machine of the tests has it)
      (if seed ≤ 2 then .ok [1, 3, 108, 111, 48, 1, 0, 2, 4, 127, 0, 0, 1, 0, 8, 0,
                             16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 128, 0]
       else .ok [2, 3, 108, 111, 48, 1, 0, 1, 4, 127, 0, 0, 1, 0, 8, 0,
                 3, 101, 110, 48, 4 + random % 4, 0, 1, 4, 10, random % 256, 0, 7, 0, 24, 4, 10, random % 256, 0, 255])
    else
    -- a recorded exchange: the host's addresses, the reply on a connection (jvm2lean.Recording)
    if what == "host addresses" && s.hosts.contains (String.ofList (arg.map Char.ofNat)) then
      .ok ((s.hosts.get? (String.ofList (arg.map Char.ofNat))).getD [])
    else if what == "peer bytes" && s.peers.contains (",".intercalate (arg.map toString)) then
      .ok ((s.peers.get? (",".intercalate (arg.map toString))).getD [])
    else
    -- the resolver knows localhost; the machine is called localhost
    if what == "host addresses" && seed ≤ 2 then
      (if arg == utf16 "localhost" then .ok [4, 127, 0, 0, 1] else .error [])
    else if what == "host name" && seed ≤ 2 then .ok (utf16 "localhost")
    -- (the loopback address has the name it has in every hosts file; no other address has one)
    else if what == "host of address" && seed ≤ 2 then (if arg == [127, 0, 0, 1] then .ok (utf16 "localhost") else .error [])
    else if what == "host addresses" then
      (if random % 3 == 0 then .error [] else .ok ([4] ++ (List.range 4).map fun i => (mix (UInt64.ofNat (random + i))).toNat % 256))
    -- the loopback interface (index 1 in the typical description of the interfaces)
    else if what == "address of interface" then
      (if arg.headD 0 == 1 || seed > 2 then .ok (if arg.getD 1 4 == 4 then [127, 0, 0, 1] else List.replicate 15 0 ++ [1]) else .error [])
    -- somebody on this machine, with a few bytes to say
    else if what == "foreign peer" then
      (if seed ≤ 2 then .error []
       else .ok ([4, 127, 0, 0, 1, 128 + random % 100, random % 256] ++ (List.range (random % 24)).map fun i => (mix (UInt64.ofNat (random + 7 * i))).toNat % 256))
    else if what == "local address towards" then
      (if arg.length == 4 then .ok [192, 168, (if seed ≤ 2 then 0 else random % 256), 10 + seed] else .error [])
    else if what == "peer bytes" then
      (if seed ≤ 2 then .ok [] else .ok ((List.range (random % 40)).map fun i => (mix (UInt64.ofNat (random + 13 * i))).toNat % 256))
    else
    -- a process writes nothing (typically), or anything
    if what == "process output" then
      (if seed ≤ 2 then .ok [] else .ok ((List.range (random % 40)).map fun i => (mix (UInt64.ofNat (random + 17 * i))).toNat % 256))
    else
    -- the machine's time zone, if the harness recorded it
    if what == "time zone" && s.timeZone.isSome then .ok (utf16 (s.timeZone.getD "UTC"))
    else if what == "time zone" || what == "GMT offset" then
      (if seed == 1 then .ok (utf16 (if what == "time zone" then "UTC" else "GMT")) else .error [])
    else if what == "file contents" && s.files.contains (String.ofList (arg.map Char.ofNat)) then
      .ok ((s.files.get? (String.ofList (arg.map Char.ofNat))).getD [])
    else if (s.place arg != 0 || s.known arg != 0) && what == "canonical path" then .ok arg
    -- (the system's sources of random bytes are what they are called: a device under another
    -- name would have to be a device there too, which no test environment says of any other
    -- path — and the JDK, not finding the device, gathers randomness by timing threads)
    else if what == "canonical path" && (arg == utf16 "/dev/urandom" || arg == utf16 "/dev/random") then .ok arg
    else if (s.place arg == 2 || (s.inClosed arg && s.known arg == 0)) && what == "file contents" then
      .error (utf16 "No such file or directory")
    else if what == "directory entries" then
      (if s.place arg == 2 || s.sandbox == some (String.ofList (arg.map Char.ofNat)) then .ok []
       -- (a directory with recorded files: those)
       else if s.known arg == 3 then .ok (utf16 (String.intercalate "/" (s.entries arg)))
       else if seed == 1 then .ok []
       else if seed == 2 then .ok (utf16 "a/b")
       else if random % 2 == 0 then .error (utf16 "Permission denied") else .ok (utf16 (toString (random % 100))))
    -- no file can be opened in one environment; in the other every file is empty
    else if what == "file contents" then
      (if seed == 1 then .error (utf16 "No such file or directory")
       else if seed == 2 then .ok []
       else if random % 2 == 0 then .error (utf16 "Permission denied") else .ok [random % 256, 10])
    -- (the system has no word on what a file's extension says of its content: the JDK's own table decides)
    else if what == "content type of extension" && seed ≤ 2 then .error []
    -- (one file system, mounted at the root; users and groups have names; the user's
    -- preferences have nothing of the program's; the JVM's management interface is version 4)
    else if what == "mount point" && seed ≤ 2 then .ok [47]
    else if what == "mounted device" && seed ≤ 2 then .ok (utf16 "/dev/disk1s1")
    else if what == "file system type" && seed ≤ 2 then .ok (utf16 (if seed == 1 then "apfs" else "hfs"))
    else if what == "mount options" && seed ≤ 2 then .ok (utf16 "rw")
    else if what == "user with id" && seed ≤ 2 then .ok (utf16 (if seed == 1 then "user" else "root"))
    else if what == "group with id" && seed ≤ 2 then .ok (utf16 (if seed == 1 then "staff" else "wheel"))
    -- (by name: the users and groups that are there by number, and the administrator's)
    else if what == "id of user" && seed ≤ 2 then
      (if arg == utf16 "root" then .ok [0] else if arg == utf16 "user" then .ok [501] else .error [])
    else if what == "id of group" && seed ≤ 2 then
      (if arg == utf16 "wheel" then .ok [0] else if arg == utf16 "staff" then .ok [20] else .error [])
    else if what == "preferences node" && seed ≤ 2 then .error []
    -- (the program's classes: defined with their loader's default domain — as the harness of
    -- the differential tests defines them —, or from a directory)
    else if what == "code source of class" && seed ≤ 2 then (if seed == 1 then .error [] else .ok (utf16 "file:/opt/app/classes/"))
    else if what == "management version" && seed ≤ 2 then .ok (utf16 "4.0")
    -- (what the processor can do, as HotSpot names it: an ARM processor, and one of Intel's kind)
    else if what == "processor features" && seed ≤ 2 then
      .ok (utf16 (if seed == 1 then "fp, asimd, aes, pmull, sha1, sha256, crc32, lse" else "cx8, cmov, fxsr, mmx, sse, sse2, sse3, ssse3, sse4.1, sse4.2, popcnt, avx, avx2"))
    -- (the memory pools and managers of the collector the JVM runs with: G1, as on the machine
    -- of the tests; and the serial collector)
    else if what == "memory pools of the JVM" && seed ≤ 2 then
      .ok (utf16 (String.intercalate "\x00" ((if seed == 1 then
        [["CodeHeap 'non-nmethods'", "", "threshold", "", "CodeCacheManager"], ["Metaspace", "", "threshold", "", "Metaspace Manager"],
         ["CodeHeap 'profiled nmethods'", "", "threshold", "", "CodeCacheManager"],
         ["Compressed Class Space", "", "threshold", "", "Metaspace Manager"],
         ["G1 Eden Space", "heap", "", "threshold", "G1 Old Generation", "G1 Young Generation"],
         ["G1 Old Gen", "heap", "threshold", "threshold", "G1 Old Generation", "G1 Concurrent GC", "G1 Young Generation"],
         ["G1 Survivor Space", "heap", "", "threshold", "G1 Old Generation", "G1 Young Generation"],
         ["CodeHeap 'non-profiled nmethods'", "", "threshold", "", "CodeCacheManager"]]
      else
        [["CodeCache", "", "threshold", "", "CodeCacheManager"], ["Metaspace", "", "threshold", "", "Metaspace Manager"],
         ["Compressed Class Space", "", "threshold", "", "Metaspace Manager"],
         ["Eden Space", "heap", "", "threshold", "MarkSweepCompact", "Copy"], ["Survivor Space", "heap", "", "threshold", "MarkSweepCompact", "Copy"],
         ["Tenured Gen", "heap", "threshold", "threshold", "MarkSweepCompact"]]).map (String.intercalate "\x01"))))
    else if what == "memory managers of the JVM" && seed ≤ 2 then
      .ok (utf16 (String.intercalate "\x00" ((if seed == 1 then
        [["CodeCacheManager", "", "CodeHeap 'profiled nmethods'", "CodeHeap 'non-nmethods'", "CodeHeap 'non-profiled nmethods'"],
         ["Metaspace Manager", "", "Metaspace", "Compressed Class Space"],
         ["G1 Young Generation", "collector", "G1 Eden Space", "G1 Survivor Space", "G1 Old Gen"],
         ["G1 Concurrent GC", "collector", "G1 Old Gen"],
         ["G1 Old Generation", "collector", "G1 Eden Space", "G1 Survivor Space", "G1 Old Gen"]]
      else
        [["CodeCacheManager", "", "CodeCache"], ["Metaspace Manager", "", "Metaspace", "Compressed Class Space"],
         ["Copy", "collector", "Eden Space", "Survivor Space"],
         ["MarkSweepCompact", "collector", "Eden Space", "Survivor Space", "Tenured Gen"]]).map (String.intercalate "\x01"))))
    else if what == "arguments of the JVM" && seed ≤ 2 then .ok (if seed == 1 then [] else utf16 "-Xmx1g")
    -- (a process: the program it runs and its user are known in the typical environments)
    else if what == "process command" && seed ≤ 2 then .ok (utf16 (if seed == 1 then "/usr/bin/java" else "/opt/jdk/bin/java"))
    else if what == "process user" && seed ≤ 2 then .ok (utf16 (if seed == 1 then "user" else "root"))
    else if seed == 1 then .ok arg
    else if seed == 2 then .ok (utf16 "/private" ++ arg)
    else if random % 2 == 0 then .error (utf16 "No such file or directory")
    else .ok (arg.reverse ++ utf16 (toString random))

/-- Parse a program file (see `tools/.../Emit.java` for the format). -/
def parseProgram (text : String) : Except String Loaded := do
  let mut out : Loaded := {}
  let mut curM : Option (Nat × Nat × String) := none
  let mut code : Array Instr := #[]
  let mut handlers : Array Handler := #[]
  let mut curC : Option (Nat × Class) := none
  let mut lineNo := 0
  for line in text.splitOn "\n" do
    lineNo := lineNo + 1
    let toks := tokens line
    match toks with
    | [] => pure ()
    | t :: rest =>
      if t.startsWith "#" then pure ()
      else match curM, curC with
        | some (id, ml, nm), _ =>
          match toks with
          | ["end"] =>
            let m : Method := { name := nm, maxLocals := ml, code := code, handlers := handlers.toList }
            out := { out with methods := setAt out.methods id m }
            curM := none
          | ["handler", s, e, tg, c] =>
            match s.toNat?, e.toNat?, tg.toNat? with
            | some s, some e, some tg =>
              handlers := handlers.push { start := s, stop := e, target := tg, catchType := c.toNat? }
            | _, _, _ => throw s!"line {lineNo}: bad handler"
          | _ =>
            match parseInstr toks with
            | some i => code := code.push i
            | none => throw s!"line {lineNo}: bad instruction: {line}"
        | none, some (id, C) =>
          match t with
          | "endclass" => out := { out with classes := setAt out.classes id C }; curC := none
          | "supers" => curC := some (id, { C with supers := rest.filterMap (·.toNat?) })
          | "super" => curC := some (id, { C with super := (rest.head?).bind (·.toNat?) })
          | "interface" => curC := some (id, { C with isInterface := rest.head? == some "1" })
          | "hidden" => curC := some (id, { C with hidden := rest.head? == some "1" })
          | "runtime" => curC := some (id, { C with runtime := rest.head? == some "1" })
          | "raw" =>
            -- raw <key> <bytes>: an annotation attribute as the class file has it
            match rest with
            | [k, bs] =>
              match unhex k, unhexBytes bs with
              | some k, some bs => out := { out with rawAttr := out.rawAttr.insert (id, k) bs }
              | _, _ => throw s!"line {lineNo}: bad class line: {line}"
            | [k] =>
              match unhex k with
              | some k => out := { out with rawAttr := out.rawAttr.insert (id, k) [] }
              | none => throw s!"line {lineNo}: bad class line: {line}"
            | _ => throw s!"line {lineNo}: bad class line: {line}"
          | "cp" =>
            -- cp <index> <kind> <value>: a constant-pool entry annotations refer to
            match rest with
            | [i, k, v] =>
              let e : Option CpEntry :=
                match k with
                | "u" => (unhex v).map .utf8
                | "i" => v.toInt?.map .int
                | "j" => v.toInt?.map .long
                | "f" => v.toNat?.map .float
                | "d" => v.toNat?.map .double
                | _ => none
              match i.toNat?, e with
              | some i, some e => out := { out with cpEntries := out.cpEntries.insert (id, i) e }
              | _, _ => throw s!"line {lineNo}: bad class line: {line}"
            | [i, "u"] =>
              match i.toNat? with
              | some i => out := { out with cpEntries := out.cpEntries.insert (id, i) (.utf8 "") }
              | none => throw s!"line {lineNo}: bad class line: {line}"
            | _ => throw s!"line {lineNo}: bad class line: {line}"
          | "mparams" =>
            -- mparams <method number> <name|->:<flags> ...
            match rest with
            | n :: ps =>
              let parsed := ps.mapM fun t =>
                match t.splitOn ":" with
                | [nm, fl] => fl.toNat?.bind fun fl => if nm == "-" then some (none, fl) else (unhex nm).map fun x => (some x, fl)
                | _ => none
              match n.toNat?, parsed with
              | some n, some ps => out := { out with methodParams := out.methodParams.insert (id, n) ps }
              | _, _ => throw s!"line {lineNo}: bad class line: {line}"
            | [] => throw s!"line {lineNo}: bad class line: {line}"
          | "proxy" =>
            -- proxy <access flags> <interface> ...: the class is the proxy class for these interfaces
            match rest with
            | fl :: is =>
              match fl.toNat?, is.mapM (·.toNat?) with
              | some fl, some is => out := { out with proxies := out.proxies.push (is, fl, id) }
              | _, _ => throw s!"line {lineNo}: bad class line: {line}"
            | [] => throw s!"line {lineNo}: bad class line: {line}"
          | "define" =>
            -- the class file of a class defined at run time, cut at the entries with its name
            match rest.mapM (fun t => if t == "-" then some [] else unhexBytes t) with
            | some ps => out := { out with definable := out.definable.push (id, ps) }
            | none => throw s!"line {lineNo}: bad class line: {line}"
          -- (the classes of the program that the class file of a class defined at run time names)
          | "refs" => out := { out with refs := out.refs.push (id, rest.filterMap String.toNat?) }
          | "group" => out := { out with group := out.group.push (id, (rest.head?.bind String.toNat?).getD 0) }
          | "key" => out := { out with learnedKey := out.learnedKey.push (id, rest.headD "-") }
          | "fields" => curC := some (id, { C with fields := (rest.filterMap zeroOf).toArray })
          | "fieldnames" => curC := some (id, { C with fieldNames := rest.filterMap unhex })
          | "vtable" =>
            let vt := rest.filterMap fun p =>
              match p.splitOn ":" with
              | [a, b] => do pure ((← a.toNat?), (← b.toNat?))
              | _ => none
            curC := some (id, { C with vtable := vt })
          | "clinit" => curC := some (id, { C with clinit := (rest.head?).bind (·.toNat?) })
          | "statics" => curC := some (id, { C with statics := (rest.filterMap parseStatic).toArray })
          | "sstr" =>
            let ss := rest.filterMap fun p =>
              match p.splitOn ":" with
              | [a, b] => do pure ((← a.toNat?), (← unhex b))
              | _ => none
            -- (a string that is not well-formed UTF-16: `index=` and four hexadecimal digits per code unit)
            let su := rest.filterMap fun p =>
              match p.splitOn "=" with
              | [a, b] => do pure ((← a.toNat?), unitsOfHex b.toList)
              | _ => none
            curC := some (id, { C with staticStrings := ss, staticUnits := su })
          | "initfirst" => curC := some (id, { C with initFirst := rest.filterMap (·.toNat?) })
          | "staticnames" => curC := some (id, { C with staticNames := rest.filterMap unhex })
          | "modifiers" => curC := some (id, { C with modifiers := ((rest.head?).bind (·.toNat?)).getD 0 })
          | "loader" => curC := some (id, { C with loader := ((rest.head?).bind (·.toNat?)).getD 0 })
          | "module" => curC := some (id, { C with module := ((rest.head?).bind unhex).getD "" })
          | "field" =>
            -- field <name> <type|-> <modifiers> <trusted 0|1> <signature|null> <annotated 0|1>
            match rest with
            | [n, ty, mods, tr, sg, an] =>
              match unhex n, mods.toNat? with
              | some n, some mods =>
                let fm : FieldMeta := { name := n, ty := if ty == "-" then none else parseTy ty, modifiers := mods,
                                         trustedFinal := tr == "1", signature := if sg == "null" then none else unhex sg,
                                         annotated := an == "1" }
                out := { out with fields := out.fields.insert id (((out.fields.get? id).getD #[]).push fm) }
              | _, _ => throw s!"line {lineNo}: bad class line: {line}"
            | _ => throw s!"line {lineNo}: bad class line: {line}"
          | "classflags" =>
            match (rest.head?).bind (·.toNat?) with
            | some f => out := { out with classFlags := out.classFlags.insert id f }
            | none => throw s!"line {lineNo}: bad class line: {line}"
          | "exec" =>
            -- exec <name> <method id|-> <modifiers> <return type|-> <parameter types> <exception types>
            --      <signature|null> <four flags: annotations, parameter annotations, default, @CallerSensitive>
            -- type lists are comma-separated, `.` if empty, `-` for a type outside the program
            match rest with
            | [n, mid, mods, rt, ps, xs, sg, fl] =>
              let tys := fun (t : String) => if t == "." then [] else (t.splitOn ",").map fun x => if x == "-" then none else parseTy x
              match unhex n, mods.toNat? with
              | some n, some mods =>
                let em : ExecMeta := { name := n, id := mid.toNat?, modifiers := mods,
                                        ret := if rt == "-" then none else parseTy rt, params := tys ps, exceptions := tys xs,
                                        signature := if sg == "null" then none else unhex sg,
                                        annotated := fl.toList.getD 0 '0' == '1', paramAnnotated := fl.toList.getD 1 '0' == '1',
                                        hasDefault := fl.toList.getD 2 '0' == '1',
                                        callerSensitive := fl.toList.getD 3 '0' == '1' }
                out := { out with execs := out.execs.insert id (((out.execs.get? id).getD #[]).push em) }
              | _, _ => throw s!"line {lineNo}: bad class line: {line}"
            | _ => throw s!"line {lineNo}: bad class line: {line}"
          | "interfaces" =>
            match rest.mapM (·.toNat?) with
            | some is => out := { out with interfaces := out.interfaces.insert id is }
            | none => throw s!"line {lineNo}: bad class line: {line}"
          | "classversion" =>
            match (rest.head?).bind (·.toNat?) with
            | some v => out := { out with classVersion := out.classVersion.insert id v }
            | none => throw s!"line {lineNo}: bad class line: {line}"
          | "permitted" => out := { out with permitted := out.permitted.insert id (rest.map (·.toNat?)) }
          | "members" => out := { out with memberClasses := out.memberClasses.insert id (rest.map (·.toNat?)) }
          | "nestmembers" => out := { out with nestMembers := out.nestMembers.insert id (rest.map (·.toNat?)) }
          | "record" => out := { out with records := out.records.insert id #[] }
          | "component" =>
            -- component <name> <type|-> <signature|null> <annotated> <type-annotated>
            match rest with
            | [n, ty, sg, an, ta] =>
              match unhex n with
              | some n =>
                let rm : RecordMeta := { name := n, ty := if ty == "-" then none else parseTy ty,
                                         signature := if sg == "null" then none else unhex sg,
                                         annotated := an == "1", typeAnnotated := ta == "1" }
                out := { out with records := out.records.insert id (((out.records.get? id).getD #[]).push rm) }
              | none => throw s!"line {lineNo}: bad class line: {line}"
            | _ => throw s!"line {lineNo}: bad class line: {line}"
          | "classsig" =>
            match (rest.head?).bind unhex with
            | some sg => out := { out with classSig := out.classSig.insert id sg }
            | none => throw s!"line {lineNo}: bad class line: {line}"
          | "nesthost" =>
            match rest with
            | [x] => out := { out with nestHost := out.nestHost.insert id x.toNat? }
            | _ => throw s!"line {lineNo}: bad class line: {line}"
          | "declaring" =>
            match (rest.head?).bind (·.toNat?) with
            | some d => out := { out with declaring := out.declaring.insert id d }
            | none => throw s!"line {lineNo}: bad class line: {line}"
          | "simplename" =>
            match (rest.head?).bind unhex with
            | some n => out := { out with simpleName := out.simpleName.insert id n }
            | none => throw s!"line {lineNo}: bad class line: {line}"
          | "enclosing" =>
            match rest with
            | [c] =>
              match c.toNat? with
              | some c => out := { out with enclosing := out.enclosing.insert id (c, none) }
              | none => throw s!"line {lineNo}: bad class line: {line}"
            | [c, n, d] =>
              match c.toNat?, unhex n, unhex d with
              | some c, some n, some d => out := { out with enclosing := out.enclosing.insert id (c, some (n, d)) }
              | _, _, _ => throw s!"line {lineNo}: bad class line: {line}"
            | _ => throw s!"line {lineNo}: bad class line: {line}"
          | _ => throw s!"line {lineNo}: bad class line: {line}"
        | none, none =>
          match toks with
          | ["method", id, ml, nm] =>
            match id.toNat?, ml.toNat?, unhex nm with
            | some id, some ml, some nm =>
              curM := some (id, ml, nm); code := #[]; handlers := #[]
              out := { out with byKey := out.byKey.insert nm id }
            | _, _, _ => throw s!"line {lineNo}: bad method header"
          | ["native", id, nm] =>
            match id.toNat?, unhex nm with
            | some id, some nm =>
              let m : Method := { name := nm, maxLocals := 0, code := #[], native := true }
              out := { out with methods := setAt out.methods id m, byKey := out.byKey.insert nm id }
            | _, _ => throw s!"line {lineNo}: bad native header"
          | ["class", id, nm] =>
            match id.toNat?, unhex nm with
            | some id, some nm =>
              curC := some (id, { name := nm, supers := [], fields := #[] })
              out := { out with byName := out.byName.insert nm id }
            | _, _ => throw s!"line {lineNo}: bad class header"
          | ["alias", id, nm] =>
            match id.toNat?, unhex nm with
            | some id, some nm => out := { out with byName := bif out.byName.contains nm then out.byName else out.byName.insert nm id }
            | _, _ => throw s!"line {lineNo}: bad alias line"
          | ["imageres", m, n] =>
            match unhex m, unhex n with
            | some m, some n => out := { out with imageResources := out.imageResources.insert (m, n) }
            | _, _ => throw s!"line {lineNo}: bad imageres line"
          | ["imagedata", m, n, d] =>
            match unhex m, unhex n with
            | some m, some n => out := { out with imageData := out.imageData.insert (m, n) (if d == "-" then "" else d) }
            | _, _ => throw s!"line {lineNo}: bad imagedata line"
          | ["srcfile", c, n] =>
            match c.toNat?, unhex n with
            | some c, some n => out := { out with sourceFile := out.sourceFile.insert c n }
            | _, _ => throw s!"line {lineNo}: bad srcfile line"
          | "exports" :: m :: pk :: ts =>
            match unhex m, unhex pk, ts.mapM unhex with
            | some m, some pk, some ts => out := { out with exports := out.exports.insert (m, pk) ts }
            | _, _, _ => throw s!"line {lineNo}: bad exports line"
          | ["bootpackage", pk, m] =>
            match unhex pk, unhex m with
            | some pk, some m => out := { out with bootPackages := out.bootPackages.insert pk m }
            | _, _ => throw s!"line {lineNo}: bad bootpackage line"
          | "reads" :: m :: ts =>
            match unhex m, ts.mapM unhex with
            | some m, some ts => out := { out with reads := out.reads.insert m ts }
            | _, _ => throw s!"line {lineNo}: bad reads line"
          | ["const", n, v] =>
            match unhex n, v.toInt? with
            | some n, some v => out := { out with platformConsts := out.platformConsts.insert n v }
            | _, _ => throw s!"line {lineNo}: bad const line"
          | ["nativeframe", c, n] =>
            match c.toNat?, unhex n with
            | some c, some n => out := { out with nativeFrames := out.nativeFrames.insert (c, n) }
            | _, _ => throw s!"line {lineNo}: bad nativeframe line"
          | ["finalizes", c] =>
            match c.toNat? with
            | some c => out := { out with finalizers := out.finalizers.insert c }
            | none => throw s!"line {lineNo}: bad finalizes line"
          | ["hiddenframe", c, n] =>
            match c.toNat?, unhex n with
            | some c, some n => out := { out with hiddenFrames := out.hiddenFrames.insert (c, n) }
            | _, _ => throw s!"line {lineNo}: bad hiddenframe line"
          | "lines" :: c :: n :: xs =>
            match c.toNat?, unhex n with
            | some c, some n => out := { out with lines := out.lines.insert (c, n) (xs.filterMap (·.toNat?)) }
            | _, _ => throw s!"line {lineNo}: bad lines line"
          | "bcis" :: c :: n :: xs =>
            match c.toNat?, unhex n with
            | some c, some n => out := { out with bcis := out.bcis.insert (c, n) (xs.filterMap (·.toNat?)) }
            | _, _ => throw s!"line {lineNo}: bad bcis line"
          | ["avail", ld, n] =>
            match ld.toNat?, unhex n with
            | some ld, some n => out := { out with otherClasses := out.otherClasses.insert n ld }
            | _, _ => throw s!"line {lineNo}: bad avail line"
          | ["initfail", c, g1, g2, g3] =>
            match c.toNat?, g1.toNat?, g2.toNat?, g3.toNat? with
            | some c, some g1, some g2, some g3 =>
              out := { out with initFail := some { cls := c, failed := g1, superFailed := g2, erroneous := g3 } }
            | _, _, _, _ => throw s!"line {lineNo}: bad initfail line"
          | ["boot", c, g] =>
            match c.toNat?, g.toNat? with
            | some c, some g => out := { out with boot := some (c, g) }
            | _, _ => throw s!"line {lineNo}: bad boot line"
          | ["sys", e, c, g0, g1] =>
            match parseSysExn e, c.toNat?, g0.toNat?, g1.toNat? with
            | some e, some c, some g0, some g1 =>
              let info : SysInfo := { cls := c, init0 := g0, init1 := g1 }
              out := { out with sys := (e, info) :: out.sys }
            | _, _, _, _ => throw s!"line {lineNo}: bad sys line"
          | _ => throw s!"line {lineNo}: unexpected line: {line}"
  if curM.isSome || curC.isSome then throw "unterminated method or class"
  return out

def parseSettings (text : String) : Except String Settings := do
  let mut out : Settings := {}
  for line in text.splitOn "\n" do
    match tokens line with
    | [] => pure ()
    | ["vmprop", v] =>
      match unhex v with
      | some s => out := { out with vmProps := out.vmProps.push s }
      | none => throw s!"bad line: {line}"
    | ["caller", c, m, f, ln, ld, md, v, fmt] =>
      -- an optional string: `-` (none) or `=<hex>`
      let opt := fun (x : String) => if x == "-" then some none else (unhex (String.ofList (x.toList.drop 1))).map some
      match unhex c, unhex m, opt f, ln.toInt?, opt ld, opt md, opt v, fmt.toNat? with
      | some c, some m, some f, some ln, some ld, some md, some v, some fmt =>
        let frame : CallerFrame :=
          { declaringClass := c, methodName := m, fileName := f, lineNumber := ln, classLoaderName := ld,
            moduleName := md, moduleVersion := v, format := fmt }
        out := { out with callers := out.callers.push frame }
      | _, _, _, _, _, _, _, _ => throw s!"bad line: {line}"
    | ["cwd", v] =>
      match unhex v with
      | some d => out := { out with cwd := d }
      | none => throw s!"bad line: {line}"
    | ["pagesize", v] => out := { out with pageSize := v.toNat? }
    | ["tz", v] => out := { out with timeZone := unhex v }
    | ["file", n, d] =>
      match unhex n, unhexBytes (if d == "-" then "" else d) with
      | some n, some bs => out := { out with files := out.files.insert n bs }
      | _, _ => throw s!"bad file line"
    | ["host", n, d] =>
      match unhex n, unhexBytes (if d == "-" then "" else d) with
      | some n, some bs => out := { out with hosts := out.hosts.insert n bs }
      | _, _ => throw s!"bad host line"
    | ["peer", k, d] =>
      match unhexBytes (if d == "-" then "" else d) with
      | some bs => out := { out with peers := out.peers.insert k bs }
      | none => throw s!"bad peer line"
    | ["sandbox", v] =>
      match unhex v with
      | some d => out := { out with sandbox := some d }
      | none => throw s!"bad line: {line}"
    | ["closed", v] =>
      match unhex v with
      | some d => out := { out with closed := out.closed.push d }
      | none => throw s!"bad line: {line}"
    | ["have", v] =>
      match unhex v with
      | some f => out := { out with have_ := out.have_.insert f }
      | none => throw s!"bad line: {line}"
    | ["stdin"] => out := { out with stdin := [] }
    | ["stdin", v] =>
      match unhex v with
      | some s => out := { out with stdin := s.toUTF8.toList.map (·.toNat) }
      | none => throw s!"bad line: {line}"
    | ["warm", v] =>
      match unhex v with
      | some s => out := { out with warm := out.warm.push s }
      | none => throw s!"bad line: {line}"
    | ["platprop", "null"] => out := { out with platformProps := out.platformProps.push none }
    | ["platprop", v] =>
      match unhex v with
      | some s => out := { out with platformProps := out.platformProps.push (some s) }
      | none => throw s!"bad line: {line}"
    | _ => throw s!"bad line: {line}"
  return out

/-! ### Test cases and outcomes -/

inductive Arg where
  | int (v : I32)
  | long (v : I64)
  | float (v : F32)
  | double (v : F64)
  | null
  | iarr (k : ElemKind) (data : Array I32)
  | larr (dbl : Bool) (data : Array I64)
  /-- A `String` (a fresh object, not interned). -/
  | str (s : String)
  /-- The interned `String` with these contents: what a string literal is (JVMS §5.1). -/
  | istr (s : String)
  /-- A new object of class `cls`, made by its constructor `ctor` on these arguments (the
      arguments are built first, then the class is initialised, as for `new` by reflection). -/
  | obj (cls ctor : Nat) (args : List Arg)
  /-- The value of the static field `name` of class `cls`, once the class is initialised (an
      enum constant). -/
  | static (cls : Nat) (name : String)
  /-- What the static method `method` of class `cls` returns on these arguments (a factory:
      `Integer.valueOf`). -/
  | call (cls method : Nat) (args : List Arg)
  /-- A new array of references with this element type. -/
  | rarr (elem : Ty) (elems : List Arg)
  /-- The value of the case's argument number `i` (counted over all its calls), already built:
      the same object twice, or an object reachable from another argument. -/
  | same (i : Nat)
deriving Inhabited

/-- A call after the first of a case, on the heap the one before it left. -/
structure Call where
  cls : Nat
  method : Nat
  kind : Nat := 0
  args : Array Arg
deriving Inhabited

structure Case where
  id : String
  cls : Nat
  method : Nat
  fuel : Nat
  /-- 0: a static method; 1: an instance method, the first argument is the receiver
      (`invokevirtual`); 2: likewise, `invokespecial` (a private method). -/
  kind : Nat := 0
  args : Array Arg
  /-- The calls that follow, each on what the one before it left (a sequence of calls). -/
  next : Array Call := #[]

/-- The arguments of all the calls of the case, numbered in order. -/
def Case.allArgs (c : Case) : Array Arg := c.next.foldl (fun acc k => acc ++ k.args) c.args

/-- What argument `i` is, through `same`. -/
def Case.argKind (c : Case) (i : Nat) : Option Arg :=
  go c.allArgs.size i
where
  go : Nat → Nat → Option Arg
    | 0, _ => none
    | n + 1, i => match c.allArgs[i]? with
      | some (.same j) => if j < i then go n j else none
      | a => a

def parseArg (toks : List String) : Option Arg :=
  match toks with
  | ["int", v] => (i32? v).map .int
  | ["long", v] => (i64? v).map .long
  | ["float", v] => (i32? v).map .float
  | ["double", v] => (i64? v).map .double
  | ["null"] => some .null
  | ["same", i] => i.toNat?.map .same
  | ["str", s] => (unhex s).map .str
  | ["istr", s] => (unhex s).map .istr
  | "iarr" :: k :: _n :: vs => do
    let k ← parseKind k
    let vs ← vs.mapM i32?
    pure (.iarr k vs.toArray)
  | "larr" :: _n :: vs => do
    let vs ← vs.mapM i64?
    pure (.larr false vs.toArray)
  | "darr" :: _n :: vs => do
    let vs ← vs.mapM i64?
    pure (.larr true vs.toArray)
  | _ => none

/-- The element type of an array of references in a case: `L<class id>`, or the descriptor of
    an array of primitives (`[I`). -/
partial def parseElemTy : List Char → Option Ty
  | ['Z'] => some (.prim .bool)
  | ['B'] => some (.prim .byte)
  | ['C'] => some (.prim .char)
  | ['S'] => some (.prim .short)
  | ['I'] => some (.prim .int)
  | ['F'] => some (.prim .float)
  | ['J'] => some .long
  | ['D'] => some .double
  | '[' :: rest => (parseElemTy rest).map .arr
  | 'L' :: rest => (String.ofList rest).toNat?.map .cls
  | _ => none

/-- The argument that starts at the first of these lines, and the lines after it: `new <class>
    <constructor> <n>` is followed by its `n` arguments. -/
partial def parseArgAt : List (List String) → Option (Arg × List (List String))
  | ["new", c, g, n] :: rest => do
    let c ← c.toNat?
    let g ← g.toNat?
    let n ← n.toNat?
    let mut args : Array Arg := #[]
    let mut rest := rest
    for _ in [0:n] do
      let (a, r) ← parseArgAt rest
      args := args.push a
      rest := r
    pure (.obj c g args.toList, rest)
  | ["static", c, nm] :: rest => do
    let c ← c.toNat?
    let nm ← unhex nm
    pure (.static c nm, rest)
  | ["scall", c, g, n] :: rest => do
    let c ← c.toNat?
    let g ← g.toNat?
    let n ← n.toNat?
    let mut args : Array Arg := #[]
    let mut rest := rest
    for _ in [0:n] do
      let (a, r) ← parseArgAt rest
      args := args.push a
      rest := r
    pure (.call c g args.toList, rest)
  | ["rarr", c, n] :: rest => do
    let c ← parseElemTy c.toList
    let n ← n.toNat?
    let mut elems : Array Arg := #[]
    let mut rest := rest
    for _ in [0:n] do
      let (a, r) ← parseArgAt rest
      elems := elems.push a
      rest := r
    pure (.rarr c elems.toList, rest)
  | toks :: rest => (parseArg toks).map fun a => (a, rest)
  | [] => none

/-- All the arguments these lines describe. -/
partial def parseArgLines (ls : List (List String)) (acc : Array Arg) : Option (Array Arg) :=
  match ls with
  | [] => some acc
  | _ => (parseArgAt ls).bind fun (a, rest) => parseArgLines rest (acc.push a)

def parseCasesFile (text : String) : Except String (Array Case) := do
  let mut out : Array Case := #[]
  let mut cur : Option Case := none
  let mut lines : Array (List String) := #[]
  let mut lineNo := 0
  let finish := fun (c : Case) (ls : Array (List String)) => do
    -- the argument lines of the first call, then for each `then <class> <method> [kind]` those
    -- of the next call
    let mut groups : Array (Option Call × Array (List String)) := #[(none, #[])]
    for toks in ls do
      match toks with
      | "then" :: cl :: m :: kind =>
        match cl.toNat?, m.toNat? with
        | some cl, some m =>
          groups := groups.push (some { cls := cl, method := m, args := #[],
                                        kind := if kind == ["virtual"] then 1 else if kind == ["special"] then 2 else 0 }, #[])
        | _, _ => throw s!"case {c.id}: bad `then` line"
      | _ => groups := groups.modify (groups.size - 1) fun (k, xs) => (k, xs.push toks)
    let mut c := c
    for (k, xs) in groups do
      match parseArgLines xs.toList #[], k with
      | some args, none => c := { c with args := args }
      | some args, some k => c := { c with next := c.next.push { k with args := args } }
      | none, _ => throw s!"case {c.id}: bad argument lines"
    pure c
  for line in text.splitOn "\n" do
    lineNo := lineNo + 1
    match tokens line with
    | [] => pure ()
    | "case" :: id :: c :: m :: fuel :: kind =>
      if let some c := cur then out := out.push (← finish c lines)
      lines := #[]
      match c.toNat?, m.toNat?, fuel.toNat? with
      | some c, some m, some fuel =>
        cur := some { id := id, cls := c, method := m, fuel := fuel, args := #[],
                      kind := if kind == ["virtual"] then 1 else if kind == ["special"] then 2 else 0 }
      | _, _, _ => throw s!"line {lineNo}: bad case header"
    | toks =>
      match cur with
      | some _ => lines := lines.push toks
      | none => throw s!"line {lineNo}: bad argument line: {line}"
  if let some c := cur then out := out.push (← finish c lines)
  return out

def showI32 (v : I32) : String := toString v.toInt
def showI64 (v : I64) : String := toString v.toInt

/-- The bits of a `float`, with one bit pattern for every NaN: which pattern a NaN has is not
    part of what a program computes (only `floatToRawIntBits` shows it, and that is the
    environment's).  The harness shows a `float` by `Float.floatToIntBits`, which does the same. -/
def showF32 (v : I32) : String :=
  if (v &&& 0x7FFFFFFF#32).toNat > 0x7F800000 then "2143289344" else showI32 v

def showF64 (v : I64) : String :=
  if (v &&& 0x7FFFFFFFFFFFFFFF#64).toNat > 0x7FF0000000000000 then "9221120237041090560" else showI64 v

/-- UTF-16 code units to a string; an unpaired surrogate becomes `?` (as Java's UTF-8 encoder does). -/
partial def ofUtf16 : List Nat → List Char → String
  | [], acc => String.ofList acc.reverse
  | u :: rest, acc =>
    if 55296 ≤ u ∧ u < 56320 then
      match rest with
      | v :: rest' =>
        if 56320 ≤ v ∧ v < 57344 then ofUtf16 rest' (Char.ofNat (65536 + (u - 55296) * 1024 + (v - 56320)) :: acc)
        else ofUtf16 rest ('?' :: acc)
      | [] => ofUtf16 [] ('?' :: acc)
    else if 56320 ≤ u ∧ u < 57344 then ofUtf16 rest ('?' :: acc)
    else ofUtf16 rest (Char.ofNat u :: acc)

/-- Contents of the `java.lang.String` object at `a`, if the heap has one there. -/
def stringAt (h : Heap) (a : Nat) : Option String :=
  (h.strUnits? a).map fun us => ofUtf16 us []

def className (P : Program) (c : Nat) : String :=
  match P.classes c with
  | some C => if C.hidden then "<hidden>" else C.name
  | none => s!"class#{c}"

/-- One-line rendering of the object at `a`; reference arrays are followed to depth `d`. -/
def showAt (P : Program) (h : Heap) : Nat → Nat → String
  | d, a =>
    match h.get? a with
    | some (.iarr k data) =>
      s!"iarr {kindName k} {data.size}" ++
        data.foldl (fun acc v => acc ++ " " ++ (if kindName k == "float" then showF32 v else showI32 v)) ""
    | some (.larr dbl data) =>
      (if dbl then "darr" else "larr") ++ s!" {data.size}" ++
        data.foldl (fun acc v => acc ++ " " ++ (if dbl then showF64 v else showI64 v)) ""
    | some (.rarr _ data) =>
      match d with
      | 0 => s!"rarr {data.size} ..."
      | d' + 1 =>
        s!"rarr {data.size}" ++ data.foldl (fun acc r =>
          acc ++ " [" ++ (match r with | .null => "null" | .addr b => showAt P h d' b) ++ "]") ""
    | some (.obj c _) =>
      if c == Cls.string then
        match stringAt h a with
        | some s => "str " ++ hex s
        | none => "str ?"
      else "obj " ++ className P c
    | some (.opaque _) => "opaque"
    | none => "missing"

/-- Detail message of the exception object at `a`: `null`, `msg:<hex>`, or `?` if the model does not know it. -/
def showMsg (P : Program) (h : Heap) (a : Nat) : String :=
  match h.get? a with
  | some (.obj c fs) =>
    match P.classes c with
    | some C =>
      match C.fieldNames.idxOf? "detailMessage" with
      | some i =>
        match fs[i]? with
        | some (.ref .null) => "null"
        | some (.ref (.addr m)) => (match stringAt h m with | some s => "msg:" ++ hex s | none => "?")
        | _ => "?"
      | none => "?"
    | none => "?"
  | _ => "?"

/-! ### A case as a script

A case builds its arguments and makes one call.  Arrays and strings are put into the heap;
an object is made by running its constructor.  The whole case is one step tree (`Next`), so
that it runs as one piece on either machine; an exception a constructor throws is the
outcome of the case. -/

instance : Inhabited Next := ⟨.done .stuck⟩

mutual
/-- Build argument `a` in `h`, then go on with the heap and the value. -/
partial def scriptArg (P : Program) (tops : Array Value) (a : Arg) (h : Heap) (k : Heap → Value → Next) : Next :=
  match a with
  | .same i => match tops[i]? with
    | some v => k h v
    | none => .done .stuck
  | .int v => k h (.int v)
  | .long v => k h (.long v)
  | .float v => k h (.float v)
  | .double v => k h (.double v)
  | .null => k h (.ref .null)
  | .iarr kind d => k (h.alloc (.iarr kind d)) (.ref (.addr h.size))
  | .larr dbl d => k (h.alloc (.larr dbl d)) (.ref (.addr h.size))
  | .str s => k (h.newString s).2 (.ref (.addr (h.newString s).1))
  | .istr s => k (h.intern s).2 (.ref (.addr (h.intern s).1))
  | .obj cls ctor args =>
    scriptArgs P tops args h fun h1 vs =>
      .ok (.init cls h1) fun h2 =>
        .ok (.invoke (.special ctor) (.ref (.addr h2.size) :: vs) (h2.alloc (.obj cls (P.fieldsOf cls)))) fun h3 =>
          k h3 (.ref (.addr h2.size))
  | .static cls name =>
    .ok (.init cls h) fun h1 =>
      match P.classes.staticIdx? cls name, h1.staticsOf? cls with
      | some i, some st => (match st[i]? with | some v => k h1 v | none => .done .stuck)
      | _, _ => .done .stuck
  | .call cls m args =>
    scriptArgs P tops args h fun h1 vs =>
      .sub (.invoke (.static cls m) vs h1) (fun o =>
        match o with
        | .returned (some v) h2 => k h2 v
        | .returned none _ => .done .stuck
        | o => .done o) vs
  | .rarr elem elems =>
    scriptArgs P tops elems h fun h1 vs =>
      k (h1.alloc (.rarr elem (vs.map fun v => match v with | .ref r => r | _ => .null).toArray)) (.ref (.addr h1.size))

partial def scriptArgs (P : Program) (tops : Array Value) (as : List Arg) (h : Heap) (k : Heap → List Value → Next) : Next :=
  match as with
  | [] => k h []
  | a :: rest => scriptArg P tops a h fun h1 v => scriptArgs P tops rest h1 fun h2 vs => k h2 (v :: vs)
end

/-- The arguments of a call, each of which may be one built before it (`same`): those of the
    calls before (`tops`), then those of this call before it. -/
partial def scriptTops (P : Program) (tops : Array Value) (as : List Arg) (h : Heap) (k : Heap → List Value → Next) : Next :=
  match as with
  | [] => k h []
  | a :: rest => scriptArg P tops a h fun h1 v => scriptTops P (tops.push v) rest h1 fun h2 vs => k h2 (v :: vs)

/-- The name under which the heap of a case records where its argument number `i` is. -/
def argName (i : Nat) : String := s!"case argument {i}"

/-- The case as a step tree in the heap `h0`.  The arguments that are arrays or objects are
    recorded by name in the heap the call starts in, to show them after the call.  The calls
    of a sequence run one after the other, each building its arguments on the heap the one
    before it left (an argument may be one of an earlier call: `same`); the outcome is the
    last call's, or that of the first that does not return. -/
partial def caseScript (P : Program) (c : Case) (h0 : Heap) : Next :=
  let calls : List (Nat × Nat × Nat × Array Arg) :=
    (c.cls, c.method, c.kind, c.args) :: c.next.toList.map fun k => (k.cls, k.method, k.kind, k.args)
  go calls #[] h0
where
  go : List (Nat × Nat × Nat × Array Arg) → Array Value → Heap → Next
  | [], _, _ => .done .stuck
  | (cls, method, kind, args) :: rest, tops, h0 =>
    scriptTops P tops args.toList h0 fun h vs =>
      let base := tops.size
      let named := (vs.zipIdx.filterMap fun (v, i) =>
        match v, c.argKind (base + i) with
        | .ref (.addr a), some (.iarr _ _) => some (argName (base + i), a)
        | .ref (.addr a), some (.larr _ _) => some (argName (base + i), a)
        | .ref (.addr a), some (.obj _ _ _) => some (argName (base + i), a)
        | .ref (.addr a), some (.static _ _) => some (argName (base + i), a)
        | .ref (.addr a), some (.call _ _ _) => some (argName (base + i), a)
        | .ref (.addr a), some (.rarr _ _) => some (argName (base + i), a)
        | _, _ => none)
      let h' := { h with named := named ++ h.named }
      let r : Req := match kind with
        | 0 => .invoke (.static cls method) vs h'
        | 1 => .invoke (.virtual method) vs h'
        | _ => .invoke (.special method) vs h'
      match rest with
      | [] => .tail r
      | _ => .sub r (fun o => match o with
          | .returned _ h2 => go rest (tops ++ vs.toArray) h2
          | o => .done o) (tops.toList ++ vs)

/-! ### What an object looks like

Objects are compared by their fields: those the classes of the application declare (the
fields of JDK classes hold caches and other things that need not be the same), with the
objects numbered in the order in which they are met.  Mirror of `Harness.dump`. -/

structure DumpSt where
  seen : List (Nat × Nat) := []
  out : String := ""

def boxClasses : List String :=
  ["java/lang/Integer", "java/lang/Long", "java/lang/Short", "java/lang/Byte", "java/lang/Character",
   "java/lang/Boolean", "java/lang/Float", "java/lang/Double"]

/-- Classes of the JDK that are shown by some of their fields: the ones that make up the
    structure of a collection (not caches and counters).  Mirror of `Harness.STRUCTURE`. -/
def structure_ : List (String × List String) :=
  [("java/util/ArrayList", ["elementData", "size"]),
   ("java/util/LinkedList", ["size", "first"]),
   ("java/util/LinkedList$Node", ["item", "next"]),
   ("java/util/ArrayDeque", ["elements", "head", "tail"]),
   ("java/util/Vector", ["elementData", "elementCount"]),
   ("java/util/PriorityQueue", ["queue", "size"]),
   ("java/util/HashMap", ["table", "size"]),
   ("java/util/HashMap$Node", ["hash", "key", "value", "next"]),
   ("java/util/HashSet", ["map"]),
   ("java/util/TreeMap", ["root", "size"]),
   ("java/util/TreeMap$Entry", ["key", "value", "left", "right"]),
   ("java/util/TreeSet", ["m"]),
   ("java/util/Optional", ["value"]),
   ("java/math/BigInteger", ["signum", "mag"]),
   ("java/util/concurrent/atomic/AtomicInteger", ["value"]),
   ("java/util/concurrent/atomic/AtomicLong", ["value"])]

/-- The instance fields an object of class `c` is shown by: those that classes of the
    application declare, and the listed ones of the classes of `structure_`; position and
    name, superclasses first, in the order of the class file. -/
partial def appFields (P : Program) (c : Nat) : List (Nat × String) :=
  match P.classes c with
  | none => []
  | some C =>
    let inherited := match C.super.bind P.classes with | some S => S.fieldNames.length | none => 0
    let above := match C.super with | some s => appFields P s | none => []
    let own := (List.range (C.fieldNames.length - inherited)).map fun i => (inherited + i, C.fieldNames.getD (inherited + i) "?")
    if C.loader == 2 then above ++ own
    else
      match structure_.lookup C.name with
      | some names => above ++ own.filter fun f => names.contains f.2
      | none => above

def joinWith (sep : String) (xs : List String) : String :=
  match xs with
  | [] => ""
  | x :: rest => rest.foldl (fun acc y => acc ++ sep ++ y) x

partial def dumpVal (P : Program) (refl : Meta) (h : Heap) (depth : Nat) (st : DumpSt) (v : Value) : DumpSt :=
  let emit := fun (s : String) => { st with out := st.out ++ s }
  match v with
  | .int x => emit (showI32 x)
  | .long x => emit (showI64 x ++ "L")
  | .float x => emit ("f" ++ showF32 x)
  | .double x => emit ("d" ++ showF64 x)
  | .top => emit "top"
  | .ref .null => emit "null"
  | .ref (.addr a) =>
    match stringAt h a with
    | some s => emit ("s" ++ hex s)
    | none =>
      match st.seen.lookup a with
      | some k => emit s!"^{k}"
      | none =>
        if depth == 0 || st.seen.length ≥ 64 then emit "..."
        else
          let k := st.seen.length
          let st1 : DumpSt := { seen := (a, k) :: st.seen, out := st.out ++ s!"#{k}" }
          let add := fun (s : String) => { st1 with out := st1.out ++ s }
          let more := fun (n : Nat) => if n > 32 then ",..." else ""
          match h.get? a with
          | some (.iarr kind data) =>
            add ("[" ++ kindName kind ++ s!":{data.size}:" ++
              joinWith "," ((data.toList.take 32).map (if kindName kind == "float" then showF32 else showI32)) ++ more data.size ++ "]")
          | some (.larr dbl data) =>
            add ("[" ++ (if dbl then "double" else "long") ++ s!":{data.size}:" ++
              joinWith "," ((data.toList.take 32).map (if dbl then showF64 else showI64)) ++ more data.size ++ "]")
          | some (.rarr _ data) =>
            let st2 := (data.toList.take 32).foldl (fun (acc : DumpSt × Bool) r =>
              let s0 := if acc.2 then { acc.1 with out := acc.1.out ++ "," } else acc.1
              (dumpVal P refl h (depth - 1) s0 (.ref r), true)) (add s!"[ref:{data.size}:", false)
            { st2.1 with out := st2.1.out ++ more data.size ++ "]" }
          | some (.obj c fs) =>
            (match P.classes c with
             | none => add "?"
             | some C =>
               if C.hidden then add "<lambda>"
               else if (match refl.classNamed "java/lang/Enum" with | some e => P.isSub c e | none => false) then
                 add ("E:" ++ C.name ++ "." ++
                   (match h.field? P.classes a "name" with
                    | some (.ref (.addr n)) => (stringAt h n).getD "?"
                    | _ => "?"))
               else if boxClasses.contains C.name then
                 dumpVal P refl h (depth - 1) (add "B:") ((h.field? P.classes a "value").getD .top)
               else
                 match appFields P c with
                 | [] => add C.name
                 | fields =>
                   let st2 := fields.foldl (fun (acc : DumpSt × Bool) (i, name) =>
                     let s0 := { acc.1 with out := acc.1.out ++ (if acc.2 then "," else "") ++ name ++ "=" }
                     (dumpVal P refl h (depth - 1) s0 (fs.getD i .top), true)) (add (C.name ++ "{"), false)
                   { st2.1 with out := st2.1.out ++ "}" })
          | some (.opaque _) => add "?"
          | none => add "!"

/-- The arguments of the case that are arrays or objects, as the heap `h` has them: ` | a<i>
    <array>` (as before the dump existed), ` | o<i> <dump>`. -/
def showArgs (P : Program) (refl : Meta) (c : Case) (h : Heap) (st : DumpSt) : String :=
  ((List.range c.allArgs.size).foldl (fun (acc : String × DumpSt) i =>
    match h.named.lookup (argName i), c.argKind i with
    | some a, some (.iarr _ _) => (acc.1 ++ s!" | a{i} " ++ showAt P h 0 a, acc.2)
    | some a, some (.larr _ _) => (acc.1 ++ s!" | a{i} " ++ showAt P h 0 a, acc.2)
    | some a, some _ =>
      let st' := dumpVal P refl h 8 { acc.2 with out := "" } (.ref (.addr a))
      (acc.1 ++ s!" | o{i} " ++ st'.out, st')
    | _, _ => acc) ("", st)).1

def hexBytes (bs : List Nat) : String :=
  bs.foldl (fun acc b => (acc.push (hexDigit (b / 16))).push (hexDigit (b % 16))) ""

/-- What the run wrote to standard output and standard error, after the first `skip` writes
    (those of the start-up): ` | out1 <hex>`, ` | out2 <hex>`. -/
def showOut (h : Heap) (skip : Nat) : String :=
  let ws := (h.out.reverse.drop skip)
  let of (fd : Nat) : String :=
    let bs := (ws.filter fun p => p.1 == fd).flatMap (·.2)
    if bs.isEmpty then "" else s!" | out{fd} " ++ hexBytes bs
  of 1 ++ of 2

/-- What the run left in the directory the harness keeps empty: ` | fs` and, by path, `F<path>=<bytes>`
    for a regular file, `D<path>` for a directory, `L<path>=<bytes>` for a symbolic link (what it
    points to) and `O<path>` for anything else (paths relative to the directory, in
    hexadecimal).  Mirror of `Harness.fsSnapshot`. -/
def showFs (sandbox : Option String) (h : Heap) : String :=
  match sandbox with
  | none => ""
  | some d =>
    let pre := d ++ "/"
    let entries := h.named.filterMap fun (key, a) =>
      if key.startsWith ("file " ++ pre) then
        let rel := (key.drop ("file " ++ pre).length).toString
        match h.get? a with
        | some (.iarr _ data) => some (rel, "F" ++ hex rel ++ "=" ++ hexBytes (data.toList.map fun b => b.toNat % 256))
        | _ => none
      else if key.startsWith ("dir " ++ pre) then
        let rel := (key.drop ("dir " ++ pre).length).toString
        some (rel, "D" ++ hex rel)
      else if key.startsWith ("link " ++ pre) then
        let rel := (key.drop ("link " ++ pre).length).toString
        match h.get? a with
        | some (.iarr _ data) => some (rel, "L" ++ hex rel ++ "=" ++ hexBytes (data.toList.map fun b => b.toNat % 256))
        | _ => none
      else if key.startsWith ("socket " ++ pre) then
        let rel := (key.drop ("socket " ++ pre).length).toString
        some (rel, "O" ++ hex rel)
      else none
    match (entries.toArray.qsort fun x y => x.1 < y.1).toList with
    | [] => ""
    | es => " | fs" ++ es.foldl (fun acc e => acc ++ " " ++ e.2) ""

/-- Canonical one-line rendering of an outcome; the Java harness prints the same format. -/
def showOutcome (P : Program) (refl : Meta) (c : Case) (skip : Nat) (sandbox : Option String) :
    Option Outcome → String
  | none => "outoffuel"
  | some .stuck => "stuck"
  | some (.unsupported w) => "unsupported " ++ hex w
  -- the JVM ended: the exit status, and what the run wrote and left behind
  | some (.exited st h) => "exit " ++ toString st.toInt ++ showOut h skip ++ showFs sandbox h
  | some (.threw a h) =>
    (match h.get? a with
     | some (.obj c _) => s!"threw {className P c} {showMsg P h a}"
     | _ => "threw ?") ++ showArgs P refl c h {} ++ showOut h skip ++ showFs sandbox h
  | some (.returned rv h) =>
    let shown : String × DumpSt := match rv with
      | none => ("ret void", {})
      | some (.int v) => ("ret int " ++ showI32 v, {})
      | some (.long v) => ("ret long " ++ showI64 v, {})
      | some (.float v) => ("ret float " ++ showF32 v, {})
      | some (.double v) => ("ret double " ++ showF64 v, {})
      | some (.ref .null) => ("ret null", {})
      | some (.ref (.addr a)) =>
        (match h.get? a with
         | some (.obj cl _) =>
           -- a string as before; another object by its fields
           if cl == Cls.string then ("ret " ++ showAt P h 2 a, {})
           else
             let st := dumpVal P refl h 8 {} (.ref (.addr a))
             ("ret obj " ++ st.out, st)
         | _ => ("ret " ++ showAt P h 2 a, {}))
      | some .top => ("ret top", {})
    shown.1 ++ showArgs P refl c h shown.2 ++ showOut h skip ++ showFs sandbox h

/-- `JVM.run` with a bound on the number of objects: the differential tester only compares
    runs in which the real JVM allocated little (`Harness.MAX_ALLOCATION`), so a model run that
    allocates far more has left the JVM's path (its environment answered differently) and
    need not be followed until the fuel runs out.  Built from the same steps as `JVM.run`
    (`execFast` is `execStep`: `JVM.execFast_eq`). -/
def runBounded (P : Program) (maxObjs : Nat) : Nat → Req → Option Outcome
  | 0, _ => none
  | n+1, .exec m fr h =>
    if h.objs.size > maxObjs then some (.unsupported "resource limit of the test interpreter")
    else execFast P (runBounded P maxObjs n) m fr h
  | n+1, .invoke t args h => invokeStep P (runBounded P maxObjs n) t args h
  | n+1, .init c h => initStep P (runBounded P maxObjs n) c h
  | n+1, .sys e msg h => sysStep P (runBounded P maxObjs n) e msg h

/-- `Next.interp` with a count of the instructions executed. -/
def interpCount (k : Req → Option Outcome × Nat) : Next → Option Outcome × Nat
  | .done o => (some o, 0)
  | .sub r f _ =>
    match k r with
    | (none, c) => (none, c)
    | (some o, c) =>
      match interpCount k (f o) with
      | (o', c') => (o', c + c')
  | .tail r => k r

/-- `runBounded` with a count of the instructions executed, for `JVMRUN_SHOWSTEPS` (how long a
    run is decides whether the Lean kernel can replay it: `scripts/tests2lean.py`).  The same
    run, one step at a time (`JVM.run_succ`, `JVM.stepNextFast_eq`). -/
def runCounted (P : Program) (maxObjs : Nat) : Nat → Req → Option Outcome × Nat
  | 0, _ => (none, 0)
  | n+1, .exec m fr h =>
    if h.objs.size > maxObjs then (some (.unsupported "resource limit of the test interpreter"), 0)
    else
      match interpCount (runCounted P maxObjs n) (stepNextFast P (.exec m fr h)) with
      | (o, c) => (o, c + 1)
  | n+1, r => interpCount (runCounted P maxObjs n) (stepNextFast P r)

/-- `JVM.run`, printing each method entry and each exception the JVM raises on standard error
    (a debugging aid: it is the same function, built from the same steps). -/
def runTraced (P : Program) : Nat → Req → Option Outcome
  | 0, _ => none
  | n+1, .exec m fr h =>
    if fr.pc == 0 then dbgTrace ("  " ++ m.name) fun _ => execFast P (runTraced P n) m fr h
    else execFast P (runTraced P n) m fr h
  | n+1, .invoke t args h => invokeStep P (runTraced P n) t args h
  | n+1, .init c h => dbgTrace s!"init {className P c}" fun _ => initStep P (runTraced P n) c h
  | n+1, .sys e msg h => dbgTrace s!"JVM raises {repr e}" fun _ => sysStep P (runTraced P n) e msg h

/-- The heap after the JVM's start-up: the outcome of the program's boot method on the empty
    heap (the empty heap itself if the program has none). -/
def bootHeap (l : Loaded) (P : Program) (trace : Bool := false) : Except String Heap :=
  match l.boot with
  | none => .ok {}
  | some (c, g) =>
    -- `runFast` is `run` (`JVM.runFast_eq`)
    match (if trace then runTraced P else runFast P) 100000000 (.invoke (.static c g) [] {}) with
    | some (.returned _ h) => .ok h
    | o => .error ("the start-up did not complete: " ++ showOutcome P l.refl { id := "", cls := 0, method := 0, fuel := 0, args := #[] } 0 none o ++
        (match o with | some (.unsupported w) => " (" ++ w ++ ")" | _ => ""))

/-- The machine with threads (`JVM.runThreadsWith` with the fast steps, which are the model's:
    `JVM.run1Fast_eq`), with the same bound on the number of objects as `runBounded`. -/
def runThreadsBounded (env : Env) (refl : Meta) (P : Program) (maxObjs : Nat) (trace : Bool) (steps : Nat) :
    Nat → Config → Option Outcome × Nat
  | 0, _ => (none, steps)
  | n+1, cfg =>
    if cfg.heap.objs.size > maxObjs then (some (.unsupported "resource limit of the test interpreter"), steps)
    else
      match cfg.pick env P with
      | none => if trace then dbgTrace "no thread can run" fun _ => (none, steps) else (none, steps)
      | some cfg1 =>
        -- (the count is of the instructions executed)
        let isExec := match cfg1.threads[cfg1.cur]? with
          | some t => (match t.pending with | Pending.req (Req.exec _ _ _) => true | _ => false)
          | none => false
        -- (with `trace`: each method entry and class initialisation on standard error)
        let cfg1 := if trace then
            (match cfg1.threads[cfg1.cur]? with
             | some t =>
               (match t.pending with
                | Pending.req (Req.exec m fr _) =>
                  if fr.pc == 0 then dbgTrace s!"T{cfg1.cur}   {m.name}" fun _ => cfg1 else cfg1
                | Pending.req (Req.init c _) => dbgTrace s!"T{cfg1.cur} init {className P c}" fun _ => cfg1
                | _ => cfg1)
             | none => cfg1)
          else cfg1
        -- (the recursive call is the last thing done: a long run is a loop, not a deep stack)
        -- (with `trace`: where the run is, should it end stuck or unsupported at this step.
        -- Said before the step is taken, and only then: the configuration must not be kept
        -- alive across the step — the step updates the heap in place only if nothing else
        -- refers to it)
        let at_ : String := if trace then
            (match cfg1.threads[cfg1.cur]? with
             | some t =>
               s!"T{cfg1.cur} ends the run in " ++
               (match t.pending with
                | Pending.req (Req.exec m fr _) => s!"{m.name} at {fr.pc}"
                | Pending.req (Req.invoke tg args _) =>
                  (match resolve P tg args cfg1.heap with
                   | .ok _ g => (match P.methods g with | some gm => s!"call of {gm.name} with {args.length} arguments" | none => "a call")
                   | _ => "a call that does not resolve")
                | Pending.req (Req.init c _) => s!"initialisation of {className P c}"
                | Pending.out o' =>
                  let what := match o' with
                    | .returned none _ => "a return without a value"
                    | .returned (some (.int _)) _ => "the return of an int"
                    | .returned (some (.long _)) _ => "the return of a long"
                    | .returned (some (.ref _)) _ => "the return of a reference"
                    | .returned (some _) _ => "the return of a value"
                    | .threw _ _ => "an exception"
                    | _ => "an outcome"
                  let to := match t.stack with
                    | Kont.fn _ (some site) _ :: _ => s!"to {site.1} at {site.2}"
                    | Kont.fn _ none _ :: _ => "to a frame without a site"
                    | [] => "to nothing"
                    | _ => "to the machine"
                  what ++ " " ++ to
                | _ => "a request of the machine")
             | none => "no thread ends the run")
          else ""
        match cfg1.step env refl P (run1Fast P) with
        | .error o =>
          let ended := match o with | .stuck => true | .unsupported _ => true | _ => false
          if trace && ended then dbgTrace at_ fun _ => (some o, steps + (bif isExec then 1 else 0))
          else (some o, steps + (bif isExec then 1 else 0))
        | .ok cfg2 => runThreadsBounded env refl P maxObjs trace (steps + (bif isExec then 1 else 0)) n cfg2

/-- A test environment: the environment, the program in it, and the heap its cases start in. -/
structure TestEnv where
  env : Env
  refl : Meta
  P : Program
  heap : Heap
  /-- The directory the harness keeps empty (what a run leaves in it is part of its outcome). -/
  sandbox : Option String := none

/-- Initialise the classes named in `names` that are part of the program, in order: classes
    that are initialised in the harness's JVM whatever method it runs.  An initialiser that
    starts a thread (the JDK's common cleaner) runs on the machine with threads; when it has
    returned, the thread it started is left where it is (for the JDK's daemon threads, which
    wait for something to do, that is one of the schedules: they are not scheduled again). -/
def warmUp (l : Loaded) (env : Env) (P : Program) (names : Array String) (h : Heap) : Except String Heap :=
  names.foldl (fun acc name =>
    match acc with
    | .error e => .error e
    | .ok h =>
      match l.byName.get? name with
      | none => .ok h
      | some c =>
        let o1 := runFast P 100000000 (.init c h)
        let o := match o1 with
          | some (.unsupported w) =>
            if w.endsWith "(needs the machine with threads)" then
              (match Config.start (.init c h) with
               | some cfg => (runThreadsBounded env l.refl P (h.objs.size + 3000000) false 0 100000000 cfg).1
               | none => o1)
            else o1
          | _ => o1
        match o with
        | some (.returned _ h') => .ok h'
        | o => .error ("initialising " ++ name ++ " before the cases did not complete: " ++ showOutcome P l.refl { id := "", cls := 0, method := 0, fuel := 0, args := #[] } 0 none o)) (.ok h)

/-- Do the environments `es` give the outcome `s` too?  With the instructions they executed
    until the answer was known. -/
def agreeAll (one : TestEnv → String × Bool × Nat) (s : String) : List TestEnv → Bool × Nat
  | [] => (true, 0)
  | e :: es =>
    match one e with
    | (s', _, n) =>
      if s' == s then (match agreeAll one s es with | (b, m) => (b, n + m)) else (false, n)

/-- Run a case in every test environment (each with its own start-up, which already asks
    the environment for a few things).  Different outcomes mean the result depends on
    something the JVM specification leaves open: `envdep`, with the first outcome for
    information.  With `count`, the second component is the number of instructions executed,
    in all the environments together. -/
def runCase (envs : List TestEnv) (c : Case) (trace : Bool := false) (showAsked : Bool := false)
    (threads : Bool := false) (count : Bool := false) : String × Nat :=
  match envs with
  | [] => (c.id ++ " stuck", 0)
  | e₁ :: rest =>
    let one := fun (e : TestEnv) =>
      let P := e.P
      let h0 := e.heap
      let nx := caseScript P c h0
      -- `threads` (JVMRUN_MACHINE=threads): everything on the machine with threads, to compare it
      -- with `JVM.run` on programs with one thread
      let o1 : Option Outcome × Nat :=
        if threads then (some (Outcome.unsupported "asked for (needs the machine with threads)"), 0)
        else if trace then (nx.interp (runTraced P c.fuel), 0)
        else if count then interpCount (runCounted P (h0.objs.size + 3000000) c.fuel) nx
        else (nx.interp (runBounded P (h0.objs.size + 3000000) c.fuel), 0)
      -- a run that needs another thread or the stack: the machine with threads takes over from
      -- the start
      let o2 : Option Outcome × Nat := match o1.1 with
        | some (.unsupported w) =>
          if w.endsWith "(needs the machine with threads)" then
            (match h0.thread with
             | some t =>
               let base : Config :=
                 { threads := #[{ obj := t, pending := .out (.returned none h0), stack := [] }], heap := h0 }
               (match base.after nx none with
                | .ok cfg => runThreadsBounded e.env e.refl P (h0.objs.size + 3000000) trace 0 c.fuel cfg
                | .error o => (some o, 0))
             | none => o1)
          else o1
        | _ => o1
      let o := o2.1
      -- with `showAsked`: how many questions the run put to its environment (none: its outcome
      -- is the same in every environment)
      let asked : Nat := match o with
        | some (.returned _ h') => h'.asked - h0.asked
        | some (.threw _ h') => h'.asked - h0.asked
        | _ => 0
      (showOutcome P e.refl c h0.out.length e.sandbox o ++ (if showAsked && asked > 0 then s!" | asked {asked}" else ""),
       (match o with | some (.unsupported _) => true | none => true | _ => false), o2.2)
    match one e₁ with
    | (s₁, final, n₁) =>
      if final then (c.id ++ " " ++ s₁, n₁)
      else
        match agreeAll one s₁ rest with
        | (true, n) => (c.id ++ " " ++ s₁, n₁ + n)
        | (false, n) => (c.id ++ " envdep " ++ s₁, n₁ + n)

end JVM.Text
