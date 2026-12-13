/-
  Specs/JDKProg.lean — what a program must have of the JDK for the JDK specifications to hold
  in it.

  NOT trusted.  The lemmas of Specs/JDKString.lean, Specs/JDKStringBuilder.lean and
  Specs/JDKInteger.lean are about runs of the JDK's own methods (`String.charAt`,
  `StringBuilder.append`, `Integer.parseInt`, ...).  Their proofs use of the program only that
  it has, at the ids the lemmas name, the bytecode the JDK has there (the lifted methods of Gen,
  `Gen/Lift/*.lean`, whose `correct` holds in any program), the classes those methods enter,
  which method a class selects for a virtual call, and — for the builder — the model's native
  methods.  So the lemmas are stated for any program `Q` with these facts, bundled here:
  `StrProg Q` (the strings), `SBProg Q` (and the builder), `IntProg Q` (and `parseInt`), and
  `StrEntries R Q` (the names `length()` and `charAt(int)` by which a specification calls).
  Each holds of Gen's program by evaluation (`strProg_gen` and so on); a program generated
  with the same ids for the JDK's classes and methods (GenLang3, GenHttp: their ids.tsv were
  seeded from Gen/ids.tsv) has them the same way, and then the lemmas apply to it as they are.
-/
import Specs.Lib
import Gen.Entries
import Gen.Facts.java_lang_String
import Gen.Facts.java_lang_StringLatin1
import Gen.Facts.java_lang_StringUTF16
import Gen.Facts.jdk_internal_util_Preconditions
import Gen.Facts.java_lang_StringBuilder
import Gen.Facts.java_lang_AbstractStringBuilder
import Gen.Facts.java_util_Arrays
import Gen.Facts.java_lang_Math
import Gen.Facts.java_lang_Integer
import Gen.Facts.java_lang_Character
import Gen.Facts.java_lang_CharacterData
import Gen.Facts.java_lang_CharacterDataLatin1

open JVM Gen

set_option maxRecDepth 100000

namespace Specs.JDKString

/-- Entering a class that has started does nothing, in any program that has the class. -/
theorem init_of {Q : Program} {c : Nat} (hc : ∃ C, Q.classes c = some C) {h : Heap} (hs : h.started c = true) :
    Runs Q (.init c h) (.returned none h) :=
  let ⟨_, e⟩ := hc
  JVM.init_started e hs

/-- The glue of a lifted static method (`JVM.HasGlue`): the method is where its id says, and
    its class has started. -/
theorem glue {Q : Program} {c g : Nat} {m : Method} {h : Heap} (hm : Q.methods g = some m)
    (hc : ∃ C, Q.classes c = some C) (hs : h.started c = true) : HasGlue Q c g m h :=
  ⟨hm, init_of hc hs⟩

/-- **The strings of the JDK** in a program `Q`: `Q` has the bytecode of the pinned JDK for the
    methods `length()`, `charAt(int)`, `indexOf(int)` of a string use (`String`,
    `StringLatin1`, `StringUTF16`, `Preconditions`), at the ids of Gen; the classes they enter;
    and class `String` selects its own methods for the virtual calls. -/
structure StrProg (Q : Program) : Prop where
  string : ∃ C, Q.classes 1 = some C
  stringLatin1 : ∃ C, Q.classes 2318 = some C
  stringUTF16 : ∃ C, Q.classes 2320 = some C
  preconditions : ∃ C, Q.classes 5466 = some C
  coder : Q.methods java_lang_String.«coder».id = some java_lang_String.«coder».method
  coderSel : Q.select 1 java_lang_String.«coder».id = some java_lang_String.«coder».id
  length : Q.methods java_lang_String.«length».id = some java_lang_String.«length».method
  lengthSel : Q.select 1 java_lang_String.«length».id = some java_lang_String.«length».id
  isLatin1 : Q.methods java_lang_String.«isLatin1».id = some java_lang_String.«isLatin1».method
  isLatin1Sel : Q.select 1 java_lang_String.«isLatin1».id = some java_lang_String.«isLatin1».id
  charAt : Q.methods java_lang_String.«charAt».id = some java_lang_String.«charAt».method
  charAtSel : Q.select 1 java_lang_String.«charAt».id = some java_lang_String.«charAt».id
  indexOf : Q.methods java_lang_String.«indexOf_I_I».id = some java_lang_String.«indexOf_I_I».method
  indexOfSel : Q.select 1 java_lang_String.«indexOf_I_I».id = some java_lang_String.«indexOf_I_I».id
  checkIndex : Q.methods java_lang_String.«checkIndex».id = some java_lang_String.«checkIndex».method
  preCheckIndex : Q.methods jdk_internal_util_Preconditions.«checkIndex_IILjava_util_function_BiFunction_I».id =
    some jdk_internal_util_Preconditions.«checkIndex_IILjava_util_function_BiFunction_I».method
  latin1CharAt : Q.methods java_lang_StringLatin1.«charAt».id = some java_lang_StringLatin1.«charAt».method
  latin1IndexOfChar : Q.methods java_lang_StringLatin1.«indexOfChar».id = some java_lang_StringLatin1.«indexOfChar».method
  latin1CanEncode : Q.methods java_lang_StringLatin1.«canEncode_I_Z».id = some java_lang_StringLatin1.«canEncode_I_Z».method
  latin1IndexOf : Q.methods java_lang_StringLatin1.«indexOf_ABIII_I».id = some java_lang_StringLatin1.«indexOf_ABIII_I».method
  utf16Length : Q.methods java_lang_StringUTF16.«length».id = some java_lang_StringUTF16.«length».method
  utf16CheckIndex : Q.methods java_lang_StringUTF16.«checkIndex».id = some java_lang_StringUTF16.«checkIndex».method
  utf16GetChar : Q.methods java_lang_StringUTF16.«getChar».id = some java_lang_StringUTF16.«getChar».method
  utf16CharAt : Q.methods java_lang_StringUTF16.«charAt».id = some java_lang_StringUTF16.«charAt».method
  utf16IndexOf : Q.methods java_lang_StringUTF16.«indexOf_ABIII_I».id = some java_lang_StringUTF16.«indexOf_ABIII_I».method
  utf16IndexOfChar : Q.methods java_lang_StringUTF16.«indexOfChar».id = some java_lang_StringUTF16.«indexOfChar».method

/-- Gen's program has the strings of the JDK. -/
theorem strProg_gen (env : Env) : StrProg (Prog env) := by
  constructor <;> first | rfl | exact ⟨_, rfl⟩

/-- **The names** by which a specification calls `length()` and `charAt(int)`: in program `Q`
    with reflective data `R`, they are the methods of `StrProg`, entered virtually. -/
structure StrEntries (R : Meta) (Q : Program) : Prop where
  length : Resolves R Q "java/lang/String.length:()I" 1 java_lang_String.«length».id .virtual
  charAt : Resolves R Q "java/lang/String.charAt:(I)C" 1 java_lang_String.«charAt».id .virtual

/-- The names in Gen's program (`Gen/Entries.lean`). -/
theorem strEntries_gen (env : Env) : StrEntries refl (Prog env) :=
  ⟨Gen.Entries.«java/lang/String.length:()I» env, Gen.Entries.«java/lang/String.charAt:(I)C» env⟩

/-- **The builder of the JDK** in a program `Q`, besides its strings: the bytecode of
    `StringBuilder()`, `append(char)`, `length()`, `toString()` and of what they call
    (`AbstractStringBuilder`, `StringLatin1.coderFromChar`, `Arrays.copyOfRange`, `Math.min`,
    `String(AbstractStringBuilder, Void)`), at the ids of Gen; the classes they enter; what class
    `StringBuilder` selects for the virtual calls; the fields of a new builder and of a new
    string; the model's native `System.arraycopy`; and `Object.<init>` on a string or a builder
    returning at once, changing nothing (`objInit`: the model's native in a program with
    finalizers, for classes without one — Gen —, the bytecode `return` otherwise). -/
structure SBProg (Q : Program) : Prop extends StrProg Q where
  stringBuilder : ∃ C, Q.classes 2314 = some C
  abstractStringBuilder : ∃ C, Q.classes 2169 = some C
  arrays : ∃ C, Q.classes 3424 = some C
  system : ∃ C, Q.classes 2322 = some C
  math : ∃ C, Q.classes 2251 = some C
  native : ∃ (env : Env) (R : Meta), Q.native = nativeCall env R
  objInit : ∀ (h : Heap) (b c : Nat) (fs : Array Value), h.get? b = some (.obj c fs) → (c = 1 ∨ c = 2314) →
    Runs Q (.invoke (.special 9330) [.ref (.addr b)] h) (.returned none h)
  arraycopy : Q.methods java_lang_System.«arraycopy».id = some java_lang_System.«arraycopy».method
  sbFields : Q.fieldsOf 2314 = #[.ref .null, .int 0#32, .int 0#32, .int 0#32]
  strFields : Q.fieldsOf 1 = #[.ref .null, .int 0#32, .int 0#32, .int 0#32]
  sbNew : Q.methods java_lang_StringBuilder.«new__V».id = some java_lang_StringBuilder.«new__V».method
  asbNew : Q.methods java_lang_AbstractStringBuilder.«new_I_V».id = some java_lang_AbstractStringBuilder.«new_I_V».method
  coderFromChar : Q.methods java_lang_StringLatin1.«coderFromChar».id = some java_lang_StringLatin1.«coderFromChar».method
  needsNewBuffer : Q.methods java_lang_AbstractStringBuilder.«needsNewBuffer».id =
    some java_lang_AbstractStringBuilder.«needsNewBuffer».method
  asbIsLatin1B : Q.methods java_lang_AbstractStringBuilder.«isLatin1_B_Z».id =
    some java_lang_AbstractStringBuilder.«isLatin1_B_Z».method
  sbAppend : Q.methods java_lang_StringBuilder.«append_C_Ljava_lang_StringBuilder».id =
    some java_lang_StringBuilder.«append_C_Ljava_lang_StringBuilder».method
  sbAppendSel : Q.select 2314 9730 = some java_lang_StringBuilder.«append_C_Ljava_lang_StringBuilder».id
  asbAppend : Q.methods java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».id =
    some java_lang_AbstractStringBuilder.«append_C_Ljava_lang_AbstractStringBuilder».method
  sbLength : Q.methods java_lang_StringBuilder.«length».id = some java_lang_StringBuilder.«length».method
  sbLengthSel : Q.select 2314 9767 = some 9767
  asbLengthSel : Q.select 2314 8287 = some 9767
  asbLength : Q.methods java_lang_AbstractStringBuilder.«length».id = some java_lang_AbstractStringBuilder.«length».method
  getValue : Q.methods java_lang_AbstractStringBuilder.«getValue».id = some java_lang_AbstractStringBuilder.«getValue».method
  getValueSel : Q.select 2314 8276 = some java_lang_AbstractStringBuilder.«getValue».id
  asbIsLatin1 : Q.methods java_lang_AbstractStringBuilder.«isLatin1__Z».id =
    some java_lang_AbstractStringBuilder.«isLatin1__Z».method
  asbIsLatin1Sel : Q.select 2314 8285 = some java_lang_AbstractStringBuilder.«isLatin1__Z».id
  copyOfRange : Q.methods java_util_Arrays.«copyOfRange_ABII_AB».id = some java_util_Arrays.«copyOfRange_ABII_AB».method
  min : Q.methods java_lang_Math.«min_II_I».id = some java_lang_Math.«min_II_I».method
  sbToString : Q.methods java_lang_StringBuilder.«toString».id = some java_lang_StringBuilder.«toString».method
  sbToStringSel : Q.select 2314 9779 = some java_lang_StringBuilder.«toString».id
  strNew : Q.methods java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».id =
    some java_lang_String.«new_Ljava_lang_AbstractStringBuilderLjava_lang_Void_V».method

/-- `Object`'s constructor as the model's native (a program with finalizers, Gen), for an object
    of a class without a finalizer: nothing. -/
theorem object_init_native {Q : Program} {env : Env} {R : Meta} (hnat : Q.native = nativeCall env R)
    (hm : Q.methods java_lang_Object.«new».id = some java_lang_Object.«new».method)
    (h : Heap) (b c : Nat) (fs : Array Value) (hb : h.get? b = some (.obj c fs)) (hf : R.finalizes c = false) :
    Runs Q (.invoke (.special 9330) [.ref (.addr b)] h) (.returned none h) := by
  refine ⟨1, ?_⟩
  have hn : Q.native Q.classes "java/lang/Object.<init>:()V" [.ref (.addr b)] h = .ret none h := by
    rw [hnat]
    unfold nativeCall nativeBody
    have : ("java/lang/Object.<init>:()V" == objectInit) = true := by decide
    rw [this, Bool.cond_true]
    simp only [created, hb, hf, Bool.cond_false, NativeResult.keepDone]
  simp only [run, invokeStep, resolve, thenOk]
  rw [show Q.methods 9330 = some java_lang_Object.«new».method from hm]
  simp only [java_lang_Object.«new».method, Bool.cond_true]
  rw [hn]

/-- Gen's program has the builder of the JDK. -/
theorem sbProg_gen (env : Env) : SBProg (Prog env) := by
  constructor
  case toStrProg => exact strProg_gen env
  case native => exact ⟨env, refl, rfl⟩
  case objInit =>
    intro h b c fs hb hc
    exact object_init_native rfl rfl h b c fs hb (by rcases hc with rfl | rfl <;> rfl)
  all_goals first | rfl | exact ⟨_, rfl⟩

end Specs.JDKString

namespace Specs.JDKInteger
open Specs.JDKString

/-- **`Integer.parseInt` of the JDK** in a program `Q`, besides its strings: the bytecode of
    `Integer.parseInt`, `Character.digit`, `CharacterData.of` and `CharacterDataLatin1.digit`,
    at the ids of Gen; the classes they enter (entering `CharacterData`, an interface without
    state, doing nothing); and what `CharacterDataLatin1` selects for `digit`. -/
structure IntProg (Q : Program) : Prop extends StrProg Q where
  integer : ∃ C, Q.classes 2240 = some C
  character : ∃ C, Q.classes 2183 = some C
  characterDataLatin1 : ∃ C, Q.classes 2194 = some C
  characterDataInit : ∀ h : Heap, Runs Q (.init 2188 h) (.returned none h)
  of : Q.methods java_lang_CharacterData.«of».id = some java_lang_CharacterData.«of».method
  latin1Digit : Q.methods java_lang_CharacterDataLatin1.«digit».id = some java_lang_CharacterDataLatin1.«digit».method
  latin1DigitSel : Q.select 2194 8457 = some java_lang_CharacterDataLatin1.«digit».id
  digitCI : Q.methods java_lang_Character.«digit_CI_I».id = some java_lang_Character.«digit_CI_I».method
  digitII : Q.methods java_lang_Character.«digit_II_I».id = some java_lang_Character.«digit_II_I».method
  parseIntRadix : Q.methods java_lang_Integer.«parseInt_Ljava_lang_StringI_I».id =
    some java_lang_Integer.«parseInt_Ljava_lang_StringI_I».method
  parseInt : Q.methods java_lang_Integer.«parseInt_Ljava_lang_String_I».id =
    some java_lang_Integer.«parseInt_Ljava_lang_String_I».method

/-- Gen's program has `Integer.parseInt` of the JDK. -/
theorem intProg_gen (env : Env) : IntProg (Prog env) := by
  constructor
  case toStrProg => exact strProg_gen env
  case characterDataInit => exact java_lang_CharacterData.init_noop env
  all_goals first | rfl | exact ⟨_, rfl⟩

end Specs.JDKInteger
