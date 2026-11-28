/-
  JVM/Native.lean — native methods of the JDK that the model implements directly.

  TRUSTED.  A native method has no bytecode to transcribe; its behaviour is written
  here by hand from its specification (Javadoc / JLS) and validated by the same
  differential tests as the instruction semantics.  Any native method not listed is
  reported as `Outcome.unsupported`.
-/
import JVM.Instr

namespace JVM

/-- Behaviour of the native method `key` (`owner.name:descriptor`) on `args`. -/
def nativeCall (key : String) (args : List Value) (h : Heap) : Outcome :=
  match key, args with
  -- java.lang.Float / java.lang.Double: conversions between a value and its bit pattern.
  -- The bits of a NaN are the hardware's choice (JLS §4.2.3), so asking for them is unsupported;
  -- in the other direction every NaN pattern denotes the model's single NaN.
  | "java/lang/Float.floatToRawIntBits:(F)I", [.float v] =>
    bif F32.isNaN v then .unsupported "floatToRawIntBits of a NaN (its bit pattern is not specified)"
    else .returned (some (.int v)) h
  | "java/lang/Float.intBitsToFloat:(I)F", [.int v] => .returned (some (.float (F32.canon v))) h
  | "java/lang/Double.doubleToRawLongBits:(D)J", [.double v] =>
    bif F64.isNaN v then .unsupported "doubleToRawLongBits of a NaN (its bit pattern is not specified)"
    else .returned (some (.long v)) h
  | "java/lang/Double.longBitsToDouble:(J)D", [.long v] => .returned (some (.double (F64.canon v))) h
  | _, _ => .unsupported ("native method " ++ key)

end JVM
