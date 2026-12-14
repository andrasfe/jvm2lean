/-
  Specs for `com.thealgorithms.maths.MinValue`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_MinValue

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_MinValue

namespace Specs.MinValue

/-- Evidence `MinValue.javadoc.return`: "@return the smaller of {@code a} and {@code b}."

    In every environment, for all `int` arguments and every heap, `MinValue.min(a, b)`
    terminates, leaves the heap unchanged and returns the smaller argument (as signed integers). -/
theorem min_returns_smaller (env : Env) (a b : I32) (h : Heap) :
    Calls (Prog env) cls «min».id [.int a, .int b] h
      (.returned (some (.int (if a.toInt ≤ b.toInt then a else b))) h) := by
  rw [«min».calls_iff]
  by_cases hab : a.toInt ≤ b.toInt
  · have hs : b.slt a = false := by simp [BitVec.slt]; omega
    simp only [AReaches, «min».step, «min».step_b0, hs, hab, ↓reduceIte, Bool.cond_false]
    exact .jump (.jump .halt)
  · have hs : b.slt a = true := by simp [BitVec.slt]; omega
    simp only [AReaches, «min».step, «min».step_b0, hs, hab, ↓reduceIte, Bool.cond_true]
    exact .jump (.jump .halt)

end Specs.MinValue
