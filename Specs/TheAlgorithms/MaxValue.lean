/-
  Specs for `com.thealgorithms.maths.MaxValue`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_MaxValue

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_MaxValue

namespace Specs.MaxValue

/-- Evidence `MaxValue.javadoc.return`: "@return the larger of {@code a} and {@code b}."

    In every environment, for all `int` arguments and every heap, `MaxValue.max(a, b)`
    terminates, leaves the heap unchanged and returns the larger argument (as signed integers). -/
theorem max_returns_larger (env : Env) (a b : I32) (h : Heap) :
    Calls (Prog env) cls «max».id [.int a, .int b] h
      (.returned (some (.int (if b.toInt ≤ a.toInt then a else b))) h) := by
  rw [«max».calls_iff]
  by_cases hab : b.toInt ≤ a.toInt
  · have hs : a.slt b = false := by simp [BitVec.slt]; omega
    simp only [AReaches, «max».step, «max».step_b0, hs, hab, ↓reduceIte, Bool.cond_false]
    exact .jump (.jump .halt)
  · have hs : a.slt b = true := by simp [BitVec.slt]; omega
    simp only [AReaches, «max».step, «max».step_b0, hs, hab, ↓reduceIte, Bool.cond_true]
    exact .jump (.jump .halt)

end Specs.MaxValue
