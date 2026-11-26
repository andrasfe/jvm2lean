/-
  Specs for `com.thealgorithms.maths.MaxValue`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_MaxValue

namespace Specs.MaxValue

/-- Evidence `MaxValue.javadoc.return`: "@return the larger of {@code a} and {@code b}."

    For all `int` arguments and every heap, `MaxValue.max(a, b)` terminates, leaves the heap
    unchanged and returns the larger argument (as signed integers). -/
theorem max_returns_larger (a b : I32) (h : Heap) :
    Calls Prog max.id [.int a, .int b] h
      (.returned (some (.int (if b.toInt ≤ a.toInt then a else b))) h) := by
  have hc := max.calls a b h
  simp only [jvm_fn] at hc
  by_cases hab : b.toInt ≤ a.toInt
  · have hs : a.slt b = false := by simp [BitVec.slt]; omega
    simpa [hs, hab] using hc
  · have hs : a.slt b = true := by simp [BitVec.slt]; omega
    simpa [hs, hab] using hc

end Specs.MaxValue
