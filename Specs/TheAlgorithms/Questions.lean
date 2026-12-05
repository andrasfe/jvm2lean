/-
  What a method of the subject asks its environment (GitHub #4, stage 1).

  `Asks P r o qs` (JVM/Trace.lean): request `r` ends with outcome `o`, having asked the questions
  `qs` of its environment, in this order.  The answers are the environment's: a theorem that holds
  in every environment can still say which questions were asked, about what, and in which order,
  even where the result depends on the answers.

  `CoordinateConverter.polarToCartesian(r, θ)` computes `r * Math.cos(t)` and `r * Math.sin(t)`
  for `t = Math.toRadians(θ)`.  `Math.cos` and `Math.sin` may return any value within one ulp of
  the exact result (their javadoc), so the model asks its environment for each: the call asks
  exactly two questions, the cosine and then the sine of `t`, in every environment.
-/
import Specs.Lib
import Gen.Base

open JVM Gen SpecLib

set_option maxRecDepth 100000

namespace Specs.Questions

/-- The run `r` ended (in an outcome) having asked exactly `qs`. -/
def asksB (r : Option Outcome × List Question) (qs : List Question) : Bool :=
  r.1.isSome && decide (r.2 = qs)

/-- A concrete run of the model that ends having asked `qs` is a request that asks `qs`. -/
theorem asks_of_runT {P : Program} {r : Req} {qs : List Question} (n : Nat)
    (hr : asksB (runT P n r) qs = true) : ∃ o, Asks P r o qs := by
  unfold asksB at hr
  rw [Bool.and_eq_true] at hr
  obtain ⟨hs, hq⟩ := hr
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨o, n, Prod.ext ho (of_decide_eq_true hq)⟩

/-- `Math.toRadians(90.0)`, π/2 rounded: the argument of both questions. -/
def halfPi : BitVec 64 := 0x3FF921FB54442D18#64

/-- `polarToCartesian(2.0, 90.0)` asks for the cosine of π/2, then for its sine — nothing else —
    in every environment. -/
theorem polarToCartesian_asks (env : Env) :
    ∃ o, Asks (Prog env)
      (.invoke (.static 437 Gen.com_thealgorithms_conversions_CoordinateConverter.«polarToCartesian».id)
        [.double 0x4000000000000000#64, .double 0x4056800000000000#64] {})
      o [.num 0 "Math.cos" [halfPi], .num 1 "Math.sin" [halfPi]] :=
  asks_of_runT 2000 (by kernel_rfl)

end Specs.Questions
