/-
  JVM/KernelRfl.lean — `kernel_rfl name : ∀ xs, lhs = rhs`: a theorem that the kernel checks by
  evaluating both sides, with free variables.

  NOT trusted, and adds nothing to what is trusted: the theorem's proof is `fun xs => Eq.refl lhs`,
  which the kernel type-checks (it reduces `lhs` and `rhs` to the same term), as it checks every
  declaration.  What it skips is the elaborator's own check of that, which gives up on long
  evaluations.  `decide +kernel` does the same for closed propositions; this is for statements
  over variables the evaluation never looks at (an environment that is never asked, ...).
-/
import Lean

namespace JVM

open Lean Elab Command Meta in
/-- `kernel_rfl name : ∀ xs, lhs = rhs`: declares the theorem, proved by `Eq.refl lhs`, which
    the kernel checks. -/
elab "kernel_rfl " n:ident " : " t:term : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let ty ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    if ty.hasMVar then throwError "kernel_rfl: the statement has holes"
    let val ← forallTelescope ty fun xs body => do
      let some (α, lhs, _) := body.eq? | throwError "kernel_rfl: not an equation"
      let u ← getLevel α
      mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [u]) α lhs)
    addDecl (Declaration.thmDecl { name := name, levelParams := [], type := ty, value := val })

end JVM
