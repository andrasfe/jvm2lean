/-
  JVM/Tactics.lean — the proof script used for every generated block lemma.

  NOT trusted.  `jvm_sim [extra]` symbolically executes the bytecode of one basic
  block by rewriting with the definitions of `JVM.Semantics`; the lifted block
  printed by the converter must come out syntactically equal.  If the converter is
  wrong the tactic fails and the method is reported as unverified.
-/
import JVM.Lift

namespace JVM

theorem cond_true' {α : Type} (a b : α) : (bif true then a else b) = a := rfl
theorem cond_false' {α : Type} (a b : α) : (bif false then a else b) = b := rfl

/-- Symbolic execution of one basic block (both sides of a `BlockSim` instance). -/
syntax "jvm_sim" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| jvm_sim [$ls,*]) => `(tactic|
      -- `-implicitDefEqProofs`: record every rewrite in the proof term.  Otherwise the kernel
      -- would have to rediscover the whole symbolic execution by itself (exponential).
      simp -implicitDefEqProofs only [execFrom_succ, callK_eq, resume_next, resume_done, resume_call, resume_cond,
        run_halt, run_jump, run_call, run_cond,
        resume_withIArr, resume_withLArr, resume_withArrLen, resume_withUninit, resume_withExn,
        run_withIArr, run_withLArr, run_withArrLen, run_withUninit, run_withExn,
        Heap.withUninit_alloc, Heap.withExn_alloc, Heap.put_alloc_size,
        stepInstr, ibin, lbin, lshift, iun, lun, fbin, dbin, fun_, dun, stackOp, branch, switchStep, arrLoad, arrStore,
        Frame.advance, Frame.jump, Frame.pushRet, getLocal, setLocal, splitArgs, Value.isCat2,
        Cond.eval, RetTy.pushTo, refEq, isNull,
        storeNorm_int, storeNorm_bool, storeNorm_byte, storeNorm_char, storeNorm_short, storeNorm_float,
        cond_true', cond_false', Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
        Bool.not_true, Bool.not_false, Nat.reduceAdd, $ls,*])

end JVM
