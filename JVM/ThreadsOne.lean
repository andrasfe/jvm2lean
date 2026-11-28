/-
  JVM/ThreadsOne.lean — on one thread the machine with threads is `JVM.run`.

  NOT trusted (theorems).
-/
import JVM.Threads

namespace JVM

/-- An outcome that ends the run for the model: it cannot go on. -/
def Outcome.aborts : Outcome → Bool
  | .unsupported _ => true
  | .stuck => true
  | _ => false

/-- A step all of whose continuations hand an aborting outcome on unchanged. -/
inductive Next.Strict : Next → Prop
  | done (o : Outcome) : Strict (.done o)
  | sub (r : Req) (k : Outcome → Next) :
      (∀ o, o.aborts = true → k o = .done o) → (∀ o, Strict (k o)) → Strict (.sub r k)

namespace Next

theorem strict_req (r : Req) : Strict (req r) :=
  .sub r _ (fun _ _ => rfl) (fun o => .done o)

theorem strict_ok (r : Req) (k : Heap → Next) (hk : ∀ h, Strict (k h)) : Strict (ok r k) := by
  refine .sub r _ ?_ ?_
  · intro o ho; cases o <;> simp_all [Outcome.aborts]
  · intro o; cases o <;> first | exact hk _ | exact .done _

theorem strict_call (r : Req) (ret : RetTy) (k : ret.Carrier → Heap → Next) (kx : Nat → Heap → Next)
    (hk : ∀ x h, Strict (k x h)) (hkx : ∀ a h, Strict (kx a h)) : Strict (call r ret k kx) := by
  refine .sub r _ ?_ ?_
  · intro o ho; cases o <;> simp_all [Outcome.aborts]
  · intro o
    cases o with
    | returned rv h =>
      simp only
      cases ret.proj rv with
      | none => exact .done _
      | some x => exact hk x h
    | threw a h => exact hkx a h
    | unsupported w => exact .done _
    | stuck => exact .done _

theorem strict_threw (r : Req) (kx : Nat → Heap → Next) (hkx : ∀ a h, Strict (kx a h)) : Strict (threw r kx) := by
  refine .sub r _ ?_ ?_
  · intro o ho; cases o <;> simp_all [Outcome.aborts]
  · intro o; cases o <;> first | exact hkx _ _ | exact .done _

end Next

theorem strict_dispatch (P : Program) (h : Heap) (a : Nat) (d : Next) (f : Nat → Next)
    (hd : d.Strict) (hf : ∀ t, (f t).Strict) (rows : List (Option Nat × Nat)) : (dispatch P h a d f rows).Strict := by
  induction rows with
  | nil => exact hd
  | cons row rest ih =>
    obtain ⟨c, t⟩ := row
    cases c with
    | none => exact hf t
    | some c =>
      simp only [dispatch]
      cases P.catches h a c
      · exact ih
      · exact hf t

theorem strict_catchNext (P : Program) (m : Method) (fr : Frame) (a : Nat) (h : Heap) : (catchNext P m fr a h).Strict :=
  strict_dispatch P h a _ _ (.done _) (fun _ => Next.strict_req _) _

theorem strict_toNext (P : Program) (m : Method) (fr : Frame) (r : StepResult) : (r.toNext P m fr).Strict := by
  induction r with
  | next fr' h => exact Next.strict_req _
  | done o => exact .done o
  | raise a h => exact strict_catchNext P m fr a h
  | sys e msg h => exact Next.strict_threw _ _ (strict_catchNext P m fr)
  | call t args ret fr' h =>
    exact Next.strict_call _ _ _ _ (fun _ _ => Next.strict_req _) (strict_catchNext P m fr)
  | init c h f ih => exact Next.strict_ok _ _ ih

theorem strict_execNext (P : Program) (m : Method) (fr : Frame) (h : Heap) : (execNext P m fr h).Strict := by
  unfold execNext
  cases m.code[fr.pc]? with
  | none => exact .done _
  | some i => exact strict_toNext P m fr _

theorem strict_enterNext (P : Program) (g : Nat) (args : List Value) (h : Heap) : (enterNext P g args h).Strict := by
  unfold enterNext
  cases P.methods g with
  | none => exact .done _
  | some gm =>
    simp only
    cases gm.native
    · exact Next.strict_req _
    · simp only [Bool.cond_true]
      cases P.native P.classes gm.name args h <;> first | exact .done _ | exact Next.strict_req _

theorem strict_invokeNext (P : Program) (t : Target) (args : List Value) (h : Heap) : (invokeNext P t args h).Strict := by
  unfold invokeNext
  cases resolve P t args h with
  | fail o => exact .done _
  | npe => exact Next.strict_req _
  | ok ci g =>
    cases ci with
    | none => exact strict_enterNext P g args h
    | some c => exact Next.strict_ok _ _ (strict_enterNext P g args)

theorem strict_initAllNext (cs : List Nat) (h : Heap) (k : Heap → Next) (hk : ∀ h, (k h).Strict) :
    (initAllNext cs h k).Strict := by
  induction cs generalizing h with
  | nil => exact hk h
  | cons c cs ih => exact Next.strict_ok _ _ (fun h' => ih h')

theorem strict_initNext (P : Program) (c : Nat) (h : Heap) : (initNext P c h).Strict := by
  unfold initNext
  cases P.classes c with
  | none => exact .done _
  | some C =>
    simp only
    cases h.started c
    · simp only [Bool.cond_false]
      apply strict_initAllNext
      intro h2
      cases C.clinit with
      | none => exact .done _
      | some g =>
        simp only
        cases P.methods g with
        | none => exact .done _
        | some gm =>
          refine .sub _ _ ?_ (fun o => .done _)
          intro o ho
          cases o <;> simp_all [Outcome.aborts, clinitOutcome]
    · exact .done _

theorem strict_sysNext (P : Program) (e : SysExn) (msg : SysMsg) (h : Heap) : (sysNext P e msg h).Strict := by
  unfold sysNext
  cases P.sys e with
  | none => exact .done _
  | some info =>
    apply Next.strict_ok
    intro h1
    cases msg <;> exact Next.strict_ok _ _ (fun _ => .done _)

/-- Every continuation of the semantics hands an aborting outcome on unchanged. -/
theorem strict_stepNext (P : Program) (r : Req) : (stepNext P r).Strict := by
  cases r with
  | exec m fr h => exact strict_execNext P m fr h
  | invoke t args h => exact strict_invokeNext P t args h
  | init c h => exact strict_initNext P c h
  | sys e msg h => exact strict_sysNext P e msg h

end JVM
