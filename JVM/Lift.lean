/-
  JVM/Lift.lean — generic theory connecting bytecode to its lifted form.

  NOT trusted: everything here is a theorem about `JVM.Exec`, checked by the kernel.

  A method is lifted to a transition system on typed "block states" `σ`
  (one constructor per basic block, carrying the values of the locals and the
  operand stack as Lean variables).  The converter only has to justify each
  basic block by straight-line symbolic execution (`BlockSim`); the theorem
  `lift_correct` then yields, once and for all, that the bytecode and the
  transition system terminate with exactly the same outcomes.
-/
import JVM.Exec

namespace JVM

/-! ## Unfolding `run` -/

theorem run_zero (P : Program) (r : Req) : run P 0 r = none := by cases r <;> rfl

theorem run_exec_succ (P : Program) (n : Nat) (m : Method) (fr : Frame) (h : Heap) :
    run P (n+1) (.exec m fr h) =
      match m.code[fr.pc]? with
      | none => some .stuck
      | some i => (stepInstr P i fr h).resume P m fr (run P n) := rfl

theorem run_invoke_succ (P : Program) (n : Nat) (t : Target) (args : List Value) (h : Heap) :
    run P (n+1) (.invoke t args h) = invokeStep P (run P n) t args h := rfl
theorem run_init_succ (P : Program) (n : Nat) (c : Nat) (h : Heap) :
    run P (n+1) (.init c h) = initStep P (run P n) c h := rfl
theorem run_sys_succ (P : Program) (n : Nat) (e : SysExn) (msg : SysMsg) (h : Heap) :
    run P (n+1) (.sys e msg h) = sysStep P (run P n) e msg h := rfl

section Resume
variable (P : Program) (m : Method) (fr : Frame) (k : Req → Option Outcome)

theorem resume_next (fr' : Frame) (h : Heap) :
    (StepResult.next fr' h).resume P m fr k = k (.exec m fr' h) := rfl
theorem resume_done (o : Outcome) : (StepResult.done o).resume P m fr k = some o := rfl
theorem resume_raise (a : Nat) (h : Heap) :
    (StepResult.raise a h).resume P m fr k = catchAt P m fr k a h := rfl
theorem resume_sys (e : SysExn) (msg : SysMsg) (h : Heap) :
    (StepResult.sys e msg h).resume P m fr k = thenThrew (k (.sys e msg h)) (catchAt P m fr k) := rfl
theorem resume_call (t : Target) (args : List Value) (ret : RetTy) (fr' : Frame) (h : Heap) :
    (StepResult.call t args ret fr' h).resume P m fr k =
      thenCall (k (.invoke t args h)) ret (fun x h' => k (.exec m (fr'.pushRet ret x) h')) (catchAt P m fr k) := rfl
theorem resume_init (c : Nat) (h : Heap) (f : Heap → StepResult) :
    (StepResult.init c h f).resume P m fr k =
      thenCall (k (.init c h)) .void (fun _ h' => (f h').resume P m fr k) (catchAt P m fr k) := rfl

theorem resume_cond (c : Bool) (a b : StepResult) :
    (bif c then a else b).resume P m fr k = bif c then a.resume P m fr k else b.resume P m fr k := by
  cases c <;> rfl

/-- What a handler lookup does, as a function of the exception and the heap. -/
theorem catchAt_eq :
    catchAt P m fr k = fun a h =>
      dispatch P h a (some (.threw a h))
        (fun t => k (.exec m { pc := t, locals := fr.locals, stack := [.ref (.addr a)] } h))
        (covering m.handlers fr.pc) := rfl

end Resume

theorem dispatch_nil {β : Type} (P : Program) (h : Heap) (a : Nat) (d : β) (k : Nat → β) :
    dispatch P h a d k [] = d := rfl
theorem dispatch_any {β : Type} (P : Program) (h : Heap) (a : Nat) (d : β) (k : Nat → β) (t : Nat)
    (rest : List (Option Nat × Nat)) : dispatch P h a d k ((none, t) :: rest) = k t := rfl
theorem dispatch_cls {β : Type} (P : Program) (h : Heap) (a : Nat) (d : β) (k : Nat → β) (c t : Nat)
    (rest : List (Option Nat × Nat)) :
    dispatch P h a d k ((some c, t) :: rest) = bif P.catches h a c then k t else dispatch P h a d k rest := rfl

/-! ## Fuel monotonicity and determinism -/

/-- `k'` answers everything `k` answers, in the same way. -/
def Mono (k k' : Req → Option Outcome) : Prop := ∀ r o, k r = some o → k' r = some o

theorem thenOk_mono {r r' : Option Outcome} {k k' : Heap → Option Outcome} {o : Outcome}
    (hr : ∀ o, r = some o → r' = some o) (hk : ∀ h o, k h = some o → k' h = some o)
    (hx : thenOk r k = some o) : thenOk r' k' = some o := by
  cases r with
  | none => cases hx
  | some o1 =>
    rw [hr o1 rfl]
    cases o1 with
    | returned v h => exact hk h o hx
    | threw a h => exact hx
    | unsupported w => exact hx
    | stuck => exact hx
    | exited st h => exact hx

theorem thenThrew_mono {r r' : Option Outcome} {k k' : Nat → Heap → Option Outcome} {o : Outcome}
    (hr : ∀ o, r = some o → r' = some o) (hk : ∀ a h o, k a h = some o → k' a h = some o)
    (hx : thenThrew r k = some o) : thenThrew r' k' = some o := by
  cases r with
  | none => cases hx
  | some o1 =>
    rw [hr o1 rfl]
    cases o1 with
    | returned v h => exact hx
    | threw a h => exact hk a h o hx
    | unsupported w => exact hx
    | stuck => exact hx
    | exited st h => exact hx

theorem thenCall_mono {r r' : Option Outcome} {ret : RetTy} {k k' : ret.Carrier → Heap → Option Outcome}
    {kx kx' : Nat → Heap → Option Outcome} {o : Outcome}
    (hr : ∀ o, r = some o → r' = some o) (hk : ∀ x h o, k x h = some o → k' x h = some o)
    (hkx : ∀ a h o, kx a h = some o → kx' a h = some o)
    (hx : thenCall r ret k kx = some o) : thenCall r' ret k' kx' = some o := by
  cases r with
  | none => cases hx
  | some o1 =>
    rw [hr o1 rfl]
    cases o1 with
    | returned v h =>
      simp only [thenCall] at hx ⊢
      cases hp : ret.proj v with
      | none => rw [hp] at hx; exact hx
      | some x => rw [hp] at hx; exact hk x h o hx
    | threw a h => exact hkx a h o hx
    | unsupported w => exact hx
    | stuck => exact hx
    | exited st h => exact hx

theorem dispatch_mono (P : Program) (h : Heap) (a : Nat) {d : Option Outcome} {k k' : Nat → Option Outcome}
    {o : Outcome} (hk : ∀ t o, k t = some o → k' t = some o) :
    ∀ l : List (Option Nat × Nat), dispatch P h a d k l = some o → dispatch P h a d k' l = some o := by
  intro l
  induction l with
  | nil => exact fun hx => hx
  | cons x rest ih =>
    obtain ⟨c, t⟩ := x
    cases c with
    | none => exact hk t o
    | some c =>
      rw [dispatch_cls, dispatch_cls]
      cases P.catches h a c
      · exact ih
      · exact hk t o

theorem catchAt_mono (P : Program) (m : Method) (fr : Frame) {k k' : Req → Option Outcome} (hk : Mono k k')
    (a : Nat) (h : Heap) (o : Outcome) (hx : catchAt P m fr k a h = some o) : catchAt P m fr k' a h = some o :=
  dispatch_mono P h a (fun _ _ hh => hk _ _ hh) _ hx

theorem resume_mono (P : Program) (m : Method) (fr : Frame) {k k' : Req → Option Outcome} (hk : Mono k k') :
    ∀ (r : StepResult) (o : Outcome), r.resume P m fr k = some o → r.resume P m fr k' = some o := by
  intro r
  induction r with
  | next fr' h => exact fun o hx => hk _ _ hx
  | done o' => exact fun o hx => hx
  | raise a h => exact fun o hx => catchAt_mono P m fr hk a h o hx
  | sys e msg h =>
    exact fun o hx => thenThrew_mono (fun _ hh => hk _ _ hh) (catchAt_mono P m fr hk) hx
  | call t args ret fr' h =>
    exact fun o hx => thenCall_mono (fun _ hh => hk _ _ hh) (fun _ _ _ hh => hk _ _ hh) (catchAt_mono P m fr hk) hx
  | init c h f ih =>
    exact fun o hx => thenCall_mono (fun _ hh => hk _ _ hh) (fun _ h' o' hh => ih h' o' hh) (catchAt_mono P m fr hk) hx

theorem initAll_mono {f f' : Nat → Heap → Option Outcome} (hf : ∀ c h o, f c h = some o → f' c h = some o) :
    ∀ (cs : List Nat) (h : Heap) (o : Outcome), initAll f cs h = some o → initAll f' cs h = some o := by
  intro cs
  induction cs with
  | nil => exact fun h o hx => hx
  | cons c cs ih => exact fun h o hx => thenOk_mono (hf c h) (fun h' o' hh => ih h' o' hh) hx

theorem thrown_mono {r r' : Option Outcome} {o : Outcome} (hr : ∀ o, r = some o → r' = some o)
    (hx : thrown r = some o) : thrown r' = some o := by
  cases r with
  | none => cases hx
  | some o1 => rw [hr o1 rfl]; exact hx

theorem initFailure_mono (P : Program) {k k' : Req → Option Outcome} (hk : Mono k k') (how : InitFail → Nat)
    (c : Nat) (args : List Value) (h : Heap) (o : Outcome) (hx : initFailure P k how c args h = some o) :
    initFailure P k' how c args h = some o := by
  unfold initFailure at hx ⊢
  cases hf : P.initFail with
  | none => rw [hf] at hx; exact hx
  | some f => rw [hf] at hx; exact thrown_mono (fun _ hh => hk _ _ hh) hx

theorem execStep_mono (P : Program) {k k' : Req → Option Outcome} (hk : Mono k k') (m : Method) (fr : Frame)
    (h : Heap) (o : Outcome) (hx : execStep P k m fr h = some o) : execStep P k' m fr h = some o := by
  unfold execStep at hx ⊢
  cases hc : m.code[fr.pc]? with
  | none => rw [hc] at hx; exact hx
  | some i => rw [hc] at hx; exact resume_mono P m fr hk _ o hx

theorem invokeStep_mono (P : Program) {k k' : Req → Option Outcome} (hk : Mono k k') (t : Target)
    (args : List Value) (h : Heap) (o : Outcome) (hx : invokeStep P k t args h = some o) :
    invokeStep P k' t args h = some o := by
  unfold invokeStep at hx ⊢
  cases hr : resolve P t args h with
  | fail o' => rw [hr] at hx; exact hx
  | npe => rw [hr] at hx; exact hk _ _ hx
  | ok ci g =>
    rw [hr] at hx
    refine thenOk_mono ?_ ?_ hx
    · cases ci with
      | none => exact fun _ hh => hh
      | some c => exact fun _ hh => hk _ _ hh
    · intro h1 o'
      cases P.methods g with
      | none => exact fun hh => hh
      | some gm =>
        dsimp only
        cases gm.native with
        | false => exact fun hh => hk _ _ hh
        | true =>
          dsimp only [Bool.cond_true]
          cases P.native P.classes gm.name args h1 with
          | ret v h2 => exact fun hh => hh
          | sys e msg h2 => exact fun hh => hk _ _ hh
          | call t' args' h2 => exact fun hh => hk _ _ hh
          | init c h2 => exact fun hh => hk _ _ hh
          | fail o2 => exact fun hh => hh

theorem initStep_mono (P : Program) {k k' : Req → Option Outcome} (hk : Mono k k') (c : Nat) (h : Heap)
    (o : Outcome) (hx : initStep P k c h = some o) : initStep P k' c h = some o := by
  unfold initStep at hx ⊢
  cases hc : P.classes c with
  | none => rw [hc] at hx; exact hx
  | some C =>
    rw [hc] at hx
    dsimp only at hx ⊢
    cases hs : h.started c with
    | true => rw [hs] at hx; exact hx
    | false =>
      rw [hs] at hx
      dsimp only [Bool.cond_false] at hx ⊢
      cases hf : (P.classes.canFail failDepth c && h.initFailed c) with
      | true => rw [hf] at hx; exact initFailure_mono P hk _ c _ h o hx
      | false =>
        rw [hf] at hx
        dsimp only [Bool.cond_false] at hx ⊢
        refine thenCall_mono (fun o' hh => initAll_mono (fun _ _ _ h1 => hk _ _ h1) _ _ o' hh) ?_ ?_ hx
        · intro _ h2 o'
          cases C.clinit with
          | none => exact fun hh => hh
          | some g =>
            dsimp only
            cases P.methods g with
            | none => exact fun hh => hh
            | some gm =>
              exact fun hh => thenCall_mono (fun _ h1 => hk _ _ h1) (fun _ _ _ h1 => h1)
                (fun a h3 o'' h1 => initFailure_mono P hk _ c _ h3 o'' h1) hh
        · intro a h2 o'
          cases P.classes.canFail failDepth c with
          | false => exact fun hh => hh
          | true => exact fun hh => initFailure_mono P hk _ c _ h2 o' hh

theorem sysStep_mono (P : Program) {k k' : Req → Option Outcome} (hk : Mono k k') (e : SysExn) (msg : SysMsg)
    (h : Heap) (o : Outcome) (hx : sysStep P k e msg h = some o) : sysStep P k' e msg h = some o := by
  unfold sysStep at hx ⊢
  cases hs : P.sys e with
  | none => rw [hs] at hx; exact hx
  | some info =>
    rw [hs] at hx
    refine thenOk_mono (fun _ hh => hk _ _ hh) ?_ hx
    intro h1 o'
    cases msg with
    | none => exact fun hh => thenOk_mono (fun _ h2 => hk _ _ h2) (fun _ _ h2 => h2) hh
    | text s => exact fun hh => thenOk_mono (fun _ h2 => hk _ _ h2) (fun _ _ h2 => h2) hh
    | «opaque» => exact fun hh => thenOk_mono (fun _ h2 => hk _ _ h2) (fun _ _ h2 => h2) hh

theorem run_mono (P : Program) : ∀ (n k : Nat), Mono (run P n) (run P (n + k)) := by
  intro n
  induction n with
  | zero => intro k r o hx; rw [run_zero] at hx; cases hx
  | succ n ih =>
    intro k r o hx
    have e : n + 1 + k = (n + k) + 1 := by omega
    rw [e]
    cases r with
    | exec m fr h => exact execStep_mono P (ih k) m fr h o hx
    | invoke t args h => exact invokeStep_mono P (ih k) t args h o hx
    | init c h => exact initStep_mono P (ih k) c h o hx
    | sys e' msg h => exact sysStep_mono P (ih k) e' msg h o hx

theorem run_mono_le (P : Program) {n m : Nat} {r : Req} {o : Outcome}
    (hx : run P n r = some o) (hle : n ≤ m) : run P m r = some o := by
  have := run_mono P n (m - n) r o hx
  rwa [show n + (m - n) = m by omega] at this

/-- The model is deterministic: a request has at most one outcome. -/
theorem Runs.unique {P : Program} {r : Req} {o₁ o₂ : Outcome} (h₁ : Runs P r o₁) (h₂ : Runs P r o₂) : o₁ = o₂ := by
  obtain ⟨n₁, e₁⟩ := h₁
  obtain ⟨n₂, e₂⟩ := h₂
  have a := run_mono_le P e₁ (Nat.le_max_left n₁ n₂)
  have b := run_mono_le P e₂ (Nat.le_max_right n₁ n₂)
  rw [a] at b; exact Option.some.inj b

theorem Terminates.unique {P : Program} {m : Method} {fr : Frame} {h : Heap} {o₁ o₂ : Outcome}
    (h₁ : Terminates P m fr h o₁) (h₂ : Terminates P m fr h o₂) : o₁ = o₂ := Runs.unique h₁ h₂

theorem Calls.unique {P : Program} {c g : Nat} {args : List Value} {h : Heap} {o₁ o₂ : Outcome}
    (h₁ : Calls P c g args h o₁) (h₂ : Calls P c g args h o₂) : o₁ = o₂ := Runs.unique h₁ h₂

/-! ## The lifted form: a transition system on block states -/

/-- What a block of a lifted method does. The requests a block issues (`call`, `init`, `sys`)
    carry the number `slack` of instructions of the block that come after the one issuing
    them; it only matters for the fuel bookkeeping of `BlockSim`. -/
inductive AStep (σ : Type) where
  /-- The method terminates. -/
  | halt (o : Outcome)
  /-- Control passes to another block. -/
  | jump (s : σ) (h : Heap)
  /-- A call; `k` continues with the returned value, `kx` with an exception it threw. -/
  | call (t : Target) (args : List Value) (h : Heap) (ret : RetTy) (slack : Nat)
      (k : ret.Carrier → Heap → AStep σ) (kx : Nat → Heap → AStep σ)
  /-- Initialise class `c`, then continue with `k`; `kx` continues with the exception of a
      failed initialisation. -/
  | init (c : Nat) (h : Heap) (slack : Nat) (k : Heap → AStep σ) (kx : Nat → Heap → AStep σ)
  /-- The JVM raises an exception; `kx` continues with the exception object. -/
  | sys (e : SysExn) (msg : SysMsg) (h : Heap) (slack : Nat) (kx : Nat → Heap → AStep σ)

/-- How the bytecode continues after a block, given the block's lifted step. -/
def AStep.run {σ : Type} (P : Program) (n : Nat) (m : Method) (conc : σ → Frame) : AStep σ → Option Outcome
  | .halt o => some o
  | .jump s h => JVM.run P n (.exec m (conc s) h)
  | .call t args h ret sl k kx =>
    thenCall (JVM.run P (n + sl) (.invoke t args h)) ret
      (fun x h' => (k x h').run P n m conc) (fun a h' => (kx a h').run P n m conc)
  | .init c h sl k kx =>
    thenCall (JVM.run P (n + sl) (.init c h)) .void
      (fun _ h' => (k h').run P n m conc) (fun a h' => (kx a h').run P n m conc)
  | .sys e msg h sl kx => thenThrew (JVM.run P (n + sl) (.sys e msg h)) fun a h' => (kx a h').run P n m conc

section RunLemmas
variable {σ : Type} (P : Program) (n : Nat) (m : Method) (conc : σ → Frame)

theorem run_halt (o : Outcome) : (AStep.halt o : AStep σ).run P n m conc = some o := rfl
theorem run_jump (s : σ) (h : Heap) : (AStep.jump s h).run P n m conc = JVM.run P n (.exec m (conc s) h) := rfl
theorem run_call (t : Target) (args : List Value) (h : Heap) (ret : RetTy) (sl : Nat)
    (k : ret.Carrier → Heap → AStep σ) (kx : Nat → Heap → AStep σ) :
    (AStep.call t args h ret sl k kx).run P n m conc =
      thenCall (JVM.run P (n + sl) (.invoke t args h)) ret
        (fun x h' => (k x h').run P n m conc) (fun a h' => (kx a h').run P n m conc) := rfl
theorem run_init (c : Nat) (h : Heap) (sl : Nat) (k : Heap → AStep σ) (kx : Nat → Heap → AStep σ) :
    (AStep.init c h sl k kx).run P n m conc =
      thenCall (JVM.run P (n + sl) (.init c h)) .void
        (fun _ h' => (k h').run P n m conc) (fun a h' => (kx a h').run P n m conc) := rfl
theorem run_sys (e : SysExn) (msg : SysMsg) (h : Heap) (sl : Nat) (kx : Nat → Heap → AStep σ) :
    (AStep.sys e msg h sl kx).run P n m conc =
      thenThrew (JVM.run P (n + sl) (.sys e msg h)) fun a h' => (kx a h').run P n m conc := rfl
theorem run_cond (c : Bool) (a b : AStep σ) :
    (bif c then a else b).run P n m conc = bif c then a.run P n m conc else b.run P n m conc := by
  cases c <;> rfl

end RunLemmas

/-- More fuel for the continuation of a block does not change an outcome. -/
theorem AStep.run_mono {σ : Type} (P : Program) (m : Method) (conc : σ → Frame) (n k : Nat) :
    ∀ (a : AStep σ) (o : Outcome), a.run P n m conc = some o → a.run P (n + k) m conc = some o := by
  intro a
  induction a with
  | halt o' => exact fun o hx => hx
  | jump s h => exact fun o hx => JVM.run_mono P n k _ o hx
  | call t args h ret sl f fx ih ihx =>
    intro o hx
    rw [run_call] at hx ⊢
    refine thenCall_mono (fun o' hh => ?_) (fun x h' o' hh => ih x h' o' hh) (fun a h' o' hh => ihx a h' o' hh) hx
    exact JVM.run_mono_le P hh (by omega)
  | init c h sl f fx ih ihx =>
    intro o hx
    rw [run_init] at hx ⊢
    refine thenCall_mono (fun o' hh => ?_) (fun _ h' o' hh => ih h' o' hh) (fun a h' o' hh => ihx a h' o' hh) hx
    exact JVM.run_mono_le P hh (by omega)
  | sys e msg h sl fx ihx =>
    intro o hx
    rw [run_sys] at hx ⊢
    exact thenThrew_mono (fun o' hh => JVM.run_mono_le P hh (by omega)) (fun a h' o' hh => ihx a h' o' hh) hx

theorem AStep.run_mono_le' {σ : Type} (P : Program) (m : Method) (conc : σ → Frame) {a : AStep σ}
    {n n' : Nat} {o : Outcome} (hx : a.run P n m conc = some o) (hle : n ≤ n') :
    a.run P n' m conc = some o := by
  have := AStep.run_mono P m conc n (n' - n) a o hx
  rwa [show n + (n' - n) = n' by omega] at this

/-- The per-method proof obligation: from the concrete frame of block state `s`, the
    bytecode runs `len s` instructions and then continues exactly as `step s` says. -/
def BlockSim {σ : Type} (P : Program) (m : Method) (conc : σ → Frame)
    (step : σ → Heap → AStep σ) (len : σ → Nat) : Prop :=
  ∀ s h n, run P (n + len s) (.exec m (conc s) h) = (step s h).run P n m conc

/-- Big-step semantics of lifted code: `ARun P step a o` says that carrying out `a` ends in
    outcome `o`. Calls, class initialisations and exceptions raised by the JVM refer to the
    model (`Runs`); everything inside the method is the transition system `step`. -/
inductive ARun {σ : Type} (P : Program) (step : σ → Heap → AStep σ) : AStep σ → Outcome → Prop where
  | halt {o} : ARun P step (.halt o) o
  | jump {s h o} : ARun P step (step s h) o → ARun P step (.jump s h) o
  | callRet {t args h ret sl k kx rv h2 x o} : Runs P (.invoke t args h) (.returned rv h2) →
      ret.proj rv = some x → ARun P step (k x h2) o → ARun P step (.call t args h ret sl k kx) o
  | callBad {t args h ret sl k kx rv h2} : Runs P (.invoke t args h) (.returned rv h2) →
      ret.proj rv = none → ARun P step (.call t args h ret sl k kx) .stuck
  | callThrew {t args h ret sl k kx a h2 o} : Runs P (.invoke t args h) (.threw a h2) →
      ARun P step (kx a h2) o → ARun P step (.call t args h ret sl k kx) o
  | callUnsupported {t args h ret sl k kx w} : Runs P (.invoke t args h) (.unsupported w) →
      ARun P step (.call t args h ret sl k kx) (.unsupported w)
  | callStuck {t args h ret sl k kx} : Runs P (.invoke t args h) .stuck →
      ARun P step (.call t args h ret sl k kx) .stuck
  | callExited {t args h ret sl k kx st h2} : Runs P (.invoke t args h) (.exited st h2) →
      ARun P step (.call t args h ret sl k kx) (.exited st h2)
  | initOk {c h sl k kx h2 o} : Runs P (.init c h) (.returned none h2) → ARun P step (k h2) o →
      ARun P step (.init c h sl k kx) o
  | initBad {c h sl k kx v h2} : Runs P (.init c h) (.returned (some v) h2) →
      ARun P step (.init c h sl k kx) .stuck
  | initThrew {c h sl k kx a h2 o} : Runs P (.init c h) (.threw a h2) → ARun P step (kx a h2) o →
      ARun P step (.init c h sl k kx) o
  | initUnsupported {c h sl k kx w} : Runs P (.init c h) (.unsupported w) →
      ARun P step (.init c h sl k kx) (.unsupported w)
  | initStuck {c h sl k kx} : Runs P (.init c h) .stuck →
      ARun P step (.init c h sl k kx) .stuck
  | initExited {c h sl k kx st h2} : Runs P (.init c h) (.exited st h2) →
      ARun P step (.init c h sl k kx) (.exited st h2)
  | sysThrew {e msg h sl kx a h2 o} : Runs P (.sys e msg h) (.threw a h2) → ARun P step (kx a h2) o →
      ARun P step (.sys e msg h sl kx) o
  | sysExit {e msg h sl kx o} : Runs P (.sys e msg h) o → (∀ a h2, o ≠ .threw a h2) →
      ARun P step (.sys e msg h sl kx) o

/-- From block state `s` and heap `h` the lifted method terminates with outcome `o`. -/
def AReaches {σ : Type} (P : Program) (step : σ → Heap → AStep σ) (s : σ) (h : Heap) (o : Outcome) : Prop :=
  ARun P step (step s h) o

section Correct
variable {σ : Type} {P : Program} {m : Method} {conc : σ → Frame}
  {step : σ → Heap → AStep σ} {len : σ → Nat}

/-- If the continuation of a block terminates with fuel `M`, the lifted code reaches the same
    outcome, provided that is known for the blocks it jumps to. -/
theorem arun_of_run (M : Nat)
    (hrest : ∀ s' h' o', run P M (.exec m (conc s') h') = some o' → AReaches P step s' h' o') :
    ∀ (a : AStep σ) (o : Outcome), a.run P M m conc = some o → ARun P step a o := by
  intro a
  induction a with
  | halt o' => intro o hx; rw [run_halt] at hx; cases hx; exact .halt
  | jump s h => intro o hx; exact .jump (hrest s h o hx)
  | call t args h ret sl f fx ih ihx =>
    intro o hx
    rw [run_call] at hx
    cases hi : run P (M + sl) (.invoke t args h) with
    | none => rw [hi] at hx; cases hx
    | some o1 =>
      rw [hi] at hx
      have hruns : Runs P (.invoke t args h) o1 := ⟨_, hi⟩
      cases o1 with
      | returned rv h2 =>
        simp only [thenCall] at hx
        cases hp : ret.proj rv with
        | none => rw [hp] at hx; cases hx; exact .callBad hruns hp
        | some x => rw [hp] at hx; exact .callRet hruns hp (ih x h2 o hx)
      | threw a h2 => exact .callThrew hruns (ihx a h2 o hx)
      | unsupported w => cases hx; exact .callUnsupported hruns
      | stuck => cases hx; exact .callStuck hruns
      | exited st h2 => cases hx; exact .callExited hruns
  | init c h sl f fx ih ihx =>
    intro o hx
    rw [run_init] at hx
    cases hi : run P (M + sl) (.init c h) with
    | none => rw [hi] at hx; cases hx
    | some o1 =>
      rw [hi] at hx
      have hruns : Runs P (.init c h) o1 := ⟨_, hi⟩
      cases o1 with
      | returned rv h2 =>
        cases rv with
        | none => exact .initOk hruns (ih h2 o hx)
        | some v => cases hx; exact .initBad hruns
      | threw a h2 => exact .initThrew hruns (ihx a h2 o hx)
      | unsupported w => cases hx; exact .initUnsupported hruns
      | stuck => cases hx; exact .initStuck hruns
      | exited st h2 => cases hx; exact .initExited hruns
  | sys e msg h sl fx ihx =>
    intro o hx
    rw [run_sys] at hx
    cases hi : run P (M + sl) (.sys e msg h) with
    | none => rw [hi] at hx; cases hx
    | some o1 =>
      rw [hi] at hx
      have hruns : Runs P (.sys e msg h) o1 := ⟨_, hi⟩
      cases o1 with
      | returned rv h2 => cases hx; exact .sysExit hruns (by intro a h2 hh; cases hh)
      | threw a h2 => exact .sysThrew hruns (ihx a h2 o hx)
      | unsupported w => cases hx; exact .sysExit hruns (by intro a h2 hh; cases hh)
      | stuck => cases hx; exact .sysExit hruns (by intro a h2 hh; cases hh)
      | exited st h2 => cases hx; exact .sysExit hruns (by intro a h2 hh; cases hh)

theorem lift_sound (hlen : ∀ s, 0 < len s) (sim : BlockSim P m conc step len) :
    ∀ (N : Nat) (s : σ) (h : Heap) (o : Outcome),
      run P N (.exec m (conc s) h) = some o → AReaches P step s h o := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro s h o hx
    by_cases hlt : N < len s
    · -- the block itself did not fit: nothing after it ran
      have h0 : (step s h).run P 0 m conc = some o := by
        rw [← sim s h 0, Nat.zero_add]; exact run_mono_le P hx (Nat.le_of_lt hlt)
      exact arun_of_run 0 (by intro s' h' o' hh; rw [run_zero] at hh; cases hh) _ o h0
    · have hsim := sim s h (N - len s)
      rw [show N - len s + len s = N by omega, hx] at hsim
      exact arun_of_run (N - len s)
        (fun s' h' o' hh => ih (N - len s) (by have := hlen s; omega) s' h' o' hh) _ o hsim.symm

theorem arun_complete (sim : BlockSim P m conc step len) :
    ∀ (a : AStep σ) (o : Outcome), ARun P step a o → ∃ n, a.run P n m conc = some o := by
  intro a o hr
  induction hr with
  | halt => exact ⟨0, rfl⟩
  | @jump s h o _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + len s, by rw [run_jump, sim]; exact hn⟩
  | @callRet t args h ret sl k kx rv h2 x o hc hp _ ih =>
    obtain ⟨n1, hn1⟩ := hc
    obtain ⟨n2, hn2⟩ := ih
    refine ⟨n1 + n2, ?_⟩
    rw [run_call, run_mono_le P hn1 (by omega)]
    simp only [thenCall, hp]
    exact AStep.run_mono_le' P m conc hn2 (by omega)
  | @callBad t args h ret sl k kx rv h2 hc hp =>
    obtain ⟨n1, hn1⟩ := hc
    refine ⟨n1, ?_⟩
    rw [run_call, run_mono_le P hn1 (by omega)]
    simp only [thenCall, hp]
  | @callThrew t args h ret sl k kx a h2 o hc _ ih =>
    obtain ⟨n1, hn1⟩ := hc
    obtain ⟨n2, hn2⟩ := ih
    refine ⟨n1 + n2, ?_⟩
    rw [run_call, run_mono_le P hn1 (by omega)]
    exact AStep.run_mono_le' P m conc hn2 (by omega)
  | @callUnsupported t args h ret sl k kx w hc =>
    obtain ⟨n1, hn1⟩ := hc
    exact ⟨n1, by rw [run_call, run_mono_le P hn1 (by omega)]; rfl⟩
  | @callStuck t args h ret sl k kx hc =>
    obtain ⟨n1, hn1⟩ := hc
    exact ⟨n1, by rw [run_call, run_mono_le P hn1 (by omega)]; rfl⟩
  | @callExited t args h ret sl k kx st h2 hc =>
    obtain ⟨n1, hn1⟩ := hc
    exact ⟨n1, by rw [run_call, run_mono_le P hn1 (by omega)]; rfl⟩
  | @initOk c h sl k kx h2 o hc _ ih =>
    obtain ⟨n1, hn1⟩ := hc
    obtain ⟨n2, hn2⟩ := ih
    refine ⟨n1 + n2, ?_⟩
    rw [run_init, run_mono_le P hn1 (by omega)]
    exact AStep.run_mono_le' P m conc hn2 (by omega)
  | @initBad c h sl k kx v h2 hc =>
    obtain ⟨n1, hn1⟩ := hc
    exact ⟨n1, by rw [run_init, run_mono_le P hn1 (by omega)]; rfl⟩
  | @initThrew c h sl k kx a h2 o hc _ ih =>
    obtain ⟨n1, hn1⟩ := hc
    obtain ⟨n2, hn2⟩ := ih
    refine ⟨n1 + n2, ?_⟩
    rw [run_init, run_mono_le P hn1 (by omega)]
    exact AStep.run_mono_le' P m conc hn2 (by omega)
  | @initUnsupported c h sl k kx w hc =>
    obtain ⟨n1, hn1⟩ := hc
    exact ⟨n1, by rw [run_init, run_mono_le P hn1 (by omega)]; rfl⟩
  | @initStuck c h sl k kx hc =>
    obtain ⟨n1, hn1⟩ := hc
    exact ⟨n1, by rw [run_init, run_mono_le P hn1 (by omega)]; rfl⟩
  | @initExited c h sl k kx st h2 hc =>
    obtain ⟨n1, hn1⟩ := hc
    exact ⟨n1, by rw [run_init, run_mono_le P hn1 (by omega)]; rfl⟩
  | @sysThrew e msg h sl kx a h2 o hc _ ih =>
    obtain ⟨n1, hn1⟩ := hc
    obtain ⟨n2, hn2⟩ := ih
    refine ⟨n1 + n2, ?_⟩
    rw [run_sys, run_mono_le P hn1 (by omega)]
    exact AStep.run_mono_le' P m conc hn2 (by omega)
  | @sysExit e msg h sl kx o hc hne =>
    obtain ⟨n1, hn1⟩ := hc
    refine ⟨n1, ?_⟩
    rw [run_sys, run_mono_le P hn1 (by omega)]
    cases o with
    | returned rv h2 => rfl
    | threw a h2 => exact absurd rfl (hne a h2)
    | unsupported w => rfl
    | stuck => rfl
    | exited st h2 => rfl

theorem lift_complete (sim : BlockSim P m conc step len) (s : σ) (h : Heap) (o : Outcome)
    (hr : AReaches P step s h o) : Terminates P m (conc s) h o := by
  obtain ⟨n, hn⟩ := arun_complete sim _ o hr
  exact ⟨n + len s, by rw [sim]; exact hn⟩

/-- **Lifting theorem.** If every block is simulated (`BlockSim`), the bytecode started in the
    concrete frame of a block state terminates with outcome `o` iff the lifted transition
    system does. -/
theorem lift_correct (hlen : ∀ s, 0 < len s) (sim : BlockSim P m conc step len)
    (s : σ) (h : Heap) (o : Outcome) :
    Terminates P m (conc s) h o ↔ AReaches P step s h o :=
  ⟨fun ⟨N, hx⟩ => lift_sound hlen sim N s h o hx, lift_complete sim s h o⟩

/-- The same, phrased for the entry of a method. -/
theorem lift_entry (hlen : ∀ s, 0 < len s) (sim : BlockSim P m conc step len)
    {args : List Value} {s : σ} (hentry : entryFrame m args = conc s) (h : Heap) (o : Outcome) :
    Terminates P m (entryFrame m args) h o ↔ AReaches P step s h o := by
  rw [hentry]; exact lift_correct hlen sim s h o

end Correct

end JVM

namespace JVM

/-! ## Heap eliminators commute with whatever consumes their result -/

theorem Heap.withIArr_map {β γ : Type} (F : β → γ) (h : Heap) (r : Ref) (ok : ElemKind → Bool) (x : β)
    (y : Outcome → β) (k : Nat → ElemKind → Array I32 → β) :
    F (h.withIArr r ok x y k) = h.withIArr r ok (F x) (fun o => F (y o)) (fun a kind d => F (k a kind d)) := by
  unfold Heap.withIArr
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> first | rfl | (rename_i kind data; dsimp only; cases ok kind <;> rfl)

theorem Heap.withLArr_map {β γ : Type} (F : β → γ) (h : Heap) (r : Ref) (dbl : Bool) (x : β)
    (y : Outcome → β) (k : Nat → Array I64 → β) :
    F (h.withLArr r dbl x y k) = h.withLArr r dbl (F x) (fun o => F (y o)) (fun a d => F (k a d)) := by
  unfold Heap.withLArr
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> first | rfl | (rename_i d data; dsimp only; cases decide (d = dbl) <;> rfl)

theorem Heap.withRArr_map {β γ : Type} (F : β → γ) (h : Heap) (r : Ref) (x : β)
    (y : Outcome → β) (k : Nat → Ty → Array Ref → β) :
    F (h.withRArr r x y k) = h.withRArr r (F x) (fun o => F (y o)) (fun a e d => F (k a e d)) := by
  unfold Heap.withRArr
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> rfl

theorem Ref.withAddr_map {β γ : Type} (F : β → γ) (r : Ref) (x : β) (k : Nat → β) :
    F (r.withAddr x k) = r.withAddr (F x) (fun a => F (k a)) := by
  cases r <;> rfl

theorem Heap.withArrLen_map {β γ : Type} (F : β → γ) (h : Heap) (r : Ref) (x : β)
    (y : Outcome → β) (k : Nat → β) :
    F (h.withArrLen r x y k) = h.withArrLen r (F x) (fun o => F (y o)) (fun n => F (k n)) := by
  unfold Heap.withArrLen
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> rfl

theorem Heap.withObj_map {β γ : Type} (F : β → γ) (h : Heap) (r : Ref) (x : β)
    (y : Outcome → β) (k : Nat → Nat → Array Value → β) :
    F (h.withObj r x y k) = h.withObj r (F x) (fun o => F (y o)) (fun a c fs => F (k a c fs)) := by
  unfold Heap.withObj
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> rfl

theorem Heap.withField_map {β γ : Type} (F : β → γ) (h : Heap) (r : Ref) (idx : Nat) (t : RetTy) (x : β)
    (y : Outcome → β) (k : t.Carrier → β) :
    F (h.withField r idx t x y k) = h.withField r idx t (F x) (fun o => F (y o)) (fun v => F (k v)) := by
  unfold Heap.withField
  rw [Heap.withObj_map F]
  congr 1
  funext _ _ fs
  cases t.proj fs[idx]? <;> rfl

theorem Heap.withStatics_map {β γ : Type} (F : β → γ) (h : Heap) (c : Nat)
    (y : Outcome → β) (k : Array Value → β) :
    F (h.withStatics c y k) = h.withStatics c (fun o => F (y o)) (fun vs => F (k vs)) := by
  unfold Heap.withStatics
  cases h.staticsOf? c <;> rfl

theorem Heap.withStatic_map {β γ : Type} (F : β → γ) (h : Heap) (c idx : Nat) (t : RetTy)
    (y : Outcome → β) (k : t.Carrier → β) :
    F (h.withStatic c idx t y k) = h.withStatic c idx t (fun o => F (y o)) (fun v => F (k v)) := by
  unfold Heap.withStatic
  rw [Heap.withStatics_map F]
  congr 1
  funext vs
  cases t.proj vs[idx]? <;> rfl

theorem Heap.withAssignable_map {β γ : Type} (F : β → γ) (h : Heap) (P : Program) (r : Ref) (t : Ty)
    (nullOk : Bool) (y : Outcome → β) (k : Bool → β) :
    F (h.withAssignable P r t nullOk y k) = h.withAssignable P r t nullOk (fun o => F (y o)) (fun b => F (k b)) := by
  unfold Heap.withAssignable
  cases r with
  | null => rfl
  | addr a => dsimp only; cases h.tyOf? a <;> rfl

theorem negOr_map {β γ : Type} (F : β → γ) (onNeg : I32 → β) (ok : Unit → β) :
    ∀ cs : List I32, F (negOr onNeg ok cs) = negOr (fun c => F (onNeg c)) (fun u => F (ok u)) cs := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [negOr]; cases c.slt 0#32 <;> simp [ih]

section Elim
variable (P : Program) (m : Method) (fr : Frame) (kk : Req → Option Outcome) (h : Heap) (r : Ref)

theorem resume_withIArr (ok : ElemKind → Bool) (x : StepResult) (y : Outcome → StepResult)
    (k : Nat → ElemKind → Array I32 → StepResult) :
    (h.withIArr r ok x y k).resume P m fr kk =
      h.withIArr r ok (x.resume P m fr kk) (fun o => (y o).resume P m fr kk)
        (fun a kind d => (k a kind d).resume P m fr kk) :=
  Heap.withIArr_map (fun s => s.resume P m fr kk) h r ok x y k
theorem resume_withLArr (dbl : Bool) (x : StepResult) (y : Outcome → StepResult) (k : Nat → Array I64 → StepResult) :
    (h.withLArr r dbl x y k).resume P m fr kk =
      h.withLArr r dbl (x.resume P m fr kk) (fun o => (y o).resume P m fr kk) (fun a d => (k a d).resume P m fr kk) :=
  Heap.withLArr_map (fun s => s.resume P m fr kk) h r dbl x y k
theorem resume_withRArr (x : StepResult) (y : Outcome → StepResult) (k : Nat → Ty → Array Ref → StepResult) :
    (h.withRArr r x y k).resume P m fr kk =
      h.withRArr r (x.resume P m fr kk) (fun o => (y o).resume P m fr kk) (fun a e d => (k a e d).resume P m fr kk) :=
  Heap.withRArr_map (fun s => s.resume P m fr kk) h r x y k
theorem resume_withAddr (x : StepResult) (k : Nat → StepResult) :
    (r.withAddr x k).resume P m fr kk = r.withAddr (x.resume P m fr kk) (fun a => (k a).resume P m fr kk) :=
  Ref.withAddr_map (fun s => s.resume P m fr kk) r x k
theorem resume_withArrLen (x : StepResult) (y : Outcome → StepResult) (k : Nat → StepResult) :
    (h.withArrLen r x y k).resume P m fr kk =
      h.withArrLen r (x.resume P m fr kk) (fun o => (y o).resume P m fr kk) (fun n => (k n).resume P m fr kk) :=
  Heap.withArrLen_map (fun s => s.resume P m fr kk) h r x y k
theorem resume_withObj (x : StepResult) (y : Outcome → StepResult) (k : Nat → Nat → Array Value → StepResult) :
    (h.withObj r x y k).resume P m fr kk =
      h.withObj r (x.resume P m fr kk) (fun o => (y o).resume P m fr kk) (fun a c fs => (k a c fs).resume P m fr kk) :=
  Heap.withObj_map (fun s => s.resume P m fr kk) h r x y k
theorem resume_withField (idx : Nat) (t : RetTy) (x : StepResult) (y : Outcome → StepResult) (k : t.Carrier → StepResult) :
    (h.withField r idx t x y k).resume P m fr kk =
      h.withField r idx t (x.resume P m fr kk) (fun o => (y o).resume P m fr kk) (fun v => (k v).resume P m fr kk) :=
  Heap.withField_map (fun s => s.resume P m fr kk) h r idx t x y k
theorem resume_withStatics (c : Nat) (y : Outcome → StepResult) (k : Array Value → StepResult) :
    (h.withStatics c y k).resume P m fr kk =
      h.withStatics c (fun o => (y o).resume P m fr kk) (fun vs => (k vs).resume P m fr kk) :=
  Heap.withStatics_map (fun s => s.resume P m fr kk) h c y k
theorem resume_withStatic (c idx : Nat) (t : RetTy) (y : Outcome → StepResult) (k : t.Carrier → StepResult) :
    (h.withStatic c idx t y k).resume P m fr kk =
      h.withStatic c idx t (fun o => (y o).resume P m fr kk) (fun v => (k v).resume P m fr kk) :=
  Heap.withStatic_map (fun s => s.resume P m fr kk) h c idx t y k
theorem resume_withAssignable (t : Ty) (nullOk : Bool) (y : Outcome → StepResult) (k : Bool → StepResult) :
    (h.withAssignable P r t nullOk y k).resume P m fr kk =
      h.withAssignable P r t nullOk (fun o => (y o).resume P m fr kk) (fun b => (k b).resume P m fr kk) :=
  Heap.withAssignable_map (fun s => s.resume P m fr kk) h P r t nullOk y k
theorem resume_negOr (onNeg : I32 → StepResult) (ok : Unit → StepResult) (cs : List I32) :
    (negOr onNeg ok cs).resume P m fr kk =
      negOr (fun c => (onNeg c).resume P m fr kk) (fun u => (ok u).resume P m fr kk) cs :=
  negOr_map (fun s => s.resume P m fr kk) onNeg ok cs

variable {σ : Type} (n : Nat) (conc : σ → Frame)

theorem run_withIArr (ok : ElemKind → Bool) (x : AStep σ) (y : Outcome → AStep σ)
    (k : Nat → ElemKind → Array I32 → AStep σ) :
    (h.withIArr r ok x y k).run P n m conc =
      h.withIArr r ok (x.run P n m conc) (fun o => (y o).run P n m conc)
        (fun a kind d => (k a kind d).run P n m conc) :=
  Heap.withIArr_map (fun s => s.run P n m conc) h r ok x y k
theorem run_withLArr (dbl : Bool) (x : AStep σ) (y : Outcome → AStep σ) (k : Nat → Array I64 → AStep σ) :
    (h.withLArr r dbl x y k).run P n m conc =
      h.withLArr r dbl (x.run P n m conc) (fun o => (y o).run P n m conc) (fun a d => (k a d).run P n m conc) :=
  Heap.withLArr_map (fun s => s.run P n m conc) h r dbl x y k
theorem run_withRArr (x : AStep σ) (y : Outcome → AStep σ) (k : Nat → Ty → Array Ref → AStep σ) :
    (h.withRArr r x y k).run P n m conc =
      h.withRArr r (x.run P n m conc) (fun o => (y o).run P n m conc) (fun a e d => (k a e d).run P n m conc) :=
  Heap.withRArr_map (fun s => s.run P n m conc) h r x y k
theorem run_withAddr (x : AStep σ) (k : Nat → AStep σ) :
    (r.withAddr x k).run P n m conc = r.withAddr (x.run P n m conc) (fun a => (k a).run P n m conc) :=
  Ref.withAddr_map (fun s => s.run P n m conc) r x k
theorem run_withArrLen (x : AStep σ) (y : Outcome → AStep σ) (k : Nat → AStep σ) :
    (h.withArrLen r x y k).run P n m conc =
      h.withArrLen r (x.run P n m conc) (fun o => (y o).run P n m conc) (fun l => (k l).run P n m conc) :=
  Heap.withArrLen_map (fun s => s.run P n m conc) h r x y k
theorem run_withObj (x : AStep σ) (y : Outcome → AStep σ) (k : Nat → Nat → Array Value → AStep σ) :
    (h.withObj r x y k).run P n m conc =
      h.withObj r (x.run P n m conc) (fun o => (y o).run P n m conc) (fun a c fs => (k a c fs).run P n m conc) :=
  Heap.withObj_map (fun s => s.run P n m conc) h r x y k
theorem run_withField (idx : Nat) (t : RetTy) (x : AStep σ) (y : Outcome → AStep σ) (k : t.Carrier → AStep σ) :
    (h.withField r idx t x y k).run P n m conc =
      h.withField r idx t (x.run P n m conc) (fun o => (y o).run P n m conc) (fun v => (k v).run P n m conc) :=
  Heap.withField_map (fun s => s.run P n m conc) h r idx t x y k
theorem run_withStatics (c : Nat) (y : Outcome → AStep σ) (k : Array Value → AStep σ) :
    (h.withStatics c y k).run P n m conc =
      h.withStatics c (fun o => (y o).run P n m conc) (fun vs => (k vs).run P n m conc) :=
  Heap.withStatics_map (fun s => s.run P n m conc) h c y k
theorem run_withStatic (c idx : Nat) (t : RetTy) (y : Outcome → AStep σ) (k : t.Carrier → AStep σ) :
    (h.withStatic c idx t y k).run P n m conc =
      h.withStatic c idx t (fun o => (y o).run P n m conc) (fun v => (k v).run P n m conc) :=
  Heap.withStatic_map (fun s => s.run P n m conc) h c idx t y k
theorem run_withAssignable (t : Ty) (nullOk : Bool) (y : Outcome → AStep σ) (k : Bool → AStep σ) :
    (h.withAssignable P r t nullOk y k).run P n m conc =
      h.withAssignable P r t nullOk (fun o => (y o).run P n m conc) (fun b => (k b).run P n m conc) :=
  Heap.withAssignable_map (fun s => s.run P n m conc) h P r t nullOk y k
theorem run_negOr (onNeg : I32 → AStep σ) (ok : Unit → AStep σ) (cs : List I32) :
    (negOr onNeg ok cs).run P n m conc =
      negOr (fun c => (onNeg c).run P n m conc) (fun u => (ok u).run P n m conc) cs :=
  negOr_map (fun s => s.run P n m conc) onNeg ok cs

end Elim

theorem storeNorm_int (v : I32) : storeNorm .int v = v := rfl
theorem storeNorm_bool (v : I32) : storeNorm .bool v = v &&& 1#32 := rfl
theorem storeNorm_byte (v : I32) : storeNorm .byte v = (v.setWidth 8).signExtend 32 := rfl
theorem storeNorm_char (v : I32) : storeNorm .char v = (v.setWidth 16).setWidth 32 := rfl
theorem storeNorm_short (v : I32) : storeNorm .short v = (v.setWidth 16).signExtend 32 := rfl
theorem storeNorm_float (v : I32) : storeNorm .float v = v := rfl

end JVM
