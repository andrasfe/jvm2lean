/-
  JVM/Lift.lean — generic theory connecting bytecode to its lifted form.

  NOT trusted: everything here is a theorem about `JVM.Semantics`, checked by the kernel.

  A method is lifted to a transition system on typed "block states" `σ`
  (one constructor per basic block, carrying the values of the locals and the
  operand stack as Lean variables).  The converter only has to justify each
  basic block by straight-line symbolic execution (`BlockSim`); the theorem
  `lift_correct` then yields, once and for all, that the bytecode and the
  transition system terminate with exactly the same outcomes.
-/
import JVM.Semantics

namespace JVM

/-! ## Unfolding `execFrom` -/

/-- What `execFrom` does when an instruction issues a call. -/
def callK (P : Program) (n : Nat) (code : Array Instr) (g : Nat) (args : List Value) (ret : RetTy)
    (fr : Frame) (h : Heap) : Option Outcome :=
  callThen (invoke P n g args h) (retK ret fun x h' => execFrom P n code (fr.pushRet ret x) h')

theorem execFrom_zero (P : Program) (code : Array Instr) (fr : Frame) (h : Heap) :
    execFrom P 0 code fr h = none := rfl

theorem execFrom_succ (P : Program) (n : Nat) (code : Array Instr) (fr : Frame) (h : Heap) :
    execFrom P (n+1) code fr h =
      match code[fr.pc]? with
      | none => some .stuck
      | some i => (stepInstr i fr h).resume (execFrom P n code) (callK P n code) := rfl

theorem callK_eq (P : Program) (n : Nat) (code : Array Instr) (g : Nat) (args : List Value) (ret : RetTy)
    (fr : Frame) (h : Heap) :
    callK P n code g args ret fr h =
      callThen (invoke P n g args h) (retK ret fun x h' => execFrom P n code (fr.pushRet ret x) h') := rfl

theorem resume_next (fr : Frame) (h : Heap) k1 k2 : (StepResult.next fr h).resume k1 k2 = k1 fr h := rfl
theorem resume_done (o : Outcome) k1 k2 : (StepResult.done o).resume k1 k2 = some o := rfl
theorem resume_call (m : Nat) (args : List Value) (ret : RetTy) (fr : Frame) (h : Heap) k1 k2 :
    (StepResult.call m args ret fr h).resume k1 k2 = k2 m args ret fr h := rfl

theorem resume_cond (c : Bool) (a b : StepResult) k1 k2 :
    (bif c then a else b).resume k1 k2 = bif c then a.resume k1 k2 else b.resume k1 k2 := by
  cases c <;> rfl

/-! ## Fuel monotonicity and determinism -/

theorem invoke_none (P : Program) (n : Nat) (g : Nat) (args : List Value) (h : Heap) (hg : P g = none) :
    invoke P n g args h = some .stuck := by
  simp only [invoke, hg]

theorem invoke_some (P : Program) (n : Nat) (g : Nat) (args : List Value) (h : Heap) (m : Method)
    (hg : P g = some m) (hn : m.native = false) :
    invoke P n g args h = execFrom P n m.code (entryFrame m args) h := by
  simp only [invoke, hg, hn, Bool.cond_false]

theorem invoke_native (P : Program) (n : Nat) (g : Nat) (args : List Value) (h : Heap) (m : Method)
    (hg : P g = some m) (hn : m.native = true) :
    invoke P n g args h = some (nativeCall m.name args h) := by
  simp only [invoke, hg, hn, Bool.cond_true]

theorem execFrom_mono (P : Program) : ∀ (n : Nat) (code : Array Instr) (fr : Frame) (h : Heap) (o : Outcome),
    execFrom P n code fr h = some o → ∀ k, execFrom P (n + k) code fr h = some o := by
  intro n
  induction n with
  | zero => intro code fr h o hx; rw [execFrom_zero] at hx; cases hx
  | succ n ih =>
    intro code fr h o hx k
    have e : n + 1 + k = (n + k) + 1 := by omega
    rw [e, execFrom_succ]
    rw [execFrom_succ] at hx
    cases hc : code[fr.pc]? with
    | none => rw [hc] at hx; exact hx
    | some i =>
      rw [hc] at hx
      show (stepInstr i fr h).resume (execFrom P (n + k) code) (callK P (n + k) code) = some o
      have hx : (stepInstr i fr h).resume (execFrom P n code) (callK P n code) = some o := hx
      cases hs : stepInstr i fr h with
      | next fr' h' =>
        rw [hs, resume_next] at hx; rw [resume_next]; exact ih _ _ _ _ hx k
      | done o' => rw [hs, resume_done] at hx; rw [resume_done]; exact hx
      | call g args ret fr' h' =>
        rw [hs, resume_call, callK_eq] at hx; rw [resume_call, callK_eq]
        have hinv : ∀ o1, invoke P n g args h' = some o1 → invoke P (n + k) g args h' = some o1 := by
          intro o1 h1
          cases hg : P g with
          | none => rw [invoke_none P _ g args h' hg] at h1 ⊢; exact h1
          | some gm =>
            cases hnat : gm.native with
            | true => rw [invoke_native P _ g args h' gm hg hnat] at h1 ⊢; exact h1
            | false =>
              rw [invoke_some P _ g args h' gm hg hnat] at h1 ⊢
              exact ih _ _ _ _ h1 k
        cases hr : invoke P n g args h' with
        | none => rw [hr] at hx; cases hx
        | some o1 =>
          rw [hr] at hx
          rw [hinv o1 hr]
          cases o1 with
          | returned rv h2 =>
            simp only [callThen, retK] at hx ⊢
            cases hp : ret.proj rv with
            | none => rw [hp] at hx; exact hx
            | some x => rw [hp] at hx; exact ih _ _ _ _ hx k
          | threw e h2 => exact hx
          | unsupported w => exact hx
          | stuck => exact hx

theorem invoke_mono (P : Program) (n : Nat) (g : Nat) (args : List Value) (h : Heap) (o : Outcome)
    (hx : invoke P n g args h = some o) (k : Nat) : invoke P (n + k) g args h = some o := by
  cases hg : P g with
  | none => rw [invoke_none P _ g args h hg] at hx ⊢; exact hx
  | some gm =>
    cases hnat : gm.native with
    | true => rw [invoke_native P _ g args h gm hg hnat] at hx ⊢; exact hx
    | false =>
      rw [invoke_some P _ g args h gm hg hnat] at hx ⊢
      exact execFrom_mono P _ _ _ _ _ hx k

theorem execFrom_mono_le (P : Program) {n m : Nat} {code : Array Instr} {fr : Frame} {h : Heap} {o : Outcome}
    (hx : execFrom P n code fr h = some o) (hle : n ≤ m) : execFrom P m code fr h = some o := by
  have := execFrom_mono P n code fr h o hx (m - n)
  rwa [show n + (m - n) = m by omega] at this

theorem invoke_mono_le (P : Program) {n m : Nat} {g : Nat} {args : List Value} {h : Heap} {o : Outcome}
    (hx : invoke P n g args h = some o) (hle : n ≤ m) : invoke P m g args h = some o := by
  have := invoke_mono P n g args h o hx (m - n)
  rwa [show n + (m - n) = m by omega] at this

/-- The model is deterministic: a run has at most one outcome. -/
theorem Terminates.unique {P : Program} {code : Array Instr} {fr : Frame} {h : Heap} {o₁ o₂ : Outcome}
    (h₁ : Terminates P code fr h o₁) (h₂ : Terminates P code fr h o₂) : o₁ = o₂ := by
  obtain ⟨n₁, e₁⟩ := h₁
  obtain ⟨n₂, e₂⟩ := h₂
  have a := execFrom_mono_le P e₁ (Nat.le_max_left n₁ n₂)
  have b := execFrom_mono_le P e₂ (Nat.le_max_right n₁ n₂)
  rw [a] at b; exact Option.some.inj b

theorem Calls.unique {P : Program} {g : Nat} {args : List Value} {h : Heap} {o₁ o₂ : Outcome}
    (h₁ : Calls P g args h o₁) (h₂ : Calls P g args h o₂) : o₁ = o₂ := by
  obtain ⟨n₁, e₁⟩ := h₁
  obtain ⟨n₂, e₂⟩ := h₂
  have a := invoke_mono_le P e₁ (Nat.le_max_left n₁ n₂)
  have b := invoke_mono_le P e₂ (Nat.le_max_right n₁ n₂)
  rw [a] at b; exact Option.some.inj b

/-! ## The lifted form: a transition system on block states -/

/-- One step of a lifted method from a block state. -/
inductive AStep (σ : Type) where
  /-- The method terminates. -/
  | halt (o : Outcome)
  /-- Control passes to another block. -/
  | jump (s : σ) (h : Heap)
  /-- Call method `g`; on normal return of a value `x` of kind `ret` continue in block state `k x`. -/
  | call (g : Nat) (args : List Value) (h : Heap) (ret : RetTy) (k : ret.Carrier → σ)

/-- How the bytecode continues after a block, given the block's lifted step. -/
def AStep.run {σ : Type} (P : Program) (n : Nat) (code : Array Instr) (conc : σ → Frame) :
    AStep σ → Option Outcome
  | .halt o => some o
  | .jump s h => execFrom P n code (conc s) h
  | .call g args h ret k =>
    callThen (invoke P n g args h) (retK ret fun x h' => execFrom P n code (conc (k x)) h')

theorem run_halt {σ : Type} (P : Program) (n : Nat) (code : Array Instr) (conc : σ → Frame) (o : Outcome) :
    (AStep.halt o : AStep σ).run P n code conc = some o := rfl
theorem run_jump {σ : Type} (P : Program) (n : Nat) (code : Array Instr) (conc : σ → Frame) (s : σ) (h : Heap) :
    (AStep.jump s h).run P n code conc = execFrom P n code (conc s) h := rfl
theorem run_call {σ : Type} (P : Program) (n : Nat) (code : Array Instr) (conc : σ → Frame)
    (g : Nat) (args : List Value) (h : Heap) (ret : RetTy) (k : ret.Carrier → σ) :
    (AStep.call g args h ret k).run P n code conc =
      callThen (invoke P n g args h) (retK ret fun x h' => execFrom P n code (conc (k x)) h') := rfl
theorem run_cond {σ : Type} (P : Program) (n : Nat) (code : Array Instr) (conc : σ → Frame)
    (c : Bool) (a b : AStep σ) :
    (bif c then a else b).run P n code conc = bif c then a.run P n code conc else b.run P n code conc := by
  cases c <;> rfl

/-! ### Heap eliminators commute with the continuation, and reduce on a fresh allocation -/

theorem resume_withIArr (h : Heap) (r : Ref) (ok : ElemKind → Bool) (x y : StepResult)
    (k : Nat → ElemKind → Array I32 → StepResult) k1 k2 :
    (h.withIArr r ok x y k).resume k1 k2 =
      h.withIArr r ok (x.resume k1 k2) (y.resume k1 k2) (fun a kind d => (k a kind d).resume k1 k2) := by
  unfold Heap.withIArr
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> first | rfl | (rename_i kind data; dsimp only; cases ok kind <;> rfl)

theorem resume_withLArr (h : Heap) (r : Ref) (dbl : Bool) (x y : StepResult) (k : Nat → Array I64 → StepResult) k1 k2 :
    (h.withLArr r dbl x y k).resume k1 k2 =
      h.withLArr r dbl (x.resume k1 k2) (y.resume k1 k2) (fun a d => (k a d).resume k1 k2) := by
  unfold Heap.withLArr
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> first | rfl | (rename_i d data; dsimp only; cases decide (d = dbl) <;> rfl)

theorem resume_withArrLen (h : Heap) (r : Ref) (x y : StepResult) (k : Nat → StepResult) k1 k2 :
    (h.withArrLen r x y k).resume k1 k2 =
      h.withArrLen r (x.resume k1 k2) (y.resume k1 k2) (fun n => (k n).resume k1 k2) := by
  unfold Heap.withArrLen
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> rfl

theorem resume_withUninit (h : Heap) (r : Ref) (y : StepResult) (k : Nat → String → StepResult) k1 k2 :
    (h.withUninit r y k).resume k1 k2 =
      h.withUninit r (y.resume k1 k2) (fun a c => (k a c).resume k1 k2) := by
  unfold Heap.withUninit
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> rfl

theorem resume_withExn (h : Heap) (r : Ref) (x y : StepResult) (k : Exn → StepResult) k1 k2 :
    (h.withExn r x y k).resume k1 k2 =
      h.withExn r (x.resume k1 k2) (y.resume k1 k2) (fun e => (k e).resume k1 k2) := by
  unfold Heap.withExn
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> rfl

section RunElim
variable {σ : Type} (P : Program) (n : Nat) (code : Array Instr) (conc : σ → Frame)

theorem run_withIArr (h : Heap) (r : Ref) (ok : ElemKind → Bool) (x y : AStep σ)
    (k : Nat → ElemKind → Array I32 → AStep σ) :
    (h.withIArr r ok x y k).run P n code conc =
      h.withIArr r ok (x.run P n code conc) (y.run P n code conc)
        (fun a kind d => (k a kind d).run P n code conc) := by
  unfold Heap.withIArr
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> first | rfl | (rename_i kind data; dsimp only; cases ok kind <;> rfl)

theorem run_withLArr (h : Heap) (r : Ref) (dbl : Bool) (x y : AStep σ) (k : Nat → Array I64 → AStep σ) :
    (h.withLArr r dbl x y k).run P n code conc =
      h.withLArr r dbl (x.run P n code conc) (y.run P n code conc) (fun a d => (k a d).run P n code conc) := by
  unfold Heap.withLArr
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> first | rfl | (rename_i d data; dsimp only; cases decide (d = dbl) <;> rfl)

theorem run_withArrLen (h : Heap) (r : Ref) (x y : AStep σ) (k : Nat → AStep σ) :
    (h.withArrLen r x y k).run P n code conc =
      h.withArrLen r (x.run P n code conc) (y.run P n code conc) (fun m => (k m).run P n code conc) := by
  unfold Heap.withArrLen
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> rfl

theorem run_withUninit (h : Heap) (r : Ref) (y : AStep σ) (k : Nat → String → AStep σ) :
    (h.withUninit r y k).run P n code conc =
      h.withUninit r (y.run P n code conc) (fun a c => (k a c).run P n code conc) := by
  unfold Heap.withUninit
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> rfl

theorem run_withExn (h : Heap) (r : Ref) (x y : AStep σ) (k : Exn → AStep σ) :
    (h.withExn r x y k).run P n code conc =
      h.withExn r (x.run P n code conc) (y.run P n code conc) (fun e => (k e).run P n code conc) := by
  unfold Heap.withExn
  cases r with
  | null => rfl
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => rfl
    | some o => cases o <;> rfl

end RunElim

/-- A call of a native method terminates at once, with the outcome `nativeCall` gives. -/
theorem Calls.native {P : Program} {g : Nat} {m : Method} (hP : P g = some m) (hnat : m.native = true)
    (args : List Value) (h : Heap) : Calls P g args h (nativeCall m.name args h) :=
  ⟨0, invoke_native P 0 g args h m hP hnat⟩

theorem Heap.get?_alloc_size (h : Heap) (o : HeapObj) : (h.alloc o).get? h.size = some o := by
  simp [Heap.alloc, Heap.get?]

theorem Heap.put_alloc_size (h : Heap) (o o' : HeapObj) : (h.alloc o).put h.size o' = h.alloc o' := by
  show (h.push o).setIfInBounds h.size o' = h.push o'
  cases h with | mk l =>
  simp

/-- `new C` immediately followed by the constructor: the object is the one just allocated. -/
theorem Heap.withUninit_alloc {β : Type} (h : Heap) (c : String) (y : β) (k : Nat → String → β) :
    (h.alloc (.uninit c)).withUninit (.addr h.size) y k = k h.size c := by
  simp only [Heap.withUninit, Heap.get?_alloc_size]

theorem Heap.withExn_alloc {β : Type} (h : Heap) (c : String) (m : Msg) (x y : β) (k : Exn → β) :
    (h.alloc (.exn c m)).withExn (.addr h.size) x y k = k ⟨c, m⟩ := by
  simp only [Heap.withExn, Heap.get?_alloc_size]

theorem storeNorm_int (v : I32) : storeNorm .int v = v := rfl
theorem storeNorm_bool (v : I32) : storeNorm .bool v = v &&& 1#32 := rfl
theorem storeNorm_byte (v : I32) : storeNorm .byte v = (v.setWidth 8).signExtend 32 := rfl
theorem storeNorm_char (v : I32) : storeNorm .char v = (v.setWidth 16).setWidth 32 := rfl
theorem storeNorm_short (v : I32) : storeNorm .short v = (v.setWidth 16).signExtend 32 := rfl
theorem storeNorm_float (v : I32) : storeNorm .float v = v := rfl

/-- The per-method proof obligation: from the concrete frame of block state `s`, the
    bytecode runs `len s` instructions and then continues exactly as `step s` says. -/
def BlockSim {σ : Type} (P : Program) (code : Array Instr) (conc : σ → Frame)
    (step : σ → Heap → AStep σ) (len : σ → Nat) : Prop :=
  ∀ s h n, execFrom P (n + len s) code (conc s) h = (step s h).run P n code conc

/-- Big-step semantics of a lifted method: `AReaches P step s h o` says that from block
    state `s` and heap `h` the method terminates with outcome `o`. -/
inductive AReaches {σ : Type} (P : Program) (step : σ → Heap → AStep σ) : σ → Heap → Outcome → Prop where
  | halt {s h o} : step s h = .halt o → AReaches P step s h o
  | jump {s h s' h' o} : step s h = .jump s' h' → AReaches P step s' h' o → AReaches P step s h o
  | callRet {s h g args h1 ret k rv h2 x o} : step s h = .call g args h1 ret k →
      Calls P g args h1 (.returned rv h2) → ret.proj rv = some x → AReaches P step (k x) h2 o →
      AReaches P step s h o
  | callBad {s h g args h1 ret k rv h2} : step s h = .call g args h1 ret k →
      Calls P g args h1 (.returned rv h2) → ret.proj rv = none → AReaches P step s h .stuck
  | callExit {s h g args h1 ret k o} : step s h = .call g args h1 ret k →
      Calls P g args h1 o → (∀ rv h2, o ≠ .returned rv h2) → AReaches P step s h o

section Correct
variable {σ : Type} {P : Program} {code : Array Instr} {conc : σ → Frame}
  {step : σ → Heap → AStep σ} {len : σ → Nat}

theorem lift_sound (hlen : ∀ s, 0 < len s) (sim : BlockSim P code conc step len) :
    ∀ (N : Nat) (s : σ) (h : Heap) (o : Outcome),
      execFrom P N code (conc s) h = some o → AReaches P step s h o := by
  intro N
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro s h o hx
    -- with `len s` more fuel the block has certainly been left
    have hbig : (step s h).run P N code conc = some o := by
      rw [← sim s h N]; exact execFrom_mono P _ _ _ _ _ hx _
    -- with exactly `len s` fuel nothing after the block can run
    have hzero : N < len s → (step s h).run P 0 code conc = some o := by
      intro hlt
      rw [← sim s h 0, Nat.zero_add]; exact execFrom_mono_le P hx (Nat.le_of_lt hlt)
    cases hs : step s h with
    | halt o' =>
      rw [hs, run_halt] at hbig
      cases hbig; exact .halt hs
    | jump s' h' =>
      by_cases hlt : N < len s
      · have := hzero hlt; rw [hs, run_jump, execFrom_zero] at this; cases this
      · have hsim := sim s h (N - len s)
        rw [show N - len s + len s = N by omega, hx, hs, run_jump] at hsim
        exact .jump hs (ih (N - len s) (by have := hlen s; omega) _ _ _ hsim.symm)
    | call g args h1 ret k =>
      -- the fuel left after the block (none if the block itself did not fit)
      have key : ∀ M, (step s h).run P M code conc = some o →
          (∀ s' h', execFrom P M code (conc s') h' = some o → AReaches P step s' h' o) →
          AReaches P step s h o := by
        intro M hrun hrest
        rw [hs, run_call] at hrun
        cases hi : invoke P M g args h1 with
        | none => rw [hi] at hrun; simp only [callThen] at hrun; cases hrun
        | some o1 =>
          rw [hi] at hrun
          have hcalls : Calls P g args h1 o1 := ⟨_, hi⟩
          cases o1 with
          | returned rv h2 =>
            simp only [callThen, retK] at hrun
            cases hp : ret.proj rv with
            | none => rw [hp] at hrun; cases hrun; exact .callBad hs hcalls hp
            | some x => rw [hp] at hrun; exact .callRet hs hcalls hp (hrest _ _ hrun)
          | threw e h2 =>
            simp only [callThen] at hrun; cases hrun
            exact .callExit hs hcalls (by intro rv h2 hh; cases hh)
          | unsupported w =>
            simp only [callThen] at hrun; cases hrun
            exact .callExit hs hcalls (by intro rv h2 hh; cases hh)
          | stuck =>
            simp only [callThen] at hrun; cases hrun
            exact .callExit hs hcalls (by intro rv h2 hh; cases hh)
      by_cases hlt : N < len s
      · exact key 0 (hzero hlt) (by intro s' h' hh; rw [execFrom_zero] at hh; cases hh)
      · have hsim := sim s h (N - len s)
        rw [show N - len s + len s = N by omega, hx] at hsim
        exact key (N - len s) hsim.symm (fun s' h' hh => ih (N - len s) (by have := hlen s; omega) _ _ _ hh)

theorem lift_complete (sim : BlockSim P code conc step len) :
    ∀ (s : σ) (h : Heap) (o : Outcome), AReaches P step s h o → Terminates P code (conc s) h o := by
  intro s h o hr
  induction hr with
  | @halt s h o hs => exact ⟨0 + len s, by rw [sim, hs, run_halt]⟩
  | @jump s h s' h' o hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + len s, by rw [sim, hs, run_jump]; exact hn⟩
  | @callRet s h g args h1 ret k rv h2 x o hs hc hp _ ih =>
    obtain ⟨n1, hn1⟩ := hc
    obtain ⟨n2, hn2⟩ := ih
    refine ⟨n1 + n2 + len s, ?_⟩
    rw [sim, hs, run_call, invoke_mono P _ _ _ _ _ hn1 n2]
    simp only [callThen, retK, hp]
    exact execFrom_mono_le P hn2 (by omega)
  | @callBad s h g args h1 ret k rv h2 hs hc hp =>
    obtain ⟨n1, hn1⟩ := hc
    refine ⟨n1 + len s, ?_⟩
    rw [sim, hs, run_call, hn1]
    simp only [callThen, retK, hp]
  | @callExit s h g args h1 ret k o hs hc hne =>
    obtain ⟨n1, hn1⟩ := hc
    refine ⟨n1 + len s, ?_⟩
    rw [sim, hs, run_call, hn1]
    cases o with
    | returned rv h2 => exact absurd rfl (hne rv h2)
    | threw e h2 => rfl
    | unsupported w => rfl
    | stuck => rfl

/-- **Lifting theorem.** If every block is simulated (`BlockSim`), the bytecode started in the
    concrete frame of a block state terminates with outcome `o` iff the lifted transition
    system does. -/
theorem lift_correct (hlen : ∀ s, 0 < len s) (sim : BlockSim P code conc step len)
    (s : σ) (h : Heap) (o : Outcome) :
    Terminates P code (conc s) h o ↔ AReaches P step s h o :=
  ⟨fun ⟨N, hx⟩ => lift_sound hlen sim N s h o hx, lift_complete sim s h o⟩

/-- The same, phrased for a call of the method from outside. -/
theorem lift_calls (hlen : ∀ s, 0 < len s) (sim : BlockSim P code conc step len)
    {g : Nat} {m : Method} (hP : P g = some m) (hnat : m.native = false) (hcode : m.code = code)
    {args : List Value} {s : σ} (hentry : entryFrame m args = conc s) (h : Heap) (o : Outcome) :
    Calls P g args h o ↔ AReaches P step s h o := by
  rw [← lift_correct hlen sim s h o]
  simp only [Calls, Terminates, invoke_some P _ g args h m hP hnat, hcode, hentry]

end Correct

end JVM
