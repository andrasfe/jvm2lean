/-
  JVM/Closed.lean — closed forms for loop-free methods.

  NOT trusted.  A method whose blocks form a DAG and whose callees have closed forms
  denotes a plain total function `fn : args → Heap → Outcome`.  The converter prints
  that function next to the lifted transition system; the lemmas here let it justify
  it block by block with a proof term that mirrors the shape of the lifted code.
-/
import JVM.Lift

namespace JVM

/-- Continue with the value a call returned; any other outcome of the call is the outcome. -/
def Outcome.andThen (o : Outcome) (ret : RetTy) (k : ret.Carrier → Heap → Outcome) : Outcome :=
  match o with
  | .returned rv h =>
    match ret.proj rv with
    | some x => k x h
    | none => .stuck
  | o => o

section
variable {σ : Type} {P : Program} {step : σ → Heap → AStep σ}

/-- `AStep.Reaches P step a o`: carrying out the lifted step result `a` ends in outcome `o`. -/
inductive AStep.Reaches (P : Program) (step : σ → Heap → AStep σ) : AStep σ → Outcome → Prop where
  | halt {o} : AStep.Reaches P step (.halt o) o
  | jump {s h o} : AReaches P step s h o → AStep.Reaches P step (.jump s h) o
  | call {g args h1 ret k o1} {kout : ret.Carrier → Heap → Outcome} :
      Calls P g args h1 o1 → (∀ x h2, AReaches P step (k x) h2 (kout x h2)) →
      AStep.Reaches P step (.call g args h1 ret k) (o1.andThen ret kout)

theorem AReaches.of_step {s : σ} {h : Heap} {o : Outcome}
    (hr : AStep.Reaches P step (step s h) o) : AReaches P step s h o := by
  generalize hs : step s h = a at hr
  cases hr with
  | halt => exact .halt hs
  | jump hj => exact .jump hs hj
  | @call g args h1 ret k o1 kout hc hk =>
    cases o1 with
    | returned rv h2 =>
      cases hp : ret.proj rv with
      | none => simp only [Outcome.andThen, hp]; exact .callBad hs hc hp
      | some x => simp only [Outcome.andThen, hp]; exact .callRet hs hc hp (hk x h2)
    | threw e h2 => exact .callExit hs hc (by intro rv h2 hh; cases hh)
    | unsupported w => exact .callExit hs hc (by intro rv h2 hh; cases hh)
    | stuck => exact .callExit hs hc (by intro rv h2 hh; cases hh)
    | exited st h2 => exact .callExit hs hc (by intro rv h2 hh; cases hh)

namespace AStep.Reaches

theorem cond {c : Bool} {a b : AStep σ} {oa ob : Outcome}
    (ha : AStep.Reaches P step a oa) (hb : AStep.Reaches P step b ob) :
    AStep.Reaches P step (bif c then a else b) (bif c then oa else ob) := by
  cases c
  · exact hb
  · exact ha

theorem withIArr {h : Heap} {r : Ref} {ok : ElemKind → Bool} {x y : AStep σ}
    {k : Nat → ElemKind → Array I32 → AStep σ} {ox oy : Outcome} {ko : Nat → ElemKind → Array I32 → Outcome}
    (hx : AStep.Reaches P step x ox) (hy : AStep.Reaches P step y oy)
    (hk : ∀ a kind d, AStep.Reaches P step (k a kind d) (ko a kind d)) :
    AStep.Reaches P step (h.withIArr r ok x y k) (h.withIArr r ok ox oy ko) := by
  unfold Heap.withIArr
  cases r with
  | null => exact hx
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => exact hy
    | some o =>
      cases o with
      | iarr kind data => dsimp only; cases ok kind; exact hy; exact hk a kind data
      | larr d data => exact hy
      | uninit c => exact hy
      | exn c m => exact hy

theorem withLArr {h : Heap} {r : Ref} {dbl : Bool} {x y : AStep σ} {k : Nat → Array I64 → AStep σ}
    {ox oy : Outcome} {ko : Nat → Array I64 → Outcome}
    (hx : AStep.Reaches P step x ox) (hy : AStep.Reaches P step y oy)
    (hk : ∀ a d, AStep.Reaches P step (k a d) (ko a d)) :
    AStep.Reaches P step (h.withLArr r dbl x y k) (h.withLArr r dbl ox oy ko) := by
  unfold Heap.withLArr
  cases r with
  | null => exact hx
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => exact hy
    | some o =>
      cases o with
      | iarr kind data => exact hy
      | larr d data => dsimp only; cases decide (d = dbl); exact hy; exact hk a data
      | uninit c => exact hy
      | exn c m => exact hy

theorem withArrLen {h : Heap} {r : Ref} {x y : AStep σ} {k : Nat → AStep σ}
    {ox oy : Outcome} {ko : Nat → Outcome}
    (hx : AStep.Reaches P step x ox) (hy : AStep.Reaches P step y oy)
    (hk : ∀ n, AStep.Reaches P step (k n) (ko n)) :
    AStep.Reaches P step (h.withArrLen r x y k) (h.withArrLen r ox oy ko) := by
  unfold Heap.withArrLen
  cases r with
  | null => exact hx
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => exact hy
    | some o =>
      cases o with
      | iarr kind data => exact hk data.size
      | larr d data => exact hk data.size
      | uninit c => exact hy
      | exn c m => exact hy

theorem withUninit {h : Heap} {r : Ref} {y : AStep σ} {k : Nat → String → AStep σ}
    {oy : Outcome} {ko : Nat → String → Outcome}
    (hy : AStep.Reaches P step y oy) (hk : ∀ a c, AStep.Reaches P step (k a c) (ko a c)) :
    AStep.Reaches P step (h.withUninit r y k) (h.withUninit r oy ko) := by
  unfold Heap.withUninit
  cases r with
  | null => exact hy
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => exact hy
    | some o =>
      cases o with
      | iarr kind data => exact hy
      | larr d data => exact hy
      | uninit c => exact hk a c
      | exn c m => exact hy

theorem withExn {h : Heap} {r : Ref} {x y : AStep σ} {k : Exn → AStep σ}
    {ox oy : Outcome} {ko : Exn → Outcome}
    (hx : AStep.Reaches P step x ox) (hy : AStep.Reaches P step y oy)
    (hk : ∀ e, AStep.Reaches P step (k e) (ko e)) :
    AStep.Reaches P step (h.withExn r x y k) (h.withExn r ox oy ko) := by
  unfold Heap.withExn
  cases r with
  | null => exact hx
  | addr a =>
    dsimp only
    generalize h.get? a = g
    cases g with
    | none => exact hy
    | some o =>
      cases o with
      | iarr kind data => exact hy
      | larr d data => exact hy
      | uninit c => exact hy
      | exn c m => exact hk ⟨c, m⟩

end AStep.Reaches
end

end JVM
