/-
  Run/Fast.lean — the store instructions without copying, for the test interpreter.

  NOT trusted.  `JVM.stepInstr` writes an array element or a field as "take the array out of
  the heap object, change it, put a new object in its place".  Compiled, that copies the whole
  array on every store, because the heap still refers to the array while it is changed (a
  loop that fills an array of n elements costs n² steps).  The functions here change the
  object in its place (`Array.modify`); `stepFast_eq` proves that the result is the same, so
  the interpreter that the differential tests run (`Run/Text.lean`) still executes exactly
  `JVM.stepInstr`.
-/
import JVM.Exec
import JVM.Steps
import JVM.Threads

set_option linter.unusedSimpArgs false

namespace JVM

/-- `modify` is `set` of the changed element. -/
theorem Array.modify_eq_set {α : Type} (xs : Array α) (a : Nat) (f : α → α) (o : α) (ho : xs[a]? = some o) :
    xs.modify a f = xs.setIfInBounds a (f o) := by
  have hlt : a < xs.size := by
    rcases Nat.lt_or_ge a xs.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at ho; cases ho
  have hx : xs[a] = o := by
    rw [Array.getElem?_eq_getElem hlt] at ho; exact Option.some.inj ho
  apply Array.ext
  · simp
  · intro i h1 h2
    by_cases hia : a = i
    · subst hia; simp [Array.getElem_modify, hx]
    · rw [Array.getElem_modify]
      simp only [hia, ↓reduceIte]
      first
        | exact (Array.getElem_setIfInBounds_ne _ _ hia).symm
        | simp [Array.setIfInBounds, hlt, Array.getElem_set, hia]

namespace Heap

/-- The heap with the object at `a` replaced by `f` of it. -/
def modifyObj (h : Heap) (a : Nat) (f : HeapObj → HeapObj) : Heap := { h with objs := h.objs.modify a f }

theorem modifyObj_eq (h : Heap) (a : Nat) (f : HeapObj → HeapObj) (o : HeapObj) (ho : h.get? a = some o) :
    h.modifyObj a f = h.put a (f o) := by
  unfold modifyObj put
  rw [Array.modify_eq_set h.objs a f o ho]

end Heap

/-- What a store needs to know about an `int`-like array before it writes: its kind and length. -/
inductive ArrInfo (κ : Type) where
  | bad (o : Outcome)
  | ok (kind : κ) (size : Nat)

def iarrInfo (h : Heap) (a : Nat) (ok : ElemKind → Bool) : ArrInfo ElemKind :=
  match h.get? a with
  | some (.iarr k data) => bif ok k then .ok k data.size else .bad .stuck
  | o => .bad (badObj o)

def larrInfo (h : Heap) (a : Nat) (dbl : Bool) : ArrInfo Unit :=
  match h.get? a with
  | some (.larr d data) => bif decide (d = dbl) then .ok () data.size else .bad .stuck
  | o => .bad (badObj o)

def rarrInfo (h : Heap) (a : Nat) : ArrInfo Ty :=
  match h.get? a with
  | some (.rarr e data) => .ok e data.size
  | o => .bad (badObj o)

def setI (i : Nat) (v : I32) : HeapObj → HeapObj
  | .iarr k d => .iarr k (d.setIfInBounds i v)
  | o => o

def setL (i : Nat) (v : I64) : HeapObj → HeapObj
  | .larr dbl d => .larr dbl (d.setIfInBounds i v)
  | o => o

def setR (i : Nat) (v : Ref) : HeapObj → HeapObj
  | .rarr e d => .rarr e (d.setIfInBounds i v)
  | o => o

def setF (i : Nat) (v : Value) : HeapObj → HeapObj
  | .obj c fs => .obj c (fs.setIfInBounds i v)
  | o => o

/-- `Heap.newStringUnits`, reading the sizes before the heap is extended (compiled, the model's
    definition extends the heap while it still needs the old one, which copies it). -/
def newStringUnitsFast (h : Heap) (units : List Nat) : Nat × Heap :=
  let n := h.size
  let h1 := h.alloc (.iarr .byte (strBytes units))
  let m := h1.size
  (m, h1.alloc (.obj Cls.string #[.ref (.addr n), .int (strCoder units), .int 0#32, .int 0#32]))

theorem newStringUnitsFast_eq (h : Heap) (units : List Nat) : newStringUnitsFast h units = h.newStringUnits units := rfl

def internFast (h : Heap) (s : String) : Nat × Heap :=
  let units := utf16 s
  match h.strings.lookup units with
  | some a => (a, h)
  | none =>
    let p := newStringUnitsFast h units
    (p.1, { p.2 with strings := (units, p.1) :: p.2.strings })

theorem internFast_eq (h : Heap) (s : String) : internFast h s = h.intern s := by
  unfold internFast Heap.intern Heap.internUnits
  simp only [newStringUnitsFast_eq]
  first | rfl | (cases List.lookup (utf16 s) h.strings <;> rfl)

/-- Whether the reference may be stored in an array of `e` (the check of `aastore`), as a value. -/
def storable (h : Heap) (P : Program) (v : Ref) (e : Ty) : Except Outcome Bool :=
  h.withAssignable P v e true (fun o => .error o) (fun ok => .ok ok)

/-- `arrStore` in place. -/
def arrStoreFast (ok : ElemKind → Bool) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .int v :: .int i :: .ref (.addr a) :: st =>
    (match iarrInfo h a ok with
     | .bad o => .done o
     | .ok k size =>
       bif inBounds i size then .next (fr.advance st) (h.modifyObj a (setI i.toNat (storeNorm k v)))
       else .sys .arrayIndex (aioobeMsg i size) h)
  | _ => arrStore ok fr h

theorem arrStoreFast_eq (ok : ElemKind → Bool) (fr : Frame) (h : Heap) : arrStoreFast ok fr h = arrStore ok fr h := by
  unfold arrStoreFast
  split
  · rename_i v i a st hs
    simp only [arrStore, hs, Heap.withIArr, iarrInfo]
    cases hg : h.get? a with
    | none => rfl
    | some o =>
      cases o <;> try rfl
      rename_i k data
      simp only
      cases ok k <;> (try simp only [Bool.cond_true, Bool.cond_false, decide_true, decide_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq]) <;>
        cases inBounds i data.size <;> first | rfl | (rw [Heap.modifyObj_eq h a _ _ hg]; rfl)
  · rfl

/-- The step of an instruction, with the stores in place. -/
def stepFast (P : Program) (i : Instr) (fr : Frame) (h : Heap) : StepResult :=
  match i with
  | .iastore => arrStoreFast isIntKind fr h
  | .bastore => arrStoreFast isByteKind fr h
  | .castore => arrStoreFast isCharKind fr h
  | .sastore => arrStoreFast isShortKind fr h
  | .lastore =>
    (match fr.stack with
     | .long v :: .int i :: .ref (.addr a) :: st =>
       (match larrInfo h a false with
        | .bad o => .done o
        | .ok _ size =>
          bif inBounds i size then .next (fr.advance st) (h.modifyObj a (setL i.toNat v))
          else .sys .arrayIndex (aioobeMsg i size) h)
     | _ => stepInstr P .lastore fr h)
  | .dastore =>
    (match fr.stack with
     | .double v :: .int i :: .ref (.addr a) :: st =>
       (match larrInfo h a true with
        | .bad o => .done o
        | .ok _ size =>
          bif inBounds i size then .next (fr.advance st) (h.modifyObj a (setL i.toNat v))
          else .sys .arrayIndex (aioobeMsg i size) h)
     | _ => stepInstr P .dastore fr h)
  | .fastore =>
    (match fr.stack with
     | .float v :: .int i :: .ref (.addr a) :: st =>
       (match iarrInfo h a isFloatKind with
        | .bad o => .done o
        | .ok _ size =>
          bif inBounds i size then .next (fr.advance st) (h.modifyObj a (setI i.toNat v))
          else .sys .arrayIndex (aioobeMsg i size) h)
     | _ => stepInstr P .fastore fr h)
  | .aastore =>
    (match fr.stack with
     | .ref v :: .int i :: .ref (.addr a) :: st =>
       (match rarrInfo h a with
        | .bad o => .done o
        | .ok e size =>
          bif inBounds i size then
            (match storable h P v e with
             | .error o => .done o
             | .ok true => .next (fr.advance st) (h.modifyObj a (setR i.toNat v))
             | .ok false => .sys .arrayStore (h.storeMsgAt P v) h)
          else .sys .arrayIndex (aioobeMsg i size) h)
     | _ => stepInstr P .aastore fr h)
  | .ldc_str s =>
    let r := internFast h s
    .next (fr.advance (.ref (.addr r.1) :: fr.stack)) r.2
  | .putfield idx t =>
    (match fr.stack with
     | v :: .ref (.addr a) :: st =>
       (match t.store v, h.get? a with
        | some v', some (.obj _ _) => .next (fr.advance st) (h.modifyObj a (setF idx v'))
        | _, _ => stepInstr P (.putfield idx t) fr h)
     | _ => stepInstr P (.putfield idx t) fr h)
  | i => stepInstr P i fr h

theorem stepFast_eq (P : Program) (i : Instr) (fr : Frame) (h : Heap) : stepFast P i fr h = stepInstr P i fr h := by
  cases i
  case iastore => simp only [stepFast, stepInstr, arrStoreFast_eq]
  case bastore => simp only [stepFast, stepInstr, arrStoreFast_eq]
  case castore => simp only [stepFast, stepInstr, arrStoreFast_eq]
  case sastore => simp only [stepFast, stepInstr, arrStoreFast_eq]
  case lastore =>
    simp only [stepFast]
    split
    · rename_i v i a st hs
      simp only [stepInstr, hs, Heap.withLArr, larrInfo]
      cases hg : h.get? a with
      | none => rfl
      | some o =>
        cases o <;> try rfl
        rename_i d data
        simp only
        cases d <;> (try simp only [Bool.cond_true, Bool.cond_false, decide_true, decide_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq]) <;>
        cases inBounds i data.size <;> first | rfl | (rw [Heap.modifyObj_eq h a _ _ hg]; rfl)
    · rfl
  case dastore =>
    simp only [stepFast]
    split
    · rename_i v i a st hs
      simp only [stepInstr, hs, Heap.withLArr, larrInfo]
      cases hg : h.get? a with
      | none => rfl
      | some o =>
        cases o <;> try rfl
        rename_i d data
        simp only
        cases d <;> (try simp only [Bool.cond_true, Bool.cond_false, decide_true, decide_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq]) <;>
        cases inBounds i data.size <;> first | rfl | (rw [Heap.modifyObj_eq h a _ _ hg]; rfl)
    · rfl
  case fastore =>
    simp only [stepFast]
    split
    · rename_i v i a st hs
      simp only [stepInstr, hs, Heap.withIArr, iarrInfo]
      cases hg : h.get? a with
      | none => rfl
      | some o =>
        cases o <;> try rfl
        rename_i k data
        simp only
        cases isFloatKind k <;> (try simp only [Bool.cond_true, Bool.cond_false, decide_true, decide_false, eq_self, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq]) <;>
        cases inBounds i data.size <;> first | rfl | (rw [Heap.modifyObj_eq h a _ _ hg]; rfl)
    · rfl
  case aastore =>
    simp only [stepFast]
    split
    · rename_i v i a st hs
      simp only [stepInstr, hs, Heap.withRArr, rarrInfo]
      cases hg : h.get? a with
      | none => rfl
      | some o =>
        cases o <;> try rfl
        rename_i e data
        simp only
        cases inBounds i data.size
        · rfl
        · simp only [Bool.cond_true, Heap.withAssignable, storable]
          cases v with
          | null => simp only; rw [Heap.modifyObj_eq h a _ _ hg]; rfl
          | addr b =>
            simp only
            cases h.tyOf? b with
            | none => rfl
            | some s => simp only; cases P.subTy s e <;> first | rfl | (rw [Heap.modifyObj_eq h a _ _ hg]; rfl)
    · rfl
  case ldc_str s => simp only [stepFast, stepInstr, internFast_eq]
  case putfield idx t =>
    simp only [stepFast]
    split
    · rename_i v a st hs
      split
      · rename_i v' c fs hv hg
        simp only [stepInstr, hs, hv, Heap.withObj, hg]
        rw [Heap.modifyObj_eq h a _ _ hg]
        rfl
      · rfl
    · rfl
  all_goals rfl

/-- `execStep` with the stores in place. -/
def execFast (P : Program) (k : Req → Option Outcome) (m : Method) (fr : Frame) (h : Heap) : Option Outcome :=
  match m.code[fr.pc]? with
  | none => some .stuck
  | some i => (stepFast P i fr h).resume P m fr k

theorem execFast_eq (P : Program) (k : Req → Option Outcome) (m : Method) (fr : Frame) (h : Heap) :
    execFast P k m fr h = execStep P k m fr h := by
  unfold execFast execStep
  cases m.code[fr.pc]? with
  | none => rfl
  | some i => simp only [stepFast_eq]

/-- `JVM.run` with the stores in place. -/
def runFast (P : Program) : Nat → Req → Option Outcome
  | 0, _ => none
  | n+1, .exec m fr h => execFast P (runFast P n) m fr h
  | n+1, .invoke t args h => invokeStep P (runFast P n) t args h
  | n+1, .init c h => initStep P (runFast P n) c h
  | n+1, .sys e msg h => sysStep P (runFast P n) e msg h

/-- `stepNext` with the stores in place (for the machine with threads). -/
def stepNextFast (P : Program) : Req → Next
  | .exec m fr h =>
    (match m.code[fr.pc]? with
     | none => .done .stuck
     | some i => (stepFast P i fr h).toNext P m fr)
  | r => stepNext P r

theorem stepNextFast_eq (P : Program) (r : Req) : stepNextFast P r = stepNext P r := by
  cases r with
  | exec m fr h =>
    simp only [stepNextFast, stepNext, execNext]
    cases m.code[fr.pc]? with
    | none => rfl
    | some i => simp only [stepFast_eq]
  | invoke t args h => rfl
  | init c h => rfl
  | sys e msg h => rfl

/-- The fast interpreter is the model. -/
theorem runFast_eq (P : Program) (n : Nat) : runFast P n = run P n := by
  induction n with
  | zero => funext r; rfl
  | succ n ih =>
    funext r
    cases r with
    | exec m fr h => simp only [runFast, run, ih, execFast_eq]
    | invoke t args h => simp only [runFast, run, ih]
    | init c h => simp only [runFast, run, ih]
    | sys e msg h => simp only [runFast, run, ih]

/-! ### The machine with threads

`Config.run1` takes the step of a request in the heap of the configuration.  Taken literally
the configuration still refers to that heap while the step runs, so that the step's in-place
stores find the heap shared and copy it.  `run1Fast` takes the heap out of the configuration
first; it is the same function, because `Config.after` does not look at the heap of the
configuration it is given. -/

theorem Config.after_heap (c : Config) (h' : Heap) (nx : Next) (site : Option Site) :
    ({ c with heap := h' }).after nx site = c.after nx site := by
  cases nx with
  | done o =>
    cases o <;> simp only [Config.after, Config.modifyThread, Config.setThread, Config.withHeapOf] <;> split <;> rfl
  | sub r k => simp only [Config.after, Config.modifyThread, Config.setThread]; split <;> rfl
  | tail r => simp only [Config.after, Config.modifyThread, Config.setThread]; split <;> rfl

/-- `Config.run1 (stepNext P)` with the fast steps, the heap taken out of the configuration
    while the step is taken. -/
def run1Fast (P : Program) (c : Config) (r : Req) (site : Option Site) : Stepped :=
  let h := c.heap
  ({ c with heap := {} }).after (stepNextFast P (r.setHeap h)) site

theorem run1Fast_eq (P : Program) : run1Fast P = Config.run1 (stepNext P) := by
  funext c r site
  simp only [run1Fast, Config.run1, stepNextFast_eq, Config.after_heap]

end JVM
