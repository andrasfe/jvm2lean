/-
  audit — kernel-level check that nothing in this project rests on `sorry`, a declared
  `axiom`, or `native_decide`.

    lake exe audit <out-file> <root module> [<root module> ...]

  It loads the compiled environment, walks every constant defined in the project's own
  modules (JVM, Gen, Specs, Run) together with everything those constants refer to, and
  collects the axioms that are reachable.  The only axioms allowed are the three that
  Lean's standard library itself uses:

      propext, Quot.sound, Classical.choice

  `sorry` shows up as `sorryAx`, `native_decide` as an auxiliary axiom
  (`<decl>._native.native_decide.ax_*`; `Lean.ofReduceBool` in older toolchains), and a user
  `axiom` as itself — all rejected, because anything outside the list above is.  The names of all theorems are written to
  <out-file> so that the evidence checker can match them against the claim registry.
-/
import Lean
open Lean

def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def ownModule (m : Name) : Bool :=
  [`JVM, `Gen, `Specs, `Run].any (·.isPrefixOf m)

structure St where
  visited : NameSet := {}
  axioms : NameSet := {}

partial def collect (env : Environment) (c : Name) : StateM St Unit := do
  if (← get).visited.contains c then return
  modify fun s => { s with visited := s.visited.insert c }
  let expr (e : Expr) : StateM St Unit := e.getUsedConstants.forM (collect env)
  match env.find? c with
  | some (.axiomInfo _) => modify fun s => { s with axioms := s.axioms.insert c }
  | some (.defnInfo v) => expr v.type *> expr v.value
  | some (.thmInfo v) => expr v.type *> expr v.value
  | some (.opaqueInfo v) => expr v.type *> expr v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => expr v.type
  | some (.recInfo v) => expr v.type *> v.rules.forM (fun r => expr r.rhs)
  | some (.inductInfo v) => expr v.type *> v.ctors.forM (collect env)
  | none => pure ()

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | outFile :: roots@(_ :: _) =>
    initSearchPath (← findSysroot)
    let env ← importModules (roots.toArray.map fun r => { module := r.toName }) {} (trustLevel := 0)
    -- constants defined in the project's own modules
    let mut own : Array (Name × ConstantInfo) := #[]
    for (n, info) in env.constants.map₁.toList do
      match env.getModuleIdxFor? n with
      | some idx => if ownModule env.header.moduleNames[idx.toNat]! then own := own.push (n, info)
      | none => pure ()
    let mut st : St := {}
    for (n, _) in own do
      st := (collect env n |>.run st).2
    let used := st.axioms.toList
    let forbidden := used.filter (fun a => !allowedAxioms.contains a)
    -- user-visible theorems (auxiliary declarations such as `foo._proof_1` are audited but not listed)
    let theorems := own.filterMap fun (n, info) =>
      match info with
      | .thmInfo _ => if n.isInternalDetail then none else some n
      | _ => none
    let sorted := (theorems.map toString).qsort (· < ·)
    IO.FS.writeFile outFile (String.intercalate "\n" sorted.toList ++ "\n")
    IO.println s!"audit: {own.size} constants in project modules, {theorems.size} theorems"
    IO.println s!"audit: axioms reachable: {used.map toString |>.toArray.qsort (· < ·)}"
    if forbidden.isEmpty then
      IO.println "audit: OK — only propext / Quot.sound / Classical.choice are used"
      return 0
    else
      IO.eprintln s!"audit: FORBIDDEN axioms reachable: {forbidden}"
      -- pinpoint the offending declarations
      for (n, info) in own do
        if info matches .thmInfo _ then
          let s := (collect env n |>.run {}).2
          let bad := s.axioms.toList.filter (fun a => !allowedAxioms.contains a)
          unless bad.isEmpty do IO.eprintln s!"  {n} depends on {bad}"
      return 1
  | _ =>
    IO.eprintln "usage: audit <out-file> <root module> ..."
    return 2
