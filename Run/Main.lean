/-
  jvmrun — run test cases through the Lean JVM model.
    jvmrun <program.ir> <cases.txt> [settings]     prints one outcome line per case

  `settings` is what the harness recorded of the JVM's start-up (system properties).  Each
  case starts in the state the program's boot method leaves.  What the JVM specification
  leaves open (the clock, identity hash codes, ...) is answered pseudo-randomly; a case that
  asked for any of it is run with two different sets of answers and printed as `envdep`
  when the outcomes differ.
-/
import Run.Text
open JVM JVM.Text

def main (args : List String) : IO UInt32 := do
  match args with
  | progFile :: casesFile :: rest =>
    let progText ← IO.FS.readFile progFile
    let casesText ← IO.FS.readFile casesFile
    let settingsText ← match rest with
      | f :: _ => IO.FS.readFile f
      | [] => pure ""
    match parseProgram progText, parseCasesFile casesText, parseSettings settingsText with
    | .ok prog, .ok cases, .ok settings =>
      let trace := (← IO.getEnv "JVMRUN_TRACE").isSome
      let mut envs : List TestEnv := []
      -- JVMRUN_SEEDS (a debugging aid): the test environments to use, e.g. "2" or "1 3"
      let seedVar ← IO.getEnv "JVMRUN_SEEDS"
      let seeds : List Nat := match seedVar with
        | some v => ((v.splitOn " ").filterMap String.toNat?).reverse
        | none => [3, 2, 1]
      for seed in seeds do
        let env := settings.env seed
        let P := prog.program env
        if (← IO.getEnv "JVMRUN_NOBOOT").isSome then
          -- cases start in the empty heap (the unit tests turned into theorems are stated for it)
          envs := { env := env, refl := prog.refl, P := P, heap := {}, sandbox := settings.sandbox } :: envs
        else
          -- JVMRUN_TRACE=boot traces the start-up as well
          match bootHeap prog P ((← IO.getEnv "JVMRUN_TRACE") == some "boot") with
          | .ok h =>
            match warmUp prog env P settings.warm h with
            | .ok h' => envs := { env := env, refl := prog.refl, P := P, heap := h', sandbox := settings.sandbox } :: envs
            | .error e => IO.eprintln e; return 3
          | .error e => IO.eprintln e; return 3
      let out ← IO.getStdout
      let showSteps := (← IO.getEnv "JVMRUN_SHOWSTEPS").isSome
      -- JVMRUN_TIMES (a debugging aid): how long each case took, on standard error
      let times := (← IO.getEnv "JVMRUN_TIMES").isSome
      for c in cases do
        let t0 ← IO.monoMsNow
        let (line, steps) := runCase envs c trace (← IO.getEnv "JVMRUN_SHOWASKED").isSome
          ((← IO.getEnv "JVMRUN_MACHINE") == some "threads") showSteps
        if showSteps then
          -- the instructions executed for this case, in all its environments together
          out.putStr line
          out.putStrLn s!" | steps {steps}"
        else out.putStrLn line
        -- (a case may take long: what is done is there to be read)
        out.flush
        if times then
          IO.eprintln s!"time {(← IO.monoMsNow) - t0} ms {(line.takeWhile (· != ' ')).toString}"
      return 0
    | .error e, _, _ => IO.eprintln s!"program: {e}"; return 2
    | _, .error e, _ => IO.eprintln s!"cases: {e}"; return 2
    | _, _, .error e => IO.eprintln s!"settings: {e}"; return 2
  | _ =>
    IO.eprintln "usage: jvmrun <program.ir> <cases.txt> [settings]"
    return 2
