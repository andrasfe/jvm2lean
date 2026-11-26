/-
  jvmrun — run test cases through the Lean JVM model.
    jvmrun <program.ir> <cases.txt>           prints one outcome line per case
    jvmrun --steps <program.ir> <cases.txt>   prints the number of instructions executed per case
-/
import Run.Text
open JVM JVM.Text

def main (args : List String) : IO UInt32 := do
  match args with
  | [progFile, casesFile] =>
    let progText ← IO.FS.readFile progFile
    let casesText ← IO.FS.readFile casesFile
    match parseProgram progText, parseCasesFile casesText with
    | .ok prog, .ok cases =>
      let P : Program := fun i => (prog[i]?).join
      let out ← IO.getStdout
      for c in cases do
        out.putStrLn (runCase P c)
      return 0
    | .error e, _ => IO.eprintln s!"program: {e}"; return 2
    | _, .error e => IO.eprintln s!"cases: {e}"; return 2
  | ["--steps", progFile, casesFile] =>
    let progText ← IO.FS.readFile progFile
    let casesText ← IO.FS.readFile casesFile
    match parseProgram progText, parseCasesFile casesText with
    | .ok prog, .ok cases =>
      let P : Program := fun i => (prog[i]?).join
      let out ← IO.getStdout
      for c in cases do
        out.putStrLn (countCase P c)
      return 0
    | .error e, _ => IO.eprintln s!"program: {e}"; return 2
    | _, .error e => IO.eprintln s!"cases: {e}"; return 2
  | _ =>
    IO.eprintln "usage: jvmrun [--steps] <program.ir> <cases.txt>"
    return 2
