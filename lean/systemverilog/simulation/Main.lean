import elaboration.Options
import elaboration.Validate
import elaboration.Print
import simulation.Sim

/-! `svsim`: an event-driven simulator for IEEE 1800-2023 SystemVerilog.
The files form one compilation unit (3.12.1), as with `svtype`. -/

open SV SV.Sim

def usage : String :=
  "usage: svsim [options] FILE... [+PLUSARG...] [-- ARG...]\n" ++
  "Preprocesses, parses, elaborates and simulates SystemVerilog (IEEE 1800-2023)\n" ++
  "and Verilog (IEEE 1364).\n\n" ++
  "options:\n" ++ commonUsage ++
  "  -E, --preprocess                             print the preprocessed text only\n" ++
  "  --show-modules                               print the list of the modules only\n" ++
  "  +NAME[=VALUE]                                plusarg for the design ($test$plusargs,\n" ++
  "                                               $value$plusargs, uvm_dpi_get_next_arg_c)\n" ++
  "  --                                           the remaining arguments are for the design\n" ++
  "                                               (uvm_dpi_get_next_arg_c; those starting\n" ++
  "                                               with + are also plusargs)\n" ++
  "  --top NAME                                   simulate the given top-level module\n" ++
  "  --max-time T                                 stop after time T\n" ++
  "  --coverage                                   print the coverage of the covergroups at the end\n\n" ++
  "Exit codes: 0 ok (including $finish), 1 error in the input, 2 usage,\n" ++
  "3 runtime error or unsupported construct, 4 assertion failures or $error/$fatal."

structure CmdOpts where
  common : CommonOpts := {}
  preprocessOnly := false
  showModules := false
  top : Option String := none
  maxTime : Option Nat := none
  /-- print the coverage report of the covergroups (Clause 19) -/
  coverage : Bool := false
  /-- the arguments for the design, in command-line order -/
  args : Array String := #[]

/-- Each option consumes at least one argument, so `args.length + 1`
rounds suffice. -/
def parseArgs (args : List String) (o : CmdOpts) : Except String CmdOpts :=
  go (args.length + 1) args o
where
  go : Nat → List String → CmdOpts → Except String CmdOpts
  | 0, _, _ => throw "internal error: the options are not consumed"
  | fuel + 1, args, o => do
    match ← parseCommonOpt o.common args with
    | some (c, r) => go fuel r { o with common := c }
    | none =>
    match args with
    | [] => return o
    | "-E" :: r | "--preprocess" :: r => go fuel r { o with preprocessOnly := true }
    | "--show-modules" :: r => go fuel r { o with showModules := true }
    | "--" :: r => return { o with args := o.args ++ r }
    | "--top" :: t :: r => go fuel r { o with top := some t }
    | "--max-time" :: t :: r =>
      match t.toNat? with
      | some n => go fuel r { o with maxTime := some n }
      | none => throw s!"invalid time '{t}'"
    | "--coverage" :: r => go fuel r { o with coverage := true }
    | a :: r =>
      -- an unknown `+arg` is a plusarg (21.6)
      if a.startsWith "+" then go fuel r { o with args := o.args.push a } else
      if a.startsWith "-" && a != "-" then throw s!"unknown option {a}"
      go fuel r { o with common.files := o.common.files.push a }

/-- The list of the modules in `tree`, in the order of the source text
(`--show-modules`). -/
def showModules (tree : SourceText Pos) : String :=
  let ms := tree.filterMap fun
    | .module m => if m.kind == .module then some m else none
    | _ => none
  String.join <| ms.zipIdx.map fun (m, i) =>
    s!"Module {i + 1}:\n  Location:   {m.pos}\n  Name:       {m.name}\n\n"

def main (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln s!"error: {e}\n{usage}"; return 2
  if o.common.files.isEmpty then
    IO.eprintln usage
    return 2
  if o.preprocessOnly then
    -- the output is streamed to stdout as it is produced
    let out ← IO.getStdout
    let r ← preprocessFrontEnd o.common out.putStr
    out.flush
    match r with
    | .ok () => return 0
    | .error e => IO.eprintln e; return 1
  let fe ← match ← runFrontEnd o.common with
    | .ok fe => pure fe
    | .error e => IO.eprintln e; return 1
  let tree := fe.tree
  if o.showModules then
    IO.print (showModules tree)
    return 0
  let (typed, env) ← match checkSourceEnv tree fe.params (top := o.top) with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 1
  if o.common.validate then
    if let some msg := env.invalid then
      IO.eprintln s!"internal error: {msg}"
      return 3
    -- the annotated tree and the specializations elaborated for the design
    let elaborated := env.elaborated.reverse.map (Description.module ·.2)
    if let .error (rule, e, c) := Validate.check (typed ++ elaborated) env.classes then
      IO.eprintln s!"internal error: an annotated expression violates {rule}:"
      IO.eprint (Print.expr 1 e).render
      IO.eprintln "the violating subexpression:"
      IO.eprint (Print.expr 1 c).render
      return 3
  let tops ← match elaborate tree env o.top with
    | .ok t => pure t
    | .error e => IO.eprintln e; return 1
  if tops.isEmpty then
    IO.eprintln "warning: no top-level module: only the initializers of packages, classes and the compilation unit are run"
  let st0 : State := { opts := { maxTime := o.maxTime, args := o.args.toList }, cov := { report := o.coverage } }
  try
    let (warnings, st) ← (runDesign typed tops (specializationBodies env) (classFacts env)).run st0
    (← IO.getStdout).flush
    if st.failures > 0 then return 4
    if !warnings.isEmpty then return 3
    return 0
  catch e =>
    (← IO.getStdout).flush
    IO.eprintln s!"simulation error: {e}"
    return 3
