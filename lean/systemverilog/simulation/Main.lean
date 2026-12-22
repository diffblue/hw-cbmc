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
  "  +NAME[=VALUE]                                plusarg for the design ($test$plusargs,\n" ++
  "                                               $value$plusargs, uvm_dpi_get_next_arg_c)\n" ++
  "  --                                           the remaining arguments are for the design\n" ++
  "                                               (uvm_dpi_get_next_arg_c; those starting\n" ++
  "                                               with + are also plusargs)\n" ++
  "  --top NAME                                   simulate the given top-level module\n" ++
  "  --max-time T                                 stop after time T\n\n" ++
  "Exit codes: 0 ok (including $finish), 1 error in the input, 2 usage,\n" ++
  "3 runtime error or unsupported construct, 4 assertion failures or $error/$fatal."

structure CmdOpts where
  common : CommonOpts := {}
  top : Option String := none
  maxTime : Option Nat := none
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
    | "--" :: r => return { o with args := o.args ++ r }
    | "--top" :: t :: r => go fuel r { o with top := some t }
    | "--max-time" :: t :: r =>
      match t.toNat? with
      | some n => go fuel r { o with maxTime := some n }
      | none => throw s!"invalid time '{t}'"
    | a :: r =>
      -- an unknown `+arg` is a plusarg (21.6)
      if a.startsWith "+" then go fuel r { o with args := o.args.push a } else
      if a.startsWith "-" && a != "-" then throw s!"unknown option {a}"
      go fuel r { o with common.files := o.common.files.push a }

def main (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln s!"error: {e}\n{usage}"; return 2
  if o.common.files.isEmpty then
    IO.eprintln usage
    return 2
  let fe ← match ← runFrontEnd o.common with
    | .ok fe => pure fe
    | .error e => IO.eprintln e; return 1
  let tree := fe.tree
  let (typed, env) ← match checkSourceEnv tree fe.params with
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
  let st0 : State := { opts := { maxTime := o.maxTime, args := o.args.toList } }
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
