import elaboration.Options
import elaboration.Validate
import elaboration.Print
import simulation.Elaborate
import synthesis.Design
import synthesis.Print
import synthesis.Eval

/-! `svsynth`: partial synthesis of IEEE 1800-2023 SystemVerilog into a
flattened word-level RTL netlist (see `synthesis/README.md`).  The files
form one compilation unit (3.12.1), as with `svtype` and `svsim`. -/

open SV SV.Sim

def usage : String :=
  "usage: svsynth [options] FILE...\n" ++
  "Preprocesses, parses, elaborates and synthesizes SystemVerilog (IEEE 1800-2023)\n" ++
  "and Verilog (IEEE 1364) into a word-level RTL netlist.\n\n" ++
  "options:\n" ++ commonUsage ++
  "  --top NAME                                   synthesize the given top-level module\n" ++
  "                                               (may be given several times)\n" ++
  "  --json                                       print the netlist as JSON\n" ++
  "  --stats                                      print statistics instead of the netlist\n" ++
  "  --quiet                                      print no netlist\n" ++
  "  --sim FILE                                   run the stimulus FILE on the netlist\n\n" ++
  "Exit codes: 0 complete, 1 error in the input, 2 usage, 3 internal error,\n" ++
  "4 partial (some constructs were not synthesized)."

structure CmdOpts where
  common : CommonOpts := {}
  /-- the top-level modules given with `--top`, in order -/
  tops : List String := []
  json : Bool := false
  stats : Bool := false
  quiet : Bool := false
  sim : Option String := none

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
    | "--top" :: t :: r => go fuel r { o with tops := o.tops ++ [t] }
    | "--json" :: r => go fuel r { o with json := true }
    | "--stats" :: r => go fuel r { o with stats := true }
    | "--quiet" :: r => go fuel r { o with quiet := true }
    | "--sim" :: f :: r => go fuel r { o with sim := some f }
    | a :: r =>
      if a.startsWith "-" && a != "-" then throw s!"unknown option {a}"
      go fuel r { o with common.files := o.common.files.push a }

def diagText (d : Synth.Diag) : String :=
  let kind := if d.err then "error" else "warning"
  let ctx := if d.ctx.isEmpty then "" else s!"{d.ctx}: "
  s!"{d.pos}: synthesis {kind}: {ctx}{d.msg}"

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
  let (typed, env) ← match checkSourceEnv tree fe.params (selected := o.tops) with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 1
  if o.common.validate then
    if let some msg := env.invalid then
      IO.eprintln s!"internal error: {msg}"
      return 3
    let elaborated := env.elaborated.reverse.map (Description.module ·.2)
    if let .error (rule, e, c) := Validate.check (typed ++ elaborated) env.classes then
      IO.eprintln s!"internal error: an annotated expression violates {rule}:"
      IO.eprint (Print.expr 1 e).render
      IO.eprintln "the violating subexpression:"
      IO.eprint (Print.expr 1 c).render
      return 3
  let tops ← match elaborate tree env o.tops with
    | .ok t => pure t
    | .error e => IO.eprintln e; return 1
  -- several top-level modules only if they are given with --top
  let top ← match tops with
    | [] => IO.eprintln "error: no top-level module"; return 1
    | t :: ts =>
      if !ts.isEmpty && o.tops.isEmpty then
        IO.eprintln s!"error: several top-level modules ({", ".intercalate (tops.map (·.unit))}); use --top"
        return 1
      pure t
  let (d, diags) ← match Synth.synthesize typed tops with
    | .ok r => pure r
    | .error e => IO.eprintln s!"internal error: {e}"; return 3
  let bad := Rtl.checkDesign d
  if !bad.isEmpty then
    for b in bad do IO.eprintln s!"internal error: the netlist is not well-formed: {b}"
    if let some i := Rtl.badNode? d.nodes d.sigs then
      IO.eprintln (d.nodeText i d.nodes[i]!)
      for a in d.nodes[i]!.op.args do
        if h : a < d.nodes.size then IO.eprintln (d.nodeText a d.nodes[a])
    return 3
  let mut errors := diags.any (·.err)
  for x in diags do IO.eprintln (diagText x)
  -- combinational loops
  let ds := Rtl.splitDrivers d
  let (_, rest) := Rtl.schedule ds
  unless rest.isEmpty do
    errors := true
    let names := Rtl.loopSignals ds rest
    IO.eprintln s!"{top.module.pos}: synthesis error: {Synth.topsName tops}: combinational loop through {", ".intercalate names}"
  let out ← IO.getStdout
  if let some f := o.sim then
    let text ← try IO.FS.readFile f catch e => IO.eprintln s!"error: {e}"; return 1
    match Rtl.runStimulus d text with
    | .ok ls => for l in ls do out.putStrLn l
    | .error e => IO.eprintln s!"error: {f}: {e}"; return 1
  else if o.stats then
    for l in d.stats.lines do out.putStrLn l
  else if !o.quiet then
    if o.json then d.writeJson out.putStr else d.writeText out.putStr
  out.flush
  return if errors then 4 else 0
