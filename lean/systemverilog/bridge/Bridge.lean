import elaboration.Options
import elaboration.Validate
import simulation.Elaborate
import synthesis.Design
import synthesis.Print
import synthesis.Eval

/-!
# The C interface of the front end for EBMC (`bridge/README.md`)

`ebmc_lean_synthesize` runs the pipeline of `svsynth` (preprocessing,
parsing, type checking, validation, elaboration, synthesis, the netlist
checks) on command-line-like arguments and returns one JSON object as a
string:

```
{"status": N,
 "diagnostics": [{"severity": "error"|"warning", "message": "...",
                  "file": "...", "line": L, "column": C, "context": "..."}, ...],
 "netlist": NETLIST | null}
```

`status` is the exit code of `svsynth` (0 complete, 1 error in the input,
2 usage, 3 internal error, 4 partial); `NETLIST` is the output of
`svsynth --json`.  `file`, `line`, `column` and `context` are present for
the diagnostics of the synthesis only; the messages of the earlier stages
carry their position in the text, as with `svsynth`.

This module does not import `synthesis.Main` (or any other module with a
`main`), so that the static library that contains it can be linked into a
C++ program with its own `main`.
-/

open SV SV.Sim

namespace SV.Bridge

/-- The options of the bridge: those of `svsynth` that make sense for
EBMC. -/
structure Opts where
  common : CommonOpts := {}
  top : Option String := none

/-- Each option consumes at least one argument, so `args.length + 1`
rounds suffice. -/
def parseArgs (args : List String) (o : Opts) : Except String Opts :=
  go (args.length + 1) args o
where
  go : Nat → List String → Opts → Except String Opts
  | 0, _, _ => throw "internal error: the options are not consumed"
  | fuel + 1, args, o => do
    match ← parseCommonOpt o.common args with
    | some (c, r) => go fuel r { o with common := c }
    | none =>
    match args with
    | [] => return o
    | "--top" :: t :: r => go fuel r { o with top := some t }
    | a :: r =>
      if a.startsWith "-" && a != "-" then throw s!"unknown option {a}"
      go fuel r { o with common.files := o.common.files.push a }

/-- A diagnostic of a stage before synthesis: the message carries its
position. -/
def plainDiag (err : Bool) (msg : String) : String :=
  let sev := if err then "error" else "warning"
  s!"\{\"severity\": {Rtl.jsonStr sev}, \"message\": {Rtl.jsonStr msg}}"

/-- A diagnostic of the synthesis. -/
def synthDiag (d : Synth.Diag) : String :=
  let sev := if d.err then "error" else "warning"
  s!"\{\"severity\": {Rtl.jsonStr sev}, \"message\": {Rtl.jsonStr d.msg}, " ++
  s!"\"file\": {Rtl.jsonStr d.pos.file}, \"line\": {d.pos.line}, " ++
  s!"\"column\": {d.pos.col}, \"context\": {Rtl.jsonStr d.ctx}}"

/-- A property (`Synth.PropOut`). -/
def propJson (p : Synth.PropOut) : String :=
  s!"\{\"name\": {Rtl.jsonStr p.name}, \"kind\": {Rtl.jsonStr p.kind}, " ++
  s!"\"initial\": {if p.initial then "true" else "false"}, " ++
  s!"\"description\": {Rtl.jsonStr p.desc}, \"file\": {Rtl.jsonStr p.pos.file}, " ++
  s!"\"line\": {p.pos.line}, \"property\": {p.json}}"

/-- The properties and the auxiliary signals of the netlist. -/
structure Extra where
  props  : Array Synth.PropOut := #[]
  hidden : Array Nat := #[]

/-- The result object. -/
def result (status : Nat) (diags : Array String) (netlist : String) (extra : Extra := {}) : String :=
  "{\"status\": " ++ toString status ++ ",\n \"diagnostics\": [" ++
  ",\n  ".intercalate diags.toList ++ "],\n \"netlist\": " ++ netlist ++
  ",\n \"properties\": [" ++ ",\n  ".intercalate (extra.props.toList.map propJson) ++
  "],\n \"hidden\": " ++ Rtl.jsonList (extra.hidden.toList.map toString) ++ "}\n"

/-- The pipeline of `svsynth`, with the options for model checking: the
status, the diagnostics, the netlist as JSON (`null` if there is none),
the properties of the assertions and the auxiliary signals. -/
def run (args : List String) : IO (Nat × Array String × String × Extra) := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => return (2, #[plainDiag true s!"error: {e}"], "null", {})
  if o.common.files.isEmpty then
    return (2, #[plainDiag true "error: no input file"], "null", {})
  let fe ← match ← runFrontEnd o.common with
    | .ok fe => pure fe
    | .error e => return (1, #[plainDiag true e], "null", {})
  let tree := fe.tree
  let (typed, env) ← match checkSourceEnv tree fe.params with
    | .ok r => pure r
    | .error e => return (1, #[plainDiag true e], "null", {})
  if o.common.validate then
    if let some msg := env.invalid then
      return (3, #[plainDiag true s!"internal error: {msg}"], "null", {})
    let elaborated := env.elaborated.reverse.map (Description.module ·.2)
    if let .error (rule, _, _) := Validate.check (typed ++ elaborated) env.classes then
      return (3, #[plainDiag true s!"internal error: an annotated expression violates {rule}"], "null", {})
  let tops ← match elaborate tree env o.top with
    | .ok t => pure t
    | .error e => return (1, #[plainDiag true e], "null", {})
  let top ← match tops with
    | [t] => pure t
    | [] => return (1, #[plainDiag true "error: no top-level module"], "null", {})
    | ts =>
      let names := ", ".intercalate (ts.map (·.unit))
      return (1, #[plainDiag true s!"error: several top-level modules ({names}); use --top"], "null", {})
  let mc : Synth.McOpts := { asserts := true, nondet := true }
  let (d, diags, extra) ← match Synth.synthesizeMc mc typed top with
    | .ok r => pure (r.design, r.diags, ({ props := r.props, hidden := r.hidden } : Extra))
    | .error e => return (3, #[plainDiag true s!"internal error: {e}"], "null", {})
  let bad := Rtl.checkDesign d
  if !bad.isEmpty then
    return (3, bad.map fun b =>
      plainDiag true s!"internal error: the netlist is not well-formed: {b}", "null", {})
  let mut out := diags.map synthDiag
  let mut errors := diags.any (·.err)
  -- combinational loops
  let (_, rest) := Rtl.schedule d
  unless rest.isEmpty do
    errors := true
    let names := Rtl.loopSignals d rest
    let msg := s!"combinational loop through {", ".intercalate names}"
    let loop : Synth.Diag := { err := true, pos := top.module.pos, ctx := top.unit, msg }
    out := out.push (synthDiag loop)
  let chunks ← IO.mkRef (#[] : Array String)
  d.writeJson fun s => chunks.modify (·.push s)
  let netlist := String.join (← chunks.get).toList
  return (if errors then 4 else 0, out, netlist, extra)

/-- The entry point for EBMC: the arguments as for `svsynth` (the options
of `svtype`, `--top NAME`, and the files), the result object as JSON.
Exceptions of `IO` (for example, unreadable files) are reported as
diagnostics with status 1. -/
@[export ebmc_lean_synthesize]
def synthesizeForEbmc (args : Array String) : IO String := do
  let (status, diags, netlist, extra) ←
    try run args.toList
    catch e => pure (1, #[plainDiag true s!"error: {e}"], "null", {})
  return result status diags netlist extra

end SV.Bridge
