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
`svsynth --json`.  `file`, `line` and `column` are present for the
diagnostics that have a position, and `context` if there is one: the path
of the instance for the synthesis, and the enclosing constructs (`module
'main', initial`) for the errors of the type checker.  The errors of the
stages before the synthesis that have a position also have a member
`"kind"`, which is `"syntax"` for syntax errors and `"input"` otherwise.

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
  /-- the top-level modules given with `--top`, in order -/
  tops : List String := []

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
    | "--top" :: t :: r => go fuel r { o with tops := o.tops ++ [t] }
    | a :: r =>
      if a.startsWith "-" && a != "-" then throw s!"unknown option {a}"
      go fuel r { o with common.files := o.common.files.push a }

/-- An error without a position. -/
def plainError (msg : String) : String :=
  s!"\{\"severity\": \"error\", \"message\": {Rtl.jsonStr msg}}"

/-- The position at the start of an error message of the stages before the
synthesis (`file:line:col: ...`), and the rest of the message. -/
def splitPos (msg : String) : Option (Pos × String) :=
  match msg.splitOn ": " with
  | [] | [_] => none
  | p :: rest =>
    match (p.splitOn ":").reverse with
    | c :: l :: f :: fs =>
      match l.toNat?, c.toNat? with
      | some line, some col =>
        some ({ file := ":".intercalate (f :: fs).reverse, line, col }, ": ".intercalate rest)
      | _, _ => none
    | _ => none

/-- The context and the message of `CONTEXT: MESSAGE`.  The context may
quote source text (`bind 'a[1 : 0]'`): the separator is the first `": "`
after an even number of quotes. -/
def splitContext (s : String) : String × String :=
  go [] (s.splitOn ": ")
where
  go (ctx : List String) : List String → String × String
    | [] => ("", s)
    | p :: rest =>
      let ctx := p :: ctx
      let c := ": ".intercalate ctx.reverse
      if rest.isEmpty then ("", s)
      else if (c.toList.filter (· == '\'')).length % 2 == 0 then (c, ": ".intercalate rest)
      else go ctx rest

/-- An error of a stage before the synthesis: `file:line:col: KIND:
MESSAGE` or `file:line:col: type error in CONTEXT: MESSAGE`.  As in the
Verilog front end of EBMC, only syntax errors are marked as such. -/
def inputError (msg : String) : String :=
  match splitPos msg with
  | none => plainError msg
  | some (pos, rest) =>
    let after (pfx : String) : Option String :=
      if rest.startsWith pfx then some (rest.drop pfx.length).toString else none
    let (ctx, m) :=
      match after "type error in " with
      | some r => splitContext r
      | none =>
        ("", (["type error: ", "lexical error: ", "preprocessor error: "].findSome? after).getD rest)
    let kind := if rest.startsWith "syntax error: " then "syntax" else "input"
    s!"\{\"severity\": \"error\", \"kind\": {Rtl.jsonStr kind}, \"message\": {Rtl.jsonStr m}, " ++
    s!"\"file\": {Rtl.jsonStr pos.file}, \"line\": {pos.line}, " ++
    s!"\"column\": {pos.col}, \"context\": {Rtl.jsonStr ctx}}"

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
    | .error e => return (2, #[plainError s!"error: {e}"], "null", {})
  if o.common.files.isEmpty then
    return (2, #[plainError "error: no input file"], "null", {})
  let fe ← match ← runFrontEnd o.common with
    | .ok fe => pure fe
    | .error e => return (1, #[inputError e], "null", {})
  let tree := fe.tree
  let (typed, env) ← match checkSourceEnv tree fe.params (selected := o.tops) with
    | .ok r => pure r
    | .error e => return (1, #[inputError e], "null", {})
  if o.common.validate then
    if let some msg := env.invalid then
      return (3, #[plainError s!"internal error: {msg}"], "null", {})
    let elaborated := env.elaborated.reverse.map (Description.module ·.2)
    if let .error (rule, _, _) := Validate.check (typed ++ elaborated) env.classes then
      return (3, #[plainError s!"internal error: an annotated expression violates {rule}"], "null", {})
  let tops ← match elaborate tree env o.tops with
    | .ok t => pure t
    | .error e => return (1, #[inputError e], "null", {})
  -- several top-level modules only if they are given with --top
  let top ← match tops with
    | [] => return (1, #[plainError "error: no top-level module"], "null", {})
    | t :: ts =>
      if !ts.isEmpty && o.tops.isEmpty then
        let names := ", ".intercalate (tops.map (·.unit))
        return (1, #[plainError s!"error: several top-level modules ({names}); use --top"], "null", {})
      pure t
  let mc : Synth.McOpts := { asserts := true, nondet := true }
  let (d, diags, extra) ← match Synth.synthesizeMc mc typed tops with
    | .ok r => pure (r.design, r.diags, ({ props := r.props, hidden := r.hidden } : Extra))
    | .error e => return (3, #[plainError s!"internal error: {e}"], "null", {})
  let bad := Rtl.checkDesign d
  if !bad.isEmpty then
    return (3, bad.map fun b =>
      plainError s!"internal error: the netlist is not well-formed: {b}", "null", {})
  let mut out := diags.map synthDiag
  let mut errors := diags.any (·.err)
  -- combinational loops
  let (_, rest) := Rtl.schedule d
  unless rest.isEmpty do
    errors := true
    let names := Rtl.loopSignals d rest
    let msg := s!"combinational loop through {", ".intercalate names}"
    let loop : Synth.Diag := { err := true, pos := top.module.pos, ctx := Synth.topsName tops, msg }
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
    catch e => pure (1, #[plainError s!"error: {e}"], "null", {})
  return result status diags netlist extra

end SV.Bridge
