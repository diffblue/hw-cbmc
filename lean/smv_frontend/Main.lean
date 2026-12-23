/-
Module: command-line driver

    smv-lean [--top M] [--show-parse | --show-model | --typecheck]
             [--limit N] [--trace | --numbered-trace] file.smv

Without an option, the properties are checked with the explicit-state
checker, and reported as ebmc does, `[name] formula: PROVED` or
`REFUTED`.  With `--trace` or `--numbered-trace`, a refuted invariant
(`AG p`, `G p`) is followed by a counterexample in ebmc's format.  The exit status follows ebmc: 0 when nothing is refuted,
10 when a property is refuted, 1 for a parse error, 2 for a type error.
-/

import SmvFrontend

open Smv

structure Options where
  top : String := "main"
  mode : String := "check"
  limit : Nat := 4096
  /-- "", "trace" or "numbered" -/
  trace : String := ""
  file : Option String := none

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--top" :: m :: rest, o | "--module" :: m :: rest, o =>
    parseArgs rest { o with top := m }
  | "--limit" :: n :: rest, o => parseArgs rest { o with limit := n.toNat! }
  | "--trace" :: rest, o => parseArgs rest { o with trace := "trace" }
  | "--numbered-trace" :: rest, o => parseArgs rest { o with trace := "numbered" }
  | "--show-parse" :: rest, o => parseArgs rest { o with mode := "parse" }
  | "--show-model" :: rest, o => parseArgs rest { o with mode := "model" }
  | "--typecheck" :: rest, o => parseArgs rest { o with mode := "typecheck" }
  | f :: rest, o =>
    if f.startsWith "-" then .error s!"unknown option {f}"
    else parseArgs rest { o with file := some f }

def showModel (M : Model) : IO Unit := do
  IO.println "VAR"
  for (x, t) in M.vars do IO.println s!"  {x} : {t};"
  for e in M.invar do IO.println s!"INVAR {e.toSmv}"
  for e in M.init do IO.println s!"INIT {e.toSmv}"
  for e in M.trans do IO.println s!"TRANS {e.toSmv}"
  for p in M.properties do
    IO.println s!"{if p.ltl then "LTLSPEC" else "CTLSPEC"} NAME {p.name} := {p.formula.toSmv}"

def main (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 6
  let some file := o.file | IO.eprintln "usage: smv-lean [options] file.smv"; return 6
  let input ← IO.FS.readFile file
  let pt ← match parse input with
    | .ok pt => pure pt
    | .error e =>
      IO.println s!"file {file} line {e.line}: {e.msg}"
      return 1
  if o.mode == "parse" then
    IO.println (repr pt)
    return 0
  let M ← match typecheckModule pt o.top with
    | .ok M => pure M
    | .error e =>
      IO.println s!"file {file} line {e.line}: {e.msg}"
      return 2
  if o.mode == "model" then
    showModel M
    return 0
  if o.mode == "typecheck" then
    return 0
  IO.println "** Results:"
  match Explicit.build M o.limit with
  | .error why =>
    for p in M.properties do
      IO.println s!"[{p.name}] {p.formula.toSmv}: UNSUPPORTED ({why})"
    return 0
  | .ok g =>
    let mut refuted := false
    for p in M.properties do
      let v := match Explicit.verdict M g p with
        | .proved => "PROVED"
        | .refuted => "REFUTED"
        | .unsupported why => s!"UNSUPPORTED ({why})"
      if v == "REFUTED" then refuted := true
      IO.println s!"[{p.name}] {p.formula.toSmv}: {v}"
      if v == "REFUTED" && o.trace != "" then
        if let some e := Trace.invariant p then
          match Trace.counterexample M g e with
          | .ok states =>
            let lines := if o.trace == "numbered" then Trace.numbered g states
              else Trace.full g states
            for l in lines do IO.println l
          | .error why => IO.println s!"no counterexample: {why}"
    return if refuted then 10 else 0
