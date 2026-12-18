import elaboration.Options
import elaboration.Validate
import elaboration.Print
import parser.Show

/-! `svtype`: preprocess, parse and elaborate SystemVerilog files, then print
the type-annotated parse tree.  The files form one compilation unit (3.12.1):
macros defined in one file stay defined in the files that follow. -/

open SV

def usage : String :=
  "usage: svtype [options] FILE...\n" ++
  "Preprocesses, parses and elaborates SystemVerilog (IEEE 1800-2023) and\n" ++
  "Verilog (IEEE 1364) and prints the type-annotated parse tree.\n\n" ++
  "options:\n" ++ commonUsage ++
  "  -E, --preprocess                             print the preprocessed text only\n" ++
  "  --parse-only                                 stop after parsing\n" ++
  "  --show-parse                                 print the parse tree (before elaboration)\n" ++
  "                                               as canonical S-expressions and stop\n" ++
  "  --stats                                      report the number of validated expressions\n" ++
  "  --show-types                                 print the types of the expressions and the\n" ++
  "                                               parameter values with their source positions\n" ++
  "                                               (one line each, see elaboration/README.md)\n\n" ++
  "Exit codes: 0 ok, 1 error in the input, 2 usage, 3 internal error."

structure Opts where
  common : CommonOpts := {}
  preprocessOnly := false
  parseOnly := false
  showParse := false
  stats := false
  showTypes := false

def parseArgs (args : List String) (o : Opts) : Except String Opts :=
  go (args.length + 1) args o
where
  /-- `fuel`: each step consumes at least one argument -/
  go : Nat → List String → Opts → Except String Opts
  | 0, _, _ => throw "internal error: the command line is not consumed"
  | fuel + 1, args, o => do
  match ← parseCommonOpt o.common args with
  | some (c, r) => go fuel r { o with common := c }
  | none =>
  match args with
  | [] => return o
  | "-E" :: r | "--preprocess" :: r => go fuel r { o with preprocessOnly := true }
  | "--parse-only" :: r => go fuel r { o with parseOnly := true }
  | "--show-parse" :: r => go fuel r { o with showParse := true }
  | "--stats" :: r => go fuel r { o with stats := true }
  | "--show-types" :: r => go fuel r { o with showTypes := true }
  | a :: r =>
    if a.startsWith "-" && a != "-" then throw s!"unknown option {a}"
    go fuel r { o with common.files := o.common.files.push a }

/-- The descriptions without the built-in package `std`. -/
def withoutStd (src : SourceText α) : SourceText α :=
  src.filter fun | .package p => p.pos.file != stdFile | _ => true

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
  if o.showParse then
    IO.print (Show.source (withoutStd fe.tree))
    return 0
  if o.parseOnly then
    IO.println s!"parsed {(withoutStd fe.tree).length} description(s)"
    return 0
  match checkSourceEnv fe.tree fe.params o.showTypes with
  | .error e =>
    IO.eprintln e
    return 1
  | .ok (typed, env) =>
    -- the tree and the specializations elaborated for the design
    let elaborated := env.elaborated.toList.map (Description.module ·.2)
    match Validate.check (typed ++ elaborated) with
    | .error e =>
      IO.eprintln "internal error: the annotated expression violates SelfRule:"
      IO.eprintln (String.intercalate "\n" (Print.expr 1 e))
      return 3
    | .ok n =>
      if o.showTypes then
        -- each line once, in the order of their first occurrence
        let mut seen : Std.HashSet String := {}
        for l in env.typeLog.getD #[] do
          if !seen.contains l && !l.contains stdFile then
            seen := seen.insert l
            IO.println l
        return 0
      IO.print (Print.source (withoutStd typed))
      if o.stats then
        IO.eprintln s!"validated {n} expression(s) against SelfRule (Table 11-21)"
      return 0
