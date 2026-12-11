/-
The `ltl2tgba` executable: command line, input, translation, HOA output.
This file is trusted and tested; the translation it calls is verified.
-/

import Ltl2tgba.Impl.Pipeline
import Ltl2tgba.Front.Parser
import Ltl2tgba.Front.Print
import Ltl2tgba.Front.Cli

open Ltl2tgba

/-- The program name used in messages. -/
def progName : String := "ltl2tgba"

/-- Spot-style report of a parse error: the formula, a caret, the message. -/
def reportParseError (text : String) (e : Front.ParseError) : String :=
  ">>> " ++ text ++ "\n" ++ "".pushn ' ' (4 + e.pos) ++ "^\n" ++ e.msg ++ "\n\n"

/-- Translate and print one formula; returns whether it succeeded. -/
def processFormula (cfg : Cli.Config) (out : IO.FS.Stream) (err : IO.FS.Stream)
    (where_ : String) (text : String) : IO Bool := do
  match Front.parse text with
  | .error e =>
      err.putStr (where_ ++ reportParseError text e)
      return false
  | .ok φ =>
      match translate cfg.opts φ with
      | .error msg =>
          err.putStrLn s!"{progName}: {msg}"
          return false
      | .ok A =>
          unless cfg.quiet do
            let lines := A.hoaLines (cfg.opts.input φ).toSpot cfg.hoa11 cfg.opts.complete
            if cfg.singleLine then out.putStrLn (" ".intercalate lines)
            else for l in lines do out.putStrLn l
          return true

/-- Process the lines of a file (or of standard input for `-`); empty lines
are skipped. -/
def processLines (cfg : Cli.Config) (out err : IO.FS.Stream) (name : String)
    (lines : Array String) : IO Bool := do
  let mut ok := true
  let mut n := 0
  for line in lines do
    n := n + 1
    let l := line.trimAscii.toString
    unless l.isEmpty do
      let r ← processFormula cfg out err s!"{progName}:{name}:{n}: parse error:\n" l
      ok := ok && r
  return ok

def readStdinLines : IO (Array String) := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  return (content.splitOn "\n").toArray

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let err ← IO.getStderr
  match Cli.parseArgs args with
  | .error msg =>
      err.putStrLn s!"{progName}: {msg}"
      err.putStrLn s!"Try '{progName} --help' for more information."
      return 2
  | .ok cfg =>
    if cfg.help then
      out.putStrLn "Usage: ltl2tgba [OPTION...] [FORMULA...]"
      out.putStrLn "Translate LTL formulas into generalized Büchi automata (HOA format)."
      out.putStrLn "A verified Lean 4 reimplementation of a subset of Spot's ltl2tgba."
      out.putStrLn "Supported: -f, -F, --negate, --tgba, -b, -B, -S, -C, -H[1|1.1|s|l], -q;"
      out.putStrLn "accepted without effect: -a, -D, -8, --small, --low, --medium, --high."
      return 0
    if cfg.version then
      out.putStrLn "ltl2tgba (lean-ltl2tgba) 0.1, after Spot 2.16.3"
      return 0
    let mut ok := true
    let sources := if cfg.sources.isEmpty then [Cli.Source.file "-"] else cfg.sources
    for s in sources do
      match s with
      | .arg text =>
          let r ← processFormula cfg out err "" text
          ok := ok && r
      | .file name =>
          let lines ← try
              if name == "-" then readStdinLines
              else IO.FS.lines name
            catch e =>
              err.putStrLn s!"{progName}: cannot open '{name}': {e}"
              ok := false
              pure #[]
          let r ← processLines cfg out err name lines
          ok := ok && r
    return if ok then 0 else 2
