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
      match translateWith { redirectSinks := cfg.redirectSinks } cfg.opts φ with
      | .error msg =>
          err.putStrLn s!"{progName}: {msg}"
          return false
      | .ok A =>
          unless cfg.quiet do
            let lines := A.hoaLines (cfg.opts.input φ).toSpot cfg.hoa11 cfg.opts.complete
            if cfg.singleLine then out.putStrLn (" ".intercalate lines)
            else for l in lines do out.putStrLn l
          return true

/-- Translate the formulas read from `h`, one per line. Like Spot, the output
for a line is written (and flushed) before the next line is read, so an endless
producer such as `randltl -n -1` can be piped in. Empty lines are skipped. -/
def processHandle (cfg : Cli.Config) (out err : IO.FS.Stream) (name : String)
    (h : IO.FS.Stream) : IO Bool := do
  let mut ok := true
  let mut n := 0
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    n := n + 1
    let l := line.trimAscii.toString
    unless l.isEmpty do
      let r ← processFormula cfg out err s!"{progName}:{name}:{n}: parse error:\n" l
      ok := ok && r
      out.flush
  return ok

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
      out.putStrLn "Our extension: --redirect-sinks  also remove accepting sinks by redirecting"
      out.putStrLn "  their edges (Ramsey-certified; about 4% fewer states, about 5x slower)."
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
          let h? ← try
              if name == "-" then pure (some (← IO.getStdin))
              else pure (some (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk name .read)))
            catch e =>
              if Cli.csvColumn name then
                err.putStrLn s!"{progName}: option '-F': selecting a CSV column is not supported"
              else
                err.putStrLn s!"{progName}: cannot open '{name}': {e}"
              pure none
          match h? with
          | none => ok := false
          | some h =>
              let r ← processHandle cfg out err name h
              ok := ok && r
    return if ok then 0 else 2
