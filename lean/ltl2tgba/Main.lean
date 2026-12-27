/-
The `ltl2tgba` executable: command line, input, translation, HOA output.
This file is trusted and tested; the translation it calls is verified.
-/

import Ltl2tgba.Impl.Pipeline
import Ltl2tgba.Front.Parser
import Ltl2tgba.Front.Print
import Ltl2tgba.Front.Cli
import Ltl2tgba.Front.Format

open Ltl2tgba

/-- The program name used in messages. -/
def progName : String := "ltl2tgba"

/-- Spot-style report of a parse error: the formula, a caret, the message. -/
def reportParseError (text : String) (e : Front.ParseError) : String :=
  ">>> " ++ text ++ "\n" ++ "".pushn ' ' (4 + e.pos) ++ "^\n" ++ e.msg ++ "\n\n"

/-- Where an automaton goes: standard output or an open file. -/
inductive Target where
  | stdout
  | file (h : IO.FS.Handle)

/-- An `-o` destination, keyed by its expanded FORMAT; `none` once closed
(it is then reopened for appending, as Spot does). -/
structure OutFile where
  key : String
  target : Option Target

/-- State kept across formulas: Spot's serial number `%l` and the `-o`
files. -/
structure State where
  index : Nat := 0
  files : Array OutFile := #[]
  previous : Option Nat := none

/-- glibc's `strerror` text for the errno values opening a file can give. -/
def strerror : UInt32 → String
  | 1 => "Operation not permitted"
  | 2 => "No such file or directory"
  | 5 => "Input/output error"
  | 6 => "No such device or address"
  | 12 => "Cannot allocate memory"
  | 13 => "Permission denied"
  | 16 => "Device or resource busy"
  | 17 => "File exists"
  | 19 => "No such device"
  | 20 => "Not a directory"
  | 21 => "Is a directory"
  | 22 => "Invalid argument"
  | 23 => "Too many open files in system"
  | 24 => "Too many open files"
  | 26 => "Text file busy"
  | 27 => "File too large"
  | 28 => "No space left on device"
  | 30 => "Read-only file system"
  | 36 => "File name too long"
  | 40 => "Too many levels of symbolic links"
  | 122 => "Disk quota exceeded"
  | n => s!"error {n}"

/-- The errno value of an I/O error, when it has one. -/
def osCode : IO.Error → Option UInt32
  | .alreadyExists _ c _ | .otherError c _ | .resourceBusy c _
  | .resourceVanished c _ | .unsupportedOperation c _ | .hardwareFault c _
  | .unsatisfiedConstraints c _ | .illegalOperation c _ | .protocolError c _
  | .timeExpired c _ | .interrupted _ c _ | .noFileOrDirectory _ c _
  | .invalidArgument _ c _ | .permissionDenied _ c _ | .resourceExhausted _ c _
  | .inappropriateType _ c _ | .noSuchThing _ c _ => some c
  | _ => none

/-- An I/O error as `strerror` prints it. -/
def ioMessage (e : IO.Error) : String :=
  match osCode e with
  | some c => strerror c
  | none => toString e

/-- Fail with a message; `main` prints it and exits with status 2, as
Spot does for these errors. -/
def fatal {α : Type} (msg : String) : IO α := throw (IO.userError msg)

/-- The result of a FORMAT expansion, or a fatal error. -/
def liftFmt (r : Except String String) : IO String :=
  match r with
  | .ok s => pure s
  | .error msg => fatal msg

/-- Open `key` (an expanded `-o` FORMAT) as Spot's `output_file` does:
`>>` appends, otherwise the first automaton truncates; `-` is standard
output. -/
def openTarget (key : String) (forceAppend : Bool) : IO Target := do
  let (app, path) := if key.startsWith ">>" then (true, (key.drop 2).toString) else (false, key)
  if path == "-" then return .stdout
  try
    return .file (← IO.FS.Handle.mk path (if app || forceAppend then .append else .write))
  catch e =>
    fatal s!"cannot {if forceAppend then "reopen" else "open"} '{path}': {ioMessage e}"

/-- The target for the expanded `-o` FORMAT `key`.  Like Spot, once more
than 10 files were used, the previous file is closed when the output moves
to another one, and reopened for appending when needed again. -/
def outputTarget (st : IO.Ref State) (key : String) : IO Target := do
  let s ← st.get
  let (i, t, files) ← match s.files.findIdx? (·.key == key) with
    | none =>
        let t ← openTarget key false
        pure (s.files.size, t, s.files.push { key, target := some t })
    | some i =>
        match (s.files.getD i { key, target := none }).target with
        | some t => pure (i, t, s.files)
        | none =>
            let t ← openTarget key true
            pure (i, t, s.files.set! i { key, target := some t })
  let isStdout : Option Target → Bool
    | some .stdout => true
    | _ => false
  let files :=
    match s.previous with
    | some p =>
        let prev := files.getD p { key, target := none }
        if files.size > 10 && p != i && !isStdout prev.target then
          files.set! p { prev with target := none }
        else files
    | none => files
  st.set { s with files, previous := some i }
  return t

/-- Translate and print one formula; returns whether it succeeded.  `file`
and `line` are Spot's `%F` and `%L`. -/
def processFormula (cfg : Cli.Config) (st : IO.Ref State) (out : IO.FS.Stream)
    (err : IO.FS.Stream) (where_ : String) (text : String) (file : String) (line : Nat) :
    IO Bool := do
  match Front.parse text with
  | .error e =>
      err.putStr (where_ ++ reportParseError text e)
      return false
  | .ok φ =>
      let index := (← st.get).index
      st.modify fun s => { s with index := s.index + 1 }
      match translateWith { redirectSinks := cfg.redirectSinks } cfg.opts φ with
      | .error msg =>
          err.putStrLn s!"{progName}: {msg}"
          return false
      | .ok A =>
          let inp : Fmt.Input :=
            { formula := (cfg.opts.input φ).toSpot, file, line, index, aut := A,
              complete := cfg.opts.complete, name := none,
              colored := cfg.opts.parityOut && cfg.opts.colored }
          let name ← liftFmt (Fmt.format (cfg.name.getD "%f") inp)
          let target ← match cfg.output with
            | none => pure none
            | some fmt => do
                let key ← liftFmt (Fmt.format fmt { inp with name := some name })
                pure (some (key, ← outputTarget st key))
          unless cfg.quiet do
            let lines := A.hoaLines name cfg.hoa11 cfg.opts.complete cfg.singleLine
              (cfg.opts.parityOut && cfg.opts.colored)
            let text :=
              if cfg.singleLine then " ".intercalate lines ++ "\n"
              else String.join (lines.map (· ++ "\n"))
            match target with
            | none => out.putStr text
            | some (_, .stdout) =>
                out.putStr text
                out.flush
            | some (key, .file h) =>
                try
                  h.putStr text
                  h.flush
                catch _ => fatal s!"error writing to {key}"
          return true

/-- Translate the formulas read from `h`, one per line. Like Spot, the output
for a line is written (and flushed) before the next line is read, so an endless
producer such as `randltl -n -1` can be piped in. Empty lines are skipped and,
as in Spot, not counted in line numbers. -/
def processHandle (cfg : Cli.Config) (st : IO.Ref State) (out err : IO.FS.Stream)
    (name : String) (h : IO.FS.Stream) : IO Bool := do
  let mut ok := true
  let mut n := 0
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    if line == "\n" then continue
    n := n + 1
    let l := line.trimAscii.toString
    unless l.isEmpty do
      let r ← processFormula cfg st out err s!"{progName}:{name}:{n}: parse error:\n" l name n
      ok := ok && r
      out.flush
  return ok

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let err ← IO.getStderr
  match Cli.parse args with
  | .error msg =>
      err.putStrLn s!"{progName}: {msg}"
      -- like Spot's `argmatch`, no hint after the list of valid arguments
      unless (msg.splitOn "\nValid arguments are:").length > 1 do
        err.putStrLn s!"Try '{progName} --help' for more information."
      return 2
  | .ok cfg =>
    if cfg.help then
      out.putStrLn "Usage: ltl2tgba [OPTION...] [FORMULA...]"
      out.putStrLn "Translate LTL formulas into generalized Büchi automata (HOA format)."
      out.putStrLn "A verified Lean 4 reimplementation of a subset of Spot's ltl2tgba."
      out.putStrLn "Supported: -f, -F, --negate, --tgba, -b, -B, -S, -C, -D, -G (not with -D), -M,"
      out.putStrLn "  -P/--parity[=any|min|max|odd|even|min odd|...], -p/--colored-parity[=...],"
      out.putStrLn "  -H[1|1.1|s|l], -q, --name=FORMAT, -o/--output=FORMAT (FORMAT escapes as in"
      out.putStrLn "  Spot: %f %F %L %l %m %s %e %t %a %c %d %n %p %g %u %x %h %< %> %%;"
      out.putStrLn "  %r %R %w are rejected);"
      out.putStrLn "-a and --small undo -D; accepted without effect: -8, --low, --medium, --high."
      out.putStrLn "Our extension: --redirect-sinks  also remove accepting sinks by redirecting"
      out.putStrLn "  their edges (Ramsey-certified; about 4% fewer states, about 5x slower)."
      return 0
    if cfg.version then
      out.putStrLn "ltl2tgba (lean-ltl2tgba) 0.1, after Spot 2.16.3"
      return 0
    for (opt, fmt?) in [("--name", cfg.name), ("--output", cfg.output)] do
      if let some fmt := fmt? then
        if let .error msg := Fmt.check opt fmt then
          err.putStrLn s!"{progName}: {msg}"
          return 2
    let st ← IO.mkRef ({} : State)
    try
      let mut ok := true
      let sources := if cfg.sources.isEmpty then [Cli.Source.file "-"] else cfg.sources
      for s in sources do
        match s with
        | .arg text =>
            let r ← processFormula cfg st out err "" text "" 0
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
                let r ← processHandle cfg st out err name h
                ok := ok && r
      return if ok then 0 else 2
    catch e =>
      out.flush
      err.putStrLn s!"{progName}: {e}"
      return 2
