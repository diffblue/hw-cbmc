/-
Module: Command line of the front-end

    tlafe --show-parse FILE            the parse tree, as `ebmc --show-parse FILE`
    tlafe --show-parse-locations FILE  the parse tree with locations, as
                                       `test/cpp/parsedump FILE`
    tlafe --check FILE                 loading, parsing and the scope check of
                                       the root module and its imports, as
                                       `test/cpp/scopedump FILE`

Output text is written with `encodeBytes`, which turns the characters that
stand for raw bytes (see `Impl/Bytes.lean`) back into the bytes, so that
inputs that are not UTF-8 are printed as the C++ prints them.
-/
import TlaFrontend.Impl.Load
import TlaFrontend.Impl.TreeLoc

namespace TlaFrontend.Cli

/-- Writes `s` to standard output, raw-byte characters as bytes. -/
def writeOut (s : String) : IO Unit := do
  (← IO.getStdout).write (encodeBytes s)

/-- Scans and parses one file, as `tla_parse(read_file(f), f)`. -/
def parseOne (f : String) : IO (Except Error Module) :=
  (Load.parseFile f).run

/-- `tlafe --show-parse FILE`: the module as `ebmc --show-parse` prints it,
or the error as ebmc prints it (`file F line L column C: error: M`); the exit
code is 0 or the error's. -/
def showParse (f : String) : IO UInt32 := do
  match ← parseOne f with
  | .ok m => writeOut m.render; pure 0
  | .error e => writeOut (e.render ++ "\n"); pure e.exitCode.toUInt32

/-- `tlafe --show-parse-locations FILE`: as `parsedump FILE`. -/
def showParseLocations (f : String) : IO UInt32 := do
  match ← parseOne f with
  | .ok m => writeOut (TreeLoc.module m); pure 0
  | .error e => writeOut (TreeLoc.error e); pure e.exitCode.toUInt32

/-- `tlafe --check FILE`: `OK`, or the error as `scopedump` prints it
(`ERROR<TAB>file<TAB>line<TAB>column<TAB>exit<TAB>message`; a missing
location is printed as empty fields). -/
def check (f : String) : IO UInt32 := do
  match ← (Load.loadAndCheck f).run with
  | .ok _ => writeOut "OK\n"; pure 0
  | .error e =>
    let loc := if e.line == 0 then "\t" else s!"{e.line}\t{e.column}"
    writeOut s!"ERROR\t{e.file}\t{loc}\t{e.exitCode}\t{e.message}\n"
    pure e.exitCode.toUInt32

end TlaFrontend.Cli
