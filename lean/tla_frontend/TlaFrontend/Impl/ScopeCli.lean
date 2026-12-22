/-
Module: Command line of the scope check on parse-tree files

`tlafe --check-scope-trees FILE.tree...`: runs the scope check on modules
given as `test/cpp/parsedump.cpp` output, for comparison with the C++ scope
check independently of the Lean parser.
-/
import TlaFrontend.Impl.Scope
import TlaFrontend.Impl.TreeFile

namespace TlaFrontend.Cli

/-- `tlafe --check-scope-trees FILE1.tree FILE2.tree ...`: reads the parse
trees (the output of `parsedump`, modules in load order, the root module
first; each module's file name is the path as given), runs the scope check
and prints `OK` or the error as `scopedump` does,
`ERROR<TAB>file<TAB>line<TAB>column<TAB>exit<TAB>message`. -/
def checkScopeTrees (args : List String) : IO UInt32 := do
  let mut modules := #[]
  for f in args do
    let b ← IO.FS.readBinFile f
    match TreeFile.parse f b with
    | .ok m => modules := modules.push m
    | .error e =>
      IO.eprintln s!"{f}: {e}"
      return 1
  match checkScopes modules.toList with
  | .ok () => IO.println "OK"
  | .error e =>
    IO.println s!"ERROR\t{e.file}\t{e.line}\t{e.column}\t{e.exitCode}\t{e.message}"
  return 0

end TlaFrontend.Cli
