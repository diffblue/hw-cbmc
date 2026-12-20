/-
  Command-line options shared by `svtype` and `svsim`, following EBMC
  where EBMC has the option:

    -I DIR, -IDIR, --incdir DIR, +incdir+DIR[+DIR...]   include path (22.4)
    -D N[=V], -DN[=V], --define N[=V], +define+N[=V][+N[=V]...]
                                                        macro definition (22.5.1)
    --1800-2023 ... --1800-2005, --1364-2005 ... --1364-1995
                                                        language standard (22.14)
    --systemverilog                                     1800-2017
    -P [TOP.]NAME=VALUE, --parameter [TOP.]NAME=VALUE   top-level parameter (23.10)

  Without a standard option, each file gets the standard of its extension
  (`.sv`: 1800-2017, otherwise 1364-2005), as in EBMC; this is done by
  wrapping each file in `` `begin_keywords `` / `` `end_keywords ``.
-/
import preprocessor.Preprocessor
import parser.Parser
import elaboration.Items
import elaboration.StdPkg

namespace SV

structure CommonOpts where
  cfg : PPConfig := {}
  standard : Option Standard := none
  /-- `-P` overrides, unparsed: unit, name, value text. -/
  params : List (Option String × String × String) := []
  files : Array String := #[]
  /-- check the annotated expressions (`Validate.check`) -/
  validate : Bool := true

def commonUsage : String :=
  "  -I DIR, --incdir DIR, +incdir+DIR[+DIR...]   add an include directory\n" ++
  "  -D NAME[=VAL], --define NAME[=VAL], +define+NAME[=VAL][+...]\n" ++
  "                                               define a macro\n" ++
  "  --1800-2023, --1800-2017, --1800-2012, --1800-2009, --1800-2005\n" ++
  "  --1364-2005, --1364-2001, --1364-2001-noconfig, --1364-1995\n" ++
  "                                               use the given standard (default: by\n" ++
  "                                               file extension, .sv 1800-2017, else 1364-2005)\n" ++
  "  --systemverilog                              use 1800-2017\n" ++
  "  -P [TOP.]NAME=VALUE, --parameter [TOP.]NAME=VALUE\n" ++
  "                                               override a parameter of the top-level module(s)\n" ++
  "  --no-validate                                do not check the annotated expressions against\n" ++
  "                                               the typing rules (elaboration/Check.lean)\n"

/-- Split `NAME=VALUE`; `NAME` alone has the empty value. -/
def splitDefine (d : String) : String × String :=
  match d.splitOn "=" with
  | [n] => (n, "")
  | n :: vs => (n, String.intercalate "=" vs)
  | [] => (d, "")

def addDefine (o : CommonOpts) (d : String) : CommonOpts :=
  { o with cfg.defines := o.cfg.defines ++ [splitDefine d] }

def addIncdir (o : CommonOpts) (d : String) : CommonOpts :=
  { o with cfg.includeDirs := o.cfg.includeDirs ++ [d] }

def addParam (o : CommonOpts) (a : String) : Except String CommonOpts := do
  let (lhs, v) := splitDefine a
  unless a.contains '=' && !lhs.isEmpty && !v.isEmpty do
    throw s!"parameter override '{a}': expected [TOP.]NAME=VALUE"
  let (u, n) := match lhs.splitOn "." with
    | [n] => (none, n)
    | ps => (some (String.intercalate "." ps.dropLast), ps.getLast!)
  return { o with params := o.params ++ [(u, n, v)] }

def setStandard (o : CommonOpts) (s : Standard) : Except String CommonOpts := do
  if o.standard.isSome then throw "more than one Verilog standard given on the command line"
  return { o with standard := some s }

/-- The `+incdir+A+B` and `+define+A=1+B` forms. -/
def plusArgs (a pfx : String) : Option (List String) :=
  if a.startsWith pfx then
    some (((a.drop pfx.length).toString.splitOn "+").filter (· != ""))
  else none

/-- Consume one common option at the head of `args`.  Returns `none` if
the head is not a common option. -/
def parseCommonOpt (o : CommonOpts) : List String →
    Except String (Option (CommonOpts × List String))
  | "-I" :: d :: r | "--incdir" :: d :: r => return some (addIncdir o d, r)
  | "-D" :: d :: r | "--define" :: d :: r => return some (addDefine o d, r)
  | "-P" :: d :: r | "--parameter" :: d :: r => return some (← addParam o d, r)
  | "--systemverilog" :: r => return some (← setStandard o .sv2017, r)
  | "--no-validate" :: r => return some ({ o with validate := false }, r)
  | a :: r =>
    if a.startsWith "--" then
      match Standard.ofSpec? (a.drop 2).toString with
      | some s => return some (← setStandard o s, r)
      | none => return none
    else if a == "+incdir" || a == "+define" then
      throw s!"{a}: expected {a}+..."
    else if let some ds := plusArgs a "+incdir+" then
      if ds.isEmpty then throw s!"{a}: expected a directory"
      else return some (ds.foldl addIncdir o, r)
    else if let some ds := plusArgs a "+define+" then
      if ds.isEmpty then throw s!"{a}: expected a macro name"
      else return some (ds.foldl addDefine o, r)
    else if a.startsWith "-I" && a.length > 2 then
      return some (addIncdir o (a.drop 2).toString, r)
    else if a.startsWith "-D" && a.length > 2 then
      return some (addDefine o (a.drop 2).toString, r)
    else if a.startsWith "-P" && a.length > 2 then
      return some (← addParam o (a.drop 2).toString, r)
    else return none
  | [] => return none

/-- The result of the front end. -/
structure FrontEnd where
  preprocessed : String
  tree : SourceText Pos
  params : List TopParam

/-- Preprocess the files of `o` as one compilation unit, passing the
output to `write` in chunks as it is produced.  Errors are positioned
messages. -/
def preprocessFrontEnd (o : CommonOpts) (write : String → IO Unit) (marks : Bool := false) :
    IO (Except String Unit) := do
  for f in o.files do
    unless ← System.FilePath.pathExists f do
      return .error s!"{f}: cannot open file"
  -- the files are included in turn into one compilation unit; without a
  -- standard option, each file gets the standard of its extension
  let incl (f : String) : String :=
    match o.standard with
    | some _ => s!"`include \"{f}\"\n"
    | none =>
      s!"`begin_keywords \"{Standard.ofFile f}\"\n`include \"{f}\"\n`end_keywords\n"
  let driver := String.join (o.files.toList.map incl)
  let cfg := { o.cfg with standard := o.standard.getD .sv2023, columnMarks := marks }
  preprocessTo write cfg "<command line>" driver

/-- Preprocess and parse the files of `o` as one compilation unit.
Errors are positioned messages. -/
def runFrontEnd (o : CommonOpts) (parseIt : Bool := true) :
    IO (Except String FrontEnd) := do
  let std := o.standard.getD .sv2023
  -- column marks for positions in macro expansions (`PP.colMark`)
  let src ← match ← collectOutput (preprocessFrontEnd o (marks := true)) with
    | .ok s => pure s
    | .error e => return .error e
  if !parseIt then return .ok { preprocessed := src, tree := [], params := [] }
  -- the built-in package `std` (Annex G), unless the design has its own
  let stdTree ← if std.isSV then
      match parse stdPackageSource stdFile .sv2023 with
      | .ok t => pure t
      | .error e => return .error s!"internal error in the built-in package std: {e}"
    else pure []
  let tree ← match parse src "<command line>" std
      (if stdTree.isEmpty then [] else stdTypeNames) with
    | .ok t => pure t
    | .error e => return .error e
  let ownStd := tree.any fun | .package p => p.name == "std" | _ => false
  let tree := if ownStd then tree else stdTree ++ tree
  let mut params := []
  for (u, n, v) in o.params do
    let what := s!"-P {(u.map (· ++ ".")).getD ""}{n}"
    match parseArgument v what (o.standard.getD .sv2017) with
    | .ok e => params := params ++ [{ unit := u, name := n, value := e : TopParam }]
    | .error e => return .error e
  return .ok { preprocessed := src, tree, params }

end SV
