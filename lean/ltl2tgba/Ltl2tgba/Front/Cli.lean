/-
Module: Front end — the command line

Option handling as in Spot's `ltl2tgba`, which uses GNU argp: short options
can be grouped (`-BC`), short option arguments can be attached (`-fa`) or
separate, long options can be abbreviated to any unique prefix, and
`--opt=ARG` or `--opt ARG` give arguments.  Formulas come from `-f`, from
`-F FILE` (one per line, `-` for standard input), from positional
arguments, or from standard input when there is none of these.

Options of `ltl2tgba` that this implementation does not support are
recognised and rejected with an error naming them, exit status 2.  So is
`-G` with `-D` (deterministic generic automata, which Spot obtains by
determinization).  The arguments of `-P`/`--parity` and
`-p`/`--colored-parity` are matched as Spot's `argmatch` does (a unique
prefix, or a prefix shared only by synonyms), with Spot's messages.
Like Spot, the last of `-b`, `-B`, `--tgba`, `-G`, `-P`, `-p`, `-M` sets
the acceptance type.
-/

import Ltl2tgba.SpotContract.Options

namespace Ltl2tgba
namespace Cli

/-- Whether an option takes an argument. -/
inductive ArgKind where
  | none | required | optional
  deriving DecidableEq

/-- What an option does here. -/
inductive Action where
  | formula | file | negate
  | buchi | sba | tgba | stateBased | complete | generic | deterministic
  | parity | coloredParity  -- `-P`, `-p`
  | monitor          -- `-M`
  | small            -- `-a`, `--small`: no longer prefer deterministic
  | hoa | quiet
  | ignore           -- accepted, without effect on the result
  | help | version
  | redirectSinks    -- our extension: sink redirection on
  | name | output     -- `--name=FORMAT`, `-o FORMAT`
  | unsupported
  deriving DecidableEq

/-- The long options of `ltl2tgba` 2.16.3, with their short forms, and
`--redirect-sinks`, our extension (no Spot option starts with `r`). -/
def longOptions : List (String × Option Char × ArgKind × Action) :=
  [ ("formula", some 'f', .required, .formula),
    ("file", some 'F', .required, .file),
    ("lbt-input", none, .none, .unsupported),
    ("lenient", none, .none, .unsupported),
    ("ltlf", none, .none, .unsupported),
    ("negate", none, .none, .negate),
    ("extra-options", some 'x', .required, .unsupported),
    ("buchi", some 'b', .none, .buchi),
    ("Buchi", none, .none, .buchi),
    ("sba", some 'B', .none, .sba),
    ("ba", none, .none, .sba),
    ("cobuchi", none, .none, .unsupported),
    ("coBuchi", none, .none, .unsupported),
    ("complete", some 'C', .none, .complete),
    ("generic", some 'G', .none, .generic),
    ("monitor", some 'M', .none, .monitor),
    ("colored-parity", some 'p', .optional, .coloredParity),
    ("parity", some 'P', .optional, .parity),
    ("state-based-acceptance", some 'S', .none, .stateBased),
    ("sbacc", none, .none, .stateBased),
    ("tgba", none, .none, .tgba),
    ("gba", none, .none, .tgba),
    ("unambiguous", some 'U', .none, .unsupported),
    ("utf8", some '8', .none, .ignore),
    ("check", none, .optional, .unsupported),
    ("dot", some 'd', .optional, .unsupported),
    ("hoaf", some 'H', .optional, .hoa),
    ("lbtt", none, .optional, .unsupported),
    ("name", none, .required, .name),
    ("output", some 'o', .required, .output),
    ("quiet", some 'q', .none, .quiet),
    ("spin", some 's', .optional, .unsupported),
    ("stats", none, .required, .unsupported),
    ("format", none, .required, .unsupported),
    ("any", some 'a', .none, .small),
    ("deterministic", some 'D', .none, .deterministic),
    ("small", none, .none, .small),
    ("high", none, .none, .ignore),
    ("low", none, .none, .ignore),
    ("medium", none, .none, .ignore),
    ("help", none, .none, .help),
    ("version", none, .none, .version),
    -- our extension, not an option of Spot
    ("redirect-sinks", none, .none, .redirectSinks) ]

/-- Where a formula comes from. -/
inductive Source where
  | arg (text : String)
  | file (name : String)
  deriving Inhabited

/-- Parsed command line. -/
structure Config where
  opts : Options := {}
  sources : List Source := []
  hoa11 : Bool := false
  singleLine : Bool := false
  quiet : Bool := false
  redirectSinks : Bool := false
  /-- `--name=FORMAT`; Spot's default is `%f` -/
  name : Option String := none
  /-- `-o FORMAT` -/
  output : Option String := none
  help : Bool := false
  version : Bool := false
  deriving Inhabited

/-- Whether a `-F` argument has Spot's `FILE/COLUMN` form (a CSV column),
which is not supported.  Like Spot, `Main` only treats it so when no file
has the whole name. -/
def csvColumn (f : String) : Bool :=
  let parts := f.splitOn "/"
  parts.length > 1 && parts.getLast!.all Char.isDigit && !parts.getLast!.isEmpty

/-- The arguments of `--parity` and `--colored-parity`, in Spot's order,
with the kind (`some true`: max) and style (`some true`: odd) they ask
for. -/
def parityArgs : List (String × Option Bool × Option Bool) :=
  [ ("any", none, none), ("min", some false, none), ("max", some true, none),
    ("odd", none, some true), ("even", none, some false),
    ("min odd", some false, some true), ("odd min", some false, some true),
    ("min even", some false, some false), ("even min", some false, some false),
    ("max odd", some true, some true), ("odd max", some true, some true),
    ("max even", some true, some false), ("even max", some true, some false) ]

/-- The list of valid arguments in Spot's `argmatch_valid` format:
synonyms on one line. -/
def validArgs : String :=
  let lines := parityArgs.foldl (fun (acc : List (String × Option Bool × Option Bool)) x =>
    match acc with
    | (s, v) :: rest => if v == x.2 then (s ++ s!", '{x.1}'", v) :: rest else (s!"'{x.1}'", x.2) :: acc
    | [] => [(s!"'{x.1}'", x.2)]) []
  "Valid arguments are:" ++ String.join (lines.reverse.map fun (s, _) => "\n  - " ++ s)

/-- Spot's `argmatch`: an exact match, or the only match up to synonyms
of a prefix. -/
def matchParity (opt arg : String) : Except String (Option Bool × Option Bool) :=
  let r := parityArgs.foldl (fun (acc : Option (Option Bool × Option Bool) × Bool × Bool) x =>
    let (m, amb, exact) := acc
    if exact || !x.1.startsWith arg then acc
    else if x.1.length == arg.length then (some x.2, false, true)
    else match m with
      | none => (some x.2, amb, false)
      | some v => (m, amb || v != x.2, false)) (none, false, false)
  match r with
  | (some v, false, _) => .ok v
  | (some _, true, _) => .error s!"ambiguous argument '{arg}' for '{opt}'\n{validArgs}"
  | (none, _, _) => .error s!"invalid argument '{arg}' for '{opt}'\n{validArgs}"

/-- `-P`/`-p` (`colored`): parity acceptance; an argument sets the kind and
style, none keeps those of an earlier parity option. -/
def applyParity (c : Config) (colored : Bool) (arg : Option String) : Except String Config := do
  let o := c.opts
  let (mx, od) ← match arg with
    | some a => matchParity (if colored then "--colored-parity" else "--parity") a
    | none => .ok (if o.parity then (o.parityMax, o.parityOdd) else (none, none))
  let o := { o with parity := true, parityMax := mx, parityOdd := od }
  return { c with opts := { o with buchi := false, generic := false, monitor := false,
                                   colored := o.colored || colored } }

/-- Another acceptance type than parity: `-P`, `-p` and `-M` no longer
apply (`-M` sets `monitor` again). -/
def noParity (o : Options) : Options := { o with parity := false, colored := false, monitor := false }

/-- Apply one option. -/
def apply (c : Config) (display : String) (act : Action) (arg : Option String) :
    Except String Config :=
  match act with
  | .parity => applyParity c false arg
  | .coloredParity => applyParity c true arg
  | .formula => .ok { c with sources := c.sources ++ [.arg (arg.getD "")] }
  | .file => .ok { c with sources := c.sources ++ [.file (arg.getD "")] }
  | .negate => .ok { c with opts := { c.opts with negate := true } }
  | .buchi => .ok { c with opts := { noParity c.opts with buchi := true, generic := false } }
  | .sba => .ok { c with opts := { noParity c.opts with buchi := true, stateBased := true, generic := false } }
  | .tgba => .ok { c with opts := { noParity c.opts with buchi := false, generic := false } }
  | .generic => .ok { c with opts := { noParity c.opts with buchi := false, generic := true } }
  | .monitor => .ok { c with opts := { noParity c.opts with buchi := false, generic := false, monitor := true } }
  | .stateBased => .ok { c with opts := { c.opts with stateBased := true } }
  | .complete => .ok { c with opts := { c.opts with complete := true } }
  | .deterministic => .ok { c with opts := { c.opts with deterministic := true } }
  | .small => .ok { c with opts := { c.opts with deterministic := false } }
  | .quiet => .ok { c with quiet := true }
  | .redirectSinks => .ok { c with redirectSinks := true }
  | .name => .ok { c with name := arg }
  | .output => .ok { c with output := arg }
  | .ignore => .ok c
  | .help => .ok { c with help := true }
  | .version => .ok { c with version := true }
  | .unsupported => .error s!"option '{display}' is not supported by this implementation"
  | .hoa =>
      match arg with
      | none => .ok c
      | some a =>
          let (v11, rest) :=
            if a.startsWith "1.1" then (true, a.drop 3)
            else if a.startsWith "1" then (false, a.drop 1)
            else (c.hoa11, a.toSlice)
          let rest := rest.toString
          if rest.all (fun ch => ch == 's' || ch == 'l') then
            .ok { c with hoa11 := v11, singleLine := c.singleLine || rest.any (· == 'l') }
          else
            .error s!"option '{display}={a}': only the HOA modifiers 1, 1.1, s and l are supported"

/-- Look up a possibly abbreviated long option. -/
def findLong (name : String) : Except String (String × ArgKind × Action) :=
  match longOptions.find? (fun (n, _, _, _) => n == name) with
  | some (n, _, k, a) => .ok (n, k, a)
  | none =>
      let ms := longOptions.filter fun (n, _, _, _) => n.startsWith name
      match ms with
      | [] => .error s!"unrecognized option '--{name}'"
      | (n, _, k, a) :: rest =>
          -- several names may denote the same option; that is no ambiguity
          if rest.all (fun (_, _, k', a') => a' == a && k' == k) && a != .unsupported then
            .ok (n, k, a)
          else if rest.all (fun (n', _, _, _) => n'.toLower == n.toLower) then
            .ok (n, k, a)
          else
            Except.error <| s!"option '--{name}' is ambiguous; possibilities:" ++
              String.join (ms.map fun (n, _, _, _) => s!" '--{n}'")

/-- The outcome of reading one argument: done, or an option that takes the
next argument as its value. -/
inductive Step where
  | done (c : Config)
  | need (display : String) (act : Action) (c : Config)

/-- Short options grouped in one argument, after the `-`. -/
def shorts (c : Config) : List Char → Except String Step
  | [] => .ok (.done c)
  | ch :: more =>
    match longOptions.find? (fun (_, s, _, _) => s == some ch) with
    | none => .error s!"invalid option -- '{ch}'"
    | some (_, _, kind, act) =>
      match kind with
      | .none => do shorts (← apply c s!"-{ch}" act none) more
      | .optional =>
          let arg := if more.isEmpty then none else some (String.ofList more)
          return .done (← apply c s!"-{ch}" act arg)
      | .required =>
          if more.isEmpty then .ok (.need s!"-{ch}" act c)
          else return .done (← apply c s!"-{ch}" act (some (String.ofList more)))

/-- One option argument (starting with `-`, not `-` or `--`). -/
def classify (c : Config) (a : String) : Except String Step :=
  if a.startsWith "--" then
    let body := (a.drop 2).toString
    let (name, inlineArg) : String × Option String :=
      match body.splitOn "=" with
      | [n] => (n, none)
      | n :: vs => (n, some ("=".intercalate vs))
      | [] => (body, none)
    match findLong name with
    | .error e => .error e
    | .ok (n, kind, act) =>
      match kind, inlineArg with
      | .none, some _ => .error s!"option '--{n}' doesn't allow an argument"
      | .required, none => .ok (.need s!"--{n}" act c)
      | _, arg => return .done (← apply c s!"--{n}" act arg)
  else shorts c (a.drop 1).toString.toList

/-- Parse the command line. -/
def parseArgs (args : List String) (c : Config := {}) (onlyPos : Bool := false) :
    Except String Config :=
  match args with
  | [] => .ok c
  | a :: rest =>
    if onlyPos || a == "-" || !a.startsWith "-" then
      parseArgs rest { c with sources := c.sources ++ [.arg a] } onlyPos
    else if a == "--" then parseArgs rest c true
    else
      match classify c a with
      | .error e => .error e
      | .ok (.done c') => parseArgs rest c' onlyPos
      | .ok (.need display act c') =>
        match rest with
        | v :: rest' =>
          match apply c' display act (some v) with
          | .ok c'' => parseArgs rest' c'' onlyPos
          | .error e => .error e
        | [] => .error s!"option '{display}' requires an argument"

/-- Parse the command line and reject combinations that are not
supported. -/
def parse (args : List String) : Except String Config := do
  let c ← parseArgs args
  if c.opts.generic && c.opts.deterministic then
    .error "options '-G' and '-D' together (deterministic generic automata) are not supported by this implementation"
  else .ok c

end Cli
end Ltl2tgba
