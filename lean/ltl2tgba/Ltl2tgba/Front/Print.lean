/-
Module: Front end — printing formulas and HOA automata

`LTL.toSpot` prints a formula in Spot's syntax for the HOA `name:` line.
It parenthesizes every binary operand that is itself a binary operator, so
the result re-parses to the same formula; it does not reproduce Spot's
normalisation (operand sorting, flattening), so names can differ from
Spot's.

`Aut.hoaLines` prints the automaton in the HOA format, version 1 or 1.1.
Like Spot's printer (`spot/twaalgos/hoa.cc`), it lists the property
`deterministic` whenever the automaton is (`Aut.isDetB`, sound by
`Aut.isDetB_spec` in `Proof/Det.lean`), and `colored` for `-p` (the
pipeline checks it, `Aut.coloredB_spec`), in Spot's order, and breaks the
`properties:` line where Spot does (`propLines`).  It writes the
acceptance condition, and the `acc-name:` that Spot's printer gives the
condition Spot reads from that line (`Front/SpotAcc.lean`).
`Aut.hoaText` is the text the executable prints.

The HOA printer is proved correct against the HOA reader of
`Spec/Hoa.lean` (`Hoa.read_hoaText` in `Proof/HoaRead.lean`,
`Hoa.printed_correct` in `Proof/HoaPrint.lean`).  The formula printer
(`LTL.toSpot`, for the `name:` line) and the text of the `acc-name:` line
are trusted, and tested by parsing their output with Spot.
-/

import Ltl2tgba.Spec.LTL
import Ltl2tgba.Spec.Omega
import Ltl2tgba.Impl.Det
import Ltl2tgba.Front.SpotAcc

namespace Ltl2tgba

/-- Escape `"` and `\` for a double-quoted string. -/
def escapeQuoted (s : String) : String :=
  s.foldl (fun acc c => if c == '"' || c == '\\' then acc.push '\\' |>.push c else acc.push c) ""

/-- A proposition name that Spot's scanner reads back unquoted in any
context. -/
def isBareAp (s : String) : Bool :=
  match s.toList with
  | c :: rest =>
      (c.isLower || c == '_') &&
      rest.all (fun d => d.isAlphanum || d == '_' || d == '.') &&
      !(rest.any fun d => d == 'F' || d == 'G' || d == 'X') &&
      !(["true", "false", "xor", "first_match"].contains s.toLower)
  | [] => false

namespace BoolF

/-- Whether a Boolean formula prints as a binary operator. -/
def isBinary : BoolF → Bool
  | .and .. | .or .. | .xor .. | .implies .. | .equiv .. => true
  | _ => false

/-- Print a Boolean formula in Spot's syntax, parenthesizing binary
operands that are binary operators. -/
def toSpot : BoolF → String
  | .tt => "1"
  | .ff => "0"
  | .ap p => if isBareAp p then p else "\"" ++ escapeQuoted p ++ "\""
  | .not a => "!" ++ (if a.isBinary || a == .tt || a == .ff then "(" ++ a.toSpot ++ ")" else a.toSpot)
  | .and a b => p a ++ " & " ++ p b
  | .or a b => p a ++ " | " ++ p b
  | .xor a b => p a ++ " xor " ++ p b
  | .implies a b => p a ++ " -> " ++ p b
  | .equiv a b => p a ++ " <-> " ++ p b
where
  p (a : BoolF) : String := if a.isBinary then "(" ++ a.toSpot ++ ")" else a.toSpot

end BoolF

namespace Sere

/-- Whether a SERE is a Boolean atom. -/
def isAtom : Sere → Bool
  | .bool _ => true
  | _ => false

/-- Braces around a non-atomic operand. -/
def brace (atom : Bool) (s : String) : String := if atom then s else "{" ++ s ++ "}"

/-- Print a SERE in Spot's syntax; every operand that is not an atom is
put in braces. -/
def toSpot : Sere → String
  | .bool b => if b.isBinary then "(" ++ b.toSpot ++ ")" else b.toSpot
  | .or r s => brace r.isAtom r.toSpot ++ " | " ++ brace s.isAtom s.toSpot
  | .andLM r s => brace r.isAtom r.toSpot ++ " && " ++ brace s.isAtom s.toSpot
  | .andNLM r s => brace r.isAtom r.toSpot ++ " & " ++ brace s.isAtom s.toSpot
  | .concat r s => brace r.isAtom r.toSpot ++ " ; " ++ brace s.isAtom s.toSpot
  | .fusion r s => brace r.isAtom r.toSpot ++ " : " ++ brace s.isAtom s.toSpot
  | .star r lo hi => brace r.isAtom r.toSpot ++ "[*" ++ toString lo ++ ".." ++
      (match hi with | some h => toString h | none => "") ++ "]"
  | .firstMatch r => "first_match(" ++ r.toSpot ++ ")"
  | .fplus r => brace r.isAtom r.toSpot ++ "[:+]"

end Sere

namespace LTL

/-- Whether a formula must be parenthesized as the operand of a prefix
operator: binary operators, and constants (`G0` would read as the
proposition `G0`). -/
def needsParenUnary : LTL → Bool
  | .tt | .ff => true
  | .and .. | .or .. | .xor .. | .implies .. | .equiv .. | .U ..
  | .R .. | .W .. | .M .. | .econcat .. | .uconcat .. => true
  | _ => false

/-- Whether a formula prints as a binary operator. -/
def isBinary : LTL → Bool
  | .and .. | .or .. | .xor .. | .implies .. | .equiv .. | .U ..
  | .R .. | .W .. | .M .. | .econcat .. | .uconcat .. => true
  | _ => false

/-- Parenthesize when `b`. -/
def paren (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

/-- Print in Spot's syntax. -/
def toSpot : LTL → String
  | .tt => "1"
  | .ff => "0"
  | .ap p => if isBareAp p then p else "\"" ++ escapeQuoted p ++ "\""
  | .not a => "!" ++ paren a.needsParenUnary a.toSpot
  | .next a => "X" ++ paren a.needsParenUnary a.toSpot
  | .strongNext a => "X[!]" ++ paren a.needsParenUnary a.toSpot
  | .eventually a => "F" ++ paren a.needsParenUnary a.toSpot
  | .always a => "G" ++ paren a.needsParenUnary a.toSpot
  | .and a b => paren a.isBinary a.toSpot ++ " & " ++ paren b.isBinary b.toSpot
  | .or a b => paren a.isBinary a.toSpot ++ " | " ++ paren b.isBinary b.toSpot
  | .xor a b => paren a.isBinary a.toSpot ++ " xor " ++ paren b.isBinary b.toSpot
  | .implies a b => paren a.isBinary a.toSpot ++ " -> " ++ paren b.isBinary b.toSpot
  | .equiv a b => paren a.isBinary a.toSpot ++ " <-> " ++ paren b.isBinary b.toSpot
  | .U a b => paren a.isBinary a.toSpot ++ " U " ++ paren b.isBinary b.toSpot
  | .R a b => paren a.isBinary a.toSpot ++ " R " ++ paren b.isBinary b.toSpot
  | .W a b => paren a.isBinary a.toSpot ++ " W " ++ paren b.isBinary b.toSpot
  | .M a b => paren a.isBinary a.toSpot ++ " M " ++ paren b.isBinary b.toSpot
  | .closure r => "{" ++ r.toSpot ++ "}"
  | .econcat r f => "{" ++ r.toSpot ++ "}<>-> " ++ paren f.isBinary f.toSpot
  | .uconcat r f => "{" ++ r.toSpot ++ "}[]-> " ++ paren f.isBinary f.toSpot

end LTL

namespace Label

/-- Whether a label prints as a disjunction or conjunction. -/
def isOr : Label → Bool
  | .or .. => true
  | _ => false

def isAndOr : Label → Bool
  | .or .. | .and .. => true
  | _ => false

/-- Print a HOA label expression; `&` binds tighter than `|`. -/
def toHoa : Label → String
  | .tt => "t"
  | .ff => "f"
  | .ap i => toString i
  | .not a => "!" ++ LTL.paren a.isAndOr a.toHoa
  | .and a b => LTL.paren a.isOr a.toHoa ++ "&" ++ LTL.paren b.isOr b.toHoa
  | .or a b => a.toHoa ++ " | " ++ b.toHoa

end Label

namespace AccCond

/-- Whether a condition prints as a disjunction. -/
def isOr : AccCond → Bool
  | .or .. => true
  | _ => false

/-- Print an acceptance condition as in HOA's `Acceptance:` line; `&`
binds tighter than `|`, so only disjunctions under a conjunction get
parentheses. -/
def toHoa : AccCond → String
  | .t => "t"
  | .f => "f"
  | .inf i => s!"Inf({i})"
  | .fin i => s!"Fin({i})"
  | .and a b => LTL.paren a.isOr a.toHoa ++ "&" ++ LTL.paren b.isOr b.toHoa
  | .or a b => a.toHoa ++ "|" ++ b.toHoa

/-- The HOA `acc-name:` of a condition over `k` sets, as Spot's printer
writes it for the condition that Spot reads from our `Acceptance:` line
(`Front/SpotAcc.lean`). -/
def accName (c : AccCond) (k : Nat) : Option String :=
  SpotAcc.hoaName k (SpotAcc.ofAcc c)

end AccCond

/-- Print a set of marks, ` {0 1}`, or nothing when empty. -/
def marksStr (ms : List Nat) : String :=
  if ms.isEmpty then "" else " {" ++ " ".intercalate (ms.map toString) ++ "}"

namespace Aut

/-- The `properties:` lines for the properties `ps`, in order, as Spot's
`print_hoa` writes them: a new line starts when the names on the current
one would exceed 60 characters (counting the space before each), except
in one-line output (`-Hl`, `%h`). -/
def propLines (oneLine : Bool) (ps : List String) : List String :=
  let step (acc : List String × String × Nat) (p : String) :=
    let (done, cur, left) := acc
    let l := p.length + 1
    if !oneLine && left < l then (done ++ [cur], "properties: " ++ p, 60 - l)
    else (done, cur ++ " " ++ p, left - l)
  let (done, cur, _) := ps.foldl step ([], "properties:", 60)
  done ++ [cur]

/-- The HOA text of the automaton, one header item or edge per line;
`oneLine` only affects where the `properties:` line is broken (the
caller joins the lines for one-line output). -/
def hoaLines (A : Aut) (name : String) (v11 : Bool) (complete : Bool)
    (oneLine : Bool := false) (colored : Bool := false) : List String :=
  let accName := match A.acc.accName A.numSets with
    | some n => ["acc-name: " ++ n]
    | none => []
  -- in the order of Spot's printer; `deterministic` whenever it holds
  let props := propLines oneLine <|
    ["trans-labels explicit-labels", if A.stateBased then "state-acc" else "trans-acc"] ++
    (if colored then ["colored"] else []) ++
    (if complete then ["complete"] else []) ++
    (if A.isDetB then ["deterministic"] else [])
  let header :=
    [ if v11 then "HOA: v1.1" else "HOA: v1",
      "name: \"" ++ escapeQuoted name ++ "\"",
      s!"States: {A.numStates}",
      s!"Start: {A.start}",
      s!"AP: {A.aps.length}" ++ String.join (A.aps.map fun p => " \"" ++ escapeQuoted p ++ "\"")
    ] ++ accName ++
    [ s!"Acceptance: {A.numSets} " ++ A.acc.toHoa ] ++ props ++
    [ "--BODY--" ]
  let body := (List.range A.numStates).flatMap fun q =>
    (s!"State: {q}" ++ marksStr (A.marksOf q)) ::
      (A.out q).map fun e => "[" ++ e.label.toHoa ++ "] " ++ toString e.dst ++ marksStr e.marks
  header ++ body ++ ["--END--"]

/-- The text the executable prints for the automaton: the lines of
`hoaLines`, joined by spaces and ended by a newline in one-line output
(`-Hl`), otherwise each ended by a newline. -/
def hoaText (A : Aut) (name : String) (v11 : Bool) (complete : Bool)
    (oneLine : Bool := false) (colored : Bool := false) : String :=
  let lines := A.hoaLines name v11 complete oneLine colored
  if oneLine then " ".intercalate lines ++ "\n"
  else String.join (lines.map (· ++ "\n"))

end Aut

end Ltl2tgba
