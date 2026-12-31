/-
  Tokens and source positions (IEEE 1800-2023 Clause 5).
-/

import lexer.Standard

namespace SV

/-- A source position: file name, line and column (both 1-based).  The
file and line follow `` `line `` directives (22.12), so that positions in
preprocessed text refer to the original source. -/
structure Pos where
  file : String := ""
  line : Nat := 0
  col  : Nat := 0
  deriving DecidableEq, Repr, Inhabited

instance : ToString Pos where
  toString p := if p.file.isEmpty then s!"{p.line}:{p.col}" else s!"{p.file}:{p.line}:{p.col}"

/-- The position in the format of the C++ tools (`ebmc`, `vlsim`), which
has no column: the output of `svsim`. -/
def Pos.loc (p : Pos) : String :=
  if p.file.isEmpty then s!"line {p.line}" else s!"file {p.file} line {p.line}"

/-- The position of its text `file:line:col`. -/
def Pos.parse? (s : String) : Option Pos :=
  match (s.splitOn ":").reverse with
  | c :: l :: f :: fs =>
    match l.toNat?, c.toNat? with
    | some line, some col => some { file := ":".intercalate (f :: fs).reverse, line, col }
    | _, _ => none
  | _ => none

/-- The position at the start of an error message of the front end
(`file:line:col: ...`), and the rest of the message. -/
def splitPos (msg : String) : Option (Pos × String) :=
  match msg.splitOn ": " with
  | [] | [_] => none
  | p :: rest => (Pos.parse? p).map (·, ": ".intercalate rest)

/-! ## Literals (A.8.7, A.8.8) -/

/-- Base of an integral number (5.7.1). -/
inductive Base where
  | dec | bin | oct | hex
  deriving DecidableEq, Repr, Inhabited

/-- An `integral_number` (A.8.7).  `digits` is normalized: underscores
removed, lower case, and `?` replaced by `z`.  For an unsized unbased
decimal number (e.g. `12`), `size = none`, `based = false`. -/
structure IntLit where
  size   : Option Nat
  based  : Bool
  signed : Bool
  base   : Base
  digits : String
  /-- the digits as written where `digits` does not show them, otherwise
  empty: those of an unsized decimal number without a base if it has
  leading zeros (for the tables of UDPs, 29.3.4), and those of a based
  number (lower case, without underscores) if it has a `?` (for the
  descriptions of properties).  Not part of the value: `?` is an
  alternative for `z` (5.7.1). -/
  raw    : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Tokens. -/
inductive Tok where
  | ident (s : String)
  | sysIdent (s : String)
  | kw (s : String)
  | int (l : IntLit)
  | real (text : String)
  | time (text : String)
  | unbased (c : Char)
  | str (s : String)
  | op (s : String)
  | eof
  deriving DecidableEq, Repr, Inhabited

/-- The power of ten (in seconds) of a time unit (Table 3-1): `s` is 0,
`fs` is -15. -/
def timeUnitExp? (u : String) : Option Int :=
  match u with
  | "s" => some 0 | "ms" => some (-3) | "us" => some (-6)
  | "ns" => some (-9) | "ps" => some (-12) | "fs" => some (-15)
  | _ => none

/-- The power of ten (in seconds) of a time value `1`, `10` or `100`
and a unit, as in `` `timescale `` (22.7) and `timeunit` (3.14.2.2),
with blanks ignored: `100ps` is -10. -/
def timeValueExp? (s : String) : Option Int := do
  let s := String.ofList (s.toList.filter (fun c => c != ' ' && c != '\t'))
  let digits := String.ofList (s.toList.takeWhile Char.isDigit)
  let k ← ["1", "10", "100"].idxOf? digits
  let u ← timeUnitExp? (s.drop digits.length).toString
  return u + k

/-- The time unit and precision of the arguments of `` `timescale ``
(22.7), as powers of ten in seconds. -/
def timescaleArgs? (args : String) : Option (Int × Int) :=
  match args.splitOn "/" with
  | [u, p] => do return (← timeValueExp? u, ← timeValueExp? p)
  | _ => none

structure Token where
  tok : Tok
  pos : Pos
  /-- The standard in effect where the token occurs (22.14). -/
  std : Standard := .sv2023
  /-- the first of the directives `` `resetall ``, `` `default_nettype ``,
  `` `begin_keywords `` and `` `end_keywords `` between the previous token
  and this one, with its position: they are not allowed inside a design
  element (22.3, 22.8, 22.14) -/
  directive : Option (String × Pos) := none
  /-- the `` `default_nettype `` in effect where the token occurs (22.8):
  a net type or `none` -/
  nettype : String := "wire"
  /-- the time unit and precision of the `` `timescale `` in effect
  (22.7), as powers of ten in seconds -/
  timescale : Option (Int × Int) := none
  deriving Repr, Inhabited

end SV
