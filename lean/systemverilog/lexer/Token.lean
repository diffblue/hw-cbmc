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
  /-- the text of an unsized decimal number without a base if it has
  leading zeros (for the tables of UDPs, 29.3.4), otherwise empty -/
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

structure Token where
  tok : Tok
  pos : Pos
  /-- The standard in effect where the token occurs (22.14). -/
  std : Standard := .sv2023
  /-- the position of a `` `resetall `` directive (22.3) between the
  previous token and this one -/
  resetall : Option Pos := none
  deriving Repr, Inhabited

end SV
