/-
Module: Specification of the TLA+ scanner

Properties of the token sequence produced by the TLA+ scanner
(`tla_scan`, `tla_scan_expression`), stated independently of the
implementation in `TlaFrontend/Impl/Scanner.lean`.  The theorems that the
implementation has them are in `TlaFrontend/Proof/Scanner.lean`.

The position convention (that of `tla_flex_scannert::advance` in the C++):
the scanner starts at a given line and column (1, 1 for a module file); a
newline byte moves to column 1 of the next line, a UTF-8 continuation byte
(`10xxxxxx`) does not move, and every other byte (including a tab, `\r`, or a
byte that is not valid UTF-8) moves one column to the right.  So a column
counts characters (code points) of valid UTF-8, not bytes, and a tab is one
column.  The position of a token is the position of the first byte of its
text in the input.
-/

import TlaFrontend.Syntax.Token

namespace TlaFrontend

namespace Spec

/-- The position after the byte `b`, at position `p` (line, column). -/
def nextPos (p : Nat × Nat) (b : UInt8) : Nat × Nat :=
  if b.toNat = 10 then (p.1 + 1, 1)
  else if 128 ≤ b.toNat ∧ b.toNat < 192 then p
  else (p.1, p.2 + 1)

/-- The position after the bytes `l`, starting at `line`, `column`. -/
def posAfter (line column : Nat) (l : List UInt8) : Nat × Nat :=
  l.foldl nextPos (line, column)

/-- The reserved words of TLA+ that the scanner knows: the keywords of the
C++ scanner, and the fairness prefixes `WF_` and `SF_`. -/
def reservedWords : List String :=
  ["ASSUME", "ASSUMPTION", "AXIOM", "BOOLEAN", "CASE", "CHOOSE", "CONSTANT",
   "CONSTANTS", "DOMAIN", "ELSE", "ENABLED", "EXCEPT", "EXTENDS", "FALSE",
   "IF", "IN", "INSTANCE", "LET", "LOCAL", "MODULE", "OTHER", "STRING",
   "SUBSET", "THEN", "THEOREM", "TRUE", "UNCHANGED", "UNION", "VARIABLE",
   "VARIABLES", "WITH", "LAMBDA", "RECURSIVE", "LEMMA", "PROPOSITION",
   "COROLLARY", "PROOF", "BY", "OBVIOUS", "OMITTED", "QED", "USE", "HIDE",
   "DEF", "DEFS", "DEFINE", "HAVE", "PICK", "PROVE", "SUFFICES", "TAKE",
   "WITNESS", "NEW", "ACTION", "STATE", "TEMPORAL", "ONLY", "WF_", "SF_"]

/-- `t` is strictly before `u` in (line, column) order. -/
def Before (t u : Token) : Prop :=
  t.line < u.line ∨ (t.line = u.line ∧ t.column < u.column)

/-! ## (2) Positions and END_OF_FILE -/

/-- The token positions are strictly increasing: every token is before every
later one. -/
def PositionsIncreasing (ts : Array Token) : Prop :=
  ts.toList.Pairwise Before

/-- The last token is END_OF_FILE, and no other one is. -/
def EofLastUnique (ts : Array Token) : Prop :=
  ∃ init t, ts.toList = init ++ [t] ∧ t.kind = .endOfFile ∧
    ∀ u ∈ init, u.kind ≠ .endOfFile

/-! ## (3) Keywords and identifiers -/

/-- Every KEYWORD token's text is a reserved word. -/
def KeywordsReserved (ts : Array Token) : Prop :=
  ∀ t ∈ ts.toList, t.kind = .keyword → t.text ∈ reservedWords

/-- No IDENT token's text is a reserved word.  This does NOT hold for the
scanner (see `IdentsNotReservedExceptSubscripts`): in `WF_IF` the subscript
`IF` is an IDENT. -/
def IdentsNotReserved (ts : Array Token) : Prop :=
  ∀ t ∈ ts.toList, t.kind = .ident → t.text ∉ reservedWords

/-- `k`, `t` are the fairness prefix `WF_` or `SF_` and its subscript, which
directly follows it on the same line. -/
def FairnessSubscript (k t : Token) : Prop :=
  k.kind = .keyword ∧ (k.text = "WF_" ∨ k.text = "SF_") ∧ k.line = t.line ∧
    k.column + 3 = t.column

/-- An IDENT token whose text is a reserved word is the subscript of a
directly preceding `WF_` or `SF_` (as in `WF_IF`). -/
def IdentsNotReservedExceptSubscripts (ts : Array Token) : Prop :=
  ∀ i (h : i < ts.size), ts[i].kind = .ident → ts[i].text ∈ reservedWords →
    ∃ (h0 : 0 < i), FairnessSubscript (ts[i - 1]'(by omega)) ts[i]

/-! ## (4) Position soundness of identifiers -/

/-- The bytes `bs` occur in `input` at the position of token `t`: at some
offset whose position (`posAfter` of the bytes before it) is the token's. -/
def OccursAt (input : List UInt8) (line column : Nat) (t : Token)
    (bs : List UInt8) : Prop :=
  ∃ off, posAfter line column (input.take off) = (t.line, t.column) ∧
    (input.drop off).take bs.length = bs

/-- The text of `t` is ASCII and its bytes occur in `input` at the token's
position. -/
def TextAt (input : List UInt8) (line column : Nat) (t : Token) : Prop :=
  (∀ c ∈ t.text.toList, c.toNat < 128) ∧
    OccursAt input line column t (t.text.toList.map fun c => c.toNat.toUInt8)

/-- Every IDENT token's text occurs in the input at the token's position.
This does NOT hold for the scanner (see `IdentPositionsSound`): ℕ is the
IDENT `Nat`. -/
def IdentTextsAt (input : List UInt8) (line column : Nat)
    (ts : Array Token) : Prop :=
  ∀ t ∈ ts.toList, t.kind = .ident → TextAt input line column t

/-- The Unicode spellings of identifiers: ℕ, ℤ and ℝ are the IDENTs `Nat`,
`Int` and `Real`. -/
def unicodeIdents : List (String × List UInt8) :=
  [("Nat", [0xe2, 0x84, 0x95]), ("Int", [0xe2, 0x84, 0xa4]),
   ("Real", [0xe2, 0x84, 0x9d])]

/-- The text of the IDENT token `t` occurs in the input at the token's
position, except that ℕ, ℤ, ℝ are the IDENTs `Nat`, `Int`, `Real`. -/
def IdentSound (input : List UInt8) (line column : Nat) (t : Token) : Prop :=
  TextAt input line column t ∨
    ∃ u ∈ unicodeIdents, t.text = u.1 ∧ OccursAt input line column t u.2

/-- Every IDENT token is `IdentSound`. -/
def IdentPositionsSound (input : List UInt8) (line column : Nat)
    (ts : Array Token) : Prop :=
  ∀ t ∈ ts.toList, t.kind = .ident → IdentSound input line column t

/-- All the properties that the scanner's result has, for the input `input`
scanned from `line`, `column`. -/
def ScanProperties (input : List UInt8) (line column : Nat)
    (ts : Array Token) : Prop :=
  PositionsIncreasing ts ∧ EofLastUnique ts ∧ KeywordsReserved ts ∧
    IdentsNotReservedExceptSubscripts ts ∧
    IdentPositionsSound input line column ts

end Spec

end TlaFrontend
