/-
Module: Operator precedence of the TLA+ parser

The precedence tables of `src/tlalang/tla_parser.cpp`: `infix_operators()`
(the ranges of Table 6 of "Specifying Systems", with associativity),
`is_flattened`, and the table `prefix_ops` of `parsert::parse_prefix`,
keyed by the canonical text that the parser stores in a PREFIX node.

    struct precedencet
    {
      int low, high;
      bool associative;
    };
-/

namespace TlaFrontend

/-- `precedencet`: a precedence range `low..high` and associativity. -/
structure Prec where
  low : Nat
  high : Nat
  assoc : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `infix_operators()`: the precedence of an infix operator, keyed by its
canonical text. -/
def infixPrec : String → Option Prec
  | "=>" => some ⟨1, 1, false⟩
  | "<=>" => some ⟨2, 2, false⟩
  | "~>" => some ⟨2, 2, false⟩
  | "-+->" => some ⟨2, 2, false⟩
  | "/\\" => some ⟨3, 3, true⟩
  | "\\/" => some ⟨3, 3, true⟩
  | "=" => some ⟨5, 5, false⟩
  | "#" => some ⟨5, 5, false⟩
  | "<" => some ⟨5, 5, false⟩
  | ">" => some ⟨5, 5, false⟩
  | "<=" => some ⟨5, 5, false⟩
  | ">=" => some ⟨5, 5, false⟩
  | "\\in" => some ⟨5, 5, false⟩
  | "\\notin" => some ⟨5, 5, false⟩
  | "\\subseteq" => some ⟨5, 5, false⟩
  | "\\subset" => some ⟨5, 5, false⟩
  | "\\supseteq" => some ⟨5, 5, false⟩
  | "\\supset" => some ⟨5, 5, false⟩
  | "\\prec" => some ⟨5, 5, false⟩
  | "\\preceq" => some ⟨5, 5, false⟩
  | "\\succ" => some ⟨5, 5, false⟩
  | "\\succeq" => some ⟨5, 5, false⟩
  | "\\sim" => some ⟨5, 5, false⟩
  | "\\simeq" => some ⟨5, 5, false⟩
  | "\\approx" => some ⟨5, 5, false⟩
  | "\\cong" => some ⟨5, 5, false⟩
  | "\\doteq" => some ⟨5, 5, false⟩
  | "\\ll" => some ⟨5, 5, false⟩
  | "\\gg" => some ⟨5, 5, false⟩
  | "\\sqsubset" => some ⟨5, 5, false⟩
  | "\\sqsubseteq" => some ⟨5, 5, false⟩
  | "\\sqsupset" => some ⟨5, 5, false⟩
  | "\\sqsupseteq" => some ⟨5, 5, false⟩
  | "\\propto" => some ⟨5, 5, false⟩
  | "\\asymp" => some ⟨5, 5, false⟩
  | "\\wr" => some ⟨9, 14, false⟩
  | "|-" => some ⟨5, 5, false⟩
  | "-|" => some ⟨5, 5, false⟩
  | "|=" => some ⟨5, 5, false⟩
  | "=|" => some ⟨5, 5, false⟩
  | ":=" => some ⟨5, 5, false⟩
  | "::=" => some ⟨5, 5, false⟩
  | "\\cdot" => some ⟨5, 14, true⟩
  | "@@" => some ⟨6, 6, true⟩
  | ":>" => some ⟨7, 7, false⟩
  | "<:" => some ⟨7, 7, false⟩
  | "\\" => some ⟨8, 8, false⟩
  | "\\cap" => some ⟨8, 8, true⟩
  | "\\cup" => some ⟨8, 8, true⟩
  | "\\sqcap" => some ⟨9, 13, true⟩
  | "\\sqcup" => some ⟨9, 13, true⟩
  | "\\uplus" => some ⟨9, 13, true⟩
  | ".." => some ⟨9, 9, false⟩
  | "..." => some ⟨9, 9, false⟩
  | "$" => some ⟨9, 13, true⟩
  | "$$" => some ⟨9, 13, true⟩
  | "??" => some ⟨9, 13, true⟩
  | "!!" => some ⟨9, 13, false⟩
  | "##" => some ⟨9, 13, true⟩
  | "+" => some ⟨10, 10, true⟩
  | "++" => some ⟨10, 10, true⟩
  | "(+)" => some ⟨10, 10, true⟩
  | "\\oplus" => some ⟨10, 10, true⟩
  | "%" => some ⟨10, 11, false⟩
  | "%%" => some ⟨10, 11, true⟩
  | "|" => some ⟨10, 11, true⟩
  | "||" => some ⟨10, 11, true⟩
  | "\\X" => some ⟨10, 13, true⟩
  | "-" => some ⟨11, 11, true⟩
  | "--" => some ⟨11, 11, true⟩
  | "(-)" => some ⟨11, 11, true⟩
  | "\\ominus" => some ⟨11, 11, true⟩
  | "*" => some ⟨13, 13, true⟩
  | "/" => some ⟨13, 13, false⟩
  | "//" => some ⟨13, 13, false⟩
  | "\\div" => some ⟨13, 13, false⟩
  | "\\circ" => some ⟨13, 13, true⟩
  | "(.)" => some ⟨13, 13, true⟩
  | "\\odot" => some ⟨13, 13, true⟩
  | "(/)" => some ⟨13, 13, false⟩
  | "\\oslash" => some ⟨13, 13, false⟩
  | "(\\X)" => some ⟨13, 13, true⟩
  | "\\otimes" => some ⟨13, 13, true⟩
  | "\\bigcirc" => some ⟨13, 13, true⟩
  | "\\bullet" => some ⟨13, 13, true⟩
  | "\\star" => some ⟨13, 13, true⟩
  | "&" => some ⟨13, 13, true⟩
  | "&&" => some ⟨13, 13, true⟩
  | "**" => some ⟨13, 13, true⟩
  | "^" => some ⟨14, 14, false⟩
  | "^^" => some ⟨14, 14, false⟩
  | _ => none

/-- `is_flattened`: operators whose chains are flattened into one n-ary
node. -/
def isFlattened (op : String) : Bool :=
  op == "/\\" || op == "\\/" || op == "\\X"

/-- The precedence range of a prefix operator, keyed by the canonical text
stored in the PREFIX node (`prefix_ops` in `parsert::parse_prefix`; the
associativity is irrelevant). -/
def prefixPrec : String → Option Prec
  | "~" => some ⟨4, 4, false⟩
  | "-." => some ⟨12, 12, false⟩
  | "[]" => some ⟨4, 15, false⟩
  | "<>" => some ⟨4, 15, false⟩
  | "ENABLED" => some ⟨4, 15, false⟩
  | "UNCHANGED" => some ⟨4, 15, false⟩
  | "SUBSET" => some ⟨8, 8, false⟩
  | "UNION" => some ⟨8, 8, false⟩
  | "DOMAIN" => some ⟨9, 9, false⟩
  | _ => none

/-- No canonical prefix operator is also an infix operator, so the
`left.op == t.text` test of the conflict check never succeeds for a prefix
operand. -/
theorem prefixPrec_infixPrec (s : String) (h : (prefixPrec s).isSome) :
    infixPrec s = none := by
  unfold prefixPrec at h
  split at h <;> first | rfl | simp at h

end TlaFrontend
