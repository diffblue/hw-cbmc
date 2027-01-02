/-
Module: SMV parse tree

Models `src/smvlang/smv_parse_tree.h` and the `exprt` trees built by
`src/smvlang/parser.y`.  Operators are an explicit enumeration rather than
irep ids, so that a pass that forgets one does not compile.

Two constructors, `sym` and `enumLit`, never come out of the parser: they
are what `smv_typecheckt::convert(exprt &)` turns an `smv_identifier` into
(a variable or define, and an enumeration constant, respectively).
-/

namespace Smv

/-- Unary operators, including the temporal ones. -/
inductive UnOp where
  | not | neg | abs | word1 | bool | toint | signed | unsigned | sizeof | next
  -- CTL
  | AX | AF | AG | EX | EF | EG
  -- LTL, including past
  | X | F | G | Y | Z | H | O
deriving Repr, BEq, DecidableEq, Inhabited

/-- Binary operators. `index` is `a[i]`. -/
inductive BinOp where
  | xnor | implies | iff
  | eq | ne | lt | le | gt | ge
  | add | sub | mul | div | mod | shr | shl
  | index | concat | union | range | setin
  | max | min | swconst | uwconst | extend | resize
  -- CTL
  | AU | EU | AR | ER
  -- LTL; `V` is parsed as `R`
  | U | R | S | T
deriving Repr, BEq, DecidableEq, Inhabited

/-- Operators with a list of operands.  `and`, `or` and `xor` are built by
`j_binary`, which flattens nested applications of the same operator. -/
inductive NOp where
  | and | or | xor | count | set
deriving Repr, BEq, DecidableEq, Inhabited

/-- Real-time CTL operators `EBF`, `ABF`, `EBG`, `ABG`, and the bounded
until operators `A[p BU a..b q]`, `E[p BU a..b q]`. -/
inductive RtOp where
  | EBF | ABF | EBG | ABG
deriving Repr, BEq, DecidableEq, Inhabited

inductive Expr where
  | tt | ff
  /-- decimal number, as written -/
  | num (s : String)
  /-- word constant, as written, e.g. `0ub8_10` -/
  | word (s : String)
  | ident (name : String)
  | member (e : Expr) (component : String)
  | self
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (a b : Expr)
  | nary (op : NOp) (args : List Expr)
  | ite (c t e : Expr)
  /-- `e[hi:lo]` -/
  | bitsel (e hi lo : Expr)
  | cases (cs : List (Expr × Expr))
  /-- `H [a, b] e` and `O [a, b] e`; the type checker rejects these -/
  | boundedPast (op : UnOp) (lo hi : String) (e : Expr)
  | rt (op : RtOp) (lo hi : String) (e : Expr)
  /-- `A[a BU lo..hi b]` (universal) and `E[...]` -/
  | bu (universal : Bool) (a : Expr) (lo hi : String) (b : Expr)
  /-- after `convert`: a variable or define, by flattened name -/
  | sym (name : String)
  /-- after `convert`: an enumeration constant -/
  | enumLit (name : String)
deriving Repr, BEq, Inhabited

inductive TypeSpec where
  | bool
  /-- `word[w]` (signed := none), `unsigned word[w]`, `signed word[w]` -/
  | word (signed : Option Bool) (width : Expr)
  | enum (elements : List String)
  /-- `a..b`; the grammar only admits unsigned numbers -/
  | range (lo hi : String)
  | array (lo hi : Expr) (element : TypeSpec)
  | inst (module : String) (args : List Expr)
  | process (module : String) (args : List Expr)
deriving Repr, BEq, Inhabited

/-- The elements of `smv_parse_treet::modulet::elementt`. -/
inductive Element where
  /-- `VAR` (input := false) and `IVAR` (input := true) -/
  | var (input : Bool) (name : Expr) (type : TypeSpec)
  /-- one per element of an enumeration type; emitted by the parser *before*
  the `VAR` it occurs in -/
  | enumDecl (name : String)
  | define (lhs rhs : Expr)
  | assignCurrent (lhs rhs : Expr)
  | assignInit (lhs rhs : Expr)
  | assignNext (lhs rhs : Expr)
  | init (e : Expr)
  | trans (e : Expr)
  | invar (e : Expr)
  | fairness (e : Expr)
  | ctlspec (name : Option String) (e : Expr)
  | ltlspec (name : Option String) (e : Expr)
  | invarspec (name : Option String) (e : Expr)
deriving Repr, BEq, Inhabited

structure LElement where
  line : Nat
  elem : Element
deriving Repr, Inhabited

structure Module where
  name : String
  params : List String
  elements : List LElement
  line : Nat
deriving Repr, Inhabited

abbrev ParseTree := List Module

end Smv
