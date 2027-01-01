/-
Module: SMV parser

Models the grammar in `src/smvlang/parser.y`.  The expression grammar is a
Bison grammar with precedence declarations; here it is a precedence-climbing
parser whose levels are those of the `%left`/`%right` lines, low to high:

| level | operators                                                  |
|-------|------------------------------------------------------------|
| 1     | `->` (right associative)                                   |
| 2     | `<->`                                                      |
| 3     | `? :`                                                      |
| 4     | `|`, `xor`, `xnor`                                         |
| 5     | `&`                                                        |
| 6     | all temporal operators, prefix (`AG`, `X`, …) and infix (`U`, `R`, `V`, `S`, `T`) |
| 7     | `=`, `!=`, `<`, `>`, `<=`, `>=`                            |
| 8     | `union`                                                    |
| 9     | `in`                                                       |
| 10    | `..`                                                       |
| 11    | `<<`, `>>`                                                 |
| 12    | `+`, `-`                                                   |
| 13    | `*`, `/`, `mod`                                            |
| 14    | `::`                                                       |
| 15    | unary `-`                                                  |
| 16    | `!`                                                        |
| 17    | `.`, `[`                                                   |

A prefix operator of level `q` takes as operand an expression whose infix
operators are all above `q`: this is what Bison does when the rule
`OP basic_expr` has the precedence of `OP` and the lookahead is an infix
operator of level `≤ q`.  Hence `AG p & q` is `(AG p) & q` and
`AG x = 1` is `AG (x = 1)`.

Inside `A[ p U q ]` both operands stop at level 6: with lookahead `&`, Bison
reduces the infix LTL `p U q` (level 6 > 5), after which the `A[...]` rule
cannot complete, so `A[p U q & r]` is a syntax error, as here.

Error messages are not Bison's; the exit status is what is compared.
-/

import SmvFrontend.Syntax.Lexer
import SmvFrontend.Syntax.Ast

namespace Smv

structure ParseError where
  line : Nat
  msg : String

abbrev P := ReaderT (Array Token) (StateT Nat (Except ParseError))

namespace Parser

def peekTok (k : Nat := 0) : P Token := do
  let ts ← read
  let i ← get
  return ts.getD (i + k) (ts.back?.getD ⟨.eof, 0⟩)

def peek (k : Nat := 0) : P Tok := return (← peekTok k).tok

def line : P Nat := return (← peekTok).line

def advance : P Unit := modify (· + 1)

def fail {α} (msg : String) : P α := do
  throw ⟨← line, msg⟩

def unexpected {α} (expecting : String := "") : P α := do
  let t ← peek
  let e := if expecting.isEmpty then "" else s!", expecting {expecting}"
  fail s!"syntax error, unexpected {t.describe}{e}"

def isSym (s : String) : P Bool := return (← peek) == .sym s
def isKw (s : String) : P Bool := return (← peek) == .kw s

def expectSym (s : String) : P Unit := do
  if ← isSym s then advance else unexpected s!"'{s}'"

def expectKw (s : String) : P Unit := do
  if ← isKw s then advance else unexpected s

def number : P String := do
  match ← peek with
  | .number n => advance; return n
  | _ => unexpected "number"

/-- `identifier : IDENTIFIER | QIDENTIFIER`, with the backslash removed -/
def identifier : P String := do
  match ← peek with
  | .ident s => advance; return s
  | .qident s => advance; return (s.drop 1).toString
  | _ => unexpected "identifier"

/-- Tokens in FIRST(basic_expr).  Note that `init` is not one. -/
def startsExpr : Tok → Bool
  | .ident _ | .qident _ | .number _ | .word _ => true
  | .sym s => ["(", "!", "-", "{"].contains s
  | .kw s => [ "TRUE", "FALSE", "self", "abs", "max", "min", "word1", "bool",
               "toint", "count", "swconst", "uwconst", "signed", "unsigned",
               "sizeof", "extend", "resize", "case", "next",
               "AX", "AF", "AG", "EX", "EF", "EG", "A", "E", "F", "G", "X",
               "Y", "Z", "H", "O", "EBF", "ABF", "EBG", "ABG" ].contains s
  | _ => false

/-- `j_binary`: flatten into an existing application of the same operator,
appending; the right operand's arguments come first if only it matches. -/
def jBinary (op : NOp) (a b : Expr) : Expr :=
  match a, b with
  | .nary op' as, _ => if op' == op then .nary op (as ++ [b]) else
      match b with
      | .nary op'' bs => if op'' == op then .nary op (bs ++ [a]) else .nary op [a, b]
      | _ => .nary op [a, b]
  | _, .nary op' bs => if op' == op then .nary op (bs ++ [a]) else .nary op [a, b]
  | _, _ => .nary op [a, b]

inductive Infix where
  | bin (op : BinOp)
  | j (op : NOp)
  | ternary
  | member
  | index

/-- level, right associativity, and what to build -/
def infixInfo : Tok → Option (Nat × Bool × Infix)
  | .sym "->" => some (1, true, .bin .implies)
  | .sym "<->" => some (2, false, .bin .iff)
  | .sym "?" => some (3, false, .ternary)
  | .sym "|" => some (4, false, .j .or)
  | .kw "xor" => some (4, false, .j .xor)
  | .kw "xnor" => some (4, false, .bin .xnor)
  | .sym "&" => some (5, false, .j .and)
  | .kw "U" => some (6, false, .bin .U)
  | .kw "R" => some (6, false, .bin .R)
  | .kw "V" => some (6, false, .bin .R)
  | .kw "S" => some (6, false, .bin .S)
  | .kw "T" => some (6, false, .bin .T)
  | .sym "=" => some (7, false, .bin .eq)
  | .sym "!=" => some (7, false, .bin .ne)
  | .sym "<" => some (7, false, .bin .lt)
  | .sym "<=" => some (7, false, .bin .le)
  | .sym ">" => some (7, false, .bin .gt)
  | .sym ">=" => some (7, false, .bin .ge)
  | .kw "union" => some (8, false, .bin .union)
  | .kw "in" => some (9, false, .bin .setin)
  | .sym ".." => some (10, false, .bin .range)
  | .sym "<<" => some (11, false, .bin .shl)
  | .sym ">>" => some (11, false, .bin .shr)
  | .sym "+" => some (12, false, .bin .add)
  | .sym "-" => some (12, false, .bin .sub)
  | .sym "*" => some (13, false, .bin .mul)
  | .sym "/" => some (13, false, .bin .div)
  | .kw "mod" => some (13, false, .bin .mod)
  | .sym "::" => some (14, false, .bin .concat)
  | .sym "." => some (17, false, .member)
  | .sym "[" => some (17, false, .index)
  | _ => none

def unaryKw : String → Option UnOp
  | "abs" => some .abs | "word1" => some .word1 | "bool" => some .bool
  | "toint" => some .toint | "signed" => some .signed
  | "unsigned" => some .unsigned | "sizeof" => some .sizeof
  | "next" => some .next
  | _ => none

def binaryKw : String → Option BinOp
  | "max" => some .max | "min" => some .min | "swconst" => some .swconst
  | "uwconst" => some .uwconst | "extend" => some .extend
  | "resize" => some .resize
  | _ => none

def temporalPrefix : String → Option UnOp
  | "AX" => some .AX | "AF" => some .AF | "AG" => some .AG
  | "EX" => some .EX | "EF" => some .EF | "EG" => some .EG
  | "F" => some .F | "G" => some .G | "X" => some .X
  | "Y" => some .Y | "Z" => some .Z | "H" => some .H | "O" => some .O
  | _ => none

def rtKw : String → Option RtOp
  | "EBF" => some .EBF | "ABF" => some .ABF | "EBG" => some .EBG
  | "ABG" => some .ABG
  | _ => none

/-- `range : integer_number DOTDOT_Token integer_number` -/
def numRange : P (String × String) := do
  let lo ← number
  expectSym ".."
  let hi ← number
  return (lo, hi)

/-- A bound of a range type, which may be negative, e.g., `-6..-1` -/
def rangeBound : P String := do
  if ← isSym "-" then
    advance
    return "-" ++ (← number)
  number

/-- `range_bound DOTDOT_Token range_bound` in a type -/
def typeRange : P (String × String) := do
  let lo ← rangeBound
  expectSym ".."
  let hi ← rangeBound
  return (lo, hi)

mutual

/-- An expression all of whose infix operators are at level `≥ minLevel`. -/
def expr (fuel : Nat) (minLevel : Nat := 1) : P Expr :=
  match fuel with
  | 0 => fail "expression nested too deeply"
  | fuel + 1 => do
      let lhs ← prefixExpr fuel
      infixLoop fuel minLevel lhs

def infixLoop (fuel : Nat) (minLevel : Nat) (lhs : Expr) : P Expr :=
  match fuel with
  | 0 => fail "expression nested too deeply"
  | fuel + 1 => do
      match infixInfo (← peek) with
      | some (level, right, kind) =>
        if level < minLevel then return lhs
        advance
        let rhsLevel := if right then level else level + 1
        let lhs' ← match kind with
          | .bin op => pure (.bin op lhs (← expr fuel rhsLevel))
          | .j op => pure (jBinary op lhs (← expr fuel rhsLevel))
          | .ternary => do
            let t ← expr fuel
            expectSym ":"
            let e ← expr fuel rhsLevel
            pure (.ite lhs t e)
          | .member => do
            match ← peek with
            | .ident s => advance; pure (.member lhs s)
            | _ => unexpected "identifier"
          | .index => do
            let i ← expr fuel
            if ← isSym ":" then
              advance
              let lo ← expr fuel
              expectSym "]"
              pure (.bitsel lhs i lo)
            else
              expectSym "]"
              pure (.bin .index lhs i)
        infixLoop fuel minLevel lhs'
      | none => return lhs

def exprList (fuel : Nat) : P (List Expr) :=
  match fuel with
  | 0 => fail "expression nested too deeply"
  | fuel + 1 => do
      let first ← expr fuel
      let mut acc := #[first]
      while ← isSym "," do
        advance
        acc := acc.push (← expr fuel)
      return acc.toList

def caseList (fuel : Nat) : P (List (Expr × Expr)) :=
  match fuel with
  | 0 => fail "expression nested too deeply"
  | fuel + 1 => do
      let mut acc := #[]
      while !(← isKw "esac") do
        let c ← expr fuel
        expectSym ":"
        let v ← expr fuel
        expectSym ";"
        acc := acc.push (c, v)
      advance
      return acc.toList

def prefixExpr (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "expression nested too deeply"
  | fuel + 1 => do
      match ← peek with
      | .kw "TRUE" => advance; return .tt
      | .kw "FALSE" => advance; return .ff
      | .number n => advance; return .num n
      | .word w => advance; return .word w
      | .ident s => advance; return .ident s
      | .qident s => advance; return .ident (s.drop 1).toString
      | .kw "self" => advance; return .self
      | .sym "(" => do
        advance
        let e ← expr fuel
        expectSym ")"
        return e
      | .sym "!" => advance; return .un .not (← expr fuel 17)
      | .sym "-" => advance; return .un .neg (← expr fuel 16)
      | .sym "{" => do
        advance
        let es ← exprList fuel
        expectSym "}"
        return .nary .set es
      | .kw "case" => advance; return .cases (← caseList fuel)
      | .kw "count" => do
        advance
        expectSym "("
        let es ← exprList fuel
        expectSym ")"
        return .nary .count es
      | .kw "A" => quantifiedPath fuel true
      | .kw "E" => quantifiedPath fuel false
      | .kw k =>
        if let some op := unaryKw k then
          advance
          expectSym "("
          let e ← expr fuel
          expectSym ")"
          return .un op e
        else if let some op := binaryKw k then
          advance
          expectSym "("
          let a ← expr fuel
          expectSym ","
          let b ← expr fuel
          expectSym ")"
          return .bin op a b
        else if let some op := temporalPrefix k then
          advance
          if (op == .H || op == .O) && (← isSym "[") then
            advance
            let lo ← number
            expectSym ","
            let hi ← number
            expectSym "]"
            return .boundedPast op lo hi (← expr fuel 7)
          else
            return .un op (← expr fuel 7)
        else if let some op := rtKw k then
          advance
          let (lo, hi) ← numRange
          return .rt op lo hi (← expr fuel 7)
        else unexpected
      | _ => unexpected

/-- `A [ p U q ]`, `A [ p R q ]`, `A [ p BU a..b q ]`, and the same for `E` -/
def quantifiedPath (fuel : Nat) (universal : Bool) : P Expr :=
  match fuel with
  | 0 => fail "expression nested too deeply"
  | fuel + 1 => do
      advance
      expectSym "["
      let a ← expr fuel 7
      match ← peek with
      | .kw "U" => do
        advance
        let b ← expr fuel 7
        expectSym "]"
        return .bin (if universal then .AU else .EU) a b
      | .kw "R" => do
        advance
        let b ← expr fuel 7
        expectSym "]"
        return .bin (if universal then .AR else .ER) a b
      | .kw "BU" => do
        advance
        let (lo, hi) ← numRange
        let b ← expr fuel
        expectSym "]"
        return .bu universal a lo hi b
      | _ => unexpected "U"

end

/-- `complex_identifier`, used on the left of `:=` and in `VAR`. -/
def complexIdentifier (fuel : Nat) : P Expr := do
  let base ← identifier
  let mut e := Expr.ident base
  repeat
    if ← isSym "." then
      advance
      match ← peek with
      | .ident s => advance; e := .member e s
      | .qident s => advance; e := .member e (s.drop 1).toString
      | _ => unexpected "identifier"
    else if ← isSym "[" then
      advance
      let i ← expr fuel
      expectSym "]"
      e := .bin .index e i
    else break
  return e

def moduleName : P String := do
  match ← peek with
  | .ident s => advance; return s
  | .str s => advance; return s
  | _ => unexpected "identifier or quoted string"

/-- `parameter_list_paren_opt` -/
def argumentsOpt (fuel : Nat) : P (List Expr) := do
  if ← isSym "(" then
    advance
    let es ← exprList fuel
    expectSym ")"
    return es
  else return []

/-- `simple_type_specifier`; the enumeration elements are returned too,
since the parser adds them to the module as it goes. -/
def simpleType (fuel : Nat) : P (TypeSpec × List String) :=
  match fuel with
  | 0 => fail "expression nested too deeply"
  | fuel + 1 => do
      match ← peek with
      | .kw "array" => do
        advance
        let lo ← expr fuel 11
        expectSym ".."
        let hi ← expr fuel
        expectKw "of"
        let (t, es) ← simpleType fuel
        return (.array lo hi t, es)
      | .kw "boolean" => advance; return (.bool, [])
      | .kw "word" => do
        advance
        expectSym "["
        let w ← expr fuel
        expectSym "]"
        return (.word none w, [])
      | .kw "signed" | .kw "unsigned" => do
        let s := (← peek) == .kw "signed"
        advance
        expectKw "word"
        expectSym "["
        let w ← expr fuel
        expectSym "]"
        return (.word (some s) w, [])
      | .sym "{" => do
        advance
        let mut acc := #[]
        repeat
          match ← peek with
          | .ident s => advance; acc := acc.push s
          | _ => unexpected "identifier"
          if ← isSym "," then advance else break
        expectSym "}"
        return (.enum acc.toList, acc.toList)
      | .number _ | .sym "-" => do
        let (lo, hi) ← typeRange
        return (.range lo hi, [])
      | _ => unexpected "type"

def typeSpec (fuel : Nat) : P (TypeSpec × List String) := do
  match ← peek with
  | .ident _ | .str _ => do
    let m ← moduleName
    return (.inst m (← argumentsOpt fuel), [])
  | .kw "process" => do
    advance
    let m ← moduleName
    return (.process m (← argumentsOpt fuel), [])
  | _ => simpleType fuel

def semiOpt : P Unit := do
  if ← isSym ";" then advance

/-- the formula of `TRANS`, `INIT`, …

DIFFERENCE: the C++ grammar accepts a bare section header, e.g. `TRANS`
followed by `INIT`, as an empty section (`parser.y`, `trans_constraint`
and the rules next to it), so that a truncated file silently weakens the
model (KNOWNBUG syntax-errors/bare_section_headers1).  Here it is a
syntax error. -/
def formulaOpt (fuel : Nat) : P (Option Expr) := do
  if startsExpr (← peek) then
    let e ← expr fuel
    semiOpt
    return some e
  else unexpected "expression"

/-- `SPEC`, `CTLSPEC`, `LTLSPEC`, with optional `NAME n :=` -/
def specification (fuel : Nat) : P (Option (Option String × Expr)) := do
  if ← isKw "NAME" then
    advance
    let n ← identifier
    expectSym ":="
    let e ← expr fuel
    semiOpt
    return some (some n, e)
  else
    return (← formulaOpt fuel).map (none, ·)

def isVarStart : Tok → Bool
  | .ident _ | .qident _ | .str _ => true
  | _ => false

/-- The elements of one section, each with its line. -/
def moduleSection (fuel : Nat) : P (List LElement) := do
  let l ← line
  let one (e : Element) : List LElement := [⟨l, e⟩]
  match ← peek with
  | .kw "VAR" => do
    advance
    let mut acc := #[]
    while isVarStart (← peek) do
      let l ← line
      let name ← match ← peek with
        | .str s => do advance; pure (Expr.ident s)
        | _ => complexIdentifier fuel
      expectSym ":"
      let (t, enums) ← typeSpec fuel
      expectSym ";"
      for e in enums do acc := acc.push ⟨l, .enumDecl e⟩
      acc := acc.push ⟨l, .var false name t⟩
    return acc.toList
  | .kw "IVAR" => do
    advance
    let mut acc := #[]
    repeat
      let l ← line
      let name ← identifier
      expectSym ":"
      let (t, enums) ← simpleType fuel
      expectSym ";"
      for e in enums do acc := acc.push ⟨l, .enumDecl e⟩
      acc := acc.push ⟨l, .var true (.ident name) t⟩
      match ← peek with
      | .ident _ | .qident _ => pure ()
      | _ => break
    return acc.toList
  | .kw "FROZENVAR" => fail "No support for FROZENVAR declarations"
  | .kw "CONSTANTS" => fail "No support for CONSTANTS declarations"
  | .kw "COMPUTE" => fail "No support for COMPUTE specifications"
  | .kw "ISA" => fail "No support for ISA declarations"
  | .kw "DEFINE" => do
    advance
    let mut acc := #[]
    while (match ← peek with | .ident _ | .qident _ => true | _ => false) do
      let l ← line
      let lhs ← complexIdentifier fuel
      expectSym ":="
      let rhs ← expr fuel
      expectSym ";"
      acc := acc.push ⟨l, .define lhs rhs⟩
    return acc.toList
  | .kw "ASSIGN" => do
    advance
    let mut acc := #[]
    repeat
      let l ← line
      match ← peek with
      | .kw "init" | .kw "next" => do
        let isInit := (← peek) == .kw "init"
        advance
        expectSym "("
        let lhs ← complexIdentifier fuel
        expectSym ")"
        expectSym ":="
        let rhs ← expr fuel
        expectSym ";"
        acc := acc.push
          ⟨l, if isInit then .assignInit lhs rhs else .assignNext lhs rhs⟩
      | .ident _ | .qident _ => do
        let lhs ← complexIdentifier fuel
        expectSym ":="
        let rhs ← expr fuel
        expectSym ";"
        acc := acc.push ⟨l, .assignCurrent lhs rhs⟩
      | _ => break
    return acc.toList
  | .kw "TRANS" => advance; return (← formulaOpt fuel).toList.map (⟨l, .trans ·⟩)
  | .kw "INIT" => advance; return (← formulaOpt fuel).toList.map (⟨l, .init ·⟩)
  | .kw "INVAR" => advance; return (← formulaOpt fuel).toList.map (⟨l, .invar ·⟩)
  | .kw "FAIRNESS" => advance; return (← formulaOpt fuel).toList.map (⟨l, .fairness ·⟩)
  | .kw "SPEC" | .kw "CTLSPEC" => do
    advance
    return (← specification fuel).toList.map fun (n, e) => ⟨l, .ctlspec n e⟩
  | .kw "LTLSPEC" => do
    advance
    return (← specification fuel).toList.map fun (n, e) => ⟨l, .ltlspec n e⟩
  | _ => return one (.init .tt) -- unreachable, see `isSectionStart`

def isSectionStart : Tok → Bool
  | .kw s => [ "VAR", "IVAR", "FROZENVAR", "DEFINE", "CONSTANTS", "ASSIGN",
               "TRANS", "INIT", "INVAR", "FAIRNESS", "SPEC", "CTLSPEC",
               "LTLSPEC", "COMPUTE", "ISA" ].contains s
  | _ => false

def module (fuel : Nat) : P Module := do
  let l ← line
  expectKw "MODULE"
  let name ← moduleName
  let params ← if ← isSym "(" then do
      advance
      let mut acc := #[]
      if !(← isSym ")") then
        acc := acc.push (← identifier)
        while ← isSym "," do
          advance
          acc := acc.push (← identifier)
      expectSym ")"
      pure acc.toList
    else pure []
  let mut elements := #[]
  while isSectionStart (← peek) do
    elements := elements ++ (← moduleSection fuel).toArray
  return { name, params, elements := elements.toList, line := l }

def file (fuel : Nat) : P ParseTree := do
  let mut acc := #[← module fuel]
  repeat
    match ← peek with
    | .eof => break
    | .kw "MODULE" => acc := acc.push (← module fuel)
    | _ => unexpected "MODULE"
  return acc.toList

end Parser

def parse (input : String) : Except ParseError ParseTree := do
  let tokens ← match lex input with
    | .ok ts => pure ts
    | .error e => throw ⟨e.line, e.msg⟩
  -- Between two tokens the parser nests at most four calls of the mutual
  -- functions, each of which consumes a unit of fuel.
  match ((Parser.file (4 * tokens.size + 8)).run tokens).run 0 with
  | .ok (t, _) => pure t
  | .error e => throw e

end Smv
