/-
Module: Front end — the LTL parser

A precedence-climbing parser for the LTL part of Spot's grammar
`spot/parsetl/parsetl.yy`.  Precedences, from loosest to tightest:

| operators | associativity |
|---|---|
| `->` `<->` | right |
| `\|` | left |
| `xor` | left |
| `&` `&&` `*` | left |
| `U` `R` `W` `M` | right |
| prefix `F` `G` `F[..]` `G[..]` | |
| prefix `X` `X[..]` `X[!]` | |
| prefix `!` | |

Every prefix operator binds tighter than every binary operator, so its
operand is the following prefix-operator chain and atom.  `F[n:m] f`,
`G[n:m] f` and `X[n] f` expand as in Spot's
`fnode::nested_unop_range`.

Inside braces, SEREs are parsed with Spot's SERE precedences, from loosest
to tightest: `;`, `:`, the SVA delays `##`, `->` `<->`, `|`, `xor`,
`&&` `&`, the postfix repetitions (`[*..]`, `[+]`, `[=..]`, `[->..]`,
`[:*..]`, `[:*]`, `[:+]`), and `!`.  The repetition and delay sugar is expanded as in
Spot's `formula::sugar_goto`, `sugar_equal` and `sugar_delay`; Boolean
operators between Boolean operands give Boolean formulas.

Spot recovers from syntax errors and reports them; `ltl2tgba` then
refuses the formula.  This parser stops at the first error.
-/

import Ltl2tgba.Spec.LTL
import Ltl2tgba.Front.Lexer

namespace Ltl2tgba
namespace Front

/-- A parse error at a character offset. -/
structure ParseError where
  pos : Nat
  msg : String

/-- Spot's largest repetition bound plus one (`fnode::unbounded()`). -/
def unbounded : Nat := 65535

/-- `uo^n f`. -/
def iterOp (strong : Bool) : Nat → LTL → LTL
  | 0, f => f
  | n + 1, f => (if strong then LTL.strongNext else LTL.next) (iterOp strong n f)

/-- `fnode::nested_unop_range(uo, bo, min, max, f)`, with `uo` `X` or
`X[!]` and `bo` `|` (for `F[..]`) or `&` (for `G[..]`).  `max = none`
means unbounded. -/
def nestedRange (strong isOr : Bool) (lo : Nat) (hi : Option Nat) (f : LTL) : LTL :=
  let (lo, hi) := match hi with
    | some h => if h < lo then (h, some lo) else (lo, some h)
    | none => (lo, none)
  let bo (a b : LTL) : LTL := if isOr then .or a b else .and a b
  let core : LTL := match hi with
    | none => if isOr then .eventually f else .always f
    | some h =>
        (List.range (h - lo)).foldl
          (fun res _ => bo f ((if strong then LTL.strongNext else LTL.next) res)) f
  iterOp strong lo core

/-- Binding power of a binary operator token, and whether it is
right-associative. -/
def binPrec : Tok → Option (Nat × Bool)
  | .implies | .equiv => some (1, true)
  | .or => some (2, false)
  | .xor => some (3, false)
  | .and | .shortAnd | .star => some (4, false)
  | .U | .R | .W | .M => some (5, true)
  | _ => none

/-- Build the formula of a binary operator. -/
def mkBin (t : Tok) (a b : LTL) : LTL :=
  match t with
  | .implies => .implies a b
  | .equiv => .equiv a b
  | .or => .or a b
  | .xor => .xor a b
  | .and | .shortAnd | .star => .and a b
  | .U => .U a b
  | .R => .R a b
  | .W => .W a b
  | _ => .M a b

abbrev PResult := Except ParseError (LTL × List PTok)

def peek : List PTok → PTok
  | t :: _ => t
  | [] => ⟨.eof, 0⟩

def unexpected (t : PTok) : ParseError :=
  match t.tok with
  | .unsupported w => ⟨t.pos, s!"unsupported: {w}"⟩
  | tok => ⟨t.pos, s!"syntax error, unexpected {tok.describe}"⟩

def checkBound (pos n : Nat) : Except ParseError Nat :=
  if n ≥ unbounded then
    .error ⟨pos, s!"{n} exceeds maximum supported repetition ({unbounded - 1})"⟩
  else .ok n

/-- The bracket of `F[..]`/`G[..]` after the opening token: returns
`(min, max, strong)` and the remaining tokens. -/
def rangeArgs (opPos : Nat) (name : String) (ts : List PTok) :
    Except ParseError ((Nat × Option Nat × Bool) × List PTok) := do
  match ts with
  | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqNum b, pb⟩ :: ⟨.sqClose, _⟩ :: rest =>
      return ((← checkBound pa a, some (← checkBound pb b), false), rest)
  | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqNum b, pb⟩ :: ⟨.sqStrongClose, _⟩ :: rest =>
      return ((← checkBound pa a, some (← checkBound pb b), true), rest)
  | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqUnbounded, _⟩ :: ⟨.sqClose, _⟩ :: rest
  | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqClose, _⟩ :: rest =>
      return ((← checkBound pa a, none, false), rest)
  | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqUnbounded, _⟩ :: ⟨.sqStrongClose, _⟩ :: rest
  | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqStrongClose, _⟩ :: rest =>
      return ((← checkBound pa a, none, true), rest)
  | ⟨.sqNum _, _⟩ :: ⟨.sqClose, _⟩ :: _
  | ⟨.sqNum _, _⟩ :: ⟨.sqStrongClose, _⟩ :: _ =>
      throw ⟨opPos, s!"{name}[n:m] expects two parameters"⟩
  | t :: _ => throw (unexpected t)
  | [] => throw ⟨opPos, s!"missing closing bracket for {name}[.]"⟩

/-! ## SEREs -/

/-- Whether a SERE accepts the empty word (as Spot's `accepts_eword`). -/
def sereNullable : Sere → Bool
  | .bool _ => false
  | .or r s => sereNullable r || sereNullable s
  | .andLM r s | .andNLM r s | .concat r s => sereNullable r && sereNullable s
  | .fusion _ _ => false
  | .star r lo hi => hi.all (lo ≤ ·) && (lo == 0 || sereNullable r)
  | .firstMatch r => sereNullable r
  | .fplus _ => false

/-- `1`, one arbitrary letter. -/
def sereOne : Sere := .bool .tt

/-- `b[*]` style repetition with Spot's unbounded marker. -/
def mkStar (r : Sere) (lo : Nat) (hi : Option Nat) : Sere := .star r lo hi

/-- `b[->lo..hi]` = `{!b[*];b}[*lo..hi]`. -/
def sugarGoto (b : BoolF) (lo : Nat) (hi : Option Nat) : Sere :=
  .star (.concat (.star (.bool (.not b)) 0 none) (.bool b)) lo hi

/-- `b[=lo..hi]` = `{!b[*];b}[*lo..hi];!b[*]`, and `b[=0..]` = `1[*]`. -/
def sugarEqual (b : BoolF) (lo : Nat) (hi : Option Nat) : Sere :=
  if lo = 0 ∧ hi = none then .star sereOne 0 none
  else
    let s := Sere.star (.bool (.not b)) 0 none
    .concat (.star (.concat s (.bool b)) lo hi) s

/-- `a ##[lo:hi] b`. -/
def sugarDelay (a : Sere) (lo : Nat) (hi : Option Nat) (b : Sere) : Sere :=
  if lo > 0 then .concat a (.concat (.star sereOne (lo - 1) (hi.map (· - 1))) b)
  else if hi = some 0 then .fusion a b
  else if !(sereNullable a) then .fusion a (.concat (.star sereOne 0 hi) b)
  else if !(sereNullable b) then .fusion (.concat a (.star sereOne 0 hi)) b
  else .or (.fusion a b) (.concat a (.concat (.star sereOne 0 (hi.map (· - 1))) b))

/-- `r[:*n]`: `r[:*0] = 1` and `r[:*(n+1)] = r : r[:*n]` (so `r[:*1] = r:1`,
which differs from `r` when `r` accepts the empty word). -/
def fusePow (r : Sere) : Nat → Sere
  | 0 => sereOne
  | n + 1 => .fusion r (fusePow r n)

/-- Bounded `r[:*lo..hi]` as a union of fused powers. -/
def sugarFStar (r : Sere) (lo hi : Nat) : Sere :=
  (List.range (hi - lo)).foldl (fun acc k => .or acc (fusePow r (lo + k + 1))) (fusePow r lo)

/-- Unbounded `r[:*lo..]`: `r[:*0..] = 1 | r[:+]`, `r[:*1..] = r[:+]` and
`r[:*(n+1)..] = r : r[:*n..]`. -/
def sugarFStarFrom (r : Sere) : Nat → Sere
  | 0 => .or sereOne (.fplus r)
  | 1 => .fplus r
  | n + 2 => .fusion r (sugarFStarFrom r (n + 1))

/-- `r[:*lo..hi]`, bounded or not. -/
def sugarFStarRange (r : Sere) (lo : Nat) : Option Nat → Sere
  | some h => sugarFStar r lo h
  | none => sugarFStarFrom r lo

/-- Union, Boolean when both sides are. -/
def mkSOr (r s : Sere) : Sere :=
  match r, s with
  | .bool a, .bool b => .bool (.or a b)
  | r, s => .or r s

/-- Intersection, Boolean when both sides are. -/
def mkSAnd (lm : Bool) (r s : Sere) : Sere :=
  match r, s with
  | .bool a, .bool b => .bool (.and a b)
  | r, s => if lm then .andLM r s else .andNLM r s

abbrev SResult := Except ParseError (Sere × List PTok)

/-- `[*..]`-style bracket arguments after the opening token (Spot's
`sqbracketargs`): `lo..hi`, `lo..`, `..hi`, `..`, empty, or `n`. -/
def sqArgs (opPos : Nat) (ts : List PTok) :
    Except ParseError ((Nat × Option Nat) × List PTok) := do
  let (r, rest) ← match ts with
    | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqNum b, pb⟩ :: ⟨.sqClose, _⟩ :: rest =>
        pure ((← checkBound pa a, some (← checkBound pb b)), rest)
    | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqUnbounded, _⟩ :: ⟨.sqClose, _⟩ :: rest
    | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqClose, _⟩ :: rest =>
        pure ((← checkBound pa a, none), rest)
    | ⟨.sqSep, _⟩ :: ⟨.sqNum b, pb⟩ :: ⟨.sqClose, _⟩ :: rest =>
        pure ((0, some (← checkBound pb b)), rest)
    | ⟨.sqSep, _⟩ :: ⟨.sqUnbounded, _⟩ :: ⟨.sqClose, _⟩ :: rest
    | ⟨.sqSep, _⟩ :: ⟨.sqClose, _⟩ :: rest
    | ⟨.sqClose, _⟩ :: rest => pure ((0, none), rest)
    | ⟨.sqNum a, pa⟩ :: ⟨.sqClose, _⟩ :: rest =>
        let a ← checkBound pa a
        pure ((a, some a), rest)
    | t :: _ => throw (unexpected t)
    | [] => throw ⟨opPos, "missing closing bracket"⟩
  match r with
  | (lo, some hi) => if hi < lo then throw ⟨opPos, "reversed range"⟩ else pure (r, rest)
  | _ => pure (r, rest)

/-- `[->..]` bracket arguments (Spot's `gotoargs`; defaults start at 1). -/
def gotoArgs (opPos : Nat) (ts : List PTok) :
    Except ParseError ((Nat × Option Nat) × List PTok) := do
  let (r, rest) ← match ts with
    | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqNum b, pb⟩ :: ⟨.sqClose, _⟩ :: rest =>
        pure ((← checkBound pa a, some (← checkBound pb b)), rest)
    | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqUnbounded, _⟩ :: ⟨.sqClose, _⟩ :: rest
    | ⟨.sqNum a, pa⟩ :: ⟨.sqSep, _⟩ :: ⟨.sqClose, _⟩ :: rest =>
        pure ((← checkBound pa a, none), rest)
    | ⟨.sqSep, _⟩ :: ⟨.sqNum b, pb⟩ :: ⟨.sqClose, _⟩ :: rest =>
        pure ((1, some (← checkBound pb b)), rest)
    | ⟨.sqSep, _⟩ :: ⟨.sqUnbounded, _⟩ :: ⟨.sqClose, _⟩ :: rest
    | ⟨.sqSep, _⟩ :: ⟨.sqClose, _⟩ :: rest => pure ((1, none), rest)
    | ⟨.sqClose, _⟩ :: rest => pure ((1, some 1), rest)
    | ⟨.sqNum a, pa⟩ :: ⟨.sqClose, _⟩ :: rest =>
        let a ← checkBound pa a
        pure ((a, some a), rest)
    | t :: _ => throw (unexpected t)
    | [] => throw ⟨opPos, "missing closing bracket for goto operator"⟩
  match r with
  | (lo, some hi) => if hi < lo then throw ⟨opPos, "reversed range"⟩ else pure (r, rest)
  | _ => pure (r, rest)

/-- Binding power of a binary SERE operator token, and whether it is
right-associative.  Delays are handled separately (power 3). -/
def sereBinPrec : Tok → Option (Nat × Bool)
  | .concat => some (1, false)
  | .fusion => some (2, false)
  | .implies | .equiv => some (4, true)
  | .or => some (5, false)
  | .xor => some (6, false)
  | .and | .shortAnd => some (7, false)
  | _ => none

/-- A delay operator at the head of `ts`: its range and the rest. -/
def delayHead (ts : List PTok) : Option (Except ParseError ((Nat × Option Nat) × List PTok)) :=
  match ts with
  | ⟨.delayN n, pn⟩ :: rest => some (do let n ← checkBound pn n; pure ((n, some n), rest))
  | ⟨.delayPlus, _⟩ :: rest => some (.ok ((1, none), rest))
  | ⟨.delayStar, _⟩ :: rest => some (.ok ((0, none), rest))
  | ⟨.delayOpen, p⟩ :: rest => some (sqArgs p rest)
  | _ => none

def nonBool (t : PTok) : ParseError := ⟨t.pos, s!"{t.tok.describe} needs Boolean operands"⟩

/-- Build a binary SERE. -/
def mkSBin (t : PTok) (a b : Sere) : Except ParseError Sere :=
  match t.tok, a, b with
  | .concat, a, b => .ok (.concat a b)
  | .fusion, a, b => .ok (.fusion a b)
  | .or, a, b => .ok (mkSOr a b)
  | .and, a, b => .ok (mkSAnd true a b)
  | .shortAnd, a, b => .ok (mkSAnd false a b)
  | .xor, .bool x, .bool y => .ok (.bool (.xor x y))
  | .implies, .bool x, .bool y => .ok (.bool (.implies x y))
  | .equiv, .bool x, .bool y => .ok (.bool (.equiv x y))
  | _, _, _ => .error (nonBool t)

mutual

/-- A SERE whose binary operators bind at least as tightly as
`minPrec`. -/
def parseSere (fuel : Nat) (minPrec : Nat) (ts : List PTok) : SResult :=
  match fuel with
  | 0 => .error ⟨(peek ts).pos, "formula too deeply nested"⟩
  | fuel + 1 =>
    match delayHead ts with
    | some hd => do
        -- prefix delay: ##[lo:hi] b = 1[*lo..hi];b
        let ((lo, hi), rest) ← hd
        let (b, rest) ← parseSere fuel 4 rest
        parseSereRest fuel minPrec (.concat (.star sereOne lo hi) b) rest
    | none => do
        let (lhs, rest) ← parseSereUnary fuel ts
        parseSereRest fuel minPrec lhs rest

/-- Continue a SERE after its left operand. -/
def parseSereRest (fuel : Nat) (minPrec : Nat) (lhs : Sere) (ts : List PTok) : SResult :=
  match fuel with
  | 0 => .error ⟨(peek ts).pos, "formula too deeply nested"⟩
  | fuel + 1 =>
    match delayHead ts with
    | some hd =>
        if 3 < minPrec then .ok (lhs, ts)
        else do
          let ((lo, hi), rest) ← hd
          let (rhs, rest) ← parseSere fuel 4 rest
          parseSereRest fuel minPrec (sugarDelay lhs lo hi rhs) rest
    | none =>
      let t := peek ts
      match sereBinPrec t.tok with
      | some (p, right) =>
          if p < minPrec then .ok (lhs, ts)
          else do
            let (rhs, rest) ← parseSere fuel (if right then p else p + 1) (ts.drop 1)
            parseSereRest fuel minPrec (← mkSBin t lhs rhs) rest
      | none => .ok (lhs, ts)

/-- `!`, atoms and postfix repetitions. -/
def parseSereUnary (fuel : Nat) (ts : List PTok) : SResult :=
  match fuel with
  | 0 => .error ⟨(peek ts).pos, "formula too deeply nested"⟩
  | fuel + 1 => do
    let t := peek ts
    let rest := ts.drop 1
    let (a, rest) ← match t.tok with
      | .not => do
          let (a, r) ← parseSereUnaryNoPost fuel rest
          match a with
          | .bool b => pure (Sere.bool (.not b), r)
          | _ => throw ⟨t.pos, "the not operator needs a Boolean operand"⟩
      | _ => parseSereUnaryNoPost fuel ts
    parsePostfix fuel a rest

/-- A `!`-chain and an atom, without postfix operators. -/
def parseSereUnaryNoPost (fuel : Nat) (ts : List PTok) : SResult :=
  match fuel with
  | 0 => .error ⟨(peek ts).pos, "formula too deeply nested"⟩
  | fuel + 1 =>
    let t := peek ts
    let rest := ts.drop 1
    match t.tok with
    | .not => do
        let (a, r) ← parseSereUnaryNoPost fuel rest
        match a with
        | .bool b => pure (Sere.bool (.not b), r)
        | _ => throw ⟨t.pos, "the not operator needs a Boolean operand"⟩
    | .tt => .ok (.bool .tt, rest)
    | .ff => .ok (.bool .ff, rest)
    | .ap s =>
        match rest with
        | ⟨.postNeg, _⟩ :: r => .ok (.bool (.not (.ap s)), r)
        | ⟨.postPos, _⟩ :: r => .ok (.bool (.ap s), r)
        | _ => .ok (.bool (.ap s), rest)
    | .lpar => do
        let (a, r) ← parseSere fuel 0 rest
        match r with
        | ⟨.rpar, _⟩ :: r' => pure (a, r')
        | u :: _ => throw (unexpected u)
        | [] => throw ⟨t.pos, "missing closing parenthesis"⟩
    | .braceOpen => do
        let (a, r) ← parseSere fuel 0 rest
        match r with
        | ⟨.braceClose, _⟩ :: r' => pure (a, r')
        | u :: _ => throw (unexpected u)
        | [] => throw ⟨t.pos, "missing closing brace"⟩
    | .firstMatch => do
        match rest with
        | ⟨.lpar, _⟩ :: r => do
            let (a, r) ← parseSere fuel 0 r
            match r with
            | ⟨.rpar, _⟩ :: r' => pure (.firstMatch a, r')
            | u :: _ => throw (unexpected u)
            | [] => throw ⟨t.pos, "missing closing parenthesis"⟩
        | u :: _ => throw (unexpected u)
        | [] => throw ⟨t.pos, "missing argument of first_match"⟩
    -- a repetition without operand repeats 1
    | .star | .bstar => .ok (.star sereOne 0 none, rest)
    | .plus => .ok (.star sereOne 1 none, rest)
    | .starOpen => do
        let ((lo, hi), r) ← sqArgs t.pos rest
        pure (.star sereOne lo hi, r)
    | .eof => .error ⟨t.pos, "unexpected end of formula"⟩
    | _ => .error (unexpected t)

/-- Postfix repetitions after an operand. -/
def parsePostfix (fuel : Nat) (a : Sere) (ts : List PTok) : SResult :=
  match fuel with
  | 0 => .error ⟨(peek ts).pos, "formula too deeply nested"⟩
  | fuel + 1 =>
    let t := peek ts
    let rest := ts.drop 1
    match t.tok with
    | .star | .bstar => parsePostfix fuel (.star a 0 none) rest
    | .plus => parsePostfix fuel (.star a 1 none) rest
    | .starOpen => do
        let ((lo, hi), r) ← sqArgs t.pos rest
        parsePostfix fuel (.star a lo hi) r
    | .bfstar => parsePostfix fuel (sugarFStarFrom a 0) rest
    | .fplus => parsePostfix fuel (sugarFStarFrom a 1) rest
    | .fstarOpen => do
        let ((lo, hi), r) ← sqArgs t.pos rest
        parsePostfix fuel (sugarFStarRange a lo hi) r
    | .equalOpen => do
        let ((lo, hi), r) ← sqArgs t.pos rest
        match a with
        | .bool b => parsePostfix fuel (sugarEqual b lo hi) r
        | _ => throw ⟨t.pos, "[=...] needs a Boolean operand"⟩
    | .gotoOpen => do
        let ((lo, hi), r) ← gotoArgs t.pos rest
        match a with
        | .bool b => parsePostfix fuel (sugarGoto b lo hi) r
        | _ => throw ⟨t.pos, "[->...] needs a Boolean operand"⟩
    | _ => .ok (a, ts)

end

mutual

/-- A binary-operator expression whose operators bind at least as tightly
as `minPrec`. -/
def parseExpr (fuel : Nat) (minPrec : Nat) (ts : List PTok) : PResult :=
  match fuel with
  | 0 => .error ⟨(peek ts).pos, "formula too deeply nested"⟩
  | fuel + 1 => do
    let (lhs, rest) ← parseUnary fuel ts
    parseRest fuel minPrec lhs rest

/-- Continue a binary-operator expression after its left operand. -/
def parseRest (fuel : Nat) (minPrec : Nat) (lhs : LTL) (ts : List PTok) : PResult :=
  match fuel with
  | 0 => .error ⟨(peek ts).pos, "formula too deeply nested"⟩
  | fuel + 1 =>
    let t := peek ts
    match binPrec t.tok with
    | some (p, right) =>
        if p < minPrec then .ok (lhs, ts)
        else do
          let ts' := ts.drop 1
          if (peek ts').tok == .eof then
            throw ⟨(peek ts').pos, s!"missing right operand for \"{t.tok.describe}\""⟩
          let (rhs, rest) ← parseExpr fuel (if right then p else p + 1) ts'
          parseRest fuel minPrec (mkBin t.tok lhs rhs) rest
    | none => .ok (lhs, ts)

/-- Prefix operators and atoms. -/
def parseUnary (fuel : Nat) (ts : List PTok) : PResult :=
  match fuel with
  | 0 => .error ⟨(peek ts).pos, "formula too deeply nested"⟩
  | fuel + 1 =>
    let t := peek ts
    let rest := ts.drop 1
    let operand (name : String) (k : LTL → LTL) (ts' : List PTok) : PResult :=
      if (peek ts').tok == .eof then
        .error ⟨t.pos, s!"missing right operand for \"{name}\""⟩
      else do
        let (a, r) ← parseUnary fuel ts'
        return (k a, r)
    match t.tok with
    | .not => operand "not operator" .not rest
    | .F => operand "sometimes operator" .eventually rest
    | .G => operand "always operator" .always rest
    | .X => operand "next operator" .next rest
    | .strongX => operand "strong next operator" .strongNext rest
    | .xrep =>
        match rest with
        | ⟨.sqNum n, pn⟩ :: ⟨.sqClose, _⟩ :: r => do
            let n ← checkBound pn n
            operand "X[.] operator" (iterOp false n) r
        | ⟨.sqNum n, pn⟩ :: ⟨.sqStrongClose, _⟩ :: r => do
            let n ← checkBound pn n
            operand "X[.!] operator" (iterOp true n) r
        | ⟨.sqStrongClose, _⟩ :: r => operand "X[!] operator" .strongNext r
        | u :: _ => .error (unexpected u)
        | [] => .error ⟨t.pos, "missing closing bracket for X[.]"⟩
    | .frep => do
        let ((lo, hi, strong), r) ← rangeArgs t.pos "F" rest
        operand "F[.] operator" (nestedRange strong true lo hi) r
    | .grep => do
        let ((lo, hi, strong), r) ← rangeArgs t.pos "G" rest
        operand "G[.] operator" (nestedRange strong false lo hi) r
    | .tt => .ok (.tt, rest)
    | .ff => .ok (.ff, rest)
    | .ap s =>
        match rest with
        | ⟨.postNeg, _⟩ :: r => .ok (.not (.ap s), r)
        | ⟨.postPos, _⟩ :: r => .ok (.ap s, r)
        | _ => .ok (.ap s, rest)
    | .lpar => do
        if (peek rest).tok == .rpar then
          throw ⟨t.pos, "treating this parenthetical block as false"⟩
        let (a, r) ← parseExpr fuel 0 rest
        match r with
        | ⟨.rpar, _⟩ :: r' => return (a, r')
        | ⟨.eof, _⟩ :: _ => throw ⟨t.pos, "missing closing parenthesis"⟩
        | u :: _ => throw (unexpected u)
        | [] => throw ⟨t.pos, "missing closing parenthesis"⟩
    | .braceOpen => do
        let (r, rest') ← parseSere fuel 0 rest
        match rest' with
        | ⟨.braceBangClose, _⟩ :: r' => return (.econcat r .tt, r')
        | ⟨.braceClose, _⟩ :: r' =>
            let body (k : LTL → LTL) (ts' : List PTok) : PResult :=
              if (peek ts').tok == .eof then
                .error ⟨(peek ts').pos, "missing right operand"⟩
              else do
                let (f, r'') ← parseExpr fuel 0 ts'
                return (k f, r'')
            match r' with
            | ⟨.uconcat, _⟩ :: r'' => body (.uconcat r) r''
            | ⟨.econcat, _⟩ :: r'' => body (.econcat r) r''
            | ⟨.uconcatNono, _⟩ :: r'' => body (.uconcat (.concat r sereOne)) r''
            | ⟨.econcatNono, _⟩ :: r'' => body (.econcat (.concat r sereOne)) r''
            | ⟨.lpar, _⟩ :: _ => do
                -- {r}(f) = {r}[]-> f
                let (f, r'') ← parseUnary fuel r'
                return (.uconcat r f, r'')
            | _ => return (.closure r, r')
        | u :: _ => throw (unexpected u)
        | [] => throw ⟨t.pos, "missing closing brace"⟩
    | .eof => .error ⟨t.pos, "empty input"⟩
    | _ => .error (unexpected t)

end

/-- Parse a formula in Spot's LTL syntax. -/
def parse (input : String) : Except ParseError LTL := do
  let ts ← match scan input with
    | .ok ts => pure ts
    | .error e => throw ⟨e.pos, e.msg⟩
  if (peek ts).tok == .eof then throw ⟨0, "empty input"⟩
  let fuel := 4 * ts.length + 4
  let (f, rest) ← parseExpr fuel 0 ts
  match rest with
  | ⟨.eof, _⟩ :: _ => return f
  | u :: _ =>
      match u.tok with
      | .unsupported _ => throw (unexpected u)
      | _ => throw ⟨u.pos, s!"syntax error, unexpected {u.tok.describe}"⟩
  | [] => return f

end Front
end Ltl2tgba
