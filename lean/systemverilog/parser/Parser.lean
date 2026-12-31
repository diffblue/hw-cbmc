/-
  Recursive-descent parser for the supported subset of the IEEE 1800-2023
  formal syntax (Annex A).  Expressions use precedence climbing following
  Table 11-2 (11.3.2).

  As in most SystemVerilog front ends, the parser keeps track of the names
  declared by `typedef` and `parameter type` to resolve the
  declaration/expression ambiguity of identifiers (`t x;` vs. `t = x;`).
-/
import lexer.Lexer
import parser.Syntax
import parser.Show

namespace SV

structure PState where
  toks      : Array Token
  pos       : Nat := 0
  typeNames : List String := []
  /-- names of user-defined nettypes (6.6.7) -/
  nettypeNames : List String := []
  /-- names of the user-defined primitives declared so far (29) -/
  udpNames : List String := []
  /-- the items of a program are being parsed (A.1.7) -/
  inProgram : Bool := false

abbrev P := StateT PState (Except String)

namespace Parser

def peekN (k : Nat) : P Tok := do
  let s ← get
  return (s.toks[s.pos + k]?.map (·.tok)).getD .eof

def peek : P Tok := peekN 0

def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

/-- Position of the current token. -/
def curPos : P Pos := do
  let s ← get
  return (s.toks[s.pos]?.map (·.pos)).getD default

/-- The `` `timescale `` in effect at the current token (22.7). -/
def curTimescale : P (Option (Int × Int)) := do
  let s ← get
  return s.toks[s.pos]?.bind (·.timescale)

def fail (msg : String) : P α := do
  let s ← get
  let t := s.toks[s.pos]?.getD default
  let shown := match t.tok with
    | .ident n => s!"identifier '{n}'"
    | .sysIdent n => s!"'{n}'"
    | .kw k => s!"keyword '{k}'"
    | .op o => s!"'{o}'"
    | .eof => "end of file"
    | .str _ => "string literal"
    | _ => "literal"
  throw s!"{t.pos}: syntax error: {msg} (found {shown})"

def isOp (o : String) : P Bool := return (← peek) == .op o

/-- A syntax error at position `p`. -/
def failAt (p : Pos) (msg : String) : P α :=
  throw s!"{p}: syntax error: {msg}"

/-- The standard in effect at the current token (22.14). -/
def curStd : P Standard := do
  let s ← get
  return (s.toks[s.pos]?.map (·.std)).getD .sv2023

/-- Reject a construct that 1364 does not have, at position `p`. -/
def requireSVAt (p : Pos) (what : String) : P Unit := do
  unless (← curStd).isSV do
    throw s!"{p}: syntax error: {what} requires SystemVerilog (the standard is {← curStd})"

def requireSV (what : String) : P Unit := do requireSVAt (← curPos) what
def isOpN (k : Nat) (o : String) : P Bool := return (← peekN k) == .op o
def isKw (k : String) : P Bool := return (← peek) == .kw k

def acceptOp (o : String) : P Bool := do
  if ← isOp o then advance; return true else return false

def acceptKw (k : String) : P Bool := do
  if ← isKw k then advance; return true else return false

def expectOp (o : String) : P Unit := do
  unless ← acceptOp o do fail s!"expected '{o}'"

def expectKw (k : String) : P Unit := do
  unless ← acceptKw k do fail s!"expected '{k}'"

def ident : P String := do
  match ← peek with
  | .ident n => advance; return n
  | _ => fail "expected identifier"

def isTypeName (n : String) : P Bool :=
  return (← get).typeNames.contains n

def addTypeName (n : String) : P Unit :=
  modify fun s => { s with typeNames := n :: s.typeNames }

/-- `[ : name ]` after `end`, `endmodule`, etc. -/
def optEndLabel : P Unit := do
  if ← acceptOp ":" then
    -- `endfunction : new` (A.2.6)
    unless ← acceptKw "new" do let _ ← ident

/-! ### Termination

The recursive productions take a budget `(rem, lvl)` and terminate by
well-founded recursion on it, ordered lexicographically: `rem` bounds the
number of tokens left at the call, and `lvl` the number of further nested
calls that may be made without consuming a token.  `rc% f a ...` calls
`f a ...` from a production with budget `rem lvl` in scope: if a token was
consumed since the caller was entered, the callee gets the (smaller)
number of tokens left and the full `lvl`; otherwise the same `rem` and
`lvl - 1`.  `top% f a ...` starts a fresh budget.  The grammar recurses
without consuming a token only boundedly (through precedence levels and
lookahead dispatch), far below `maxLvl`; exceeding it is an internal
error, not a silently different parse. -/

/-- The bound on nested productions entered without consuming a token. -/
def maxLvl : Nat := 10000

/-- The number of tokens left. -/
@[inline] def remaining : P Nat := do
  let s ← get
  return s.toks.size - s.pos

def noProgress : P α := do
  let p ← curPos
  throw s!"{p}: internal error: more than {maxLvl} nested productions without consuming a token"

/-- Call `k` with a budget smaller than `(rem, lvl)` (see above). -/
@[inline] def step (rem lvl : Nat)
    (k : (r l : Nat) → (r < rem ∨ r = rem ∧ l < lvl) → P α) : P α := do
  let m ← remaining
  if h : m < rem then k m maxLvl (Or.inl h)
  else if h' : 0 < lvl then k rem (lvl - 1) (Or.inr ⟨rfl, by omega⟩)
  else noProgress

/-- Call `k` with a fresh budget. -/
@[inline] def top (k : Nat → Nat → P α) : P α := do
  k (← remaining) maxLvl

/-! `while` and `repeat` loops iterate with the same measure (core's
`Loop.forIn` is a `partial` definition): the body runs again only if it
consumed a token, or else at most `maxLvl` times in a row; exceeding that
is an internal error. -/

def noLoopProgress : P α := do
  let p ← curPos
  throw s!"{p}: internal error: more than {maxLvl} loop iterations without consuming a token"

/-- Iterate `f` from `b`; `rem` is the number of tokens left before the
iteration, `stall` the number of iterations still allowed without
progress. -/
@[specialize] def loopGo (f : Unit → β → P (ForInStep β)) (b : β) (rem stall : Nat) : P β := do
  match ← f () b with
  | .done b => return b
  | .yield b =>
    let m ← remaining
    if m < rem then loopGo f b m maxLvl
    else if 0 < stall then loopGo f b rem (stall - 1)
    else noLoopProgress
termination_by (rem, stall)

/-- The loop of `repeat` and `while` in the parser. -/
structure LoopP where

@[inline] instance (priority := low) : ForIn P LoopP Unit where
  forIn _ b f := do loopGo f b (← remaining) maxLvl

-- `repeat` (and so `while`, which expands to it) iterates with `loopGo`
-- instead of core's `Loop.forIn`
local macro_rules
  | `(doElem| repeat $seq:doSeq) => `(doElem| for _ in LoopP.mk do $seq:doSeq)

/-- `rc% f a ...`: a call of the production `f` from a production. -/
syntax:max "rc% " ident (ppSpace colGt term:max)* : term
/-- `top% f a ...`: a call of the production `f` with a fresh budget. -/
syntax:max "top% " ident (ppSpace colGt term:max)* : term
macro_rules
  | `(rc% $f $args*) => do
    let rem := Lean.mkIdent `rem
    let lvl := Lean.mkIdent `lvl
    `(Parser.step $rem $lvl fun r l _ => $f (rem := r) (lvl := l) $args*)
  | `(top% $f $args*) => `(Parser.top fun r l => $f (rem := r) (lvl := l) $args*)

/-- Separated list, at least one element. -/
def sepBy1 (rem lvl : Nat) (p : P α) (sep : String) : P (List α) := do
  let x ← p
  if ← acceptOp sep then return x :: (← rc% sepBy1 p sep) else return [x]
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-! ### Operator tables -/

def unOpOf : Tok → Option UnOp
  | .op "+" => some .plus | .op "-" => some .minus | .op "!" => some .lnot
  | .op "~" => some .bnot | .op "&" => some .redAnd | .op "~&" => some .redNand
  | .op "|" => some .redOr | .op "~|" => some .redNor | .op "^" => some .redXor
  | .op "~^" => some .redXnor | .op "^~" => some .redXnor
  | _ => none

/-- Binary operators with their precedence (Table 11-2); higher binds
tighter.  `->`/`<->` and `?:` are handled separately. -/
def binOpOf : Tok → Option (BinOp × Nat)
  | .op "||" => some (.lor, 1)
  | .op "&&" => some (.land, 2)
  | .op "|" => some (.bor, 3)
  | .op "^" => some (.bxor, 4) | .op "~^" => some (.bxnor, 4) | .op "^~" => some (.bxnor, 4)
  | .op "&" => some (.band, 5)
  | .op "==" => some (.eq, 6) | .op "!=" => some (.neq, 6)
  | .op "===" => some (.caseEq, 6) | .op "!==" => some (.caseNeq, 6)
  | .op "==?" => some (.wildEq, 6) | .op "!=?" => some (.wildNeq, 6)
  | .op "<" => some (.lt, 7) | .op "<=" => some (.le, 7)
  | .op ">" => some (.gt, 7) | .op ">=" => some (.ge, 7)
  | .op "<<" => some (.shl, 8) | .op ">>" => some (.shr, 8)
  | .op "<<<" => some (.ashl, 8) | .op ">>>" => some (.ashr, 8)
  | .op "+" => some (.add, 9) | .op "-" => some (.sub, 9)
  | .op "*" => some (.mul, 10) | .op "/" => some (.div, 10) | .op "%" => some (.mod, 10)
  | .op "**" => some (.pow, 11)
  | _ => none

def relPrec : Nat := 7

/-- Whether a token may start the primary of a tagged union expression
`tagged m primary` (11.9). -/
def startsTaggedValue : Tok → Bool
  | .op "(" | .op "'{" | .op "{" | .ident _ | .int _ | .real _ | .unbased _ | .str _
  | .kw "tagged" => true
  | _ => false

/-- Whether a token may start the nested pattern of `tagged m pattern`
(12.6); a constant expression may start with a sign or a negation. -/
def startsPattern (t : Tok) : Bool :=
  startsTaggedValue t || t == .op "." || t == .op ".*" || t == .op "-" || t == .op "+" ||
    t == .op "~" || t == .op "!"

def assignOpOf : Tok → Option AssignOp
  | .op "=" => some .eq | .op "+=" => some .add | .op "-=" => some .sub
  | .op "*=" => some .mul | .op "/=" => some .div | .op "%=" => some .mod
  | .op "&=" => some .band | .op "|=" => some .bor | .op "^=" => some .bxor
  | .op "<<=" => some .shl | .op ">>=" => some .shr
  | .op "<<<=" => some .ashl | .op ">>>=" => some .ashr
  | _ => none

def simpleTypeOf : Tok → Option SimpleType
  | .kw "bit" => some (.vec .bit) | .kw "logic" => some (.vec .logic)
  | .kw "reg" => some (.vec .reg)
  | .kw "byte" => some (.atom .byte) | .kw "shortint" => some (.atom .shortint)
  | .kw "int" => some (.atom .int) | .kw "longint" => some (.atom .longint)
  | .kw "integer" => some (.atom .integer) | .kw "time" => some (.atom .time)
  | .kw "shortreal" => some (.real .shortreal) | .kw "real" => some (.real .real)
  | .kw "realtime" => some (.real .realtime) | .kw "string" => some .string
  | _ => none

def netTypeOf : Tok → Option NetType
  | .kw "supply0" => some .supply0 | .kw "supply1" => some .supply1
  | .kw "tri" => some .tri | .kw "triand" => some .triand | .kw "trior" => some .trior
  | .kw "trireg" => some .trireg | .kw "tri0" => some .tri0 | .kw "tri1" => some .tri1
  | .kw "uwire" => some .uwire | .kw "wire" => some .wire | .kw "wand" => some .wand
  | .kw "wor" => some .wor
  | .kw "interconnect" => some .interconnect
  | _ => none

def strengthOf : Tok → Option (StrengthLevel × Bool)
  | .kw "supply0" => some (.supply, false) | .kw "supply1" => some (.supply, true)
  | .kw "strong0" => some (.strong, false) | .kw "strong1" => some (.strong, true)
  | .kw "pull0" => some (.pull, false) | .kw "pull1" => some (.pull, true)
  | .kw "weak0" => some (.weak, false) | .kw "weak1" => some (.weak, true)
  | .kw "highz0" => some (.highz, false) | .kw "highz1" => some (.highz, true)
  | _ => none

def dirOf : Tok → Option Dir
  | .kw "input" => some .input | .kw "output" => some .output
  | .kw "inout" => some .inout | .kw "ref" => some .ref
  | _ => none

/-- The offset of the first token after the balanced bracket groups
`[...]...[...]` that start at offset `k` (`k` itself if there are none);
`none` if a group is not closed. -/
def afterBrackets (k : Nat) : P (Option Nat) := do
  let s ← get
  return go s.toks s.pos k
where
  /-- The token at offset `j` from `base`, as `peekN`. -/
  tokAt (toks : Array Token) (base j : Nat) : Tok :=
    (toks[base + j]?.map (·.tok)).getD .eof
  go (toks : Array Token) (base k : Nat) : Option Nat :=
    if tokAt toks base k != .op "[" then some k else inner toks base k 0
  termination_by (toks.size - (base + k), 1)
  inner (toks : Array Token) (base j depth : Nat) : Option Nat :=
    -- beyond the last token, `tokAt` is `.eof`
    if base + j < toks.size then
      match tokAt toks base j with
      | .eof => none
      | .op "[" => inner toks base (j + 1) (depth + 1)
      | .op "]" => if depth == 1 then go toks base (j + 1) else inner toks base (j + 1) (depth - 1)
      | _ => inner toks base (j + 1) depth
    else none
  termination_by (toks.size - (base + j), 0)

/-- Is the token at offset `k`, after any bracket groups, an identifier?
After a name, this makes the name a data type, whether or not the parser
knows it as one: `t [1:0] x`, `p::t x`, `p::t [3:0] x` (A.2.2.1
`data_type ::= [ class_scope | package_scope ] type_identifier {
packed_dimension }`); no expression, instance or other item has this
form. -/
def declNameAfter (k : Nat) : P Bool := do
  -- 1364 has no user-defined types
  unless (← curStd).isSV do return false
  match ← afterBrackets k with
  | some j => return ((← peekN j) matches .ident _)
  | none => return false

/-- The offset after the `:: name` pairs that start at offset `k` from
`base` (beyond the last token, `peekN` gives `.eof`). -/
def scopedEnd (toks : Array Token) (base k : Nat) : Nat :=
  if base + k < toks.size then
    if (afterBrackets.tokAt toks base k) == .op "::" &&
        (afterBrackets.tokAt toks base (k + 1)) matches .ident _ then
      scopedEnd toks base (k + 2)
    else k
  else k
termination_by toks.size - (base + k)

/-- Does the current token start a data type (not an implicit one)? -/
def startsDataType : P Bool := do
  match ← peek with
  | .kw k =>
    if k == "virtual" then return (← peekN 1) != .kw "class"
    return ["bit", "logic", "reg", "byte", "shortint", "int", "longint", "integer",
            "time", "shortreal", "real", "realtime", "string", "event", "chandle",
            "enum", "struct", "union", "type"].contains k
  | .ident n =>
    if (← peekN 1) == .op "::" then
      match ← peekN 2 with
      | .ident m =>
        if ← isTypeName m then return true
        -- a scoped name `p::t` or `A::B::t` followed by a declared name:
        -- the package (or class) need not have been seen
        let s ← get
        return ← declNameAfter (scopedEnd s.toks s.pos 3)
      | _ => return false
    if ← isTypeName n then return true
    -- `t [d] x` with packed dimensions
    if (← peekN 1) == .op "[" then return ← declNameAfter 1
    -- `t x;`, `t x = e`, `t x, y`, `t x [d];`: a declaration (an
    -- instance `m u [d] (...)` has a port list)
    if (← peekN 1) matches .ident _ then
      if !(← curStd).isSV then return false
      if let some j ← afterBrackets 2 then
        match ← peekN j with
        | .op ";" | .op "," | .op "=" => return true
        | _ => pure ()
    return false
  | _ => return false

/-! ### Expressions (A.8) -/

/-- The sampled value functions with an optional clocking event argument
(16.9.3). -/
def sampledValueFns : List String := ["$past", "$rose", "$fell", "$stable", "$changed"]

/-- Does `[` at the current position start a sequence repetition
`[*`, `[=`, `[->` or `[+]` (16.9.2) rather than a select?  `[+` is a
repetition only in `[+]`: `a[+b]` is a select. -/
def atRepetition : P Bool := do
  if (← peek) != .op "[" then return false
  match ← peekN 1 with
  | .op "*" | .op "=" | .op "->" => return true
  | .op "+" => return (← peekN 2) == .op "]"
  | _ => return false

mutual

/-- `{ attribute_instance }` (A.9.1): attribute instances are checked and
dropped.  Returns whether there was one. -/
def attrs (rem lvl : Nat) : P Bool := do
  let mut any := false
  while ← acceptOp "(*" do
    any := true
    -- attr_spec ::= attr_name [ = constant_expression ]
    let _ ← rc% sepBy1 (do
      let _ ← ident
      if ← acceptOp "=" then let _ ← rc% expr) ","
    expectOp "*)"
  return any
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def expr (rem lvl : Nat) : P (Expr Pos) := do
  let l ← rc% condExpr
  let p ← curPos
  if ← acceptOp "->" then let _ ← rc% attrs; return .binary p .implies l (← rc% expr)
  if ← acceptOp "<->" then let _ ← rc% attrs; return .binary p .equiv l (← rc% expr)
  return l
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def condExpr (rem lvl : Nat) : P (Expr Pos) := do
  let c ← rc% predicate
  let p ← curPos
  if ← acceptOp "?" then
    let _ ← rc% attrs
    let t ← rc% expr
    expectOp ":"
    let e ← rc% condExpr
    return .cond p c t e
  return c
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- A `cond_predicate` (A.6.6): clauses `expression [matches pattern]`
separated by `&&&` (12.6.2, 12.6.3); a single clause without `matches` is
an ordinary expression. -/
def predicate (rem lvl : Nat) : P (Expr Pos) := do
  let mut c ← rc% predClause
  repeat
    let p ← curPos
    unless ← acceptOp "&&&" do break
    c := .guarded p c (← rc% predClause)
  return c
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def predClause (rem lvl : Nat) : P (Expr Pos) := do
  let e ← rc% binary 1
  let p ← curPos
  if ← acceptKw "matches" then return .matchPat p e (← rc% pattern)
  return e
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- A `pattern` (A.6.7.1, 12.6). -/
def pattern (rem lvl : Nat) : P (Expr Pos) := do
  let p ← curPos
  if ← acceptOp ".*" then return .patWild p
  if ← acceptOp "." then
    if ← acceptOp "*" then return .patWild p
    return .patVar p (← ident)
  if ← acceptKw "tagged" then
    let m ← ident
    let x ← if startsPattern (← peek) then rc% pattern else pure (.empty p)
    return .tagged p m x
  if ← acceptOp "'{" then
    let mut items : Array (Expr Pos) := #[]
    repeat
      let q ← curPos
      if (← peek) matches .ident _ then
        if (← peekN 1) == .op ":" then
          let n ← ident
          advance
          items := items.push (.keyMember q n (← rc% pattern))
          unless ← acceptOp "," do break
          continue
      items := items.push (← rc% pattern)
      unless ← acceptOp "," do break
    expectOp "}"
    return .pattern p items.toList
  if (← peek) == .op "(" then
    -- a parenthesized constant expression or `( pattern )`; the tokens
    -- after the parentheses decide, if they can: `(tagged m .v)` would
    -- otherwise be the member `v` of a tagged union expression
    let mut n := 1
    while (← peekN n) == .op "(" do n := n + 1
    let isPattern := (← peekN n) matches .kw "tagged" | .op "'{" | .op "." | .op ".*"
    let save ← get
    let e? ← if isPattern then pure none else
      try pure (some (← rc% binary 1)) catch _ => pure none
    match e? with
    | some e => return e
    | none =>
      set save
      advance
      let x ← rc% pattern
      expectOp ")"
      return x
  rc% binary 1
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def binary (rem lvl : Nat) (minPrec : Nat) : P (Expr Pos) := do
  let lhs ← rc% unary
  rc% binaryLoop minPrec lhs
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def binaryLoop (rem lvl : Nat) (minPrec : Nat) (lhs : Expr Pos) : P (Expr Pos) := do
  let t ← peek
  let p ← curPos
  if t == .kw "inside" && relPrec ≥ minPrec then
    advance
    let set ← rc% insideList
    return ← rc% binaryLoop minPrec (.inside p lhs set)
  match binOpOf t with
  | some (op, prec) =>
    if prec < minPrec then return lhs
    advance
    let _ ← rc% attrs
    -- `**` and all other binary operators are left associative (11.3.2)
    let rhs ← rc% binary (prec + 1)
    rc% binaryLoop minPrec (.binary p op lhs rhs)
  | none => return lhs
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def insideList (rem lvl : Nat) : P (List (Expr Pos)) := do
  expectOp "{"
  let items ← rc% sepBy1 (rc% valueRange) ","
  expectOp "}"
  return items
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `value_range` (A.6.7) -/
def valueRange (rem lvl : Nat) : P (Expr Pos) := do
  let p ← curPos
  if ← acceptOp "[" then
    let lo ← if ← isOp "$" then (do let q ← curPos; advance; pure (.dollar q)) else rc% expr
    expectOp ":"
    let hi ← if ← isOp "$" then (do let q ← curPos; advance; pure (.dollar q)) else rc% expr
    expectOp "]"
    return .rangeItem p lo hi
  rc% expr
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `unary_operator { attribute_instance } primary`,
`inc_or_dec_operator { attribute_instance } variable_lvalue` (A.8.3), or a
primary.  The operand of a unary operator is a primary (with its
selects), not another unary expression: `-(-a)`, but not `- -a`. -/
def unary (rem lvl : Nat) : P (Expr Pos) := do
  let t ← peek
  let p ← curPos
  if t == .op "++" then advance; let _ ← rc% attrs; return .incDec p .preInc (← rc% postfixE false)
  if t == .op "--" then advance; let _ ← rc% attrs; return .incDec p .preDec (← rc% postfixE false)
  match unOpOf t with
  | some op =>
    advance
    let _ ← rc% attrs
    if (unOpOf (← peek)).isSome || (← peek) == .op "++" || (← peek) == .op "--" then
      fail "the operand of a unary operator must be a primary (A.8.3)"
    return .unary p op (← rc% postfixE false)
  | none => rc% postfixE
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- A primary with its selects, member selects and calls; with `incdec`,
also a postfix increment or decrement. -/
def postfixE (rem lvl : Nat) (incdec : Bool := true) : P (Expr Pos) := do
  let p ← rc% primary
  rc% postfixLoopE p incdec
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- After `name` or `e.name`: `{ attribute_instance } ( args )` makes a
subroutine call (`tf_call`, `method_call`, A.8.2); attribute instances
without arguments make a call without arguments, unless an increment or
decrement follows. -/
def callAfterName (rem lvl : Nat) (plain : Expr Pos) (call : List (Expr Pos) → Expr Pos) :
    P (Expr Pos) := do
  if ← isOp "(*" then
    let save ← get
    let _ ← rc% attrs
    if (← peek) == .op "(" then return call (← rc% args)
    if (← peek) == .op "++" || (← peek) == .op "--" then set save; return plain
    return call []
  if (← peek) == .op "(" then return call (← rc% args)
  return plain
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def postfixLoopE (rem lvl : Nat) (e : Expr Pos) (incdec : Bool := true) : P (Expr Pos) := do
  let p ← curPos
  match ← peek with
  | .kw "with" =>
    -- an inline constraint `randomize(...) with [(ids)] { ... }` (18.7),
    -- encoded as an expression (`ConstraintItem.encodeBlock`)
    let isRand := match e with
      | .call _ _ "randomize" _ | .methodCall _ _ "randomize" _ | .member _ _ "randomize" => true
      | _ => false
    unless isRand do return e
    advance
    let mut ids := none
    if ← acceptOp "(" then
      if ← acceptOp ")" then ids := some []
      else
        ids := some (← rc% sepBy1 ident ",")
        expectOp ")"
    unless (← peek) == .op "{" do fail "expected '{' of an inline constraint block (18.7)"
    let cs ← rc% constraintBlock
    let e := match e with
      | .member q o f => Expr.methodCall q o f []
      | e => e
    return .withCall p e "randomize" "{}" (ConstraintItem.encodeBlock p ids cs)
  | .op "[" =>
    if ← atRepetition then return e
    advance
    let i ← rc% expr
    if ← acceptOp ":" then
      let l ← rc% expr; expectOp "]"; rc% postfixLoopE (.range p e i l) incdec
    else if ← acceptOp "+:" then
      let w ← rc% expr; expectOp "]"; rc% postfixLoopE (.indexed p e i true w) incdec
    else if ← acceptOp "-:" then
      let w ← rc% expr; expectOp "]"; rc% postfixLoopE (.indexed p e i false w) incdec
    else
      expectOp "]"; rc% postfixLoopE (.select p e i) incdec
  | .op "." =>
    advance
    -- `array_method_name` includes the keywords `unique`, `and`, `or`,
    -- `xor` (A.8.2)
    let f ← match ← peek with
      | .kw "new" => advance; pure "new"
      | .kw k =>
        if ["unique", "and", "or", "xor"].contains k then advance; pure k else ident
      | _ => ident
    let c ← rc% callAfterName (.member p e f) (.methodCall p e f)
    -- `with ( expression )` of an array manipulation method (7.12)
    if (← peek) == .kw "with" && (← peekN 1) == .op "(" && f != "randomize" then
      advance
      let iter ← match c with
        | .methodCall _ _ _ [] | .member .. => pure "item"
        | .methodCall _ _ _ [.ident _ none i] => pure i
        | _ => fail "the argument of an array method with a 'with' clause must be an iterator name (7.12)"
      expectOp "("
      let w ← rc% expr
      expectOp ")"
      return ← rc% postfixLoopE (.withCall p e f iter w) incdec
    rc% postfixLoopE c incdec
  | .op "'" =>
    if (← peekN 1) == .op "(" then
      advance; advance
      let x ← rc% expr
      expectOp ")"
      rc% postfixLoopE (.castPrimary p e x) incdec
    else return e
  | .op "'{" =>
    -- assignment_pattern_expression with a type: `T'{...}` (10.9)
    advance
    let items ← rc% patternItems
    rc% postfixLoopE (.castPrimary p e (.pattern p items)) incdec
  | .op "(*" =>
    -- `variable_lvalue { attribute_instance } inc_or_dec_operator`
    if !incdec then return e
    let save ← get
    let _ ← rc% attrs
    match ← peek with
    | .op "++" => advance; return .incDec p .postInc e
    | .op "--" => advance; return .incDec p .postDec e
    | _ => set save; return e
  | .op "++" => if incdec then advance; return .incDec p .postInc e else return e
  | .op "--" => if incdec then advance; return .incDec p .postDec e else return e
  | _ => return e
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `( list_of_arguments )` (A.6.9): an omitted positional argument is
`Expr.empty`; a named argument `.n(e)` (13.5.4) is `keyMember n e`, with
`e` empty for `.n()`; named arguments follow the positional ones.  `()`
has no arguments. -/
def args (rem lvl : Nat) : P (List (Expr Pos)) := do
  expectOp "("
  if ← acceptOp ")" then return []
  let mut as : Array (Expr Pos) := #[]
  let mut named := false
  repeat
    let p ← curPos
    if ← acceptOp "." then
      let n ← ident
      expectOp "("
      let e ← if (← isOp ")") then pure (Expr.empty (← curPos)) else rc% expr
      expectOp ")"
      as := as.push (Expr.keyMember p n e)
      named := true
    else if named then
      fail "a positional argument after a named argument (13.5.4)"
    else if (← isOp ",") || (← isOp ")") then as := as.push (Expr.empty p)
    else as := as.push (← rc% argument)
    unless ← acceptOp "," do break
  expectOp ")"
  return as.toList
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- The arguments of a sampled value function (16.9.3): expressions,
omitted arguments, and a clocking event `@name` or `@(event_expression)`
as the last argument, encoded as `$clocking_event(ev, ...)` (see
`clockingEventArg`). -/
def sampledArgs (rem lvl : Nat) : P (List (Expr Pos)) := do
  expectOp "("
  if ← acceptOp ")" then return []
  let mut as : Array (Expr Pos) := #[]
  repeat
    let p ← curPos
    if ← isOp "@" then
      as := as.push (← rc% clockingEventArg)
      unless (← isOp ")") do fail "expected ')': a clocking event is the last argument (16.9.3)"
    else if (← isOp ",") || (← isOp ")") then as := as.push (Expr.empty p)
    else as := as.push (← rc% argument)
    unless ← acceptOp "," do break
  expectOp ")"
  return as.toList
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- A `clocking_event` (A.6.11) as an expression: `$clocking_event(ev,
...)`, one argument per `event_expression` separated by `or` or `,`, each
`$event(e)`, `$posedge(e)`, `$negedge(e)` or `$edge(e)` with the `iff`
condition as a second argument. -/
def clockingEventArg (rem lvl : Nat) : P (Expr Pos) := do
  let p ← curPos
  expectOp "@"
  let one : P (Expr Pos) := do
    let q ← curPos
    let f ← if ← acceptKw "posedge" then pure "$posedge" else
      if ← acceptKw "negedge" then pure "$negedge" else
      if ← acceptKw "edge" then pure "$edge" else pure "$event"
    let e ← rc% expr
    let iff ← if ← acceptKw "iff" then pure [← rc% expr] else pure []
    return Expr.sysCall q f (e :: iff)
  if ← acceptOp "(" then
    let mut evs : Array (Expr Pos) := #[← one]
    while (← acceptKw "or") || (← acceptOp ",") do evs := evs.push (← one)
    expectOp ")"
    return .sysCall p "$clocking_event" evs.toList
  -- `@ hierarchical_identifier` (A.6.11)
  let q ← curPos
  let e ← rc% postfixE false
  return .sysCall p "$clocking_event" [.sysCall q "$event" [e]]
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `mintypmax_expression` (A.8.3): the typical value is kept. -/
def mintypmax (rem lvl : Nat) : P (Expr Pos) := do
  let e ← rc% expr
  if ← acceptOp ":" then
    let typ ← rc% expr; expectOp ":"; let _ ← rc% expr
    return typ
  return e
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- An argument: an expression, or a data type that starts with a simple
type keyword (for system functions such as `$bits(int)` and
`$bits(logic [7:0])`, 20.6.2, 20.7): a simple type is a `typeArg`, another
data type is a type reference `$type(t)` (see `typeRefPrimary`). -/
def argument (rem lvl : Nat) : P (Expr Pos) := do
  let p ← curPos
  match simpleTypeOf (← peek) with
  | some st =>
    if (← peekN 1) == .op "'" then rc% expr else
    match ← peekN 1 with
    | .op "[" | .kw "signed" | .kw "unsigned" =>
      return .sysCall p "$type" [← rc% typeRefEnc p (← rc% dataType)]
    | _ => advance; return .typeArg p st
  | none => rc% expr
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def castArg (rem lvl : Nat) : P (Expr Pos) := do
  expectOp "'"; expectOp "("
  let e ← rc% expr
  expectOp ")"
  return e
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- After `new`: `new`, `new(args)` (8.7) or `new[n](init)` (7.5.1). -/
def newExpr (rem lvl : Nat) (p : Pos) (cls : Option String) : P (Expr Pos) := do
  if cls.isNone && (← isOp "[") then
    advance
    let n ← rc% expr
    expectOp "]"
    if ← acceptOp "(" then
      let i ← rc% expr
      expectOp ")"
      return .newArray p n [i]
    return .newArray p n []
  if (← peek) == .op "(" then return .newObj p cls (← rc% args)
  -- shallow copy `new e` (8.12)
  if cls.isNone && ((← peek) matches .ident _) then return .newCopy p (← rc% postfixE false)
  return .newObj p cls []
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- A parameter value of a class scope `C #(...) ::` as an expression
(see `Expr.call`): a type is a `typeArg` or a type name, a named value
`.n(v)` a `keyMember`. -/
def classScopeArg (p : Pos) : ParamConn Pos → P (Expr Pos)
  | .ordered e => pure e
  | .named n e => pure (.keyMember p n (e.getD (.empty p)))
  | .orderedType t => top% classScopeType p t
  | .namedType n t => do pure (.keyMember p n (← top% classScopeType p t))

def classScopeType (rem lvl : Nat) (p : Pos) : DataType Pos → P (Expr Pos)
    | .vec k none [] => pure (.typeArg p (.vec k))
    | .atom k none => pure (.typeArg p (.atom k))
    | .real k => pure (.typeArg p (.real k))
    | .string => pure (.typeArg p .string)
    | .named s n [] [] => pure (.ident p s n)
    -- a signing is a `castSign`, packed dimensions are part-selects
    | .vec k (some sg) [] => pure (.castSign p sg (.typeArg p (.vec k)))
    | .atom k (some sg) => pure (.castSign p sg (.typeArg p (.atom k)))
    | .vec k sg ds => do
      let mut e ← rc% classScopeType p (.vec k sg [])
      for d in ds do
        match d with
        | .range m l => e := .range p e m l
        | _ => failAt p "unsupported type parameter value in a class scope 'C #(...)::'"
      pure e
    -- a virtual interface type is `$virtual(I)` or `$virtual(I.mp)`
    | .virtualIntf i [] none => pure (.sysCall p "$virtual" [.ident p none i])
    | .virtualIntf i [] (some m) => pure (.sysCall p "$virtual" [.member p (.ident p none i) m])
    | _ => failAt p "unsupported type parameter value in a class scope 'C #(...)::' (only simple types, integral types, virtual interfaces and type names)"
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- The rest of a primary after the class scope `C #(cs)` (8.25.1), at
the `::`; `n` may be package-qualified, `P::C`. -/
def classScopeTail (rem lvl : Nat) (p : Pos) (n : String) (cs : List (ParamConn Pos)) :
    P (Expr Pos) := do
  expectOp "::"
  -- a chain `C #(...)::T::m` has the scope `#::T` (see `Expr.call`)
  let mut tag := "#"
  repeat
    let .ident m ← peek | break
    unless (← peekN 1) == .op "::" do break
    advance; advance
    tag := tag ++ "::" ++ m
  let scope := Expr.call p (some tag) n (← cs.mapM (classScopeArg p))
  if ← acceptKw "new" then
    return .methodCall p scope "new" (← if (← peek) == .op "(" then rc% args else pure [])
  let name ← ident
  rc% callAfterName (.member p scope name) (.methodCall p scope name)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- The parenthesized operand of `type` (A.2.2.1, 6.23), after `type`: a
data type or an expression. -/
def typeRefBody (rem lvl : Nat) : P (DataType Pos ⊕ Expr Pos) := do
  advance; expectOp "("
  if ← startsDataType then
    let save ← get
    let ok ← try
        let t ← rc% dataType
        if (← peek) == .op ")" then pure (some t) else pure none
      catch _ => pure none
    match ok with
    | some t => advance; return .inl t
    | none => set save
  let e ← rc% expr
  expectOp ")"
  return .inr e
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- A type reference `type(...)` as a primary (6.23): `$type(t)` for a data
type `t`, encoded as an expression as in `classScopeType`, and
`$typeof(e)` for an expression. -/
def typeRefPrimary (rem lvl : Nat) (p : Pos) : P (Expr Pos) := do
  match ← rc% typeRefBody with
  | .inr e => return .sysCall p "$typeof" [e]
  | .inl t => return .sysCall p "$type" [← rc% typeRefEnc p t]
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- The data type `t` of a type reference `$type(t)`, encoded as an
expression as in `classScopeType`. -/
def typeRefEnc (rem lvl : Nat) (p : Pos) (t : DataType Pos) : P (Expr Pos) :=
  match t with
  | .named s n [] ds => do
    let mut e : Expr Pos := .ident p s n
    for d in ds do
      match d with
      | .range m l => e := .range p e m l
      | _ => failAt p "unsupported data type in a type reference (6.23)"
    pure e
  | .vec .. | .atom .. | .real _ | .string | .virtualIntf .. => rc% classScopeType p t
  | _ => failAt p "unsupported data type in a type reference (6.23): only simple types, integral vector types, virtual interfaces and type names"

def primary (rem lvl : Nat) : P (Expr Pos) := do
  let p ← curPos
  match ← peek with
  | .kw "type" => rc% typeRefPrimary p
  | .int l => advance; return .lit p (.int l)
  | .real r => advance; return .lit p (.real r)
  | .time t =>
    if t == "1step" then fail "'1step' is only allowed as a delay value (A.2.2.3)"
    advance; return .lit p (.time t)
  | .unbased c => advance; return .lit p (.unbased c)
  | .str s => advance; return .lit p (.str s)
  | .ident n =>
    advance
    -- a class scope with parameter values `C #(...) ::` (8.25.1)
    if (← peek) == .op "#" && (← peekN 1) == .op "(" then
      let save ← get
      let ok ← try
          let cs ← rc% paramConns
          if (← peek) == .op "::" then pure (some cs) else pure none
        catch _ => pure none
      match ok with
      | none => set save
      | some cs => return ← rc% classScopeTail p n cs
    if ← acceptOp "::" then
      -- a chain of scopes `A::B::c` has the scope "A::B" (8.23)
      let mut sc := n
      repeat
        if (← peek) == .kw "new" then break
        let .ident m ← peek | break
        -- a class specialization of a package `P::C #(...)::` (8.25.1)
        if (← peekN 1) == .op "#" && (← peekN 2) == .op "(" then
          let save ← get
          advance
          let ok ← try
              let cs ← rc% paramConns
              if (← peek) == .op "::" then pure (some cs) else pure none
            catch _ => pure none
          match ok with
          | none => set save; break
          | some cs => return ← rc% classScopeTail p (sc ++ "::" ++ m) cs
        unless (← peekN 1) == .op "::" do break
        advance; advance
        sc := sc ++ "::" ++ m
      if ← acceptKw "new" then return ← rc% newExpr p (some sc)
      let name ← ident
      return ← rc% callAfterName (.ident p (some sc) name) (.call p (some sc) name)
    rc% callAfterName (.ident p none n) (.call p none n)
  | .kw "this" => advance; return .ident p none "this"
  | .kw "super" => advance; return .ident p none "super"
  | .kw "local" =>
    -- `local::x` in an inline constraint (18.7.1)
    unless (← peekN 1) == .op "::" do fail "expected expression"
    advance; advance
    if ← acceptKw "this" then return .ident p (some "local") "this"
    if ← acceptKw "super" then return .ident p (some "local") "super"
    let name ← ident
    rc% callAfterName (.ident p (some "local") name) (.call p (some "local") name)
  | .kw "new" => advance; rc% newExpr p none
  | .sysIdent n =>
    if n == "$root" || n == "$unit" then requireSV n
    advance
    -- `$root` and `$unit` start hierarchical / scoped names (23.6, 26.3)
    if n == "$root" then return .ident p none n
    if n == "$unit" && (← peek) == .op "::" then
      advance
      let name ← ident
      return ← rc% callAfterName (.ident p (some n) name) (.call p (some n) name)
    if (← peek) == .op "(" then
      if sampledValueFns.contains n then return .sysCall p n (← rc% sampledArgs)
      return .sysCall p n (← rc% args)
    return .sysCall p n []
  | .op "(" =>
    advance
    let e ← rc% expr
    match assignOpOf (← peek) with
    | some op =>
      advance
      let r ← rc% expr
      expectOp ")"
      return .assign p op e r
    | none =>
      if ← acceptOp ":" then
        -- mintypmax_expression: keep the typical value
        let typ ← rc% expr; expectOp ":"; let _ ← rc% expr; expectOp ")"
        return typ
      expectOp ")"
      return e
  | .op "{" =>
    advance
    -- `{}`: an empty unpacked array concatenation (10.10)
    if (← peek) == .op "}" then
      requireSV "an empty concatenation"
      advance; return .concat p []
    if (← peek) == .op "<<" || (← peek) == .op ">>" then
      -- streaming_concatenation (A.8.1, 11.4.14)
      requireSV "streaming concatenation"
      let left := (← peek) == .op "<<"
      advance
      let sl ← if ← isOp "{" then pure (Expr.empty p) else
        match simpleTypeOf (← peek) with
        | some st => do let q ← curPos; advance; pure (Expr.typeArg q st)
        | none => rc% expr
      expectOp "{"
      let es ← rc% sepBy1 (rc% streamExpression) ","
      expectOp "}"; expectOp "}"
      return .stream p left sl es
    let first ← rc% expr
    if ← acceptOp "{" then
      let es ← rc% sepBy1 (rc% expr) ","
      expectOp "}"; expectOp "}"
      return .repl p first es
    let mut es : Array (Expr Pos) := #[first]
    while ← acceptOp "," do es := es.push (← rc% expr)
    expectOp "}"
    return .concat p es.toList
  | .op "'{" =>
    advance
    return .pattern p (← rc% patternItems)
  | .op "$" => advance; return .dollar p
  | .kw "tagged" =>
    -- tagged union expression `tagged m [primary]` (11.9)
    advance
    let m ← ident
    let x ← if startsTaggedValue (← peek) then rc% primary else pure (.empty p)
    return .tagged p m x
  | .kw "null" => advance; return .lit p .null
  | .kw "signed" => advance; return .castSign p .signed (← rc% castArg)
  | .kw "unsigned" => advance; return .castSign p .unsigned (← rc% castArg)
  | .kw "const" => advance; return .castConst p (← rc% castArg)
  | t =>
    match simpleTypeOf t with
    | some st => advance; return .castSimple p st (← rc% castArg)
    | none => fail "expected expression"
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- An optional `drive_strength` or `charge_strength` (A.2.2.2): one
strength for the value 0 and one for the value 1, in either order, not
both `highz` (10.3.4). -/
def strength : P Strength := do
  unless (← peek) == .op "(" do return {}
  let p ← curPos
  match ← peekN 1 with
  | .kw c =>
    if ["small", "medium", "large"].contains c then
      advance; advance; expectOp ")"
      return { charge := some c }
    let some (l0, one0) := strengthOf (.kw c) | return {}
    advance; advance
    expectOp ","
    let some (l1, one1) := strengthOf (← peek) |
      fail "expected a strength (supply, strong, pull, weak, highz) of the other value (A.2.2.2)"
    advance
    expectOp ")"
    if one0 == one1 then
      failAt p s!"a drive strength needs one strength for the value 0 and one for the value 1 (10.3.4)"
    let (s0, s1) := if one0 then (l1, l0) else (l0, l1)
    if s0 == .highz && s1 == .highz then
      failAt p "the drive strengths (highz0, highz1) and (highz1, highz0) are illegal (10.3.4)"
    return { s0, s1 }
  | _ => return {}

/-- `stream_expression` (A.8.1): `expression [with [array_range_expression]]`;
the `with` range is represented as a select or part-select of the
expression. -/
def streamExpression (rem lvl : Nat) : P (Expr Pos) := do
  let e ← rc% expr
  let p ← curPos
  unless ← acceptKw "with" do return e
  expectOp "["
  let i ← rc% expr
  let r ← if ← acceptOp ":" then pure (Expr.range p e i (← rc% expr))
    else if ← acceptOp "+:" then pure (Expr.indexed p e i true (← rc% expr))
    else if ← acceptOp "-:" then pure (Expr.indexed p e i false (← rc% expr))
    else pure (Expr.select p e i)
  expectOp "]"
  return r
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- An item of an assignment pattern (A.6.7.1) and its form: positional
(0), keyed (1), or a replication `n{...}` (2). -/
def patternItem (rem lvl : Nat) : P (Expr Pos × Nat) := do
  let p ← curPos
  if ← acceptKw "default" then
    expectOp ":"
    return (.keyDefault p (← rc% expr), 1)
  -- a `simple_type` key (assignment_pattern_key); `string` is not one
  if let some st := simpleTypeOf (← peek) then
    if st != .string && (← peekN 1) == .op ":" then
      advance; advance
      return (.keyIndex p (.typeArg p st) (← rc% expr), 1)
  let k ← rc% expr
  if ← acceptOp ":" then
    let v ← rc% expr
    match k with
    | .ident _ none n => return (.keyMember p n v, 1)
    | _ => return (.keyIndex p k v, 1)
  if ← acceptOp "{" then
    let es ← rc% sepBy1 (rc% expr) ","
    expectOp "}"
    return (.repl p k es, 2)
  return (k, 0)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- The items of an assignment pattern after `'{`, up to and including
the `}` (A.6.7.1): all positional, all keyed, or one replication. -/
def patternItems (rem lvl : Nat) : P (List (Expr Pos)) := do
  let mut items : Array (Expr Pos) := #[]
  let mut form : Option Nat := none
  repeat
    let q ← curPos
    let (e, f) ← rc% patternItem
    match form with
    | none => form := some f
    | some g =>
      if f == 2 || g == 2 then
        failAt q "a replication in an assignment pattern must be its only item (10.9.1)"
      if f != g then
        failAt q "assignment pattern items must be all positional or all keyed (10.9)"
    items := items.push (e)
    unless ← acceptOp "," do break
  expectOp "}"
  return items.toList
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)



-- Data types and dimensions (A.2.2, A.2.5)

def packedDim (rem lvl : Nat) : P (Dim Pos) := do
  expectOp "["
  if ← acceptOp "]" then return .unsized
  let m ← rc% expr
  expectOp ":"
  let l ← rc% expr
  expectOp "]"
  return .range m l
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def packedDims (rem lvl : Nat) : P (List (Dim Pos)) := do
  if ← isOp "[" then
    let d ← rc% packedDim
    if ← isOp "[" then requireSV "multiple packed dimensions"
    return d :: (← rc% packedDims)
  else return []
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `variable_dimension` (A.2.5) -/
def unpackedDim (rem lvl : Nat) : P (Dim Pos) := do
  let p ← curPos
  expectOp "["
  unless (← curStd).isSV do
    -- 1364 has `[msb:lsb]` only
    let m ← rc% expr
    unless ← isOp ":" do requireSVAt p "unpacked array size"
    expectOp ":"
    let l ← rc% expr
    expectOp "]"
    return .range m l
  if ← acceptOp "]" then return .unsized
  if ← acceptOp "$" then
    let b ← if ← acceptOp ":" then pure (some (← rc% expr)) else pure none
    expectOp "]"
    return .queue b
  if (← peek) == .op "*" && (← peekN 1) == .op "]" then
    advance; advance; return .assoc none
  -- an index type other than a simple type or type name (7.8)
  if (simpleTypeOf (← peek)).isSome then
    match ← peekN 1 with
    | .kw "signed" | .kw "unsigned" | .op "[" =>
      let t ← rc% dataType
      expectOp "]"
      return .assocType t
    | _ => pure ()
  if (← peek) == .kw "enum" || (← peek) == .kw "struct" || (← peek) == .kw "union" then
    let t ← rc% dataType
    expectOp "]"
    return .assocType t
  let m ← rc% argument
  if ← acceptOp ":" then
    let l ← rc% expr
    expectOp "]"
    return .range m l
  expectOp "]"
  match m with
  | .typeArg .. => return .assoc (some m)
  | .ident _ _ n => if ← isTypeName n then return .assoc (some m) else return .size m
  | _ => return .size m
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def unpackedDims (rem lvl : Nat) : P (List (Dim Pos)) := do
  if ← isOp "[" then return (← rc% unpackedDim) :: (← rc% unpackedDims) else return []
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def signing? : P (Option Signing) := do
  if ← acceptKw "signed" then return some .signed
  if ← acceptKw "unsigned" then return some .unsigned
  return none



/-- `data_type` (A.2.2.1); fails if no data type starts here. -/
def dataType (rem lvl : Nat) : P (DataType Pos) := do
  let t ← peek
  match t with
  | .kw "bit" => advance; return .vec .bit (← signing?) (← rc% packedDims)
  | .kw "logic" => advance; return .vec .logic (← signing?) (← rc% packedDims)
  | .kw "reg" => advance; return .vec .reg (← signing?) (← rc% packedDims)
  | .kw "byte" => advance; return .atom .byte (← signing?)
  | .kw "shortint" => advance; return .atom .shortint (← signing?)
  | .kw "int" => advance; return .atom .int (← signing?)
  | .kw "longint" => advance; return .atom .longint (← signing?)
  | .kw "integer" => advance; return .atom .integer (← signing?)
  | .kw "time" => advance; return .atom .time (← signing?)
  | .kw "shortreal" => advance; return .real .shortreal
  | .kw "real" => advance; return .real .real
  | .kw "realtime" => advance; return .real .realtime
  | .kw "string" => advance; return .string
  | .kw "event" => advance; return .event
  | .kw "chandle" => advance; return .chandle
  | .kw "void" => advance; return .void
  | .kw "virtual" =>
    -- virtual interface type (25.9)
    advance
    let _ ← acceptKw "interface"
    let i ← ident
    -- `virtual I #(...) [.mp]` (A.2.2.1, 25.9)
    let ps ← if (← isOp "#") && (← peekN 1) == .op "(" then rc% paramConns else pure []
    let mp ← if ← acceptOp "." then pure (some (← ident)) else pure none
    return .virtualIntf i ps mp
  | .kw "type" =>
    -- type_reference (A.2.2.1, 6.23): `type(data_type)` is that type
    match ← rc% typeRefBody with
    | .inl t => return t
    | .inr e => return .typeOf e
  | .kw "enum" =>
    advance
    -- enum_base_type (A.2.2.1): an integer atom or vector type, or a type
    -- identifier, with at most one packed dimension; not implicit
    let q ← curPos
    let base ← if ← isOp "{" then pure none else
      unless ← startsDataType do fail "expected an enum base type or '{' (A.2.2.1)"
      let bt ← rc% dataType
      match bt with
      | .atom .. => pure (some bt)
      | .vec _ _ ds | .named _ _ [] ds =>
        if ds.length > 1 then failAt q "an enum base type has at most one packed dimension (A.2.2.1)"
        pure (some bt)
      | _ => failAt q "invalid enum base type (A.2.2.1)"
    expectOp "{"
    let items := (← rc% sepBy1 (rc% enumItem) ",").flatten
    expectOp "}"
    return .enum base items (← rc% packedDims)
  | .kw "struct" | .kw "union" =>
    advance
    let kind ← if t == .kw "struct" then pure StructKind.struct else
      if ← acceptKw "tagged" then pure StructKind.taggedUnion else
        let _ ← acceptKw "soft"; pure StructKind.union
    let packed ← acceptKw "packed"
    let s ← if packed then signing? else pure none
    expectOp "{"
    let mut members : Array (StructMember Pos) := #[]
    while !(← isOp "}") do
      members := members ++ (← rc% structMembers packed)
    expectOp "}"
    return .struct kind packed s members.toList (← rc% packedDims)
  | .ident n =>
    advance
    let ps ← if (← isOp "#") && (← peekN 1) == .op "(" then rc% paramConns else pure []
    let (scope, name) ← do
      if ← acceptOp "::" then pure (some n, ← ident) else pure (none, n)
    -- a chain of class scopes `A::B::t` has the scope `A::B` (8.23)
    let mut scope := scope
    let mut name := name
    while ps.isEmpty && scope.isSome && (← isOp "::") && (← peekN 1) matches .ident _ do
      advance
      scope := scope.map (· ++ "::" ++ name)
      name ← ident
    -- a parameterized class of a package, `P::C #(...)` (8.25)
    let ps ← if ps.isEmpty && scope.isSome && (← isOp "#") && (← peekN 1) == .op "(" then
        rc% paramConns else pure ps
    -- a type of a class specialization of a package, `P::C #(...)::T`
    -- (8.25.1): the scope is `P::C`
    if let some sc := scope then
      if !ps.isEmpty && (← isOp "::") then
        advance
        let t ← ident
        return .named (some (sc ++ "::" ++ name)) t ps (← rc% packedDims)
    return .named scope name ps (← rc% packedDims)
  | _ => fail "expected data type"
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- An `enum_name_declaration` (A.2.2.1); a range `name[N]` stands for
`name0`, ..., `nameN-1`, and `name[N:M]` for `nameN`, ..., `nameM`
(6.19.2, Table 6-10).  The value, if any, belongs to the first name; the
others are implicit. -/
def enumItem (rem lvl : Nat) : P (List (EnumItem Pos)) := do
  let n ← ident
  let num : P Nat := do
    match ← peek with
    | .int l =>
      match (if l.based || l.size.isSome then none else l.digits.toNat?) with
      | some k => advance; pure k
      | none => fail "expected a decimal number in an enum name range (A.2.2.1)"
    | _ => fail "expected a decimal number in an enum name range (A.2.2.1)"
  let names ← if ← acceptOp "[" then do
      let a ← num
      let r ← if ← acceptOp ":" then do
          let b ← num
          pure (if a ≤ b then (List.range (b - a + 1)).map (a + ·)
                else (List.range (a - b + 1)).map (a - ·))
        else do
          if a == 0 then fail "an enum name range [N] needs N > 0 (6.19.2)"
          pure (List.range a)
      expectOp "]"
      pure (r.map fun k => n ++ toString k)
    else pure [n]
  let v ← if ← acceptOp "=" then pure (some (← rc% expr)) else pure none
  return names.zipIdx.map fun (m, i) => .mk m (if i == 0 then v else none)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- The members of one `struct_union_member` (A.2.2.1); default member
values are skipped, and not allowed in a packed structure (7.2.2). -/
def structMembers (rem lvl : Nat) (packed : Bool) : P (List (StructMember Pos)) := do
  let _ ← rc% attrs
  let _ ← acceptKw "rand"
  let _ ← acceptKw "randc"
  let dt ← rc% dataType
  let ms ← rc% sepBy1 (do
    let n ← ident
    let ud ← rc% unpackedDims
    let q ← curPos
    if ← acceptOp "=" then
      if packed then failAt q "members of a packed structure cannot have default values (7.2.2)"
      let _ ← rc% expr
    return StructMember.mk dt n ud) ","
  expectOp ";"
  return ms
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- Parameter value assignment `#( ... )` (A.4.1.1). -/
def paramConns (rem lvl : Nat) : P (List (ParamConn Pos)) := do
  expectOp "#"
  expectOp "("
  if ← acceptOp ")" then return []
  let cs ← rc% sepBy1 (do
    if ← acceptOp "." then
      let n ← ident
      expectOp "("
      if ← acceptOp ")" then return ParamConn.named n none
      -- param_expression ::= mintypmax_expression | data_type | $ (A.8.3);
      -- a type followed by `'` starts a cast
      let c ← if (← startsDataType) && (← peekN 1) != .op "'" then
          pure (ParamConn.namedType n (← rc% dataType))
        else pure (ParamConn.named n (some (← rc% mintypmax)))
      expectOp ")"
      return c
    if ← startsDataType then
      if (← peekN 1) != .op "'" then return ParamConn.orderedType (← rc% dataType)
    return ParamConn.ordered (← rc% mintypmax)) ","
  expectOp ")"
  return cs
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- The array of a `foreach` loop: the primary with its selects, but
without the final `[...]` that lists the loop variables. -/
def foreachBase (rem lvl : Nat) (e : Expr Pos) : P (Expr Pos) := do
  let p ← curPos
  if ← acceptOp "." then
    let f ← ident
    return ← rc% foreachBase (.member p e f)
  -- a select of a hierarchical array identifier, `a[s].m[i]` (12.7.3)
  if (← peek) == .op "[" then
    let save ← get
    let sel? ← try
        advance
        let i ← rc% expr
        expectOp "]"
        pure (if (← peek) == .op "." then some i else none)
      catch _ => pure none
    match sel? with
    | some i => return ← rc% foreachBase (.select p e i)
    | none => set save
  return e
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

-- Constraints (A.1.10, 18.5)

/-- `constraint_primary` (A.1.10): a variable reference with selects,
optionally `.size()` and the like. -/
def constraintPrimary (rem lvl : Nat) : P (Expr Pos) := rc% postfixE false
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `dist_item` (A.1.10, 18.5.3); `:=` and `:/` are two tokens each. -/
def distItem (rem lvl : Nat) : P (DistItem Pos) := do
  let weight : P (Option (Bool × Expr Pos)) := do
    if (← isOp ":") && ((← peekN 1) == .op "=" || (← peekN 1) == .op "/") then
      advance
      let perValue := (← peek) == .op "="
      advance
      return some (perValue, ← rc% expr)
    return none
  let p ← curPos
  if ← acceptKw "default" then
    let w ← weight
    match w with
    | some (false, _) => return { range := none, weight := w }
    | _ => failAt p "'default' in a distribution requires the ':/' weight operator (18.5.3)"
  let r ← rc% valueRange
  return { range := some r, weight := ← weight }
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `[dist { dist_list }]` after an expression. -/
def optDist (rem lvl : Nat) : P (Option (List (DistItem Pos))) := do
  unless ← acceptKw "dist" do return none
  expectOp "{"
  let is ← rc% sepBy1 (rc% distItem) ","
  expectOp "}"
  return some is
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `constraint_set` (A.1.10): one `constraint_expression`, or a braced
list of them.  A `{` that does not start a list of constraints starts an
expression (a concatenation). -/
def constraintSet (rem lvl : Nat) : P (List (ConstraintItem Pos)) := do
  if (← peek) == .op "{" then
    let save ← get
    try
      advance
      let mut out : Array (ConstraintItem Pos) := #[]
      while !(← isOp "}") do out := out.push (← rc% constraintExpression)
      advance
      return out.toList
    catch e =>
      let after ← get
      set save
      try return [← rc% constraintExpression]
      catch _ => set after; throw e
  return [← rc% constraintExpression]
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `constraint_expression` (A.1.10). -/
def constraintExpression (rem lvl : Nat) : P (ConstraintItem Pos) := do
  match ← peek with
  | .kw "soft" =>
    advance
    let e ← rc% expr
    let d ← rc% optDist
    expectOp ";"
    return .expr true e d
  | .kw "unique" =>
    advance
    expectOp "{"
    let es ← rc% sepBy1 (rc% valueRange) ","
    expectOp "}"
    expectOp ";"
    return .unique es
  | .kw "if" =>
    advance
    expectOp "("
    let c ← rc% expr
    expectOp ")"
    let t ← rc% constraintSet
    let e ← if ← acceptKw "else" then pure (some (← rc% constraintSet)) else pure none
    return .ifElse c t e
  | .kw "foreach" =>
    advance; expectOp "("
    let arr ← rc% primary
    let arr ← rc% foreachBase arr
    expectOp "["
    let mut vars := []
    repeat
      if (← isOp ",") || (← isOp "]") then vars := vars ++ [none]
      else vars := vars ++ [some (← ident)]
      unless ← acceptOp "," do break
    expectOp "]"
    expectOp ")"
    return .foreach arr vars (← rc% constraintSet)
  | .kw "disable" =>
    advance
    expectKw "soft"
    let e ← rc% constraintPrimary
    expectOp ";"
    return .disableSoft e
  | .kw "solve" => fail "'solve ... before' is only allowed directly in a constraint block (18.5.9)"
  | _ =>
    let l ← rc% condExpr
    let p ← curPos
    if ← acceptOp "->" then
      let _ ← rc% attrs
      return .implies l (← rc% constraintSet)
    let e ← if ← acceptOp "<->" then
        let _ ← rc% attrs; pure (Expr.binary p .equiv l (← rc% expr))
      else pure l
    let d ← rc% optDist
    expectOp ";"
    return .expr false e d
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `constraint_block` (A.1.10): `{ { constraint_block_item } }`. -/
def constraintBlock (rem lvl : Nat) : P (List (ConstraintItem Pos)) := do
  expectOp "{"
  let mut out : Array (ConstraintItem Pos) := #[]
  while !(← isOp "}") do
    if ← acceptKw "solve" then
      let b ← rc% sepBy1 (rc% constraintPrimary) ","
      expectKw "before"
      let a ← rc% sepBy1 (rc% constraintPrimary) ","
      expectOp ";"
      out := out.push (.solve b a)
    else out := out.push (← rc% constraintExpression)
  advance
  return out.toList
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

end

/-- `data_type_or_implicit` -/
def dataTypeOrImplicit : P (DataType Pos) := do
  if ← startsDataType then top% dataType
  -- `t x`: a name followed by the declared name is a type, also if the
  -- parser does not know it (an import of a package not seen yet)
  else if (← peek) matches .ident _ then
    if ((← peekN 1) matches .ident _) && (← curStd).isSV then top% dataType
    else return .implicit none []
  else return .implicit (← signing?) (← top% packedDims)

def declarator : P (Declarator Pos) := do
  let p ← curPos
  let n ← ident
  let ud ← top% unpackedDims
  let init ← if ← acceptOp "=" then pure (some (← top% expr)) else pure none
  return { name := n, udims := ud, init, ann := p }

def declarators : P (List (Declarator Pos)) := top% sepBy1 declarator ","

/-! ### Declarations (A.2.1) -/

/-- After `parameter`/`localparam`: a type parameter or a value
parameter.  Comma-separated lists in a parameter port list may switch
between the two, so this parses exactly one declarator. -/
def paramBody (isLocal : Bool) (dtDefault : Option (DataType Pos)) :
    P (Decl Pos) := do
  if ← acceptKw "type" then
    let p ← curPos
    let n ← ident
    addTypeName n
    let d ← if ← acceptOp "=" then pure (some (← top% dataType)) else pure none
    return .typeParam isLocal n d p
  -- `parameter W = 8`: the identifier is followed by `=`, `,` or `)`
  let explicit ← do
    match ← peek with
    | .ident _ =>
      let nxt ← peekN 1
      -- `parameter W [1:0] = ...` (unpacked dimensions) or `parameter
      -- t [1:0] W = ...` (a type with packed dimensions, A.2.1.1)
      if nxt == .op "[" then declNameAfter 1 else
      pure !(nxt == .op "=" || nxt == .op "," || nxt == .op ")" || nxt == .op ";")
    | _ => pure true
  let dt ← if explicit then dataTypeOrImplicit else pure (dtDefault.getD (.implicit none []))
  let d ← declarator
  return .param isLocal dt [d]

/-- A parameter port declaration after `,` in a parameter port list,
following the declaration `prev`: a bare `name = ...` continues the list
of type assignments of a type parameter (A.2.1.1) or the list of
parameter assignments of a value parameter. -/
def paramBodyAfter (isLocal : Bool) (prev : Option (Decl Pos)) : P (Decl Pos) := do
  match prev with
  | some (.typeParam ..) =>
    if let .ident _ ← peek then
      let nxt ← peekN 1
      if nxt == .op "=" || nxt == .op "," || nxt == .op ")" then
        let save ← get
        try
          let p ← curPos
          let n ← ident
          let d ← if ← acceptOp "=" then pure (some (← top% dataType)) else pure none
          unless (← peek) == .op "," || (← peek) == .op ")" do fail "not a type"
          addTypeName n
          return .typeParam isLocal n d p
        catch _ => set save
    paramBody isLocal none
  | some (.param _ dt _) => paramBody isLocal (some dt)
  | _ => paramBody isLocal none

def importItems : P (List (Decl Pos)) := do
  let items ← top% sepBy1 (do
    let p ← ident
    expectOp "::"
    if ← acceptOp "*" then return Decl.import p none
    return Decl.import p (some (← ident))) ","
  expectOp ";"
  return items

/-- A user-defined nettype `[scope::]name` (6.6.7) that starts a net
declaration or a port type, followed by an identifier or `#`; consumed. -/
def nettypeRef? : P (Option NetType) := do
  let names := (← get).nettypeNames
  let follows (k : Nat) : P Bool := do
    match ← peekN k with
    | .ident _ | .op "#" => return true
    | _ => return false
  match ← peek, ← peekN 1, ← peekN 2 with
  | .ident sc, .op "::", .ident n =>
    if names.contains n && (← follows 3) then
      advance; advance; advance; return some (.user (some sc) n)
    return none
  | .ident n, _, _ =>
    if names.contains n && (← follows 1) then advance; return some (.user none n)
    return none
  | _, _, _ => return none

/-- `nettype_declaration` (A.2.1.3, 6.6.7), after `nettype`:
`nettype data_type name [with [scope::]f] ;`, or the alias form
`nettype [scope::]other name ;`. -/
def nettypeDecl : P (Decl Pos) := do
  requireSV "'nettype'"
  let names := (← get).nettypeNames
  -- the alias form: the data type is a nettype name
  let dt ← match ← peek, ← peekN 1, ← peekN 2 with
    | .ident sc, .op "::", .ident n =>
      if names.contains n then do advance; advance; advance; pure (DataType.named (some sc) n [] [])
      else top% dataType
    | .ident n, _, _ =>
      if names.contains n then do advance; pure (DataType.named none n [] [])
      else top% dataType
    | _, _, _ => top% dataType
  let p ← curPos
  let n ← ident
  let r ← if ← acceptKw "with" then do
      let f ← ident
      if ← acceptOp "::" then pure (some (some f, ← ident)) else pure (some (none, f))
    else pure none
  expectOp ";"
  modify fun s => { s with nettypeNames := n :: s.nettypeNames }
  return .nettype dt n r p

/-- `typedef data_type name {dim} ;` or a forward type declaration
`typedef [class|enum|struct|union|interface class] name ;` (6.18). -/
def typedefDecl : P (Decl Pos) := do
  expectKw "typedef"
  let fwdKw ← do
    match ← peek with
    | .kw "class" | .kw "enum" | .kw "struct" | .kw "union" =>
      if let .ident _ ← peekN 1 then
        if (← peekN 2) == .op ";" then advance; pure true else pure false
      else pure false
    | .kw "interface" =>
      if (← peekN 1) == .kw "class" then advance; advance; pure true else pure false
    | _ => pure false
  if fwdKw || ((← peek) matches .ident _ && (← peekN 1) == .op ";") then
    let p ← curPos
    let n ← ident
    expectOp ";"
    addTypeName n
    return .forwardType n p
  -- an interface-based typedef `typedef port.type_identifier name ;`
  -- (6.18); the scope of the named type is `port.`
  if let .ident ip ← peek then
    if (← peekN 1) == .op "." then
      if let .ident tn ← peekN 2 then
        if let .ident _ ← peekN 3 then
          advance; advance; advance
          let p ← curPos
          let n ← ident
          let ud ← top% unpackedDims
          expectOp ";"
          addTypeName n
          return .typedef (.named (some (ip ++ ".")) tn [] []) n ud p
  let dt ← top% dataType
  let p ← curPos
  let n ← ident
  let ud ← top% unpackedDims
  expectOp ";"
  addTypeName n
  return .typedef dt n ud p

/-- `let_declaration` (A.2.12, 11.12).  A formal without a type takes
the type of the previous formal (untyped for the first one). -/
def letDecl : P (Decl Pos) := do
  let p ← curPos
  expectKw "let"
  let name ← ident
  let mut ports : List (LetPort Pos) := []
  if ← acceptOp "(" then
    if !(← acceptOp ")") then
      let mut prev : Option (DataType Pos) := none
      repeat
        let _ ← top% attrs
        let dt ← match ← peek with
          | .kw "untyped" => advance; pure none
          | .kw "signed" | .kw "unsigned" | .op "[" => pure (some (← dataTypeOrImplicit))
          | .ident _ =>
            if (← startsDataType) || (← peekN 1) matches .ident _ then pure (some (← top% dataType))
            else pure prev
          | _ => if ← startsDataType then pure (some (← top% dataType)) else pure prev
        prev := dt
        let n ← ident
        if (← peek) == .op "[" then
          fail "unpacked dimensions of let formal arguments are not supported"
        let dflt ← if ← acceptOp "=" then pure (some (← top% expr)) else pure none
        ports := ports ++ [{ dt, name := n, dflt }]
        unless ← acceptOp "," do break
      expectOp ")"
  expectOp "="
  let body ← top% expr
  expectOp ";"
  return .letDecl p name ports body

/-- Does a (block-item or module-item) data declaration start here? -/
def startsDataDecl : P Bool := do
  match ← peek with
  | .kw k =>
    if ["const", "var", "static", "automatic"].contains k then return true
    startsDataType
  | _ => startsDataType

/-- `data_declaration` with a variable data type. -/
def dataDecl : P (Decl Pos) := do
  let const ← acceptKw "const"
  let isVar ← acceptKw "var"
  let lt ← if ← acceptKw "static" then pure (some Lifetime.static) else
    if ← acceptKw "automatic" then pure (some Lifetime.automatic) else pure none
  let dt ← if isVar then dataTypeOrImplicit else top% dataType
  let ds ← declarators
  expectOp ";"
  return .var const lt dt ds

/-- A `specparam_declaration` (A.2.4, 6.20.5), checked as a `const`
variable: a specparam is not a constant of parameter assignments (6.20.5)
and has a value set at run time (by SDF annotation).  Without a range, it
has type `real` for a real literal value, `integer` otherwise. -/
def specparamDecl : P (Decl Pos) := do
  advance
  let dims ← top% packedDims
  let ds ← declarators
  expectOp ";"
  let dt : DataType Pos :=
    if !dims.isEmpty then .vec .logic none dims
    else if ds.all (fun d => d.init matches some (.lit _ (.real _))) then .real .real
    else .atom .integer none
  return .var true none dt ds

/-- One `parameter_declaration` or `local_parameter_declaration` up to
and including the `;` (one item per declarator). -/
def paramDecl : P (List (Decl Pos)) := do
  let isLocal := (← peek) == .kw "localparam"
  advance
  let first ← paramBody isLocal none
  let mut ds := [first]
  while ← acceptOp "," do
    match first with
    | .typeParam .. =>
      -- `type` covers the whole list of type assignments (A.2.1.1)
      let p ← curPos
      let n ← ident
      addTypeName n
      let d ← if ← acceptOp "=" then pure (some (← top% dataType)) else pure none
      ds := ds ++ [.typeParam isLocal n d p]
    | .param _ dt _ => ds := ds ++ [← paramBody isLocal (some dt)]
    | _ => ds := ds ++ [← paramBody isLocal none]
  expectOp ";"
  return ds

/-- Block item declarations (A.2.8), each with optional attribute
instances. -/
def blockDecls (rem lvl : Nat) : P (List (Decl Pos)) := do
  let save ← get
  let _ ← rc% attrs
  match ← peek with
  | .kw "typedef" => return (← typedefDecl) :: (← rc% blockDecls)
  | .kw "localparam" | .kw "parameter" => return (← paramDecl) ++ (← rc% blockDecls)
  | .kw "import" => advance; return (← importItems) ++ (← rc% blockDecls)
  | .kw "let" => return (← letDecl) :: (← rc% blockDecls)
  | _ =>
    if ← startsDataDecl then return (← dataDecl) :: (← rc% blockDecls)
    -- the attribute instances belong to the statement that follows
    set save
    return []
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-! ### Statements (A.6) -/

def edge? : P (Option Edge) := do
  if ← acceptKw "posedge" then return some .posedge
  if ← acceptKw "negedge" then return some .negedge
  if ← acceptKw "edge" then return some .edge
  return none

/-- `event_expression` (A.6.5) as a flat list (separated by `or`/`,`). -/
def eventExprs (rem lvl : Nat) : P (List (EventExpr Pos)) := do
  let edge ← edge?
  let e ← rc% expr
  let iff ← if ← acceptKw "iff" then pure (some (← rc% expr)) else pure none
  let ev := { edge, e, iff : EventExpr Pos }
  if (← acceptKw "or") || (← acceptOp ",") then return ev :: (← rc% eventExprs)
  return [ev]
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `delay_value` (A.2.2.3) after `#`: an unsigned number, a real number,
a `ps_identifier`, a time literal or `1step`. -/
def delayValue : P (Expr Pos) := do
  let p ← curPos
  match ← peek with
  | .int l =>
    if l.based || l.size.isSome then fail "expected delay value (A.2.2.3)"
    advance; return .lit p (.int l)
  | .real r => advance; return .lit p (.real r)
  | .time t => advance; return .lit p (.time t)
  | .ident n =>
    advance
    if ← acceptOp "::" then return .ident p (some n) (← ident)
    -- a hierarchical identifier `#obj.delay`, as accepted by common tools
    -- (and used by UVM); A.2.2.3 has only a ps_identifier
    let mut e := Expr.ident p none n
    while (← peek) == .op "." do
      if let .ident _ ← peekN 1 then
        advance
        e := .member p e (← ident)
      else break
    return e
  | .sysIdent "$unit" =>
    advance; expectOp "::"
    return .ident p (some "$unit") (← ident)
  | _ => fail "expected delay value (A.2.2.3)"

/-- `delay2`/`delay3` (A.2.2.3) after `#`: at most `n` mintypmax values. -/
def delayN (n : Nat) : P (List (Expr Pos)) := do
  if ← acceptOp "(" then
    let mut es := [← top% mintypmax]
    while es.length < n do
      unless ← acceptOp "," do break
      es := es ++ [← top% mintypmax]
    expectOp ")"
    return es
  return [← delayValue]

/-- The rest of a `hierarchical_identifier`: `{ constant_bit_select .
identifier }` (A.9.3), where `constant_bit_select` is
`{ [ constant_expression ] }`, e.g., `a[1][2].b` for an element of a
two-dimensional array of instances (23.3.2). -/
def hierRest (rem lvl : Nat) (e : Expr Pos) : P (Expr Pos) := do
  let q ← curPos
  if ← acceptOp "[" then
    -- one select of the constant_bit_select of an intermediate component
    let i ← rc% expr
    expectOp "]"
    unless (← isOp ".") || (← isOp "[") do fail "expected '.'"
    rc% hierRest (.select q e i)
  else if ← acceptOp "." then
    rc% hierRest (.member q e (← ident))
  else return e
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `hierarchical_identifier` or `ps_identifier` (A.9.3) after `@`. -/
def eventName : P (Expr Pos) := do
  let p ← curPos
  if (← peek) == .sysIdent "$root" then
    advance
    unless ← isOp "." do fail "expected '.'"
    return ← top% hierRest (.ident p none "$root")
  let n ← ident
  if ← acceptOp "::" then return .ident p (some n) (← ident)
  top% hierRest (.ident p none n)

/-- `delay_control` or `event_control` (A.6.5), if present: `# delay_value`,
`# ( mintypmax_expression )`, `@ name`, `@ ( event_expression )`, `@*`,
`@(*)`. -/
def timing? : P (Option (Timing Pos)) := do
  if ← acceptOp "#" then
    if ← acceptOp "(" then
      let e ← top% mintypmax; expectOp ")"; return some (.delay e)
    return some (.delay (← delayValue))
  if ← acceptOp "@*" then return some .star
  if ← acceptOp "@" then
    if ← acceptOp "*" then return some .star
    if ← acceptOp "(*)" then return some .star
    if (← isOp "(*") && (← peekN 1) == .op ")" then advance; advance; return some .star
    if ← acceptOp "(" then
      if ← acceptOp "*)" then return some .star
      if ← acceptOp "*" then expectOp ")"; return some .star
      let evs ← top% eventExprs
      expectOp ")"
      return some (.event evs)
    let e ← eventName
    return some (.event [{ edge := none, e, iff := none }])
  return none

/-- `delay_or_event_control` (A.6.5) of an intra-assignment timing control:
also `repeat ( expression ) event_control`. -/
def intraTiming? : P (Option (Timing Pos)) := do
  if ← acceptKw "repeat" then
    expectOp "("
    let n ← top% expr
    expectOp ")"
    unless (← peek) == .op "@" || (← peek) == .op "@*" do fail "expected event control"
    let some ev ← timing? | fail "expected event control"
    return some (.repeat_ n ev)
  timing?

def qualifier? : P (Option Qualifier) := do
  if ← acceptKw "unique" then return some .unique
  if ← acceptKw "unique0" then return some .unique0
  if ← acceptKw "priority" then return some .priority
  return none

/-! ### Sequences and properties (A.2.10, Table 16-3) -/

/-- A literal integer expression (for `[*]`, `[+]`, `##[*]`, `##[+]`). -/
def natLit (p : Pos) (n : Nat) : Expr Pos :=
  .lit p (.int { size := none, based := false, signed := true, base := .dec, digits := toString n })

/-- Range bounds after the opening `[` or `[*`: `n]`, `lo:hi]`, `lo:$]`. -/
def rangeBody : P (SRange Pos) := do
  let lo ← top% expr
  if ← acceptOp ":" then
    if ← acceptOp "$" then expectOp "]"; return { lo, hi := some none }
    let hi ← top% expr
    expectOp "]"
    return { lo, hi := some (some hi) }
  expectOp "]"
  return { lo, hi := none }

/-- `cycle_delay_range` after `##` (A.2.10). -/
def cycleDelay : P (SRange Pos) := do
  let p ← curPos
  if ← acceptOp "[" then
    if (← peek) == .op "*" && (← peekN 1) == .op "]" then
      advance; advance; return { lo := natLit p 0, hi := some none }
    if (← peek) == .op "+" && (← peekN 1) == .op "]" then
      advance; advance; return { lo := natLit p 1, hi := some none }
    return ← rangeBody
  -- `## constant_primary` (A.2.10), which includes constant function
  -- calls: `##d (a)` is a call of `d`
  return { lo := ← top% primary, hi := none }

def isKwOf (ks : List String) : P (Option String) := do
  match ← peek with
  | .kw k => return if ks.contains k then some k else none
  | _ => return none

/-- `sequence_match_item` (A.2.10): an operator assignment, an increment
or decrement, or a subroutine call (16.10, 16.11). -/
def seqMatchItem : P (Expr Pos) := do
  if (← peek) == .op "++" || (← peek) == .op "--" then return (← top% unary)
  let p ← curPos
  let lhs ← top% postfixE
  match assignOpOf (← peek) with
  | some op => advance; return .assign p op lhs (← top% expr)
  | none =>
    match lhs with
    | .incDec _ .postInc _ | .incDec _ .postDec _ | .call .. | .sysCall .. | .methodCall .. =>
      return lhs
    | .ident q s n => return .call q s n []
    | .member q o n => return .methodCall q o n []
    | _ => failAt p "expected a sequence match item: an operator assignment, an increment or decrement, or a subroutine call (16.10, 16.11)"

/-- Keywords of the lowest-precedence property operators (Table 16-3). -/
def lowPrefixKws : List String :=
  ["always", "s_always", "eventually", "s_eventually", "if", "accept_on", "reject_on",
   "sync_accept_on", "sync_reject_on"]

mutual

/-- `property_expr` / `sequence_expr` at the lowest precedence. -/
def sva (rem lvl : Nat) : P (Sva Pos) := do
  let l ← rc% svaUntil
  match ← peek with
  | .op "|->" => advance; return .implication true l (← rc% sva)
  | .op "|=>" => advance; return .implication false l (← rc% sva)
  | .op "#-#" => advance; return .followedBy true l (← rc% sva)
  | .op "#=#" => advance; return .followedBy false l (← rc% sva)
  | _ => return l
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `until` family and `implies` (right associative). -/
def svaUntil (rem lvl : Nat) : P (Sva Pos) := do
  let l ← rc% svaIff
  match ← peek with
  | .kw "until" => advance; return .until false false l (← rc% svaUntil)
  | .kw "s_until" => advance; return .until true false l (← rc% svaUntil)
  | .kw "until_with" => advance; return .until false true l (← rc% svaUntil)
  | .kw "s_until_with" => advance; return .until true true l (← rc% svaUntil)
  | .kw "implies" => advance; return .implies l (← rc% svaUntil)
  | _ => return l
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def svaIff (rem lvl : Nat) : P (Sva Pos) := do
  let l ← rc% svaOr
  if ← acceptKw "iff" then return .iff l (← rc% svaIff)
  return l
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def svaOr (rem lvl : Nat) : P (Sva Pos) := do
  let mut l ← rc% svaAnd
  while ← acceptKw "or" do l := .or_ l (← rc% svaAnd)
  return l
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def svaAnd (rem lvl : Nat) : P (Sva Pos) := do
  let mut l ← rc% svaNot
  while ← acceptKw "and" do l := .and_ l (← rc% svaNot)
  return l
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `not`, `nexttime`, `s_nexttime` (prefix). -/
def svaNot (rem lvl : Nat) : P (Sva Pos) := do
  if ← acceptKw "not" then return .not_ (← rc% svaNot)
  if let some k ← isKwOf ["nexttime", "s_nexttime"] then
    advance
    let n ← if ← acceptOp "[" then
        let e ← rc% expr
        expectOp "]"
        pure (some e)
      else pure none
    return .nexttime (k == "s_nexttime") n (← rc% svaNot)
  rc% svaIntersect
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def svaIntersect (rem lvl : Nat) : P (Sva Pos) := do
  let mut l ← rc% svaWithin
  while ← acceptKw "intersect" do l := .intersect l (← rc% svaWithin)
  return l
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def svaWithin (rem lvl : Nat) : P (Sva Pos) := do
  let mut l ← rc% svaThroughout
  while ← acceptKw "within" do l := .within l (← rc% svaThroughout)
  return l
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def svaThroughout (rem lvl : Nat) : P (Sva Pos) := do
  let l ← rc% svaDelay
  if ← acceptKw "throughout" then return .throughout l (← rc% svaThroughout)
  return l
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- Cycle delays `##` (left associative), including a leading `##r s`. -/
def svaDelay (rem lvl : Nat) : P (Sva Pos) := do
  let mut l ← if ← acceptOp "##" then
      let r ← cycleDelay
      pure (Sva.delay none r (← rc% svaRep))
    else rc% svaRep
  while ← acceptOp "##" do
    let r ← cycleDelay
    l := .delay (some l) r (← rc% svaRep)
  return l
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- Repetition postfixes `[*r]`, `[->r]`, `[=r]` (16.9.2). -/
def svaRep (rem lvl : Nat) : P (Sva Pos) := do
  let mut s ← rc% svaPrimary
  while ← atRepetition do
    let p ← curPos
    advance
    match ← peek with
    | .op "*" =>
      advance
      if ← acceptOp "]" then s := .rep .consecutive s { lo := natLit p 0, hi := some none }
      else s := .rep .consecutive s (← rangeBody)
    | .op "+" =>
      advance; expectOp "]"
      s := .rep .consecutive s { lo := natLit p 1, hi := some none }
    | .op "->" => advance; s := .rep .goto s (← rangeBody)
    | _ => expectOp "="; s := .rep .nonconsecutive s (← rangeBody)
  return s
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- Primary sequence/property expressions.  Boolean expressions are
parsed with the expression parser; a parenthesized operand that is not an
expression is parsed as a sequence/property. -/
def svaPrimary (rem lvl : Nat) : P (Sva Pos) := do
  let p ← curPos
  match ← peek with
  | .op "@" =>
    let some ev ← timing? | fail "expected clocking event"
    return .clocked ev (← rc% sva)
  | .kw "strong" => advance; expectOp "("; let s ← rc% sva; expectOp ")"; return .strong s
  | .kw "weak" => advance; expectOp "("; let s ← rc% sva; expectOp ")"; return .weak s
  | .kw "first_match" =>
    advance; expectOp "("
    let s ← rc% sva
    let s ← if ← acceptOp "," then pure (Sva.matchItems s (← rc% sepBy1 seqMatchItem ","))
      else pure s
    expectOp ")"
    return .firstMatch s
  | .kw "not" | .kw "nexttime" | .kw "s_nexttime" => rc% svaNot
  | .kw "always" | .kw "s_always" =>
    let strong := (← peek) == .kw "s_always"
    advance
    let r ← if ← acceptOp "[" then pure (some (← rangeBody)) else pure none
    return .always strong r (← rc% sva)
  | .kw "eventually" | .kw "s_eventually" =>
    let strong := (← peek) == .kw "s_eventually"
    advance
    let r ← if ← acceptOp "[" then pure (some (← rangeBody)) else pure none
    return .eventually strong r (← rc% sva)
  | .kw "if" =>
    advance; expectOp "("
    let c ← rc% expr
    expectOp ")"
    let t ← rc% sva
    let e ← if ← acceptKw "else" then pure (some (← rc% sva)) else pure none
    return .ifElse c t e
  | .kw k =>
    if ["accept_on", "reject_on", "sync_accept_on", "sync_reject_on"].contains k then
      advance; expectOp "("
      let c ← rc% expr
      expectOp ")"
      return .abort (k == "accept_on" || k == "sync_accept_on") (k.startsWith "sync") c (← rc% sva)
    return .bool (← rc% expr)
  | .op "(" =>
    -- an expression, or a parenthesized sequence/property
    let save ← get
    try
      let e ← rc% expr
      if (← peek) == .op "," then throw "not an expression"
      return .bool e
    catch _ =>
      set save
      advance
      let s ← rc% sva
      if ← acceptOp "," then
        -- sequence match items (16.10, 16.11)
        let items ← rc% sepBy1 seqMatchItem ","
        expectOp ")"
        return .matchItems s items
      expectOp ")"
      return s
  | .ident n =>
    if (← peekN 1) == .op "(" then
      -- an expression (including a function call or an instance with
      -- expression arguments), or an instance with sequence arguments
      let save ← get
      try
        return .bool (← rc% expr)
      catch _ =>
        set save
        advance; advance
        let as ← if ← isOp ")" then pure [] else rc% sepBy1 (rc% sva) ","
        expectOp ")"
        return .inst p n as
    return .bool (← rc% expr)
  | _ => return .bool (← rc% expr)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

end

/-- `property_spec` (A.2.10): `[clocking_event] [disable iff (e)] property_expr`. -/
def propertySpec : P (Option (Timing Pos) × Option (Expr Pos) × Sva Pos) := do
  let clock ← if (← peek) == .op "@" || (← peek) == .op "@*" then timing? else pure none
  let dis ← if ← acceptKw "disable" then
      expectKw "iff"; expectOp "("
      let e ← top% expr
      expectOp ")"
      pure (some e)
    else pure none
  return (clock, dis, ← top% sva)

/-- `tf_port_list` (ANSI style), resolving the inheritance of direction
and type from the previous port (13.3). -/
def tfPorts (rem lvl : Nat) (prevDir : Dir) (prevTy : DataType Pos) (prevConst : Bool := false) :
    P (List (TfPort Pos)) := do
  -- `const ref` (13.5.2)
  let isConst ← if (← peek) == .kw "const" && (← peekN 1) == .kw "ref" then
      advance; pure true
    else pure false
  let dir? := dirOf (← peek)
  if dir?.isSome then advance
  let isConst := if dir?.isSome then isConst else prevConst
  let _ ← acceptKw "var"
  let hasType ← do
    if ← startsDataType then pure true
    -- `input t x` with `t` unknown to the parser: a port name is not
    -- followed by an identifier
    else if (← peek) matches .ident _ then
      pure (((← peekN 1) matches .ident _) && (← curStd).isSV)
    else pure ((← peek) == .kw "signed" || (← peek) == .kw "unsigned" || (← peek) == .op "[")
  let dir := dir?.getD prevDir
  let dt ← if hasType then dataTypeOrImplicit else
    if dir?.isSome then pure (.implicit none []) else pure prevTy
  -- the port identifier may be omitted in a prototype (A.2.7, footnote);
  -- such a port gets the name "" here
  let d ← if hasType && ((← peek) == .op "," || (← peek) == .op ")") then
      pure { name := "", udims := [], init := none, ann := ← curPos }
    else declarator
  if d.init.isSome then requireSVAt d.ann "default argument value"
  let p := { dir, dt, d, isConst : TfPort Pos }
  if ← acceptOp "," then
    let _ ← rc% attrs
    return p :: (← rc% tfPorts dir dt isConst)
  else return [p]
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

mutual

/-- `statement_or_null` (A.6.4): `[ block_identifier : ] { attribute_instance }
statement_item` or `{ attribute_instance } ;`. -/
def stmt (rem lvl : Nat) : P (Stmt Pos) := do
  -- statement label `name :`
  if let .ident n ← peek then
    if (← peekN 1) == .op ":" && (← peekN 2) != .op ":" then
      advance; advance
      let s ← rc% stmtNonNull
      match s with
      | .block none par ds b => return .block (some n) par ds b
      | .concurrent (.mk p k none c d pr pa fa) => return .concurrent (.mk p k (some n) c d pr pa fa)
      -- the label of an immediate assertion names it (16.3): kept as a
      -- named block around the assertion
      | s@(.assertion ..) => return .block (some n) none [] [s]
      | s => return s
  let _ ← rc% attrs
  match ← peek with
  | .op ";" => advance; return .null
  | .kw "begin" =>
    advance
    let name ← if ← acceptOp ":" then pure (some (← ident)) else pure none
    let ds ← rc% blockDecls
    let body ← rc% stmtsUntil (fun t => t == .kw "end")
    expectKw "end"; optEndLabel
    return .block name none ds body
  | .kw "fork" =>
    advance
    let name ← if ← acceptOp ":" then pure (some (← ident)) else pure none
    let ds ← rc% blockDecls
    let body ← rc% stmtsUntil (fun t => t == .kw "join" || t == .kw "join_any" || t == .kw "join_none")
    let jk ← if ← acceptKw "join" then pure JoinKind.join else
      if ← acceptKw "join_any" then pure JoinKind.join_any else
        expectKw "join_none"; pure JoinKind.join_none
    optEndLabel
    return .block name (some jk) ds body
  | .kw "unique" | .kw "unique0" | .kw "priority" =>
    let q ← qualifier?
    if ← isKw "if" then rc% ifStmt q else rc% caseStmt q
  | .kw "if" => rc% ifStmt none
  | .kw "case" | .kw "casez" | .kw "casex" => rc% caseStmt none
  | .kw "randcase" =>
    -- `randcase` (18.16): weight : statement
    advance
    let mut items : Array (CaseItem Pos) := #[]
    while !(← isKw "endcase") do
      let w ← rc% expr
      expectOp ":"
      items := items.push (CaseItem.mk [w] (← rc% stmt))
    expectKw "endcase"
    if items.isEmpty then fail "randcase without items (A.6.7)"
    return .randcase items.toList
  | .kw "randsequence" =>
    advance
    expectOp "("
    let top ← if (← peek) == .op ")" then pure none else pure (some (← ident))
    expectOp ")"
    let mut prods := []
    while !(← isKw "endsequence") do prods := prods ++ [← rc% rsProduction]
    expectKw "endsequence"
    if prods.isEmpty then fail "randsequence without productions (A.6.12)"
    return .randsequence top prods
  | .kw "for" =>
    advance; expectOp "("
    let init ← if ← isOp ";" then pure [] else rc% sepBy1 forInit ","
    expectOp ";"
    let c ← if ← isOp ";" then pure none else pure (some (← rc% expr))
    expectOp ";"
    let step ← if ← isOp ")" then pure [] else rc% sepBy1 forStep ","
    expectOp ")"
    return .forLoop init c step (← rc% stmt)
  | .kw "foreach" =>
    -- `foreach (a[i, , j]) s` (12.7.3)
    advance; expectOp "("
    let arr ← rc% primary
    let arr ← rc% foreachBase arr
    expectOp "["
    let mut vars := []
    repeat
      if (← isOp ",") || (← isOp "]") then vars := vars ++ [none]
      else vars := vars ++ [some (← ident)]
      unless ← acceptOp "," do break
    expectOp "]"
    expectOp ")"
    return .foreach arr vars (← rc% stmt)
  | .kw "while" =>
    advance; expectOp "("
    let c ← rc% expr; expectOp ")"
    return .whileLoop c (← rc% stmt)
  | .kw "do" =>
    advance
    let b ← rc% stmt
    expectKw "while"; expectOp "("
    let c ← rc% expr
    expectOp ")"; expectOp ";"
    return .doWhile b c
  | .kw "repeat" =>
    advance; expectOp "("
    let n ← rc% expr; expectOp ")"
    return .repeatLoop n (← rc% stmt)
  | .kw "forever" => advance; return .forever (← rc% stmt)
  | .kw "wait" =>
    advance
    if ← acceptKw "fork" then expectOp ";"; return .waitFork
    expectOp "("
    let c ← rc% expr; expectOp ")"
    return .wait c (← rc% stmt)
  | .kw "return" =>
    let p ← curPos
    advance
    if ← acceptOp ";" then return .ret p none
    let e ← rc% expr; expectOp ";"
    return .ret p (some e)
  | .kw "break" => advance; expectOp ";"; return .brk
  | .kw "continue" => advance; expectOp ";"; return .cont
  | .kw "disable" =>
    advance
    if ← acceptKw "fork" then expectOp ";"; return .disableFork
    let n ← ident; expectOp ";"; return .disable n
  | .kw "assert" | .kw "assume" | .kw "cover" | .kw "restrict" =>
    let p ← curPos
    let k ← assertKind
    if ← acceptKw "property" then return .concurrent (← rc% concurrentBody p k none)
    if k == .cover && (← acceptKw "sequence") then
      return .concurrent (← rc% concurrentBody p .coverSeq none)
    rc% immediateAssertion p k
  | .kw "expect" =>
    -- `expect_property_statement` (16.17)
    let p ← curPos
    advance
    return .concurrent (← rc% concurrentBody p .expect none)
  | .op "->" =>
    advance
    let e ← rc% postfixE; expectOp ";"
    return .trigger e
  | .op "->>" =>
    advance
    let ctl ← intraTiming?
    let e ← rc% postfixE; expectOp ";"
    return .ntrigger ctl e
  | .op "#" | .op "@" | .op "@*" =>
    let some ctl ← timing? | fail "expected timing control"
    return .timed ctl (← rc% stmt)
  | .kw "assign" | .kw "force" =>
    -- procedural_continuous_assignment (A.6.2, 10.6)
    let k := if (← peek) == .kw "assign" then ProcAssignKind.assign else .force
    advance
    let lhs ← rc% postfixE false
    expectOp "="
    let rhs ← rc% expr
    expectOp ";"
    return .procAssign k lhs (some rhs)
  | .kw "deassign" | .kw "release" =>
    let k := if (← peek) == .kw "deassign" then ProcAssignKind.deassign else .release
    advance
    let lhs ← rc% postfixE false
    expectOp ";"
    return .procAssign k lhs none
  | .kw "void" =>
    advance
    let e ← rc% castArg
    expectOp ";"
    return .expr e true
  | .sysIdent _ =>
    let e ← rc% postfixE
    if ← acceptOp "=" then
      let rhs ← rc% expr
      expectOp ";"
      return .blocking e .eq none rhs
    expectOp ";"
    return .expr e false
  | .op "++" | .op "--" =>
    let e ← rc% unary; expectOp ";"
    return .expr e false
  | _ =>
    let lhs ← rc% postfixE
    if ← acceptOp "<=" then
      let ctl ← intraTiming?
      let rhs ← rc% expr
      expectOp ";"
      return .nonblocking lhs ctl rhs
    match assignOpOf (← peek) with
    | some op =>
      advance
      let ctl ← if op == .eq then intraTiming? else pure none
      let rhs ← rc% expr
      expectOp ";"
      return .blocking lhs op ctl rhs
    | none =>
      expectOp ";"
      match lhs with
      | .ident p s n => return .expr (.call p s n []) false
      | .member p o n => return .expr (.methodCall p o n []) false
      | _ => return .expr lhs false
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- A `statement` (A.6.4): not a null statement (for `always`, `final`
and after a statement label). -/
def stmtNonNull (rem lvl : Nat) : P (Stmt Pos) := do
  let save ← get
  let _ ← rc% attrs
  if ← isOp ";" then fail "expected a statement (a null statement is not allowed here)"
  set save
  rc% stmt
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def assertKind : P AssertKind := do
  let k := match (← peek) with
    | .kw "assert" => AssertKind.assert | .kw "assume" => .assume
    | .kw "restrict" => .restrict | _ => .cover
  advance
  return k

/-- `action_block` (A.6.3): `(pass, fail)` -/
def actionBlock (rem lvl : Nat) : P (Option (Stmt Pos) × Option (Stmt Pos)) := do
  if ← acceptOp ";" then return (none, none)
  if ← acceptKw "else" then return (none, some (← rc% stmt))
  let p ← rc% stmt
  let f ← if ← acceptKw "else" then pure (some (← rc% stmt)) else pure none
  return (some p, f)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `( property_spec ) action_block` of a concurrent assertion, after
`assert property` etc. (16.14). -/
def concurrentBody (rem lvl : Nat) (p : Pos) (k : AssertKind) (label : Option String) :
    P (ConcAssert Pos) := do
  expectOp "("
  let (clock, dis, prop) ← propertySpec
  expectOp ")"
  let (pa, fa) ← if k == .restrict then expectOp ";"; pure (none, none) else rc% actionBlock
  return .mk p k label clock dis prop pa fa
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- Simple or deferred immediate assertion (16.3, 16.4), after the
keyword. -/
def immediateAssertion (rem lvl : Nat) (p : Pos) (k : AssertKind) : P (Stmt Pos) := do
  let deferred ← do
    if ← acceptKw "final" then pure Deferral.final
    else if (← peek) == .op "#" then
      advance
      match ← peek with
      | .int l => if l.digits == "0" then advance; pure .observed else fail "expected #0"
      | _ => fail "expected #0"
    else pure .immediate
  expectOp "("
  let c ← rc% expr
  expectOp ")"
  let (pa, fa) ← rc% actionBlock
  return .assertion p k deferred c pa fa
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def stmtsUntil (rem lvl : Nat) (stop : Tok → Bool) : P (List (Stmt Pos)) := do
  if stop (← peek) || (← peek) == .eof then return []
  let s ← rc% stmt
  return s :: (← rc% stmtsUntil stop)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def ifStmt (rem lvl : Nat) (q : Option Qualifier) : P (Stmt Pos) := do
  expectKw "if"; expectOp "("
  let c ← rc% expr
  expectOp ")"
  let t ← rc% stmt
  let e ← if ← acceptKw "else" then pure (some (← rc% stmt)) else pure none
  return .ifStmt q c t e
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `rs_production` (A.6.12). -/
def rsProduction (rem lvl : Nat) : P (RsProduction Pos) := do
  let p ← curPos
  -- `[data_type_or_void] name [(ports)] :`
  let ret ← match ← peek, ← peekN 1 with
    | .ident _, .op ":" | .ident _, .op "(" => pure DataType.void
    | _, _ => if ← acceptKw "void" then pure .void else rc% dataType
  let name ← ident
  let ports ← if ← acceptOp "(" then
      if ← acceptOp ")" then pure [] else
        let ps ← rc% tfPorts .input (.vec .logic none [])
        expectOp ")"
        pure ps
    else pure []
  expectOp ":"
  let rules ← rc% sepBy1 (rc% rsRule) "|"
  expectOp ";"
  return .mk p ret name ports rules
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `rs_rule` (A.6.12). -/
def rsRule (rem lvl : Nat) : P (RsRule Pos) := do
  if ← acceptKw "rand" then
    expectKw "join"
    let bias ← if ← acceptOp "(" then
        let e ← rc% expr
        expectOp ")"
        pure (some e)
      else pure none
    let mut items := []
    while (← peek) matches .ident _ do items := items ++ [← rsItem]
    if items.length < 2 then fail "rand join needs at least two production items (A.6.12)"
    return .randJoin bias items
  -- `:=` is the two tokens `:` `=`
  let atWeight : P Bool := do
    pure ((← peek) == .op ":=" || ((← peek) == .op ":" && (← peekN 1) == .op "="))
  let mut prods := []
  while !((← peek) == .op "|" || (← peek) == .op ";" || (← atWeight)) do
    prods := prods ++ [← rc% rsProd]
  if prods.isEmpty then fail "expected a production list (A.6.12)"
  if ← atWeight then
    if !(← acceptOp ":=") then advance; advance
    let w ← match ← peek with
      | .op "(" => do advance; let e ← rc% expr; expectOp ")"; pure e
      | _ => rc% primary
    let code ← if (← peek) == .op "{" then pure (some (← rc% rsCode)) else pure none
    return .mk prods (some w) code
  return .mk prods none none
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `rs_code_block` (A.6.12), as a `block` statement. -/
def rsCode (rem lvl : Nat) : P (Stmt Pos) := do
  expectOp "{"
  let ds ← rc% blockDecls
  let body ← rc% stmtsUntil (fun t => t == .op "}")
  expectOp "}"
  return .block none none ds body
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `rs_production_item` (A.6.12). -/
def rsItem : P (RsProd Pos) := do
  let p ← curPos
  let n ← ident
  let as ← if (← peek) == .op "(" then top% args else pure []
  return .item p n as

/-- `rs_prod` (A.6.12). -/
def rsProd (rem lvl : Nat) : P (RsProd Pos) := do
  match ← peek with
  | .op "{" => return .code (← rc% rsCode)
  | .kw "if" =>
    advance; expectOp "("
    let c ← rc% expr
    expectOp ")"
    let t ← rsItem
    let e ← if ← acceptKw "else" then pure (some (← rsItem)) else pure none
    return .ifElse c t e
  | .kw "repeat" =>
    advance; expectOp "("
    let n ← rc% expr
    expectOp ")"
    return .rep n (← rsItem)
  | .kw "case" =>
    advance; expectOp "("
    let e ← rc% expr
    expectOp ")"
    let mut items : Array (List (Expr Pos) × RsProd Pos) := #[]
    while !(← isKw "endcase") do
      if ← acceptKw "default" then
        let _ ← acceptOp ":"
        let x ← rsItem
        expectOp ";"
        items := items.push (([], x))
      else
        let ls ← rc% sepBy1 (rc% expr) ","
        expectOp ":"
        let x ← rsItem
        expectOp ";"
        items := items.push ((ls, x))
    expectKw "endcase"
    return .case e items.toList
  | _ => rsItem
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def caseStmt (rem lvl : Nat) (q : Option Qualifier) : P (Stmt Pos) := do
  let k ← if ← acceptKw "case" then pure CaseKind.case else
    if ← acceptKw "casez" then pure CaseKind.casez else
      expectKw "casex"; pure CaseKind.casex
  expectOp "("
  let e ← rc% expr
  expectOp ")"
  if ← acceptKw "matches" then
    -- pattern-matching case statement (12.6.1)
    let mut items : Array (CaseItem Pos) := #[]
    let mut hasDefault := false
    while !(← isKw "endcase") do
      if ← isKw "default" then
        if hasDefault then fail "multiple default items in a case statement (12.5)"
        hasDefault := true
        advance
        let _ ← acceptOp ":"
        items := items.push (CaseItem.mk [] (← rc% stmt))
      else
        let p ← curPos
        let mut l := Expr.matchPat p (.empty p) (← rc% pattern)
        let g ← curPos
        if ← acceptOp "&&&" then l := .guarded g l (← rc% expr)
        expectOp ":"
        items := items.push (CaseItem.mk [l] (← rc% stmt))
    expectKw "endcase"
    return .caseStmt q k false e items.toList
  let ins ← acceptKw "inside"
  -- `inside` only after `case` (12.5.4, A.6.7)
  if ins && k != CaseKind.case then fail "'inside' is only allowed with 'case', not with 'casez' or 'casex' (12.5.4)"
  let mut items : Array (CaseItem Pos) := #[]
  let mut hasDefault := false
  while !(← isKw "endcase") do
    if ← isKw "default" then
      if hasDefault then fail "multiple default items in a case statement (12.5)"
      hasDefault := true
      advance
      let _ ← acceptOp ":"
      items := items.push (CaseItem.mk [] (← rc% stmt))
    else
      let labels ← rc% sepBy1 (if ins then rc% valueRange else rc% expr) ","
      expectOp ":"
      items := items.push (CaseItem.mk labels (← rc% stmt))
  expectKw "endcase"
  return .caseStmt q k ins e items.toList
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def forInit : P (ForInit Pos) := do
  let isVar ← acceptKw "var"
  if isVar || (← startsDataType) then
    let dt ← top% dataType
    let p ← curPos
    let n ← ident
    expectOp "="
    let e ← top% expr
    return .decl dt { name := n, udims := [], init := some e, ann := p }
  let lhs ← top% postfixE
  expectOp "="
  return .assign lhs (← top% expr)

/-- `for_step_assignment` (A.6.8): an operator assignment, an increment
or decrement, or a function call (`f` without arguments is a call, as
a statement `f;` is), as an expression. -/
def forStep : P (Expr Pos) := do
  if (← peek) == .op "++" || (← peek) == .op "--" then return (← top% unary)
  let p ← curPos
  let lhs ← top% postfixE
  match assignOpOf (← peek) with
  | some op => advance; return .assign p op lhs (← top% expr)
  | none =>
    match lhs with
    | .incDec _ .postInc _ | .incDec _ .postDec _ | .call .. | .sysCall .. | .methodCall .. =>
      return lhs
    | .ident q s n => return .call q s n []
    | .member q o n => return .methodCall q o n []
    | _ => failAt p "expected an operator assignment, an increment or decrement, or a function call (A.6.8)"

end

/-! ### Subroutines (A.2.6, A.2.7) -/

/-- Old-style `tf_port_declaration`s and block declarations. -/
def tfItems (rem lvl : Nat) : P (List (TfPort Pos) × List (Decl Pos)) := do
  let save ← get
  let _ ← rc% attrs
  match dirOf (← peek) with
  | some dir =>
    advance
    let _ ← acceptKw "var"
    let dt ← dataTypeOrImplicit
    let ds ← declarators
    expectOp ";"
    let (ps, decls) ← rc% tfItems
    return (ds.map (fun d => { dir, dt, d }) ++ ps, decls)
  | none =>
    set save
    let ds ← rc% blockDecls
    if ds.isEmpty then return ([], [])
    let (ps, decls) ← rc% tfItems
    return (ps, ds ++ decls)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- Function or task header up to and including the `;`, and whether it
has a port list in parentheses. -/
def subroutineHeader : P (Subroutine Pos × Bool) := do
  let isTask ← if ← acceptKw "task" then pure true else expectKw "function"; pure false
  let lt ← if ← acceptKw "automatic" then pure (some Lifetime.automatic) else
    if ← acceptKw "static" then pure (some Lifetime.static) else pure none
  let ret ← if isTask then pure DataType.void else
    match ← peek, ← peekN 1, ← peekN 2, ← peekN 3 with
    | .kw "new", _, _, _ => pure .void  -- a constructor returns no value (8.7)
    | .ident _, .op "(", _, _ | .ident _, .op ";", _, _ => pure (.implicit none [])
    -- an out-of-block declaration `C::name` (8.24)
    | .ident _, .op "::", .kw "new", _ => pure .void
    | .ident _, .op "::", .ident _, .op "(" | .ident _, .op "::", .ident _, .op ";" =>
      pure (.implicit none [])
    | _, _, _, _ => if ← acceptKw "void" then pure .void else dataTypeOrImplicit
  let p ← curPos
  let name ← if ← acceptKw "new" then pure "new" else ident
  -- the name of an out-of-block declaration is `C::name` (8.24)
  let name ← if name != "new" && (← peek) == .op "::" then
      advance
      let m ← if ← acceptKw "new" then pure "new" else ident
      pure (name ++ "::" ++ m)
    else pure name
  let mut ports := []
  let parens ← acceptOp "("
  if parens then
    if !(← isOp ")") then
      let _ ← top% attrs
      ports ← top% tfPorts .input (.vec .logic none [])
    expectOp ")"
  expectOp ";"
  return ({ isTask, lifetime := lt, ret, name, ports, decls := [], body := [], ann := p }, parens)

/-- Name the unnamed ports of a prototype `#1`, `#2`, ... (not
identifiers, so they cannot be bound by name). -/
def nameUnnamed (f : Subroutine Pos) : Subroutine Pos :=
  { f with ports := f.ports.zipIdx.map fun (q, i) =>
      if q.d.name == "" then { q with d := { q.d with name := s!"#{i + 1}" } } else q }

def subroutine : P (Subroutine Pos) := do
  let (h, parens) ← subroutineHeader
  if let some q := h.ports.find? (·.d.name == "") then
    failAt q.d.ann "a port identifier may only be omitted in a prototype (A.2.7)"
  -- with a port list, only block item declarations follow (A.2.6, A.2.7)
  let (ps, decls) ← if parens then
      let ds ← top% blockDecls
      let save ← get
      let _ ← top% attrs
      if (dirOf (← peek)).isSome then
        fail "port declarations are not allowed in a subroutine with a port list (13.3)"
      set save
      pure ([], ds)
    else top% tfItems
  let body ← top% stmtsUntil (fun t => t == .kw "endfunction" || t == .kw "endtask")
  if h.isTask then expectKw "endtask" else expectKw "endfunction"
  optEndLabel
  return { h with ports := h.ports ++ ps, decls, body }

/-! ### Covergroups (A.2.11, 19) -/

/-- `covergroup_range_list` (A.2.11): values and ranges `[lo:hi]`, where
a bound may be `$` (19.5.1). -/
def covRangeList : P (List (Expr Pos)) := top% sepBy1 (top% valueRange) ","

/-- `iff ( expression )`, if present (A.2.11). -/
def covIff? : P (Option (Expr Pos)) := do
  unless ← acceptKw "iff" do return none
  expectOp "("
  let e ← top% expr
  expectOp ")"
  return some e

/-- `with ( with_covergroup_expression )`, if present (A.2.11). -/
def covWith? : P (Option (Expr Pos)) := do
  unless ← acceptKw "with" do return none
  expectOp "("
  let e ← top% expr
  expectOp ")"
  return some e

/-- `coverage_option` (A.2.11), if the next tokens are `option .` or
`type_option .`. -/
def covOption? : P (Option (CovOption Pos)) := do
  let p ← curPos
  match ← peek, ← peekN 1 with
  | .ident n, .op "." =>
    unless n == "option" || n == "type_option" do return none
    advance; advance
    let m ← ident
    -- an option of 1800-2005 that the later standards do not have
    -- (1800-2017, Table 19-1 and 19.10)
    if n == "option" && m == "cross_auto_bin_max" && (← curStd) == .sv2005 then
      failAt p "'option.cross_auto_bin_max' of 1800-2005 is not supported: 1800-2017 has no such option (19.7)"
    expectOp "="
    let e ← top% expr
    return some { pos := p, isType := n == "type_option", name := m, value := e }
  | _, _ => return none

def binsKindOf : Tok → Option BinsKind
  | .kw "bins" => some .bins
  | .kw "illegal_bins" => some .illegal
  | .kw "ignore_bins" => some .ignore
  | _ => none

/-- Is the current token `=` directly followed by `>` (the `=>` of a
transition, 19.5.2)? -/
def atArrow : P Bool := do
  let s ← get
  match s.toks[s.pos]?, s.toks[s.pos + 1]? with
  | some a, some b =>
    return a.tok == .op "=" && b.tok == .op ">" && a.pos.line == b.pos.line &&
      b.pos.col == a.pos.col + 1
  | _, _ => return false

/-- Is there a `=>` between the `(` at the current position and its
matching `)`, not inside nested brackets? -/
def arrowInParens : P Bool := do
  let s ← get
  let tok (i : Nat) : Tok := (s.toks[i]?.map (·.tok)).getD .eof
  let mut depth := 0
  for i in [s.pos:s.toks.size] do
    match tok i with
    | .op "(" | .op "[" | .op "{" => depth := depth + 1
    | .op ")" | .op "]" | .op "}" =>
      depth := depth - 1
      if depth == 0 then return false
    | .op "=" => if depth == 1 && tok (i + 1) == .op ">" then return true
    | .eof => return false
    | _ => pure ()
  return false

/-- `trans_range_list` (A.2.11): a range list with an optional repetition
`[* r]`, `[-> r]` or `[= r]`. -/
def transItem : P (TransItem Pos) := do
  let items ← covRangeList
  unless (← peek) == .op "[" do return { items, rep := none }
  let k ← match ← peekN 1 with
    | .op "*" => pure RepKind.consecutive
    | .op "->" => pure RepKind.goto
    | .op "=" => pure RepKind.nonconsecutive
    | _ => fail "expected ',', '=>' or a repetition '[*', '[->' or '[=' in a transition (19.5.2)"
  advance; advance
  let lo ← top% expr
  let hi ← if ← acceptOp ":" then pure (some (← top% expr)) else pure none
  expectOp "]"
  return { items, rep := some (k, lo, hi) }

/-- `trans_list` (A.2.11): `( trans_set ) {, ( trans_set )}`. -/
def transList : P (List (List (TransItem Pos))) := do
  let mut sets := []
  repeat
    expectOp "("
    let mut set := [← transItem]
    while ← atArrow do
      advance; advance
      set := set ++ [← transItem]
    expectOp ")"
    sets := sets ++ [set]
    unless ← acceptOp "," do break
  return sets

/-- The right-hand side of a bins declaration of a coverpoint, after `=`
(A.2.11 `bins_or_options`). -/
def binsRhs : P (BinsRhs Pos) := do
  match ← peek, ← peekN 1 with
  | .op "{", _ =>
    advance
    let items ← covRangeList
    expectOp "}"
    return .ranges items (← covWith?)
  | .kw "default", _ =>
    advance
    if ← acceptKw "sequence" then return .defaultSeq
    return .default
  | .ident n, .kw "with" =>
    advance
    let some w ← covWith? | fail "expected 'with'"
    return .cpWith n w
  | .op "(", _ =>
    -- a `trans_list`; otherwise, without a `=>`, a set expression that
    -- starts with `(`
    if ← arrowInParens then return .trans (← transList)
    let t? ← try
        let t ← transList
        unless (← peek) == .op ";" || (← peek) == .kw "iff" do fail "expected ';'"
        pure (some t)
      catch _ => pure none
    match t? with
    | some t => return .trans t
    | none => return .setExpr (← top% expr)
  | _, _ => return .setExpr (← top% expr)

/-- `bins_or_empty` (A.2.11): `{ { bins_or_options ; } }` or `;`. -/
def binsOrEmpty : P (List (CpItem Pos)) := do
  if ← acceptOp ";" then return []
  expectOp "{"
  let mut items := []
  repeat
    let _ ← top% attrs
    if ← acceptOp "}" then break
    if let some o ← covOption? then
      expectOp ";"
      items := items ++ [CpItem.option o]
      continue
    let p ← curPos
    let wildcard ← acceptKw "wildcard"
    let some kind := binsKindOf (← peek) |
      fail "expected a bins declaration, a coverage option or '}' (A.2.11)"
    advance
    let name ← ident
    let array ← if ← acceptOp "[" then
        if ← acceptOp "]" then pure (some none)
        else
          let n ← top% expr
          expectOp "]"
          pure (some (some n))
      else pure none
    expectOp "="
    let rhs ← binsRhs
    -- the forms of `bins_or_options` (A.2.11)
    match rhs with
    | .trans _ =>
      if array matches some (some _) then
        failAt p s!"bins '{name}' with transitions take '[]', not a number of bins (A.2.11, 19.5.2)"
    | .default =>
      if wildcard then failAt p s!"'default' bins '{name}' cannot be wildcard bins (A.2.11)"
    | .defaultSeq =>
      if wildcard then failAt p s!"'default sequence' bins '{name}' cannot be wildcard bins (A.2.11)"
      if array.isSome then
        failAt p s!"'default sequence' bins '{name}' cannot be an array of bins (A.2.11, 19.5.2)"
    | _ => pure ()
    let iff ← covIff?
    expectOp ";"
    items := items ++ [CpItem.bins { pos := p, wildcard, kind, name, array, rhs, iff }]
  return items

/-- `cover_point` (A.2.11): `[ [ data_type_or_implicit ] label : ]
coverpoint expression [ iff ( expression ) ] bins_or_empty`. -/
def coverPoint : P (Coverpoint Pos) := do
  let mut dt := none
  let mut label := none
  unless (← peek) == .kw "coverpoint" do
    match ← peek, ← peekN 1 with
    | .ident n, .op ":" => advance; advance; label := some n
    | _, _ =>
      dt := some (← dataTypeOrImplicit)
      label := some (← ident)
      expectOp ":"
  let p ← curPos
  expectKw "coverpoint"
  let e ← top% expr
  let iff ← covIff?
  let items ← binsOrEmpty
  return { pos := p, dt, label, e, iff, items, ann := p, name := label.getD "" }

/-- `select_expression` (A.2.11, 19.6.1).  `&&` binds tighter than `||`,
as in expressions (11.3.2; A.2.11 gives no precedence for the two), and
`matches` tighter than both (footnote 24 of A.10); `!` applies to a
`binsof` condition, and `with` to the select expression before it (as
in the example of 19.6.1.2). -/
def selectExpr (rem lvl : Nat) (level : Nat := 0) : P (SelectExpr Pos) := do
  match level with
  | 0 =>
    let mut l ← rc% selectExpr 1
    while ← acceptOp "||" do l := .or l (← rc% selectExpr 1)
    return l
  | 1 =>
    let mut l ← rc% selectExpr 2
    while ← acceptOp "&&" do l := .and l (← rc% selectExpr 2)
    return l
  | _ =>
    let p ← curPos
    let binsof : P (SelectExpr Pos) := do
      let q ← curPos
      expectKw "binsof"
      expectOp "("
      let cp ← ident
      let bin ← if ← acceptOp "." then pure (some (← ident)) else pure none
      expectOp ")"
      let isect ← if ← acceptKw "intersect" then
          expectOp "{"
          let rs ← covRangeList
          expectOp "}"
          pure (some rs)
        else pure none
      return .binsof q cp bin isect
    -- `matches` binds tighter than `&&` and `||` (footnote 24 of A.10):
    -- its operand has no such operator; it may be `$` (19.6.1.2)
    let matches? : P (Option (Expr Pos)) := do
      unless ← acceptKw "matches" do return none
      if ← isOp "$" then
        let q ← curPos
        advance
        return some (.dollar q)
      return some (← top% binary 3)
    -- a cross set expression: `&&` and `||` after it are operators of
    -- the select expression
    let setExpr : P (SelectExpr Pos) := do
      let e ← top% binary 3
      return .setExpr p e (← matches?)
    let ends (t : Tok) : Bool :=
      t == .op ";" || t == .op ")" || t == .op "&&" || t == .op "||" || t == .kw "iff" ||
      t == .kw "with"
    let mut s ← match ← peek, ← peekN 1 with
      | .kw "binsof", _ => binsof
      | .op "!", .kw "binsof" => advance; pure (.not (← binsof))
      | .op "(", _ =>
        -- a parenthesized select expression, or a cross set expression
        -- that starts with `(`
        let s? ← try
            advance
            let s ← rc% selectExpr 0
            expectOp ")"
            unless ends (← peek) do fail "expected ';'"
            pure (some s)
          catch _ => pure none
        match s? with
        | some s => pure s
        | none =>
          setExpr
      | .ident n, t =>
        if ends t then advance; pure (.name p n)
        else
          setExpr
      | _, _ => setExpr
    while (← peek) == .kw "with" do
      let q ← curPos
      let some w ← covWith? | fail "expected 'with'"
      s := .withE q s w (← matches?)
    return s
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `cover_cross` (A.2.11): `[ label : ] cross item, item {, item}
[ iff ( expression ) ] cross_body`. -/
def coverCross : P (Cross Pos) := do
  let label ← match ← peek, ← peekN 1 with
    | .ident n, .op ":" => advance; advance; pure (some n)
    | _, _ => pure none
  let p ← curPos
  expectKw "cross"
  let item : P (Pos × String) := do return (← curPos, ← ident)
  let items ← top% sepBy1 item ","
  -- "expressions cannot be used directly in a cross" (19.6)
  unless (← peek) == .op ";" || (← peek) == .op "{" || (← peek) == .kw "iff" do
    fail "expected ',', 'iff', '{' or ';' after an item of a cross: the items are coverpoints or variables, not expressions (A.2.11, 19.6)"
  if items.length < 2 then fail "a cross has at least two items (A.2.11, 19.6)"
  let iff ← covIff?
  let mut body := []
  unless ← acceptOp ";" do
    expectOp "{"
    repeat
      let _ ← top% attrs
      if ← acceptOp "}" then break
      if (← peek) == .kw "function" then
        body := body ++ [CrossItem.func (← subroutine)]
        let _ ← acceptOp ";"
        continue
      if let some o ← covOption? then
        expectOp ";"
        let _ ← acceptOp ";"
        body := body ++ [CrossItem.option o]
        continue
      let q ← curPos
      let some kind := binsKindOf (← peek) |
        fail "expected a bins selection, a coverage option, a function declaration or '}' (A.2.11)"
      advance
      let name ← ident
      expectOp "="
      let sel ← top% selectExpr
      let iff ← covIff?
      expectOp ";"
      -- `cross_body_item ::= bins_selection_or_option ;` in `{ cross_body_item ; }`
      let _ ← acceptOp ";"
      body := body ++ [CrossItem.bins { pos := q, kind, name, sel, iff }]
  return { pos := p, label, items, iff, body, name := label.getD "" }

/-- `block_event_expression` (A.2.11) after `@@(`: `begin` or `end` of
a task, function, method or block, joined by `or`. -/
def blockEvents : P (List (BlockEvent Pos)) := do
  let mut evs := []
  repeat
    let p ← curPos
    let isBegin ← if ← acceptKw "begin" then pure true
      else if ← acceptKw "end" then pure false
      else fail "expected 'begin' or 'end' in a block event expression (A.2.11)"
    evs := evs ++ [{ pos := p, isBegin, name := ← eventName : BlockEvent Pos }]
    unless ← acceptKw "or" do break
  return evs

/-- `covergroup_declaration` (A.2.11): `covergroup name [ ( [ tf_port_list
] ) ] [ coverage_event ] ; { coverage_spec_or_option } endgroup [ : name ]`. -/
def covergroupDecl (embedded : Bool := false) : P (Covergroup Pos) := do
  let p ← curPos
  expectKw "covergroup"
  let name ← ident
  -- the name of a covergroup embedded in a class is a property (19.4)
  unless embedded do addTypeName name
  let ports ← if ← acceptOp "(" then
      let ps ← if ← isOp ")" then pure [] else do
        let _ ← top% attrs
        top% tfPorts .input (.vec .logic none [])
      expectOp ")"
      pure (some ps)
    else pure none
  if let some q := (ports.getD []).find? (·.d.name == "") then
    failAt q.d.ann "a port of a covergroup has a name (A.2.11)"
  let event ← match ← peek, ← peekN 1 with
    | .op "@", .op "@" =>
      advance; advance
      expectOp "("
      let evs ← blockEvents
      expectOp ")"
      pure (CovEvent.block evs)
    | .op "@", _ | .op "@*", _ =>
      let some ev ← timing? | fail "expected a clocking event"
      unless ev matches .event _ do
        failAt p "the coverage event of a covergroup is a clocking event, not '@*' (A.2.11)"
      pure (CovEvent.clocking ev)
    | .kw "with", _ =>
      advance
      expectKw "function"
      let q ← curPos
      let n ← ident
      unless n == "sample" do
        failAt q "expected 'sample': the coverage event is 'with function sample (...)' (A.2.11)"
      expectOp "("
      let ps ← if ← isOp ")" then pure [] else do
        let _ ← top% attrs
        top% tfPorts .input (.vec .logic none [])
      expectOp ")"
      if let some x := ps.find? (·.d.name == "") then
        failAt x.d.ann "a port of the sample function has a name (A.2.11)"
      pure (CovEvent.sample ps)
    | _, _ => pure CovEvent.none
  expectOp ";"
  let mut items := []
  repeat
    let _ ← top% attrs
    if (← peek) == .kw "endgroup" || (← peek) == .eof then break
    if let some o ← covOption? then
      expectOp ";"
      items := items ++ [CovItem.option o]
      continue
    -- `[ label : ] cross`, otherwise a coverpoint
    let isCross := (← peek) == .kw "cross" ||
      ((← peek) matches .ident _) && (← peekN 1) == .op ":" && (← peekN 2) == .kw "cross"
    if isCross then items := items ++ [CovItem.cross (← coverCross)]
    else
      -- a coverpoint starts with `coverpoint`, a label or a data type
      let starts ← match ← peek with
        | .kw "coverpoint" | .ident _ | .op "[" | .kw "signed" | .kw "unsigned" => pure true
        | _ => startsDataType
      unless starts do
        fail "expected a coverpoint, a cross, a coverage option or 'endgroup' (A.2.11)"
      items := items ++ [CovItem.point (← coverPoint)]
  expectKw "endgroup"
  optEndLabel
  return { pos := p, name, ports, event, items, ann := p }

/-! ### Sequence and property declarations (16.8, 16.12) -/

def svaPorts : P (List (SvaPort Pos)) := do
  if !(← acceptOp "(") then return []
  if ← acceptOp ")" then return []
  let ps ← top% sepBy1 (do
    let isLocal ← acceptKw "local"
    let dir? := dirOf (← peek)
    if dir?.isSome then advance
    let kind ← match ← peek with
      | .kw "untyped" => advance; pure SvaPortKind.untyped
      | .kw "sequence" => advance; pure .sequence
      | .kw "property" => advance; pure .property
      | .ident _ =>
        if (← peekN 1) matches .ident _ then pure (.data (← top% dataType)) else pure .untyped
      | _ => if ← startsDataType then pure (.data (← top% dataType)) else pure .untyped
    let name ← ident
    let dflt ← if ← acceptOp "=" then pure (some (← top% sva)) else pure none
    let localIn := isLocal && (dir?.all (· == .input)) && kind matches .data _
    return { kind, name, dflt, localIn : SvaPort Pos }) ","
  expectOp ")"
  return ps

def svaDecl : P (SvaDecl Pos) := do
  let p ← curPos
  let isProperty ← if ← acceptKw "property" then pure true else expectKw "sequence"; pure false
  let name ← ident
  let ports ← svaPorts
  expectOp ";"
  -- `assertion_variable_declaration`s (16.10)
  let mut locals := []
  while ← startsDataDecl do locals := locals ++ [← dataDecl]
  let (clock, dis, body) ← if isProperty then propertySpec
    else pure (none, none, ← top% sva)
  let body := match clock with | some c => Sva.clocked c body | none => body
  let body := if locals.isEmpty then body else .locals locals body
  let _ ← acceptOp ";"
  if isProperty then expectKw "endproperty" else expectKw "endsequence"
  optEndLabel
  return { pos := p, isProperty, name, ports, disableIff := dis, body }

/-! ### Classes (Clause 8, A.1.9) -/

/-- Qualifiers before a class item. -/
def classQuals (rem lvl : Nat) (q : Quals := {}) : P Quals := do
  match ← peek with
  | .kw "static" => advance; rc% classQuals { q with isStatic := true }
  | .kw "virtual" =>
    -- `virtual I vif;` declares a virtual interface, not a virtual method
    match ← peekN 1 with
    | .ident _ | .kw "interface" => return q
    | _ => advance; rc% classQuals { q with isVirtual := true }
  | .kw "pure" => advance; rc% classQuals { q with isPure := true }
  | .kw "local" => advance; rc% classQuals { q with isLocal := true }
  | .kw "protected" => advance; rc% classQuals { q with isProtected := true }
  | .kw "rand" | .kw "randc" =>
    -- only one of `rand` or `randc` (18.4)
    if q.isRand then fail "only one of 'rand' or 'randc' is allowed in a declaration (18.4)"
    let c := (← peek) == .kw "randc"
    advance; rc% classQuals { q with isRand := true, isRandc := c }
  | .kw "automatic" => advance; rc% classQuals q
  | _ => return q
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

mutual
def classItem (rem lvl : Nat) : P (List (ClassItem Pos)) := do
  let hadAttrs ← rc% attrs
  if hadAttrs && ((← peek) == .kw "parameter" || (← peek) == .kw "localparam" || (← peek) == .op ";") then
    fail "attribute instances are not allowed here (A.1.9)"
  -- a constraint block, or a constraint prototype `constraint c;` whose
  -- body is an out-of-block declaration (18.5.1)
  let constraintItem (q : Quals) (explicit : Bool) : P (List (ClassItem Pos)) := do
    expectKw "constraint"
    let n ← ident
    if ← acceptOp ";" then return [.constraint q n (if q.isPure then none else some explicit) []]
    if explicit then fail "an 'extern' constraint prototype has no body (18.5.1)"
    if q.isPure then fail "a pure constraint has no body (18.5.2)"
    return [.constraint q n none (← rc% constraintBlock)]
  if (← peek) == .kw "constraint" then return ← constraintItem {} false
  -- an embedded covergroup (19.4)
  if (← peek) == .kw "covergroup" then return [.covergroup (← covergroupDecl true)]
  -- a nested class (8.23)
  match ← peek, ← peekN 1 with
  | .kw "class", _ | .kw "virtual", .kw "class" | .kw "interface", .kw "class" =>
    return [.cls (← rc% classDecl)]
  | _, _ => pure ()
  let q ← rc% classQuals
  match ← peek with
  | .kw "function" | .kw "task" =>
    if q.isPure then
      let (h, _) ← subroutineHeader
      return [.proto q (nameUnnamed h)]
    return [.method q (← subroutine)]
  | .kw "extern" =>
    advance
    let q ← rc% classQuals q
    if (← peek) == .kw "constraint" then return ← constraintItem q true
    unless (← peek) == .kw "function" || (← peek) == .kw "task" do
      fail "expected a method or constraint prototype after 'extern' (8.24)"
    let (h, _) ← subroutineHeader
    return [.method { q with isExtern := true } h]
  | .kw "typedef" => return [.prop q (← typedefDecl)]
  | .kw "parameter" | .kw "localparam" => return (← paramDecl).map (.prop q)
  -- `static constraint`, `pure constraint` (18.5.2, 18.5.11)
  | .kw "constraint" => constraintItem q false
  -- `const { class_item_qualifier } data_type ...` (A.1.9)
  | .kw "const" =>
    match ← peekN 1 with
    | .kw "static" | .kw "local" | .kw "protected" =>
      advance
      let q ← rc% classQuals q
      match ← dataDecl with
      | .var _ lt dt ds => return [.prop q (.var true lt dt ds)]
      | d => return [.prop q d]
    | _ => return [.prop q (← dataDecl)]
  | _ => return [.prop q (← dataDecl)]
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def classItems (rem lvl : Nat) : P (List (ClassItem Pos)) := do
  match ← peek with
  | .kw "endclass" | .eof => return []
  | .op ";" => advance; rc% classItems
  | _ =>
    let it ← rc% classItem
    return it ++ (← rc% classItems)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def classDecl (rem lvl : Nat) : P (ClassDecl Pos) := do
  let isVirtual ← acceptKw "virtual"
  let p ← curPos
  let isInterface ← if !isVirtual && (← peek) == .kw "interface" then advance; pure true
    else pure false
  expectKw "class"
  let _ ← acceptKw "automatic"
  let name ← ident
  addTypeName name
  let params ← if ← isOp "#" then
      expectOp "#"; expectOp "("
      let mut out : List (Decl Pos) := []
      let mut prev : Option (Decl Pos) := none
      repeat
        let kw := (← peek) == .kw "localparam" || (← peek) == .kw "parameter"
        let isLocal ← if ← acceptKw "localparam" then pure true else
          let _ ← acceptKw "parameter"; pure false
        let d ← paramBodyAfter isLocal (if kw then none else prev)
        prev := some d
        out := out ++ [d]
        unless ← acceptOp "," do break
      expectOp ")"
      pure out
    else pure []
  -- a class type, possibly `pkg::name` (A.2.2.1 interface_class_type)
  let classRef : P (String × List (ParamConn Pos)) := do
    let b ← ident
    let b ← if (← peek) == .op "::" then advance; pure (b ++ "::" ++ (← ident)) else pure b
    let ps ← if ← isOp "#" then rc% paramConns else pure []
    pure (b, ps)
  let mut ifaceBases := []
  let mut base := none
  let mut baseArgs := []
  let mut impls := []
  if ← acceptKw "extends" then
    if isInterface then
      -- an interface class extends interface classes (8.26.3)
      ifaceBases ← rc% sepBy1 classRef ","
    else
      let (b, ps) ← classRef
      base := some (b, ps)
      baseArgs ← if (← peek) == .op "(" then rc% args else pure []
  if !isInterface then
    if ← acceptKw "implements" then impls ← rc% sepBy1 classRef ","

  expectOp ";"
  let items ← rc% classItems
  expectKw "endclass"
  optEndLabel
  return { pos := p, isVirtual, name, params, base, baseArgs, items, isInterface,
           implements := ifaceBases ++ impls }
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)
end

/-! ### Clocking blocks (A.6.11, 14) -/

/-- `clocking_skew` (A.6.11): `[edge] [# delay]`; the delay values. -/
def clockingSkew : P (List (Expr Pos)) := do
  match ← peek with
  | .kw "posedge" | .kw "negedge" | .kw "edge" => advance
  | _ => pure ()
  if ← acceptOp "#" then delayN 1 else return []

/-- `clocking_declaration` (A.6.11) after `default` or `global`. -/
def clockingDecl (isDefault isGlobal : Bool) : P (List (Item Pos)) := do
  let p ← curPos
  expectKw "clocking"
  let name ← match ← peek with
    | .ident n => advance; pure (some n)
    | _ => pure none
  -- `default clocking name;` makes a declared clocking block the default
  -- (14.12)
  if isDefault then
    if let some n := name then
      if ← acceptOp ";" then
        return [.defaultClocking (.event [{ edge := none, e := .ident p none n, iff := none }])]
  let some ev ← timing? | fail "expected a clocking event (14.3)"
  expectOp ";"
  let mut skews := []
  let mut sigs := []
  while !(← isKw "endclocking") do
    if isGlobal then fail "a global clocking declaration has no clocking items (14.14)"
    let _ ← top% attrs
    let q ← curPos
    if ← acceptKw "default" then
      -- `default input skew [output skew] | default output skew`
      let mut any := false
      if ← acceptKw "input" then skews := skews ++ (← clockingSkew); any := true
      if ← acceptKw "output" then skews := skews ++ (← clockingSkew); any := true
      unless any do fail "expected 'input' or 'output' in a default skew (A.6.11)"
      expectOp ";"
    else
      let (dir, sk) ← match ← peek with
        | .kw "input" =>
          advance
          let s1 ← clockingSkew
          if ← acceptKw "output" then pure (Dir.inout, s1 ++ (← clockingSkew)) else pure (.input, s1)
        | .kw "output" => advance; pure (Dir.output, ← clockingSkew)
        | .kw "inout" => advance; pure (Dir.inout, [])
        | .kw "property" | .kw "sequence" =>
          fail "assertion declarations in clocking blocks are not supported"
        | _ => fail "expected a clocking item (A.6.11)"
      let ds ← top% sepBy1 (do
        let r ← curPos
        let n ← ident
        let e ← if ← acceptOp "=" then pure (some (← top% expr)) else pure none
        pure (r, n, e)) ","
      expectOp ";"
      for (r, n, e) in ds do
        sigs := sigs ++ [{ pos := r, dir, name := n, e, skews := sk : ClockingSig Pos }]
      let _ := q
  expectKw "endclocking"
  optEndLabel
  let cb := Item.clocking p name isGlobal ev skews sigs
  return if isDefault then [cb, .defaultClocking ev] else [cb]

/-! ### Module items (A.1.4, A.4) -/

/-- `( [ list_of_port_connections ] )` (A.4.1.1): all ordered or all
named. -/
def portConns : P (List (PortConn Pos)) := do
  expectOp "("
  if ← acceptOp ")" then return []
  let cs ← top% sepBy1 (do
    let _ ← top% attrs
    let q ← curPos
    let c ← portConn
    return (q, c)) ","
  expectOp ")"
  let isNamed : PortConn Pos → Bool := fun | .ordered _ => false | _ => true
  if let some (_, c) := cs.head? then
    if let some (q, _) := cs.find? (fun (_, d) => isNamed d != isNamed c) then
      failAt q "port connections must be all ordered or all named (A.4.1.1)"
  return cs.map (·.2)
where
  portConn : P (PortConn Pos) := do
    if ← isOp ".*" then requireSV "wildcard port connection"
    if ← acceptOp ".*" then return PortConn.wildcard
    if ← acceptOp "." then
      let q ← curPos
      let n ← ident
      if ← acceptOp "(" then
        if ← acceptOp ")" then return PortConn.named n none
        let e ← top% expr
        expectOp ")"
        return PortConn.named n (some e)
      requireSVAt q "implicit named port connection"
      return PortConn.namedImplicit n
    if (← isOp ",") || (← isOp ")") then return PortConn.ordered none
    return PortConn.ordered (some (← top% expr))

def instances : P (List (Instance Pos)) := do
  let is ← top% sepBy1 (do
    let n ← ident
    let ud ← top% unpackedDims
    let cs ← portConns
    return { name := n, udims := ud, conns := cs : Instance Pos }) ","
  expectOp ";"
  return is

def elabTasks : List String := ["$fatal", "$error", "$warning", "$info"]

/-- `genvar_iteration` (A.4.2): `i op= e`, `++i`, `--i`, `i++`, `i--`. -/
def genvarIteration : P (Expr Pos) := do
  let p ← curPos
  if (← peek) == .op "++" || (← peek) == .op "--" then
    let op := if (← peek) == .op "++" then IncDec.preInc else .preDec
    advance
    let q ← curPos
    return .incDec p op (.ident q none (← ident))
  let n ← ident
  let v : Expr Pos := .ident p none n
  let q ← curPos
  if ← acceptOp "++" then return .incDec q .postInc v
  if ← acceptOp "--" then return .incDec q .postDec v
  match assignOpOf (← peek) with
  | some op => advance; return .assign p op v (← top% expr)
  | none => fail "expected an assignment operator, '++' or '--' (genvar_iteration, A.4.2)"

/-- `modport` declaration (25.5). -/
def modportDecl : P (List (Item Pos)) := do
  expectKw "modport"
  let mps ← top% sepBy1 (do
    let name ← ident
    expectOp "("
    let mut ports : List (Dir × String) := []
    let mut imports : List String := []
    let mut dir : Option Dir := none
    let mut isImport := false
    repeat
      -- modport_ports_declaration ::= { attribute_instance } ...
      let save ← get
      if ← top% attrs then
        unless (dirOf (← peek)).isSome || (← peek) == .kw "import" ||
               (← peek) == .kw "export" || (← peek) == .kw "clocking" do
          set save; fail "attribute instances are not allowed here (A.2.9)"
      match dirOf (← peek) with
      | some d => advance; dir := some d; isImport := false
      | none =>
        if ← acceptKw "import" then isImport := true
        else if (← peek) == .kw "export" || (← peek) == .kw "clocking" then
          fail "modport exports and clocking blocks are not supported"
      if isImport then
        if (← peek) == .kw "function" || (← peek) == .kw "task" then
          fail "modport import prototypes are not supported"
        imports := imports ++ [← ident]
      else
        let some d := dir | fail "expected port direction in modport"
        if ← acceptOp "." then fail "modport expressions are not supported"
        ports := ports ++ [(d, ← ident)]
      unless ← acceptOp "," do break
    expectOp ")"
    return Item.modport name ports imports) ","
  expectOp ";"
  return mps

/-- The optional `c_identifier =` of a DPI import or export (35.5.4). -/
def dpiCName : P (Option String) := do
  if let .ident c ← peek then
    if (← peekN 1) == .op "=" then
      advance; advance
      return some c
  return none

/-- `pullup_strength` / `pulldown_strength` (A.2.2.2): one strength of
the value the source drives, or both; the strengths that are not given
are `pull` (28.10). -/
def pullStrength (up : Bool) : P Strength := do
  let dflt : Strength := { s0 := .pull, s1 := .pull }
  unless (← peek) == .op "(" do return dflt
  let p ← curPos
  let some (l, one) := strengthOf (← peekN 1) | return dflt
  if (← peekN 2) == .op ")" then
    advance; advance; advance
    if one != up then
      failAt p s!"a {if up then "pullup" else "pulldown"} with one strength takes a {if up then "strength1" else "strength0"} (28.3.2, A.2.2.2)"
    return if up then { dflt with s1 := l } else { dflt with s0 := l }
  strength

/-- `gate_instantiation` (A.3.1) after the gate type keyword `k`. -/
def gateItem (p : Pos) (k : String) (c : GateClass) : P (Item Pos) := do
  let sp ← curPos
  let st ← if c == .pull then pullStrength (k == "pullup")
    else if (← peek) == .op "(" && (strengthOf (← peekN 1)).isSome then
      unless c.strength do failAt sp s!"'{k}' instances have no drive strength (Table 28-2)"
      strength
    else pure {}
  if st.charge.isSome then failAt sp "a gate has a drive strength, not a charge strength (28.3.2)"
  let delay ← if (← isOp "#") then
      if c.delays == 0 then
        fail s!"'{k}' instances have no delay (28.3.3, A.3.1)"
      advance; delayN c.delays
    else pure []
  let insts ← top% sepBy1 (do
    let q ← curPos
    let name ← if let .ident n ← peek then advance; pure (some n) else pure none
    let range ← if name.isSome && (← isOp "[") then do
        advance
        let m ← top% expr; expectOp ":"; let l ← top% expr; expectOp "]"
        pure (some (m, l))
      else pure none
    expectOp "("
    let terms ← top% sepBy1 (top% expr) ","
    expectOp ")"
    return { pos := q, name, range, terms : GateInst Pos }) ","
  expectOp ";"
  return .gate p k st delay insts

/-- `defparam list_of_defparam_assignments ;` (A.1.4, A.2.3) after
`defparam`. -/
def defparamItem (p : Pos) : P (Item Pos) := do
  let as ← top% sepBy1 (do
    let l ← eventName
    expectOp "="
    return (l, ← top% mintypmax)) ","
  expectOp ";"
  return .defparam p as

/-- `bind_target_scope` or `bind_target_instance` (A.1.4): a
hierarchical identifier, which may end in a constant bit-select (an
element of an array of instances, 23.3.2). -/
def bindTarget : P (Expr Pos) := do
  let p ← curPos
  let mut e : Expr Pos ← if (← peek) == .sysIdent "$root" then do
      advance
      unless ← isOp "." do fail "expected '.'"
      pure (.ident p none "$root")
    else pure (.ident p none (← ident))
  repeat
    let q ← curPos
    if ← acceptOp "[" then
      let i ← top% expr
      expectOp "]"
      e := .select q e i
    else if ← acceptOp "." then
      e := .member q e (← ident)
    else break
  return e

/-- `bind_directive` (A.1.4, 23.11) after `bind`:
`bind bind_target_scope [ : bind_target_instance_list ] bind_instantiation ;`
or `bind bind_target_instance bind_instantiation ;`.  The
`bind_instantiation` is parsed as a module, interface or program
instantiation (A.4.1).  Checkers are not supported: a checker
instantiation with a package scope (`p::c`) is rejected here; one with a
simple name has the form of a module instantiation and is rejected by
elaboration, as a unit that is not found.

A bind directive is a `description` (A.1.2) or a `module_common_item`
(A.1.4), so an item of a module, an interface or a generate block of
these: it is not a `non_port_program_item` (A.1.7; 23.11 lists a module,
an interface and a compilation-unit scope), also not in a generate block
of a program (A.10, footnote 5). -/
def bindDirective (p : Pos) : P (Item Pos) := do
  if (← get).inProgram then
    failAt p "a bind directive is not allowed in a program, only in a module, an interface or the compilation-unit scope (23.11, A.1.7)"
  let t ← bindTarget
  let ts ← if ← isOp ":" then do
      unless t matches .ident _ none _ do
        failAt p "the target scope of a bind directive with a list of target instances is a module or interface identifier (A.1.4)"
      advance
      pure (some (← top% sepBy1 bindTarget ","))
    else pure none
  let q ← curPos
  let m ← ident
  if ← isOp "::" then
    advance
    let c ← ident
    failAt q s!"the instantiation of the checker '{m}::{c}' in a bind directive: checkers are not supported (17, 23.11)"
  let ps ← if ← isOp "#" then top% paramConns else pure []
  return .bind p t ts m ps (← instances)

/-- A time literal of `timeunit`/`timeprecision` (3.14.2.2, 5.8). -/
def timeLiteral : P String := do
  match ← peek with
  | .time t =>
    if t.endsWith "step" then fail "'1step' cannot set a time unit or precision (3.14.3)"
    advance; return t
  | _ => fail "expected a time literal (3.14.2.2)"

/-- `timeunits_declaration` (A.1.2) at `timeunit` or `timeprecision`. -/
def timeunitsItem (p : Pos) : P (Item Pos) := do
  requireSV "'timeunit' and 'timeprecision'"
  if ← acceptKw "timeunit" then
    let u ← timeLiteral
    let pr ← if ← acceptOp "/" then pure (some (← timeLiteral)) else pure none
    expectOp ";"
    -- `timeunit u; timeprecision p;` and the reverse order are one
    -- declaration (A.1.2)
    if pr.isNone && (← isKw "timeprecision") then
      advance
      let pr ← timeLiteral
      expectOp ";"
      return .timeunits p (some u) (some pr)
    return .timeunits p (some u) pr
  expectKw "timeprecision"
  let pr ← timeLiteral
  expectOp ";"
  if ← acceptKw "timeunit" then
    let u ← timeLiteral
    expectOp ";"
    return .timeunits p (some u) (some pr)
  return .timeunits p none (some pr)

/-- A time literal in femtoseconds (5.8), if it is one. -/
def timeFs? (t : String) : Option Float :=
  let units := [("fs", 1.0), ("ps", 1e3), ("ns", 1e6), ("us", 1e9), ("ms", 1e12), ("s", 1e15)]
  units.findSome? fun (u, f) =>
    if t.endsWith u then
      let num : String := String.ofList ((t.toList.take (t.length - u.length)).filter (· != '_'))
      let num : Option String := if num.endsWith "m" || num.endsWith "u" || num.endsWith "n" ||
          num.endsWith "p" || num.endsWith "f" then none else some num
      num.bind fun (n : String) =>
        match n.splitOn "." with
        | [i] => i.toNat?.map fun v => v.toFloat * f
        | [i, d] => (i.toNat?.bind fun a => d.toNat?.map fun b =>
            (a.toFloat + b.toFloat / (10.0 ^ d.length.toFloat)) * f)
        | _ => none
    else none

/-- The checks of 3.14.2.2 on the items of a time scope (a design
element or the compilation unit): at most one time unit and one time
precision, declared before any other item, repeated only with the same
values; the precision is at least as precise as the unit. -/
def checkTimeunits (is : List (Item Pos)) : Except String Unit := do
  let mut unit : Option String := none
  let mut prec : Option String := none
  let mut other := false
  for it in is do
    match it with
    | .timeunits p u pr =>
      let err (m : String) : Except String Unit := throw s!"{p}: syntax error: {m}"
      if let some x := u then
        match unit with
        | some y => if timeFs? x != timeFs? y then err s!"the time unit {x} differs from the earlier time unit {y} of this time scope (3.14.2.2)"
        | none => if other then err "a timeunit declaration must precede the other items of its time scope (3.14.2.2)"
        unit := some x
      if let some x := pr then
        match prec with
        | some y => if timeFs? x != timeFs? y then err s!"the time precision {x} differs from the earlier time precision {y} of this time scope (3.14.2.2)"
        | none => if other then err "a timeprecision declaration must precede the other items of its time scope (3.14.2.2)"
        prec := some x
      if let (some x, some y) := (unit, prec) then
        if let (some a, some b) := (timeFs? x, timeFs? y) then
          if b > a then err s!"the time precision {y} is coarser than the time unit {x} (3.14.2.2, 22.7)"
    | _ => other := true

/-- Skip a `specify_block` (Clause 30, A.7.1) after `specify`: its items
(path declarations, timing checks, specparams, pulse controls) are not
checked. -/
def skipSpecify (rem lvl : Nat) (p : Pos) : P Unit := do
  match ← peek with
  | .eof => failAt p "'specify' without 'endspecify'"
  | .kw "endspecify" => advance
  | _ => advance; rc% skipSpecify p
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `package_export_declaration` (A.2.1.3, 26.6) after `export`. -/
def exportItems (p : Pos) : P (List (Item Pos)) := do
  if ← acceptOp "*" then
    expectOp "::"; expectOp "*"; expectOp ";"
    return [.pkgExport p none none]
  let items ← top% sepBy1 (do
    let q ← curPos
    let pk ← ident
    expectOp "::"
    if ← acceptOp "*" then return Item.pkgExport q (some pk) none
    return Item.pkgExport q (some pk) (some (← ident))) ","
  expectOp ";"
  return items

/-- The text of a token of a UDP table (29.3): numbers, letters and the
symbols `? * - ( )`. -/
def udpTokText : Tok → Option String
  | .int l => if l.based || l.size.isSome then none else some (if l.raw.isEmpty then l.digits else l.raw)
  | .ident n => some n
  | .op o => if ["?", "*", "-", "(", ")", "**"].contains o then some o else none
  | _ => none

/-- Split the text of the inputs of a UDP table row into symbols: level
and edge symbols, and edges `(vw)` (29.3.5). -/
def udpSymbols (t : String) : Option (List String) :=
  let rec go : List Char → List String → Option (List String)
    | [], acc => some acc.reverse
    | '(' :: a :: b :: ')' :: r, acc => go r (s!"({a}{b})" :: acc)
    | '(' :: _, _ => none
    | c :: r, acc => go r (c.toString :: acc)
  go t.toList []

/-- `init_val` (A.5.3): `0`, `1`, `1'b0`, `1'b1`, `1'bx` and the like;
returns the value as `0`, `1` or `x`. -/
def udpInitVal (name : String) : P String := do
  let q ← curPos
  let bad : P String := failAt q s!"invalid initial value of UDP '{name}': 0, 1, 1'b0, 1'b1 or 1'bx (29.6, A.5.3)"
  match ← peek with
  | .int l =>
    let d := l.digits.toLower
    if !l.based && l.size.isNone && (d == "0" || d == "1") then
      advance; return d
    if l.based && l.size == some 1 && l.base == .bin && ["0", "1", "x"].contains d then
      advance; return d
    bad
  | _ => bad

/-- `udp_declaration` (A.5.1) after the attribute instances. -/
def udpDecl : P Udp := do
  let p ← curPos
  expectKw "primitive"
  let name ← ident
  expectOp "("
  let mut ports : List String := []
  let mut outs : List String := []
  let mut ins : List String := []
  let mut regs : List String := []
  let mut init : Option String := none
  let mut ansi := false
  -- a port list, or a declaration port list (A.5.2)
  if (← isKw "output") then
    ansi := true
    advance
    let isReg ← acceptKw "reg"
    let o ← ident
    outs := [o]; ports := [o]
    if isReg then regs := [o]
    if isReg && (← acceptOp "=") then
      init := some (← udpInitVal name)
    while ← acceptOp "," do
      let _ ← top% attrs
      if ← acceptKw "input" then pure ()
      else if ins.isEmpty then fail "expected 'input' (A.5.2)"
      let i ← ident
      ins := ins ++ [i]; ports := ports ++ [i]
  else
    ports ← top% sepBy1 ident ","
  expectOp ")"
  expectOp ";"
  -- port declarations of a non-ANSI header (A.5.2)
  if !ansi then
    repeat
      let _ ← top% attrs
      let q ← curPos
      if ← acceptKw "output" then
        let isReg ← acceptKw "reg"
        let o ← ident
        if !outs.isEmpty then failAt q "a UDP has exactly one output (29.3.1)"
        outs := [o]
        if isReg then regs := regs ++ [o]
        if isReg && (← acceptOp "=") then init := some (← udpInitVal name)
        expectOp ";"
      else if ← acceptKw "input" then
        let is ← top% sepBy1 ident ","
        ins := ins ++ is
        expectOp ";"
      else if ← acceptKw "reg" then
        regs := regs ++ [← ident]
        expectOp ";"
      else break
    for n in ports do
      unless outs.contains n || ins.contains n do
        failAt p s!"port '{n}' of UDP '{name}' is not declared (29.3.2)"
    for n in outs ++ ins do
      unless ports.contains n do failAt p s!"'{n}' is not a port of UDP '{name}' (29.3.2)"
    if ports.head? != outs.head? then
      failAt p s!"the output of UDP '{name}' must be its first port (29.3.1)"
  if outs.isEmpty then failAt p s!"UDP '{name}' has no output (29.3.1)"
  if ins.isEmpty then failAt p s!"UDP '{name}' has no input (29.3.1)"
  for r in regs do
    unless outs.contains r do failAt p s!"'reg {r}': only the output of a UDP can be a reg (29.3.2)"
  let sequential := !regs.isEmpty
  -- `initial o = v;` (29.6)
  if ← isKw "initial" then
    let q ← curPos
    advance
    unless sequential do failAt q "only a sequential UDP has an initial statement (29.6)"
    let o ← ident
    unless outs.contains o do failAt q s!"the initial statement of UDP '{name}' assigns '{o}', not its output (29.6)"
    expectOp "="
    if init.isSome then failAt q s!"the output of UDP '{name}' has two initial values (29.6)"
    init := some (← udpInitVal name)
    expectOp ";"
  expectKw "table"
  let mut rows : Array (Pos × List String × Option String × String) := #[]
  while !(← isKw "endtable") do
    let q ← curPos
    let mut parts : List String := [""]
    repeat
      match ← peek with
      | .op ";" => advance; break
      | .op ":" => advance; parts := parts ++ [""]
      | .eof => fail "expected 'endtable'"
      | t =>
        let some x := udpTokText t | fail "invalid symbol in a UDP table (29.3.5)"
        advance
        parts := parts.dropLast ++ [parts.getLast! ++ x]
    let syms ← match udpSymbols (parts.headD "") with
      | some l => pure l
      | none => failAt q "invalid edge in a UDP table row (29.3.5)"
    let (cur, out) ← match sequential, parts with
      | false, [_, o] => pure (none, o)
      | true, [_, c, o] => pure (some c, o)
      | false, _ => failAt q "a row of a combinational UDP table is 'inputs : output ;' (29.3.5)"
      | true, _ => failAt q "a row of a sequential UDP table is 'inputs : state : next state ;' (29.3.5)"
    let level (x : String) := ["0", "1", "x", "X", "?", "b", "B"].contains x
    let edgeSym (x : String) := ["r", "R", "f", "F", "p", "P", "n", "N", "*"].contains x
    let isEdge (x : String) := edgeSym x || (x.startsWith "(" && x.length == 4 &&
        level (x.drop 1 |>.take 1).toString && level (x.drop 2 |>.take 1).toString)
    for x in syms do
      unless level x || isEdge x do
        failAt q s!"invalid symbol '{x}' in a UDP table row (29.3.5)"
    if syms.length != ins.length then
      failAt q s!"a row of the table of UDP '{name}' has {syms.length} input symbols, not {ins.length} (29.3.5)"
    let edges := (syms.filter isEdge).length
    if !sequential && edges > 0 then
      failAt q "a combinational UDP table has no edges (29.3.5)"
    if edges > 1 then failAt q "a row of a UDP table has at most one edge (29.4.2)"
    if let some c := cur then
      unless level c do failAt q s!"invalid current state '{c}' (29.3.5)"
    unless ["0", "1", "x", "X"].contains out || (sequential && out == "-") do
      failAt q s!"invalid output symbol '{out}' (29.3.5)"
    rows := rows.push (q, syms, cur, out)
  expectKw "endtable"
  expectKw "endprimitive"
  optEndLabel
  if rows.isEmpty then failAt p s!"UDP '{name}' has an empty table (29.3.5)"
  modify fun s => { s with udpNames := name :: s.udpNames }
  return { pos := p, name, ports := outs ++ ins, sequential, init, rows := rows.toList }

mutual

/-- A module, interface, program, package or generate item (A.1.4–A.1.11,
A.4.2) with its attribute instances. -/
def item (rem lvl : Nat) : P (List (Item Pos)) := do
  let hadAttrs ← rc% attrs
  let t ← peek
  let p ← curPos
  if hadAttrs && (t == .op ";" || t == .kw "generate") then
    fail "attribute instances are not allowed here (A.1.4)"
  match t with
  | .op ";" => advance; return []
  | .kw "input" | .kw "output" | .kw "inout" | .kw "ref" =>
    let some dir := dirOf t | fail "expected direction"
    advance
    let nt := netTypeOf (← peek)
    let nt ← if nt.isSome then do advance; pure nt else nettypeRef?
    let isVar ← acceptKw "var"
    let dt ← dataTypeOrImplicit
    let ds ← declarators
    expectOp ";"
    return [.portDecl dir nt isVar dt ds]
  | .kw "parameter" | .kw "localparam" =>
    return (← paramDecl).map .decl
  | .kw "specparam" => return [.decl (← specparamDecl)]
  | .kw "typedef" => return [.decl (← typedefDecl)]
  | .kw "nettype" => advance; return [.decl (← nettypeDecl)]
  | .kw "let" => return [.decl (← letDecl)]
  | .kw "import" =>
    advance
    if let .str sp ← peek then
      -- dpi_import_export (A.2.6)
      advance
      unless sp == "DPI-C" || sp == "DPI" do
        failAt p s!"unknown DPI spec string \"{sp}\": expected \"DPI-C\" (35.5.4)"
      let prop ← if ← acceptKw "context" then pure (some "context") else
        if ← acceptKw "pure" then pure (some "pure") else pure none
      let cname ← dpiCName
      unless (← peek) == .kw "function" || (← peek) == .kw "task" do
        fail "expected 'function' or 'task'"
      if prop == some "pure" && (← peek) == .kw "task" then
        fail "an imported task cannot be pure (35.5.2)"
      let (f, _) ← subroutineHeader
      return [.dpiImport p sp prop cname (nameUnnamed f)]
    return (← importItems).map .decl
  | .kw "export" =>
    advance
    if (← peek) == .op "*" || (← peek) matches .ident _ then return ← exportItems p
    let .str sp ← peek | fail "expected a DPI spec string or a package export (26.6)"
    advance
    unless sp == "DPI-C" || sp == "DPI" do
      failAt p s!"unknown DPI spec string \"{sp}\": expected \"DPI-C\" (35.5.4)"
    let cname ← dpiCName
    let isTask ← if ← acceptKw "task" then pure true else expectKw "function"; pure false
    let n ← ident
    expectOp ";"
    return [.dpiExport p sp cname isTask n]
  | .kw "genvar" =>
    advance
    let ns ← rc% sepBy1 ident ","
    expectOp ";"
    return [.decl (.genvar ns)]
  | .kw "defparam" => advance; return [← defparamItem p]
  | .kw "bind" => advance; return [← bindDirective p]
  | .kw "timeunit" | .kw "timeprecision" => return [← timeunitsItem p]
  | .kw "specify" => advance; rc% skipSpecify p; return []
  | .kw "assign" =>
    advance
    let st ← strength
    let delay ← if ← acceptOp "#" then delayN 3 else pure []
    let as ← rc% sepBy1 (do
      let l ← rc% postfixE
      expectOp "="
      return { lhs := l, rhs := ← rc% expr : Assignment Pos }) ","
    expectOp ";"
    return [.contAssign st delay as]
  | .kw "initial" => advance; return [.initial (← rc% stmt)]
  | .kw "final" => advance; return [.final (← rc% stmtNonNull)]
  | .kw "always" => advance; return [.always .always (← rc% stmtNonNull)]
  | .kw "always_comb" => advance; return [.always .always_comb (← rc% stmtNonNull)]
  | .kw "always_latch" => advance; return [.always .always_latch (← rc% stmtNonNull)]
  | .kw "always_ff" => advance; return [.always .always_ff (← rc% stmtNonNull)]
  | .kw "function" | .kw "task" => return [.subroutine (← subroutine)]
  | .kw "generate" =>
    advance
    let is ← rc% itemsUntil (fun t => t == .kw "endgenerate")
    expectKw "endgenerate"
    return [.genRegion is]
  | .kw "for" =>
    advance; expectOp "("
    let decl ← acceptKw "genvar"
    let v ← ident
    expectOp "="
    let init ← rc% expr
    expectOp ";"
    let c ← rc% expr
    expectOp ";"
    let step ← genvarIteration
    expectOp ")"
    return [.genFor decl v init c step (← rc% genBlock)]
  | .kw "if" => return [← rc% genIf]
  | .kw "case" =>
    advance; expectOp "("
    let e ← rc% expr
    expectOp ")"
    let mut items : Array (GenCaseItem Pos) := #[]
    while !(← isKw "endcase") do
      if ← acceptKw "default" then
        let _ ← acceptOp ":"
        items := items.push (GenCaseItem.mk [] (← rc% genBlock))
      else
        let labels ← rc% sepBy1 (rc% expr) ","
        expectOp ":"
        items := items.push (GenCaseItem.mk labels (← rc% genBlock))
    expectKw "endcase"
    return [.genCase e items.toList]
  | .kw "begin" => return [.genBlock (← rc% genBlock)]
  | .kw "assert" | .kw "assume" | .kw "cover" | .kw "restrict" => return [← assertionItem none]
  | .kw "sequence" | .kw "property" => return [.svaDecl (← svaDecl)]
  | .kw "default" =>
    advance
    if ← isKw "clocking" then return ← clockingDecl true false
    expectKw "disable"; expectKw "iff"
    let e ← rc% expr
    expectOp ";"
    return [.defaultDisable e]
  | .kw "modport" => modportDecl
  | .kw "clocking" => clockingDecl false false
  | .kw "global" =>
    if (← peekN 1) == .kw "clocking" then advance; return ← clockingDecl false true
    fail "unsupported construct 'global'"
  | .kw "constraint" =>
    -- an out-of-block constraint `constraint C::c { ... }` (18.5.1); its
    -- body is not represented
    let p ← curPos
    advance
    let c ← ident
    expectOp "::"
    let n ← ident
    let cs ← rc% constraintBlock
    -- represented until `OutOfBlock` merges it into the class as a
    -- subroutine named `constraint C::c` (not an identifier), whose body
    -- is the encoded constraint block
    return [.subroutine { isTask := false, lifetime := none, ret := .void,
                          name := s!"constraint {c}::{n}", ports := [], decls := [],
                          body := [.expr (ConstraintItem.encodeBlock p none cs) false],
                          ann := p }]
  | .kw "covergroup" => return [.covergroup (← covergroupDecl)]
  | .kw "class" => return [.classDecl (← rc% classDecl)]
  | .kw "interface" =>
    if (← peekN 1) == .kw "class" then return [.classDecl (← rc% classDecl)]
    fail "unsupported construct 'interface'"
  | .kw "virtual" =>
    if (← peekN 1) == .kw "class" then return [.classDecl (← rc% classDecl)]
    return [.decl (← dataDecl)]
  | .sysIdent n =>
    if elabTasks.contains n then
      advance
      let as ← if (← peek) == .op "(" then rc% args else pure []
      expectOp ";"
      return [.elabTask n as]
    fail "unexpected system task in module item"
  | _ =>
    match netTypeOf t with
    | some nt =>
      advance
      let st ← strength
      if !(← acceptKw "vectored") then let _ ← acceptKw "scalared"
      let dt ← dataTypeOrImplicit
      let delay ← if ← acceptOp "#" then delayN 3 else pure []
      let ds ← declarators
      expectOp ";"
      return [.decl (.net nt st dt delay ds)]
    | none =>
      -- `nettype_identifier [delay_control] list_of_net_decl_assignments`
      -- (A.2.1.3, 6.7.2)
      if let some nt ← nettypeRef? then
        let delay ← if ← acceptOp "#" then delayN 1 else pure []
        let ds ← declarators
        expectOp ";"
        return [.decl (.net nt {} (.implicit none []) delay ds)]
      -- `I.mp x, y;`: an interface port declaration of a non-ANSI module
      -- (A.2.1.2, 25.5); like the virtual interface type `I.mp`, resolved
      -- by elaboration
      if let .ident i := t then
        if (← peekN 1) == .op "." then
          if let .ident _ := ← peekN 2 then
            if let .ident _ := ← peekN 3 then
              advance; advance
              let mp ← ident
              let ds ← declarators
              expectOp ";"
              return [.intfPortDecl p i mp ds]
      if ← startsDataDecl then return [.decl (← dataDecl)]
      match t with
      | .ident m =>
        -- labeled assertion `name : assert ...`
        if (← peekN 1) == .op ":" then
          match ← peekN 2 with
          | .kw "assert" | .kw "assume" | .kw "cover" | .kw "restrict" =>
            advance; advance
            return [← assertionItem (some m)]
          | _ => pure ()
        -- generate block with a label: `name : begin ... end`
        if (← peekN 1) == .op ":" then
          advance; advance
          match ← rc% genBlock with
          | .mk none is => return [.genBlock (.mk (some m) is)]
          | b => return [.genBlock b]
        -- an instance of a UDP declared before (29.3, A.5.4): with a
        -- drive strength and delays
        if (← get).udpNames.contains m then
          advance
          let .gate _ _ st d is ← gateItem p m .nInput | fail "expected UDP instance"
          return [.udpInst p m st d is]
        advance
        let ps ← if ← isOp "#" then rc% paramConns else pure []
        return [.inst p m ps (← instances)]
      | .kw k =>
        if let some c := gateClass? k then
          advance
          return [← gateItem p k c]
        if k == "module" || k == "macromodule" || k == "program" then
          fail s!"nested {k}s are not supported (23.4)"
        fail s!"unsupported construct '{k}'"
      | _ => fail "expected module item"
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

/-- `assertion_item` (A.6.10): a concurrent assertion or a deferred
immediate assertion. -/
def assertionItem (label : Option String) : P (Item Pos) := do
  let p ← curPos
  let k ← assertKind
  if ← acceptKw "property" then return .concurrent (← top% concurrentBody p k label)
  if k == .cover && (← acceptKw "sequence") then
    return .concurrent (← top% concurrentBody p .coverSeq label)
  match ← top% immediateAssertion p k with
  | s@(.assertion _ _ d _ _ _) =>
    if d.isDeferred then return .assertion label s
    fail "an immediate assertion as a module item must be deferred (final or #0)"
  | _ => fail "an immediate assertion as a module item must be deferred (final or #0)"

def itemsUntil (rem lvl : Nat) (stop : Tok → Bool) : P (List (Item Pos)) := do
  if stop (← peek) || (← peek) == .eof then return []
  let is ← rc% item
  return is ++ (← rc% itemsUntil stop)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def genBlock (rem lvl : Nat) : P (GenBlock Pos) := do
  if let .ident n ← peek then
    if (← peekN 1) == .op ":" && (← peekN 2) == .kw "begin" then
      advance; advance
      let .mk _ is ← rc% genBlock
      return .mk (some n) is
  if ← acceptKw "begin" then
    let name ← if ← acceptOp ":" then pure (some (← ident)) else pure none
    let is ← rc% itemsUntil (fun t => t == .kw "end")
    expectKw "end"; optEndLabel
    return .mk name is
  return .mk none (← rc% item)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def genIf (rem lvl : Nat) : P (Item Pos) := do
  expectKw "if"; expectOp "("
  let c ← rc% expr
  expectOp ")"
  let t ← rc% genBlock
  let e ← if ← acceptKw "else" then pure (some (← rc% genBlock)) else pure none
  return .genIf c t e
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

end

/-! ### Source text (A.1) -/

/-- Parameter port list `#( ... )` (A.1.3). -/
def paramPortList : P (List (Decl Pos)) := do
  expectOp "#"; expectOp "("
  if ← acceptOp ")" then return []
  let mut out : Array (Decl Pos) := #[]
  let mut isLocal := false
  let mut prev : Option (Decl Pos) := none
  repeat
    if ← acceptKw "parameter" then isLocal := false; prev := none
    else if ← acceptKw "localparam" then isLocal := true; prev := none
    let d ← paramBodyAfter isLocal prev
    prev := some d
    out := out.push d
    unless ← acceptOp "," do break
  expectOp ")"
  return out.toList

/-- A `port_reference` (A.1.3): a port identifier with an optional
constant select. -/
def portReference : P (Expr Pos) := do
  let p ← curPos
  let n ← ident
  let e ← top% postfixLoopE (.ident p none n) false
  let rec ok : Expr Pos → Bool
    | .ident .. => true
    | .select _ b _ | .range _ b _ _ | .indexed _ b _ _ _ => ok b
    | _ => false
  unless ok e do failAt p "expected a port reference (A.1.3)"
  return e

/-- `port_expression` (A.1.3): a port reference or a concatenation of
port references. -/
def portExpression : P (Expr Pos) := do
  let p ← curPos
  if ← acceptOp "{" then
    let rs ← top% sepBy1 portReference ","
    expectOp "}"
    return .concat p rs
  portReference

/-- A `port` of a non-ANSI header (A.1.3): `x`, `.x(e)`, `.x()`, a port
expression, or an empty port. -/
def nonAnsiPort : P (Port Pos) := do
  let q ← curPos
  let mk (n : String) (pe : Option (Option (Expr Pos))) : Port Pos :=
    { dir := none, nt := none, isVar := false, dt := none,
      d := { name := n, udims := [], init := none, ann := q }, pexpr := pe }
  if (← isOp ",") || (← isOp ")") then return mk "" (some none)
  if ← acceptOp "." then
    let n ← ident
    expectOp "("
    if ← acceptOp ")" then return mk n (some none)
    let e ← portExpression
    expectOp ")"
    return mk n (some (some e))
  match ← portExpression with
  | .ident _ none n => return mk n none
  | e => return mk "" (some (some e))

/-- One ANSI port declaration (A.1.3), including interface ports (25.3). -/
def ansiPort : P (Port Pos) := do
  -- interface port: `interface[.mp] x` or `I.mp x`
  if ← acceptKw "interface" then
    let mp ← if ← acceptOp "." then pure (some (← ident)) else pure none
    let d ← declarator
    return { dir := none, nt := none, isVar := false, dt := none, d, intf := some (none, mp) }
  if let .ident i ← peek then
    if (← peekN 1) == .op "." then
      if let .ident _ ← peekN 2 then
        if let .ident _ ← peekN 3 then
          advance; advance
          let mp ← ident
          let d ← declarator
          return { dir := none, nt := none, isVar := false, dt := none, d,
                   intf := some (some i, some mp) }
  let dir := dirOf (← peek)
  if dir.isSome then advance
  let nt := netTypeOf (← peek)
  let nt ← if nt.isSome then do advance; pure nt else nettypeRef?
  if nt matches some (.user ..) then
    return { dir, nt, isVar := false, dt := some (.implicit none []), d := ← declarator }
  let isVar ← acceptKw "var"
  let hasType ← do
    if ← startsDataType then pure true
    else
      -- `input foo_t x` (or an interface port `I x`) with `foo_t` unknown
      -- to the parser
      match ← peek, ← peekN 1 with
      | .ident _, .ident _ => pure true
      | _, _ => pure ((← peek) == .kw "signed" || (← peek) == .kw "unsigned" || (← peek) == .op "[")
  let dt ← if hasType then
      if ← startsDataType then pure (some (← top% dataType))
      else match ← peek with
        | .ident _ => pure (some (← top% dataType))
        | _ => pure (some (← dataTypeOrImplicit))
    else pure none
  let d ← declarator
  return { dir, nt, isVar, dt, d }

/-- `module_declaration`, `interface_declaration`, `program_declaration`. -/
def moduleDecl : P (Module Pos) := do
  let p ← curPos
  -- the `default_nettype in effect (22.8); it does not change inside
  -- the design element
  let implicitNet := netTypeOf (.kw (((← get).toks[(← get).pos]?.map (·.nettype)).getD "wire"))
  let timescale ← curTimescale
  let (kind, endKw) ← match ← peek with
    | .kw "interface" => pure (UnitKind.interface, "endinterface")
    | .kw "program" => pure (UnitKind.program, "endprogram")
    | _ => pure (UnitKind.module, "endmodule")
  advance
  let lifetime ← if ← acceptKw "static" then pure (some Lifetime.static) else
    if ← acceptKw "automatic" then pure (some Lifetime.automatic) else pure none
  let name ← ident
  let mut imports := []
  while ← acceptKw "import" do imports := imports ++ (← importItems)
  let params ← if ← isOp "#" then paramPortList else pure []
  let mut ansi := true
  let mut ports := []
  if ← acceptOp "(" then
    if ← isOp ".*" then fail "(.*) port lists are not supported"
    if !(← isOp ")") then
      -- non-ANSI header (list_of_ports): port names, port expressions
      -- `.x(e)` and `{a, b}`, and empty ports
      let nonAnsi ← do
        match ← peek, ← peekN 1 with
        | .ident n, .op "," | .ident n, .op ")" => pure !(← isTypeName n)
        | .op ".", .ident _ => pure ((← peekN 2) == .op "(")
        | .op "{", _ | .op ",", _ => pure true
        | _, _ => pure false
      if nonAnsi then
        ansi := false
        ports ← top% sepBy1 nonAnsiPort ","
      else
        ports ← top% sepBy1 (do let _ ← top% attrs; ansiPort) ","
    expectOp ")"
  expectOp ";"
  let outer := (← get).inProgram
  modify fun s => { s with inProgram := kind == .program }
  let items ← top% itemsUntil (fun t => t == .kw endKw)
  modify fun s => { s with inProgram := outer }
  if let .error e := checkTimeunits items then throw e
  expectKw endKw
  optEndLabel
  return { pos := p, kind, name, imports, params, ansi, ports, items, lifetime, implicitNet,
           timescale }

/-- The kind of a module item that is not a `package_item` (A.1.11), and
so is allowed neither in a package nor in the compilation unit (A.1.2):
only declarations, subroutines, DPI imports and exports, classes, and
sequence, property and `let` declarations are. -/
def notPackageItem? : Item Pos → Option String
  | .portDecl .. => some "a port declaration"
  | .contAssign .. => some "a continuous assignment"
  | .initial _ => some "an initial procedure"
  | .final _ => some "a final procedure"
  | .always k _ => some (match k with
    | .always => "an always procedure"
    | .always_comb => "an always_comb procedure"
    | .always_latch => "an always_latch procedure"
    | .always_ff => "an always_ff procedure")
  | .inst _ m _ _ => some s!"an instantiation of '{m}'"
  | .genRegion _ => some "a generate region"
  | .genFor .. | .genIf .. | .genCase .. | .genBlock _ => some "a generate construct"
  | .elabTask n _ => some s!"the elaboration system task {n}"
  | .assertion .. => some "an assertion"
  | .concurrent _ => some "a concurrent assertion"
  | .defaultClocking _ | .clocking .. => some "a clocking declaration"
  | .defaultDisable _ => some "a default disable iff declaration"
  | .modport .. => some "a modport declaration"
  | .decl (.genvar _) => some "a genvar declaration"
  | .gate _ k .. => some s!"a gate instance ('{k}')"
  | .udpInst _ u .. => some s!"an instance of the primitive '{u}'"
  | .defparam .. => some "a defparam statement"
  | _ => none

/-- A `package_item` (A.1.11) in `what`: a package, or the compilation
unit (A.1.2). -/
def packageItem (what : String) : P (List (Item Pos)) := do
  let p ← curPos
  let spec := (← peek) == .kw "specparam"
  let is ← top% item
  if spec then failAt p s!"a specparam declaration is not allowed in {what} (A.1.11)"
  for i in is do
    if let some k := notPackageItem? i then
      failAt p s!"{k} is not allowed in {what}, only in a design element (A.1.2, A.1.11)"
    -- a bind directive is a `description` (A.1.2), not a `package_item`
    if i matches .bind .. then
      failAt p s!"a bind directive is not allowed in {what} (A.1.11, 23.11)"
  return is

/-- `package_item`s up to a token for which `stop` holds. -/
def packageItemsUntil (rem lvl : Nat) (what : String) (stop : Tok → Bool) : P (List (Item Pos)) := do
  if stop (← peek) || (← peek) == .eof then return []
  let is ← packageItem what
  return is ++ (← rc% packageItemsUntil what stop)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

def packageDecl : P (Package Pos) := do
  let p ← curPos
  let timescale ← curTimescale
  expectKw "package"
  let lifetime ← if ← acceptKw "static" then pure (some Lifetime.static) else
    if ← acceptKw "automatic" then pure (some Lifetime.automatic) else pure none
  let name ← ident
  expectOp ";"
  let items ← top% packageItemsUntil "a package" (fun t => t == .kw "endpackage")
  if let .error e := checkTimeunits items then throw e
  expectKw "endpackage"
  optEndLabel
  return { pos := p, name, items, lifetime, timescale }

/-- Run the parser `m` of a design element (3.2): `` `resetall ``,
`` `default_nettype ``, `` `begin_keywords `` and `` `end_keywords `` are
not allowed between its first and its last token (22.3, 22.8, 22.14). -/
def designElement (m : P α) : P α := do
  let i ← (·.pos) <$> get
  let r ← m
  let s ← get
  for k in [i + 1:s.pos] do
    if let some (d, p) := s.toks[k]?.bind (·.directive) then
      let clause := match d with
        | "resetall" => "22.3" | "default_nettype" => "22.8" | _ => "22.14"
      failAt p s!"`{d} inside a design element ({clause})"
  return r

def descriptions (rem lvl : Nat) : P (SourceText Pos) := do
  let _ ← rc% attrs
  match ← peek with
  | .eof => return []
  | .kw "interface" =>
    if (← peekN 1) == .kw "class" then
      let is ← rc% item
      return is.map .item ++ (← rc% descriptions)
    let m ← designElement moduleDecl
    return .module m :: (← rc% descriptions)
  | .kw "module" | .kw "macromodule" | .kw "program" =>
    let m ← designElement moduleDecl
    return .module m :: (← rc% descriptions)
  | .kw "package" =>
    let p ← designElement packageDecl
    return .package p :: (← rc% descriptions)
  | .kw k =>
    if k == "primitive" then
      let u ← designElement udpDecl
      return .item (.udp u) :: (← rc% descriptions)
    if ["checker", "config", "library"].contains k then
      fail s!"unsupported construct '{k}'"
    -- `bind_directive` (A.1.2)
    if k == "bind" then
      let p ← curPos
      advance
      return .item (← bindDirective p) :: (← rc% descriptions)
    let is ← packageItem "the compilation unit"
    return is.map .item ++ (← rc% descriptions)
  | _ =>
    let is ← packageItem "the compilation unit"
    return is.map .item ++ (← rc% descriptions)
termination_by (rem, lvl)
decreasing_by all_goals (simp_wf; omega)

end Parser

/-! ### Out-of-block method declarations (8.24) -/

namespace OutOfBlock

/-- The return type of an out-of-block declaration of a method of class
`c`, with the class scope `c::` of a type of the class removed. -/
def unscope (c : String) : DataType Pos → DataType Pos
  | .named (some s) n ps ds => if s == c then .named none n ps ds else .named (some s) n ps ds
  | t => t

/-- A data type without a signing that is the default (6.11.3): `bit
unsigned` is `bit`, `int signed` is `int`. -/
def normSigning : DataType Pos → DataType Pos
  | .vec k (some .unsigned) ds => .vec k none ds
  | .atom k (some s) =>
    if (s == .signed) == (k != .time) then .atom k none else .atom k (some s)
  | t => t

def portText (p : TfPort Pos) : String :=
  s!"{if p.isConst then "const " else ""}{Show.dir p.dir} {Show.dataType (normSigning p.dt)} {p.d.name} {Show.dims p.d.udims}"

/-- Attach the out-of-block declaration `f` of method `m` to class `cd`,
replacing its `extern` prototype: the declaration matches the prototype
exactly, except that default argument values may be omitted (8.24). -/
def attach (cd : ClassDecl Pos) (m : String) (f : Subroutine Pos) : Except String (ClassDecl Pos) := do
  let pfx := s!"{f.ann}: syntax error: "
  let some j := cd.items.findIdx? (fun | .method q h => q.isExtern && h.name == m | _ => false) |
    if cd.items.any (fun | .method _ h => h.name == m | _ => false) then
      throw (pfx ++ s!"method '{m}' of class '{cd.name}' already has a body: more than one out-of-block declaration, or no 'extern' prototype (8.24)")
    else throw (pfx ++ s!"class '{cd.name}' has no 'extern' prototype of method '{m}' (8.24)")
  let .method q h := cd.items[j]! | throw "internal error"
  if h.isTask != f.isTask then
    throw (pfx ++ s!"the out-of-block declaration of '{cd.name}::{m}' and its prototype are not both tasks or both functions (8.24)")
  if !h.isTask && Show.dataType (normSigning (unscope cd.name f.ret)) != Show.dataType (normSigning h.ret) then
    throw (pfx ++ s!"the return type of the out-of-block declaration of '{cd.name}::{m}' does not match its prototype (8.24)")
  if f.ports.length != h.ports.length || (f.ports.zip h.ports).any (fun (a, b) => portText a != portText b) then
    throw (pfx ++ s!"the arguments of the out-of-block declaration of '{cd.name}::{m}' do not match its prototype (8.24)")
  for (a, b) in f.ports.zip h.ports do
    if let some d := a.d.init then
      unless (b.d.init.map Show.expr) == some (Show.expr d) do
        throw (pfx ++ s!"the default value of argument '{a.d.name}' of '{cd.name}::{m}' differs from its prototype (8.24)")
  let body := { f with name := m, ret := h.ret, ports := h.ports }
  return { cd with items := cd.items.set j (.method { q with isExtern := false } body) }

mutual
/-- Move the out-of-block method declarations of a list of items into the
preceding class declarations of the same scope (8.24). -/
def items (is : List (Item Pos)) : Except String (List (Item Pos)) := do
  let mut out : Array (Item Pos) := #[]
  for _h : it in is do
    match _hit : it with
    | .subroutine f =>
      if f.name.startsWith "constraint " then
        let cn := (f.name.drop 11).toString
        let (c, n) := match cn.splitOn "::" with
          | [c, n] => (c, n)
          | _ => (cn, "")
        let some i := out.findIdx? (fun | .classDecl cd => cd.name == c | _ => false) |
          throw s!"{f.ann}: syntax error: out-of-block constraint '{cn}' without a preceding declaration of class '{c}' in the same scope (18.5.1)"
        let .classDecl cd := out[i]! | throw "internal error"
        let some j := cd.items.findIdx? (fun | .constraint _ k (some _) _ => k == n | _ => false) |
          throw s!"{f.ann}: syntax error: class '{c}' has no constraint prototype '{n}', or it already has a body (18.5.1)"
        let q := match cd.items[j]! with | .constraint q _ _ _ => q | _ => {}
        let body := match f.body with
          | [.expr b _] => ((ConstraintItem.decodeBlock? b).map (·.2)).getD []
          | _ => []
        out := out.set! i (.classDecl { cd with items := cd.items.set j (.constraint q n none body) })
        continue
      match f.name.splitOn "::" with
      | [c, m] =>
        let some i := out.findIdx? (fun | .classDecl cd => cd.name == c | _ => false) |
          throw s!"{f.ann}: syntax error: out-of-block declaration of '{f.name}' without a preceding declaration of class '{c}' in the same scope (8.24)"
        let .classDecl cd := out[i]! | throw "internal error"
        out := out.set! i (.classDecl (← attach cd m f))
      | _ => out := out.push it
    | .genRegion xs => out := out.push (.genRegion (← items xs))
    | .genBlock b => out := out.push (.genBlock (← block b))
    | .genIf c t e =>
      let t' ← block t
      let e' ← match _he : e with
        | none => pure none
        | some b => pure (some (← block b))
      out := out.push (.genIf c t' e')
    | .genFor d v i c st b => out := out.push (.genFor d v i c st (← block b))
    | .genCase e cs =>
      out := out.push (.genCase e (← cs.attach.mapM fun ⟨gc, _hgc⟩ =>
        match _hg : gc with
        | .mk ls b => do pure (.mk ls (← block b))))
    | _ => out := out.push it
  for it in out do
    if let .classDecl cd := it then
      for ci in cd.items do
        if let .method q h := ci then
          if q.isExtern then
            throw s!"{h.ann}: syntax error: 'extern' method '{cd.name}::{h.name}' has no out-of-block declaration (8.24)"
        -- an explicit `extern` constraint prototype needs a definition; an
        -- implicit one is an empty constraint (18.5.1)
        if let .constraint _ n (some true) _ := ci then
          throw s!"{cd.pos}: syntax error: 'extern' constraint '{cd.name}::{n}' has no out-of-block declaration (18.5.1)"
  return out.toList
termination_by sizeOf is
decreasing_by
  all_goals
    have hm := List.sizeOf_lt_of_mem _h
    subst _hit
    try subst _he
    try (have := List.sizeOf_lt_of_mem _hgc; subst _hg)
    simp_wf
    simp only [Item.genRegion.sizeOf_spec, Item.genBlock.sizeOf_spec, Item.genIf.sizeOf_spec,
      Item.genFor.sizeOf_spec, Item.genCase.sizeOf_spec, GenCaseItem.mk.sizeOf_spec,
      Option.some.sizeOf_spec] at *
    omega

def block : GenBlock Pos → Except String (GenBlock Pos)
  | .mk n is => return .mk n (← items is)
termination_by b => sizeOf b
end

/-- The out-of-block declarations of a source text (8.24): in modules,
packages, and the compilation unit. -/
def sourceText (src : SourceText Pos) : Except String (SourceText Pos) := do
  let unitItems := src.filterMap fun | .item i => some i | _ => none
  let merged ← items unitItems
  -- the compilation-unit items keep their places among the design units;
  -- the out-of-block declarations disappear
  let mut rest := merged
  let mut out : Array (Description Pos) := #[]
  for d in src do
    match d with
    | .item (.subroutine f) =>
      if (f.name.splitOn "::").length == 2 then continue  -- also `constraint C::c`
      match rest with
      | x :: xs => out := out.push (Description.item x); rest := xs
      | [] => pure ()
    | .item _ =>
      match rest with
      | x :: xs => out := out.push (Description.item x); rest := xs
      | [] => pure ()
    | .module m => out := out.push (.module { m with items := ← items m.items })
    | .package p => out := out.push (.package { p with items := ← items p.items })
  return out.toList

end OutOfBlock

/-- Parse a token stream into a parse tree. -/
def parseTokens (toks : Array Token) (typeNames : List String := []) :
    Except String (SourceText Pos) := do
  let src ← (top% Parser.descriptions).run' { toks, typeNames }
  -- the compilation unit is a time scope (3.14.2.2)
  Parser.checkTimeunits (src.filterMap fun | .item i => some i | _ => none)
  OutOfBlock.sourceText src

/-- Parse a constant expression or a simple type given as text, e.g. the
value of a parameter override on the command line. -/
def parseArgument (src : String) (file : String := "") (std : Standard := .sv2023) :
    Except String (Expr Pos) := do
  let toks ← lex src file std
  (do
    let e ← top% Parser.argument
    unless (← Parser.peek) == Tok.eof do Parser.fail "expected end of expression"
    return e).run' { toks }

/-- Lex and parse SystemVerilog source text named `file`. -/
def parse (src : String) (file : String := "") (std : Standard := .sv2023)
    (typeNames : List String := []) : Except String (SourceText Pos) := do
  parseTokens (← lex src file std) typeNames

end SV
