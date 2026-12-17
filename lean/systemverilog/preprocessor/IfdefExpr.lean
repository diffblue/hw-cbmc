/-
  `ifdef` macro expressions (IEEE 1800-2023 22.6, Syntax 22-5).

  ifdef_condition ::= text_macro_identifier | ( ifdef_macro_expression )
  ifdef_macro_expression ::=
      text_macro_identifier
    | ifdef_macro_expression binary_logical_operator ifdef_macro_expression
    | ! ifdef_macro_expression
    | ( ifdef_macro_expression )
  binary_logical_operator ::= && | || | -> | <->
-/

namespace SV.PP

/-- Abstract syntax of an `ifdef_macro_expression` (22.6). -/
inductive IfdefExpr where
  | name (s : String)
  | not (e : IfdefExpr)
  | and (a b : IfdefExpr)
  | or (a b : IfdefExpr)
  | imp (a b : IfdefExpr)
  | iff (a b : IfdefExpr)
  deriving Repr, Inhabited

/-- Evaluate: identifiers are replaced by 1 if they name a currently
defined text macro and 0 otherwise, then the expression is resolved
according to 11.8 (22.6). -/
def IfdefExpr.eval (defined : String → Bool) : IfdefExpr → Bool
  | .name s => defined s
  | .not e => !e.eval defined
  | .and a b => a.eval defined && b.eval defined
  | .or a b => a.eval defined || b.eval defined
  | .imp a b => !a.eval defined || b.eval defined
  | .iff a b => a.eval defined == b.eval defined

private inductive ETok where
  | id (s : String) | lp | rp | bang | andand | oror | imp | iff
  deriving BEq, Inhabited

private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'
private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'

private def tokenize (cs : List Char) (acc : Array ETok) :
    Except String (Array ETok) :=
  match cs with
  | [] => .ok acc
  | '&' :: '&' :: r => tokenize r (acc.push .andand)
  | '|' :: '|' :: r => tokenize r (acc.push .oror)
  | '-' :: '>' :: r => tokenize r (acc.push .imp)
  | '<' :: '-' :: '>' :: r => tokenize r (acc.push .iff)
  | '\\' :: r =>
    -- escaped identifier (5.6.1); `\foo` denotes the same name as `foo`
    let n := r.takeWhile (fun c => !isWs c)
    if n.isEmpty then .error "empty escaped identifier"
    else tokenize (r.drop n.length) (acc.push (.id (String.ofList n)))
  | c :: rest =>
    if isWs c then tokenize rest acc
    else if c == '(' then tokenize rest (acc.push .lp)
    else if c == ')' then tokenize rest (acc.push .rp)
    else if c == '!' then tokenize rest (acc.push .bang)
    else if isIdStart c then
      -- `c` is an identifier character too
      let n := rest.takeWhile isIdChar
      tokenize (rest.drop n.length) (acc.push (.id (String.ofList (c :: n))))
    else .error s!"unexpected character '{c}' in `ifdef expression"
termination_by cs.length
decreasing_by all_goals first | omega | (simp_all; omega) | simp_all

/-- The rest of the tokens after a parse: no longer than the input. -/
private abbrev Rest (ts : List ETok) := { r : List ETok // r.length ≤ ts.length }

/-! The recursive descent below is well founded on `6 * length + rank`,
where the rank orders the functions that do not consume a token before
calling another one: `pImp` 5, `pOr` 4, `pOrRest` 3, `pAnd` 2,
`pAndRest` 1, `pUnary` 0. -/

mutual
/-- `->` and `<->` have the lowest precedence and are right associative
(11.3.2). -/
private def pImp (ts : List ETok) : Except String (IfdefExpr × Rest ts) := do
  let (a, ⟨r, hr⟩) ← pOr ts
  match h : r with
  | .imp :: r' =>
    let (b, ⟨r'', h''⟩) ← pImp r'
    return (.imp a b, ⟨r'', by first | omega | (simp_all; omega) | simp_all⟩)
  | .iff :: r' =>
    let (b, ⟨r'', h''⟩) ← pImp r'
    return (.iff a b, ⟨r'', by first | omega | (simp_all; omega) | simp_all⟩)
  | _ => return (a, ⟨r, hr⟩)
termination_by 6 * ts.length + 5
decreasing_by all_goals first | omega | (simp_all; omega) | simp_all

private def pOr (ts : List ETok) : Except String (IfdefExpr × Rest ts) := do
  let (a, ⟨r, hr⟩) ← pAnd ts
  let (e, ⟨r', h'⟩) ← pOrRest a r
  return (e, ⟨r', by omega⟩)
termination_by 6 * ts.length + 4
decreasing_by all_goals first | omega | (simp_all; omega) | simp_all

/-- `a || ...`: the operands after the first, left associative. -/
private def pOrRest (a : IfdefExpr) (ts : List ETok) :
    Except String (IfdefExpr × Rest ts) := do
  match h : ts with
  | .oror :: r =>
    let (b, ⟨r', h'⟩) ← pAnd r
    let (e, ⟨r'', h''⟩) ← pOrRest (.or a b) r'
    return (e, ⟨r'', by first | omega | (simp_all; omega) | simp_all⟩)
  | _ => return (a, ⟨ts, by first | omega | (simp_all; omega) | simp_all⟩)
termination_by 6 * ts.length + 3
decreasing_by all_goals first | omega | (simp_all; omega) | simp_all

private def pAnd (ts : List ETok) : Except String (IfdefExpr × Rest ts) := do
  let (a, ⟨r, hr⟩) ← pUnary ts
  let (e, ⟨r', h'⟩) ← pAndRest a r
  return (e, ⟨r', by omega⟩)
termination_by 6 * ts.length + 2
decreasing_by all_goals first | omega | (simp_all; omega) | simp_all

/-- `a && ...`: the operands after the first, left associative. -/
private def pAndRest (a : IfdefExpr) (ts : List ETok) :
    Except String (IfdefExpr × Rest ts) := do
  match h : ts with
  | .andand :: r =>
    let (b, ⟨r', h'⟩) ← pUnary r
    let (e, ⟨r'', h''⟩) ← pAndRest (.and a b) r'
    return (e, ⟨r'', by first | omega | (simp_all; omega) | simp_all⟩)
  | _ => return (a, ⟨ts, by first | omega | (simp_all; omega) | simp_all⟩)
termination_by 6 * ts.length + 1
decreasing_by all_goals first | omega | (simp_all; omega) | simp_all

private def pUnary (ts : List ETok) : Except String (IfdefExpr × Rest ts) := do
  match h : ts with
  | .bang :: r =>
    let (e, ⟨r', h'⟩) ← pUnary r
    return (.not e, ⟨r', by first | omega | (simp_all; omega) | simp_all⟩)
  | .lp :: r =>
    let (e, ⟨r', h'⟩) ← pImp r
    match hr' : r' with
    | .rp :: r'' => return (e, ⟨r'', by first | omega | (simp_all; omega) | simp_all⟩)
    | _ => throw "expected ')' in `ifdef expression"
  | .id s :: r => return (.name s, ⟨r, by first | omega | (simp_all; omega) | simp_all⟩)
  | _ => throw "expected macro name, '!' or '(' in `ifdef expression"
termination_by 6 * ts.length
decreasing_by all_goals first | omega | (simp_all; omega) | simp_all
end

/-- Parse an `ifdef_macro_expression` given as text (including the
enclosing parentheses). -/
def parseIfdefExpr (s : String) : Except String IfdefExpr := do
  let toks ← tokenize s.toList #[]
  let (e, ⟨rest, _⟩) ← pImp toks.toList
  unless rest.isEmpty do throw "trailing text in `ifdef expression"
  return e

end SV.PP
