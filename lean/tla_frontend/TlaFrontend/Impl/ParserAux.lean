/-
Module: TLA+ parser, non-recursive parts

The functions of `src/tlalang/tla_parser.cpp` that do not parse
expressions: `parse_instance_suffix`, `parse_pattern`, the parameter list
of `parse_definition`, `bounds_from_expressions`, the conditions of
`parse_braces` and `parse_prefix`, and the stop facts of the infix loop.
-/
import TlaFrontend.Impl.ParserPrec

namespace TlaFrontend.Parser

/-- `parse_instance_suffix`: `!Op!Op...` after a name, appended to `acc`.

    while(peek().is_op("!"))
    {
      next();
      const auto &s = peek();
      if(s.kind != tla_tokent::kindt::IDENT)
        unsupported(s, "positional subexpression references");
      next();
      result += "!" + s.text;
    } -/
def instanceSuffix (c : Ctx) (lim : Option Nat) (acc : String) (i : Nat) :
    Res String i :=
  if h : (peekAt c lim i).isOp "!" = true then
    have : i < c.toks.size := peekAt_lt (ne_eof_of_isOp h)
    let s := peekAt c lim (i + 1)
    if s.kind = .ident then
      Res.lift (by omega) (instanceSuffix c lim (acc ++ "!" ++ s.text) (i + 2))
    else .error (unsupErr c s "positional subexpression references")
  else .ok (acc, ⟨i, Nat.le_refl _⟩)
termination_by c.toks.size - i

/-- `parse_instance_suffix` in the monad. -/
def instanceSuffixP (c : Ctx) (lim : Option Nat) : P String :=
  instanceSuffix c lim ""

/-- The identifiers of a tuple pattern `<<a, b>>`, after `<<`. -/
def tupleLoop (c : Ctx) (lim : Option Nat) (acc : Array (SNode c lim))
    (i : Nat) : Res (Array (SNode c lim)) i :=
  let v := peekAt c lim i
  if hk : v.kind = .ident then
    have : i < c.toks.size := peekAt_lt (ne_eof_of_ident hk)
    let acc' := acc.push (mkAt .ident v (peekAt_col (ne_eof_of_ident hk))
      v.text []).1
    if (peekAt c lim (i + 1)).isOp "," then
      Res.lift (by omega) (tupleLoop c lim acc' (i + 2))
    else
      match expectOpAt c lim ">>" (i + 1) with
      | .error e => .error e
      | .ok _ => .ok (acc', ⟨i + 2, by omega⟩)
  else .error (unexpectedErr c v)
termination_by c.toks.size - i

/-- `parse_pattern`: an identifier or a tuple of identifiers; consumes at
least one token. -/
def patternS (c : Ctx) (lim : Option Nat) (i : Nat) :
    Except Err {x : SNode c lim × Nat // i < x.2} :=
  let t := peekAt c lim i
  if hk : t.kind = .ident then
    .ok ⟨((mkAt .ident t (peekAt_col (ne_eof_of_ident hk)) t.text []).1, i + 1),
      Nat.lt_succ_self _⟩
  else if h : t.isOp "<<" = true then
    match tupleLoop c lim #[] (i + 1) with
    | .error e => .error e
    | .ok (vs, ⟨j, hj⟩) =>
      .ok ⟨((mkAt .tuple t (peekAt_col (ne_eof_of_isOp h)) "" vs.toList).1, j),
        by omega⟩
  else .error (unexpectedErr c t)

/-- `parse_pattern` in the monad. -/
def patternP (c : Ctx) (lim : Option Nat) : P (SNode c lim) := fun i =>
  match patternS c lim i with
  | .error e => .error e
  | .ok ⟨(n, j), h⟩ => .ok (n, ⟨j, Nat.le_of_lt h⟩)

/-- The parameter list of `parse_definition`, after `(`, up to and
including `)`.

    while(true)
    {
      const auto &p = peek();
      if(p.is_op("_"))
        unsupported(p, "operator parameters");
      def.parameters.push_back(expect_ident());
      if(peek().is_op("("))
        unsupported(peek(), "operator parameters");
      if(infix_operators().count(peek().text) != 0 && peek().text != ",")
        unsupported(peek(), "operator parameters");
      if(peek().is_op(",")) { next(); continue; }
      expect_op(")");
      break;
    } -/
def paramsLoop (c : Ctx) (lim : Option Nat) (acc : Array String) (i : Nat) :
    Res (Array String) i :=
  let p := peekAt c lim i
  if p.isOp "_" then .error (unsupErr c p "operator parameters")
  else if hk : p.kind = .ident then
    have : i < c.toks.size := peekAt_lt (ne_eof_of_ident hk)
    let u := peekAt c lim (i + 1)
    if u.isOp "(" then .error (unsupErr c u "operator parameters")
    else if (infixPrec u.text).isSome && u.text != "," then
      .error (unsupErr c u "operator parameters")
    else if u.isOp "," then
      Res.lift (by omega) (paramsLoop c lim (acc.push p.text) (i + 2))
    else
      match expectOpAt c lim ")" (i + 1) with
      | .error e => .error e
      | .ok _ => .ok (acc.push p.text, ⟨i + 2, by omega⟩)
  else .error (unexpectedErr c p)
termination_by c.toks.size - i

/-- A bound whose set may still be pending: the location and the pattern. -/
structure PB (c : Ctx) (lim : Option Nat) where
  line : Nat
  col : Nat
  hcol : ColAbove lim col
  pat : SNode c lim

/-- The pending bound of a pattern, at the location of the pattern. -/
def PB.ofNode {c : Ctx} {lim : Option Nat} (n : SNode c lim) : PB c lim :=
  ⟨n.val.line, n.val.column, snode_col n, n⟩

/-- A BOUND node with the pattern and the set, if any. -/
def mkBound {c : Ctx} {lim : Option Nat} (b : PB c lim)
    (set : List (SNode c lim)) : SNode c lim :=
  (mkNode .bound "" (b.pat :: set) b.line b.col b.hcol).1

/-- The pattern check of `bounds_from_expressions`: an identifier without
arguments, or a tuple of such. -/
def isBoundPattern (n : Node) : Bool :=
  (n.kind == .ident && n.operands.isEmpty) ||
    (n.kind == .tuple &&
      n.operands.all fun v => v.kind == .ident && v.operands.isEmpty)

/-- `bounds_from_expressions`: turns the items `x \in S, y, z \in T` of
`[... |-> e]` into BOUND nodes.  `done` are the complete bounds, `pend`
the bounds waiting for their set. -/
def boundsFromItems {c : Ctx} {lim : Option Nat} (done : Array (SNode c lim))
    (pend : Array (PB c lim)) : List (SNode c lim) →
    Except Err (List (SNode c lim))
  | [] =>
    match pend.back? with
    | some b => .error (synErrAt c b.line b.col "syntax error, expected \\in")
    | none => .ok done.toList
  | item :: rest =>
    let n := item.val
    if hk : n.kind = .infix ∧ n.text = "\\in" ∧ n.parenthesized = false then
      let ops := infixOperands item hk.1
      if isBoundPattern ops.1.val then
        let pend' := pend.push ⟨n.line, n.column, snode_col item, ops.1⟩
        boundsFromItems (done ++ pend'.map fun b => mkBound b [ops.2]) #[] rest
      else .error (synErrAt c n.line n.column
        "syntax error, expected a bound variable")
    else if n.kind = .ident ∧ n.operands = [] then
      boundsFromItems done (pend.push ⟨n.line, n.column, snode_col item, item⟩)
        rest
    else .error (synErrAt c n.line n.column
      "syntax error, expected a bound variable")

/-- The filter condition of `parse_braces`: `{x \in S : P}` or
`{<<x, y>> \in S : P}`.

    bool is_filter = first.kind == tla_nodet::kindt::INFIX &&
                     first.text == "\\in" && !first.parenthesized &&
                     (first.operands[0].kind == tla_nodet::kindt::IDENT
                        ? first.operands[0].operands.empty()
                        : (first.operands[0].kind == tla_nodet::kindt::TUPLE &&
                           !first.operands[0].parenthesized));
    // and every element of a TUPLE is an IDENT without operands -/
def isFilter (n : Node) : Bool :=
  n.kind == .infix && n.text == "\\in" && !n.parenthesized &&
    match n.operands with
    | a :: _ =>
      if a.kind == .ident then a.operands.isEmpty
      else a.kind == .tuple && !a.parenthesized &&
        a.operands.all fun v => v.kind == .ident && v.operands.isEmpty
    | [] => false

/-- A filter `{x \in S : P}` starts with an infix node. -/
theorem isFilter_infix {n : Node} (h : isFilter n = true) :
    n.kind = .infix := by
  simp only [isFilter, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

/-- `prefix_ops` of `parse_prefix`: the canonical text of a prefix
operator token. -/
def prefixCanon (t : Token) : Option String :=
  if t.isOp "~" then some "~"
  else if t.isOp "-" then some "-."
  else if t.isOp "[]" then some "[]"
  else if t.isOp "<>" then some "<>"
  else if t.isKeyword "ENABLED" then some "ENABLED"
  else if t.isKeyword "UNCHANGED" then some "UNCHANGED"
  else if t.isKeyword "SUBSET" then some "SUBSET"
  else if t.isKeyword "UNION" then some "UNION"
  else if t.isKeyword "DOMAIN" then some "DOMAIN"
  else none

/-- A prefix operator token is not end-of-file, and its canonical text has a precedence. -/
theorem prefixCanon_spec {t : Token} {canon : String}
    (h : prefixCanon t = some canon) :
    t.kind ≠ .endOfFile ∧ (prefixPrec canon).isSome := by
  unfold prefixCanon at h
  split at h
  · rename_i hh; cases h; exact ⟨ne_eof_of_isOp hh, rfl⟩
  split at h
  · rename_i hh; cases h; exact ⟨ne_eof_of_isOp hh, rfl⟩
  split at h
  · rename_i hh; cases h; exact ⟨ne_eof_of_isOp hh, rfl⟩
  split at h
  · rename_i hh; cases h; exact ⟨ne_eof_of_isOp hh, rfl⟩
  split at h
  · rename_i hh; cases h; exact ⟨ne_eof_of_isKeyword hh, rfl⟩
  split at h
  · rename_i hh; cases h; exact ⟨ne_eof_of_isKeyword hh, rfl⟩
  split at h
  · rename_i hh; cases h; exact ⟨ne_eof_of_isKeyword hh, rfl⟩
  split at h
  · rename_i hh; cases h; exact ⟨ne_eof_of_isKeyword hh, rfl⟩
  split at h
  · rename_i hh; cases h; exact ⟨ne_eof_of_isKeyword hh, rfl⟩
  cases h

/-! ## Postconditions of the precedence functions -/

/-- `parse_expr_result(m)` stops at a token it would not consume, and its
operator has `low ≥ m`. -/
def ExprPost (c : Ctx) (lim : Option Nat) (m : Nat) (r : R c lim) (j : Nat) :
    Prop :=
  ¬InfixGe m (peekAt c lim j) ∧ MinOK m r

/-- `parse_prefix(min_prec)` stops at a token that the infix loop may
consume only if the precedence discipline allows it, and its infix operator
(that of a labelled expression) has `low ≥ min_prec`. -/
def PrefixPost (c : Ctx) (lim : Option Nat) (m : Nat) (r : R c lim) (j : Nat) :
    Prop :=
  LeftStopT r (peekAt c lim j) ∧ MinOK m r

/-- A result whose range is that of a prefix operator satisfies `MinOK`
for every bound. -/
theorem minOK_of_pre {c : Ctx} {lim : Option Nat} {r : R c lim} (m : Nat)
    (h : ∀ l h op, r.rng = some (l, h, op) → r.node.val.kind = .pre) :
    MinOK m r := by
  intro l hh op hr hk
  have := h l hh op hr
  rw [this] at hk
  exact NodeKind.noConfusion hk

/-- A result without a range satisfies `MinOK` for every bound. -/
theorem minOK_of_none {c : Ctx} {lim : Option Nat} {r : R c lim} (m : Nat)
    (h : r.rng = none) : MinOK m r := by
  intro l hh op hr
  rw [h] at hr
  cases hr

/-- A token that is no infix operator at all is not consumed by any infix
loop. -/
theorem not_infixGe_of_zero {m : Nat} {t : Token} (h : ¬InfixGe 0 t) :
    ¬InfixGe m t := fun ⟨hk, p, hp, _⟩ => h ⟨hk, p, hp, Nat.zero_le _⟩

/-- Every result stops before a token that is no infix operator. -/
theorem leftStop_of_zero {c : Ctx} {lim : Option Nat} {r : R c lim}
    {t : Token} (h : ¬InfixGe 0 t) : LeftStopT r t :=
  ⟨fun _ _ _ _ => not_infixGe_of_zero h, fun _ _ => h⟩

/-- The error of a label whose removal would change the parse. -/
def labelErr (c : Ctx) (label : Token) : Err :=
  synErr c label ("syntax error, removing label `" ++ label.text ++
    "' would change the parse; use parentheses")

/-- The check of a labelled expression `body` (parsed with
`parse_expr_result(0)`) in `parse_prefix(min_prec)`:

    if(
      body.has_range && body.node.kind == tla_nodet::kindt::INFIX &&
      body.low < min_prec)
    {
      if(body.op != "\\X" && !nested)
        error(label, ...);
      body.node.parenthesized = true;
      body.has_range = false;
    }
    return body; -/
def labelR {c : Ctx} {lim : Option Nat} (label : Token) (nested : Bool)
    (m : Nat) (body : R c lim) : Except Err {r : R c lim // MinOK m r} :=
  match hr : body.rng with
  | some (l, _, op) =>
    if hk : body.node.val.kind = .infix ∧ l < m then
      if op != "\\X" && !nested then .error (labelErr c label)
      else
        let n := setParen body.node
        .ok ⟨⟨n.1, none, n.2⟩, minOK_of_none m rfl⟩
    else
      .ok ⟨body, fun l' h' op' he hk' => by
        rw [hr] at he
        cases he
        exact Classical.byContradiction fun hc => hk ⟨hk', by omega⟩⟩
  | none => .ok ⟨body, minOK_of_none m hr⟩

/-- The stop fact after `left op right`, from the stop fact of `right`. -/
theorem mkInfixR_stop {c : Ctx} {lim : Option Nat} (left : R c lim)
    (t : Token) (p : Prec) (hp : infixPrec t.text = some p)
    (hk : t.kind = .op) (hconf : ConflictOK left t p) (hst : LeftStopT left t)
    (right : R c lim) (hmin : MinOK (p.high + 1) right) (u : Token)
    (hu : ¬InfixGe (p.high + 1) u) :
    LeftStopT (mkInfixR left t p hp hk hconf hst right hmin) u := by
  rw [LeftStopT, mkInfixR_rng]
  refine ⟨fun l h op he => ?_, fun he => absurd he (by simp)⟩
  cases he
  exact hu

/-- The operator of `left op right` has `low ≥ min_prec`. -/
theorem mkInfixR_min {c : Ctx} {lim : Option Nat} (left : R c lim)
    (t : Token) (p : Prec) (hp : infixPrec t.text = some p)
    (hk : t.kind = .op) (hconf : ConflictOK left t p) (hst : LeftStopT left t)
    (right : R c lim) (hmin : MinOK (p.high + 1) right) (m : Nat)
    (hlow : ¬p.low < m) :
    MinOK m (mkInfixR left t p hp hk hconf hst right hmin) := by
  intro l h op he _
  rw [mkInfixR_rng] at he
  cases he
  omega

/-- The stop fact of a result with the range of `p`, from the stop fact of its last operand. -/
theorem stop_of_rng {c : Ctx} {lim : Option Nat} {r : R c lim} {p : Prec}
    {o : String} (hr : r.rng = some (p.low, p.high, o)) {u : Token}
    (hu : ¬InfixGe (p.high + 1) u) : LeftStopT r u := by
  rw [LeftStopT, hr]
  refine ⟨fun l h op he => ?_, fun he => absurd he (by simp)⟩
  cases he
  exact hu

/-- A result with the range of `p` satisfies `MinOK m` if `p.low ≥ m`. -/
theorem min_of_rng {c : Ctx} {lim : Option Nat} {r : R c lim} {p : Prec}
    {o : String} (hr : r.rng = some (p.low, p.high, o)) {m : Nat}
    (hlow : ¬p.low < m) : MinOK m r := by
  intro l h op he _
  rw [hr] at he
  cases he
  omega

/-- A token that is no operator is not consumed by the infix loop. -/
theorem not_infixGe_of_kind {m : Nat} {t : Token} (h : ¬t.kind = .op) :
    ¬InfixGe m t := fun h' => h h'.1

/-- A token that is no infix operator is not consumed by the infix loop. -/
theorem not_infixGe_of_none {m : Nat} {t : Token}
    (h : infixPrec t.text = none) : ¬InfixGe m t := by
  intro ⟨_, p, hp, _⟩
  rw [h] at hp
  cases hp

/-- An infix operator below `m` is not consumed by the infix loop at `m`. -/
theorem not_infixGe_of_low {m : Nat} {t : Token} {p : Prec}
    (h : infixPrec t.text = some p) (hl : p.low < m) : ¬InfixGe m t := by
  intro ⟨_, p', hp', hm⟩
  rw [h] at hp'
  cases hp'
  omega

end TlaFrontend.Parser
