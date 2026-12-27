/-
Module: TLA+ parser, expressions

The recursive part of `src/tlalang/tla_parser.cpp`: `parse_expr_result`,
`parse_prefix`, `parse_postfix`, `parse_primary`, `parse_bullets` and the
constructs below `parse_primary`, plus `parse_definition` (used by LET).
Each function cites the C++ function it implements.

Every function takes the context `c`, the remaining depth budget `d`
(`max_depth - depth`) and the innermost bullet column `lim`.  The four
functions with a `depth_guardt` (`parse_expr_result`, `parse_prefix`,
`parse_primary`, `parse_subscript`) fail with "expression nested too
deeply" when the budget is exhausted and call their callees with
`d - 1`.  Loops are written as
recursive functions of the token index.

Termination is by the lexicographic measure

    (d, rank, number of remaining tokens)

where `rank` orders the functions that call each other with the same
budget; a loop calls itself after consuming a token, as do
`parse_action_subscript` → `parse_subscript`.  Every cycle of calls passes
a depth guard; the cycle `parse_angle` → `parse_action_subscript` →
`parse_subscript` → `parse_angle` passes the guard of `parse_subscript`.
There is no fuel: the parser is total by construction.

The functions `exprR` and `prefixR` return, besides the node, facts about
the token at which they stop (`ExprPost`, `PrefixPost`), and `primaryR`
that its node is no bare operator; with these, the node constructors of
`ParserPrec.lean` prove the precedence invariant.  A label `l :: e` is
parsed in `prefixR`; `labelR` checks that it does not change the parse.
-/
import TlaFrontend.Impl.ParserAux

namespace TlaFrontend.Parser

set_option maxHeartbeats 4000000 in
mutual

/-- `parse_expr_result(min_prec)`: precedence climbing.

    depth_guardt guard(*this);
    auto left = parse_prefix();
    while(true) { ... } -/
def exprR (c : Ctx) (d : Nat) (lim : Option Nat) (m : Nat) (i : Nat) :
    Except Err {x : R c lim × Nat // i ≤ x.2 ∧ ExprPost c lim m x.1 x.2} :=
  match d with
  | 0 => .error (depthErr c (peekAt c lim i))
  | d + 1 =>
    match prefixR c d lim m i with
    | .error e => .error e
    | .ok ⟨(left, j), hj, hpost⟩ =>
      match exprLoop c d lim m left j hpost.1 hpost.2 with
      | .error e => .error e
      | .ok ⟨(r, k), hk, hpost'⟩ => .ok ⟨(r, k), Nat.le_trans hj hk, hpost'⟩
termination_by (d, 0, 0)

/-- The loop of `parse_expr_result`:

    const auto &t = peek();
    if(t.kind != tla_tokent::kindt::OP) break;
    auto it = infix_operators().find(t.text);
    if(it == infix_operators().end()) break;
    const auto &prec = it->second;
    if(prec.low < min_prec) break;
    ... conflict check ...
    const tla_tokent op_token = t;
    next();
    auto right = parse_expr_result(prec.high + 1);
    ... flatten or new INFIX node ... -/
def exprLoop (c : Ctx) (d : Nat) (lim : Option Nat) (m : Nat) (left : R c lim)
    (i : Nat) (hst : LeftStopT left (peekAt c lim i)) (hmin : MinOK m left) :
    Except Err {x : R c lim × Nat // i ≤ x.2 ∧ ExprPost c lim m x.1 x.2} :=
  let t := peekAt c lim i
  if hk : t.kind = .op then
    match hp : infixPrec t.text with
    | none => .ok ⟨(left, i), Nat.le_refl _, not_infixGe_of_none hp, hmin⟩
    | some p =>
      if hlow : p.low < m then
        .ok ⟨(left, i), Nat.le_refl _, not_infixGe_of_low hp hlow, hmin⟩
      else
        match hc : conflictErr left t p with
        | some e => .error e
        | none =>
          have hlt : i < c.toks.size := peekAt_lt (by rw [hk]; decide)
          if hm : mergeable left t = true then
            -- a flattened chain: collect the operands
            match flatLoop c d lim t.text p #[] i hk with
            | .error e => .error e
            | .ok ⟨(rs, j), hj, hstop⟩ =>
              have hj : i < j := hj
              let new := mkMergeR left t p hp hm rs.toList
              match exprLoop c d lim m new j
                  (stop_of_rng (mkMergeR_rng left t p hp hm _) hstop)
                  (min_of_rng (mkMergeR_rng left t p hp hm _) hlow) with
              | .error e => .error e
              | .ok ⟨(r, k), hk', hpost'⟩ => .ok ⟨(r, k), by omega, hpost'⟩
          else
          match exprR c d lim (p.high + 1) (i + 1) with
          | .error e => .error e
          | .ok ⟨(right, j), hj, hpost⟩ =>
            let new := mkInfixR left t p hp hk (conflictOK_of hc) hst right
              hpost.2
            match exprLoop c d lim m new j
                (mkInfixR_stop left t p hp hk _ hst right hpost.2 _ hpost.1)
                (mkInfixR_min left t p hp hk _ hst right hpost.2 m hlow) with
            | .error e => .error e
            | .ok ⟨(r, k), hk', hpost'⟩ => .ok ⟨(r, k), by omega, hpost'⟩
  else .ok ⟨(left, i), Nat.le_refl _, not_infixGe_of_kind hk, hmin⟩
termination_by (d, 2, c.toks.size - i)

/-- The loop of `parse_expr_result` for a flattened chain `op r1 op r2 ...`
of one of `/\`, `\/`, `\X` (at the operator `op`): the loop merges every
further `op` into the same node, since the conflict check passes for an
associative operator with itself.  The operands are collected in an array
(the C++ appends them to the node). -/
def flatLoop (c : Ctx) (d : Nat) (lim : Option Nat) (op : String) (p : Prec)
    (acc : Array (ASNode c lim p.high)) (i : Nat)
    (hcur : (peekAt c lim i).kind = .op) :
    Except Err {x : Array (ASNode c lim p.high) × Nat //
      i < x.2 ∧ ¬InfixGe (p.high + 1) (peekAt c lim x.2)} :=
  have hlt : i < c.toks.size := peekAt_lt (by rw [hcur]; decide)
  match exprR c d lim (p.high + 1) (i + 1) with
  | .error e => .error e
  | .ok ⟨(right, j), hj, hpost⟩ =>
    let acc' := acc.push ⟨right.node, above_of_min hpost.2⟩
    if hu : (peekAt c lim j).kind = .op ∧ (peekAt c lim j).text = op then
      match flatLoop c d lim op p acc' j hu.1 with
      | .error e => .error e
      | .ok ⟨(rs, k), hk, hstop⟩ => .ok ⟨(rs, k), by omega, hstop⟩
    else .ok ⟨(acc', j), by omega, hpost.1⟩
termination_by (d, 1, c.toks.size - i)

/-- `parse_prefix(min_prec)`: bullets, prefix operators, a label `l :: e`
(the expression `e` is parsed with `parse_expr_result(0)` and checked by
`labelR`), or a primary expression with its postfix operators. -/
def prefixR (c : Ctx) (d : Nat) (lim : Option Nat) (m : Nat) (i : Nat) :
    Except Err {x : R c lim × Nat // i ≤ x.2 ∧ PrefixPost c lim m x.1 x.2} :=
  match d with
  | 0 => .error (depthErr c (peekAt c lim i))
  | d + 1 =>
    let t := peekAt c lim i
    if hb : t.isOp "/\\" = true ∨ t.isOp "\\/" = true then
      have hne : t.kind ≠ .endOfFile := hb.elim ne_eof_of_isOp ne_eof_of_isOp
      match bulletsLoop c d lim t (peekAt_col hne) #[] i hne with
      | .error e => .error e
      | .ok (n, ⟨j, hj⟩) =>
        .ok ⟨(⟨n.1, none, n.2⟩, j), hj,
          ⟨⟨fun _ _ _ h => absurd h (by simp), fun _ hb' => absurd hb' n.2⟩,
            minOK_of_none m rfl⟩⟩
    else
      match hc : prefixCanon t with
      | some canon =>
        have hs := prefixCanon_spec hc
        have hlt : i < c.toks.size := peekAt_lt hs.1
        let pp := (prefixPrec canon).get hs.2
        match exprR c d lim (pp.high + 1) (i + 1) with
        | .error e => .error e
        | .ok ⟨(operand, j), hj, hpost⟩ =>
          .ok ⟨(mkPrefixR t (peekAt_col hs.1) canon pp (Option.some_get _).symm
              operand hpost.2, j), by omega,
            ⟨⟨fun l h op he => by
                simp only [mkPrefixR, Option.some.injEq, Prod.mk.injEq] at he
                obtain ⟨_, rfl, _⟩ := he
                exact hpost.1,
              fun he => by simp [mkPrefixR] at he⟩,
             minOK_of_pre m fun _ _ _ _ => rfl⟩⟩
      | none =>
        if hl : t.kind = .ident ∧
            (peekAt c lim (i + 1)).isOp "::" = true then
          -- a label, which has no meaning for model checking
          have hlt : i + 1 < c.toks.size := peekAt_lt (ne_eof_of_isOp hl.2)
          let nested := (peekAt c lim (i + 2)).kind == .ident &&
            (peekAt c lim (i + 3)).isOp "::"
          match exprR c d lim 0 (i + 2) with
          | .error e => .error e
          | .ok ⟨(body, j), hj, hpost⟩ =>
            match labelR t nested m body with
            | .error e => .error e
            | .ok ⟨r, hmin⟩ =>
              .ok ⟨(r, j), by omega, leftStop_of_zero hpost.1, hmin⟩
        else
          match primaryR c d lim i with
          | .error e => .error e
          | .ok ⟨(n, j0), hj0, ppost⟩ =>
            match postfixLoop c d lim n j0 with
            | .error e => .error e
            | .ok ⟨(r, j), hj, hpf⟩ =>
              .ok ⟨(⟨r, none, by
                  rcases hpf with hnb | ⟨rfl, _⟩
                  · exact hnb
                  · exact ppost⟩, j),
                Nat.le_trans hj0 hj,
                ⟨⟨fun _ _ _ h => absurd h (by simp), fun _ hb' => by
                    rcases hpf with hnb | ⟨rfl, rfl⟩
                    · exact absurd hb' hnb
                    · exact absurd hb' ppost⟩,
                  minOK_of_none m rfl⟩⟩
termination_by (d, 0, 0)

/-- `parse_primary` (its depth guard; the cases are in `primaryMain`).  The
result is no bare operator. -/
def primaryR (c : Ctx) (d : Nat) (lim : Option Nat) (i : Nat) :
    Except Err {x : SNode c lim × Nat // i ≤ x.2 ∧ ¬Bare x.1.val} :=
  match d with
  | 0 => .error (depthErr c (peekAt c lim i))
  | d + 1 =>
    match primaryMain c d lim i with
    | .error e => .error e
    | .ok (n, ⟨j, hj⟩) => .ok ⟨(n.1, j), hj, n.2⟩
termination_by (d, 0, 0)

/-- `parse_expr`. -/
def parseExpr (c : Ctx) (d : Nat) (lim : Option Nat) : P (SNode c lim) :=
  fun i =>
    match exprR c d lim 0 i with
    | .error e => .error e
    | .ok ⟨(r, j), h, _⟩ => .ok (r.node, ⟨j, h⟩)
termination_by (d, 1, 0)

/-- `parse_bullets`, at a bullet:

    next(); // the bullet
    limits.push_back(first.column);
    n.operands.push_back(parse_expr());
    limits.pop_back();
    const auto &t = peek();
    if(t.is_op(first.text.c_str()) && t.column == first.column)
      continue;
    break; -/
def bulletsLoop (c : Ctx) (d : Nat) (lim : Option Nat) (first : Token)
    (hf : ColAbove lim first.column) (acc : Array (SNode c (some first.column)))
    (i : Nat) (hcur : (peekAt c lim i).kind ≠ .endOfFile) : Res (NB c lim) i :=
  have hlt : i < c.toks.size := peekAt_lt hcur
  match parseExpr c d (some first.column) (i + 1) with
  | .error e => .error e
  | .ok (item, ⟨j, hj⟩) =>
    let acc' := acc.push item
    if h : (peekAt c lim j).isOp first.text = true ∧
        (peekAt c lim j).column = first.column then
      Res.lift (by omega) (bulletsLoop c d lim first hf acc' j (ne_eof_of_isOp h.1))
    else .ok (mkBullets first hf acc'.toList (by simp [acc']), ⟨j, by omega⟩)
termination_by (d, 2, c.toks.size - i)

/-- `parse_postfix`: `'`, `^+`, `^*`, `^#`, `f[a, b]` and `r.a`.  The result
is no bare operator, or the operand itself with the index unchanged. -/
def postfixLoop (c : Ctx) (d : Nat) (lim : Option Nat) (n : SNode c lim)
    (i : Nat) :
    Except Err {x : SNode c lim × Nat //
      i ≤ x.2 ∧ (¬Bare x.1.val ∨ (x.1 = n ∧ x.2 = i))} :=
  let t := peekAt c lim i
  if h : t.isOp "'" = true ∨ t.isOp "^+" = true ∨ t.isOp "^*" = true ∨
      t.isOp "^#" = true then
    have hne : t.kind ≠ .endOfFile := by
      rcases h with h | h | h | h <;> exact ne_eof_of_isOp h
    have hlt : i < c.toks.size := peekAt_lt hne
    let p := mkAt .post t (peekAt_col hne) t.text [n]
    match postfixLoop c d lim p.1 (i + 1) with
    | .error e => .error e
    | .ok ⟨(r, j), hj, hr⟩ =>
      .ok ⟨(r, j), by omega, Or.inl (hr.elim id fun h => h.1 ▸ p.2)⟩
  else if h : t.isOp "[" = true then
    have hne : t.kind ≠ .endOfFile := ne_eof_of_isOp h
    have hlt : i < c.toks.size := peekAt_lt hne
    match exprsSep c d lim #[] (i + 1) with
    | .error e => .error e
    | .ok (args, ⟨j, hj⟩) =>
      match expectOpAt c lim "]" j with
      | .error e => .error e
      | .ok ⟨hlt2⟩ =>
        let a := mkAt .funApply t (peekAt_col hne) "" (n :: args.toList)
        match postfixLoop c d lim a.1 (j + 1) with
        | .error e => .error e
        | .ok ⟨(r, k), hk, hr⟩ =>
          .ok ⟨(r, k), by omega, Or.inl (hr.elim id fun h => h.1 ▸ a.2)⟩
  else if h : t.isOp "." = true ∧ (peekAt c lim (i + 1)).kind = .ident then
    have hlt : i < c.toks.size := peekAt_lt (ne_eof_of_isOp h.1)
    let f := peekAt c lim (i + 1)
    let a := mkAt .fieldAccess f (peekAt_col (ne_eof_of_ident h.2)) f.text [n]
    match postfixLoop c d lim a.1 (i + 2) with
    | .error e => .error e
    | .ok ⟨(r, k), hk, hr⟩ =>
      .ok ⟨(r, k), by omega, Or.inl (hr.elim id fun h => h.1 ▸ a.2)⟩
  else .ok ⟨(n, i), Nat.le_refl _, Or.inr ⟨rfl, rfl⟩⟩
termination_by (d, 3, c.toks.size - i)

/-- Expressions separated by commas (the loops of `f[a, b]`, `![a, b]`,
`<<a, b>>`), without the closing token. -/
def exprsSep (c : Ctx) (d : Nat) (lim : Option Nat) (acc : Array (SNode c lim))
    (i : Nat) : Res (Array (SNode c lim)) i :=
  match parseExpr c d lim i with
  | .error e => .error e
  | .ok (n, ⟨j, hj⟩) =>
    if h : (peekAt c lim j).isOp "," = true then
      have : j < c.toks.size := peekAt_lt (ne_eof_of_isOp h)
      Res.lift (by omega) (exprsSep c d lim (acc.push n) (j + 1))
    else .ok (acc.push n, ⟨j, hj⟩)
termination_by (d, 2, c.toks.size - i)

/-- `parse_arguments`, after `(`, up to and including `)`. -/
def argsLoop (c : Ctx) (d : Nat) (lim : Option Nat) (acc : Array (SNode c lim))
    (i : Nat) : Res (Array (SNode c lim)) i :=
  let t := peekAt c lim i
  if t.isOp "_" then .error (unsupErr c t "operator arguments")
  else if t.kind == .op && (infixPrec t.text).isSome &&
      ((rawPeek c (i + 1)).isOp "," || (rawPeek c (i + 1)).isOp ")") then
    .error (unsupErr c t "operator arguments")
  else
    match parseExpr c d lim i with
    | .error e => .error e
    | .ok (n, ⟨j, hj⟩) =>
      if h : (peekAt c lim j).isOp "," = true then
        have : j < c.toks.size := peekAt_lt (ne_eof_of_isOp h)
        Res.lift (by omega) (argsLoop c d lim (acc.push n) (j + 1))
      else
        match expectOpAt c lim ")" j with
        | .error e => .error e
        | .ok _ => .ok (acc.push n, ⟨j + 1, by omega⟩)
termination_by (d, 2, c.toks.size - i)

/-- `parse_bounds(allow_unbounded)`: `x \in S, y, z \in T, <<a, b>> \in U`.
`acc` are the complete bounds, `pend` those waiting for their set. -/
def boundsLoop (c : Ctx) (d : Nat) (lim : Option Nat) (allow : Bool)
    (acc : Array (SNode c lim)) (pend : Array (PB c lim)) (i : Nat) :
    Res (Array (SNode c lim)) i :=
  match patternS c lim i with
  | .error e => .error e
  | .ok ⟨(pat, j), hj⟩ =>
    let pend1 := pend.push (PB.ofNode pat)
    let step : Except Err {x : Array (SNode c lim) × Array (PB c lim) × Nat //
        i < x.2.2} :=
      if h : (peekAt c lim j).isOp "\\in" = true then
        match parseExpr c d lim (j + 1) with
        | .error e => .error e
        | .ok (set, ⟨k, hk⟩) =>
          .ok ⟨(acc ++ pend1.map fun b => mkBound b [set], #[], k), by dsimp only; omega⟩
      else if pat.val.kind == .tuple && !allow then
        .error (synErr c (peekAt c lim j) "syntax error, expected \\in")
      else .ok ⟨(acc, pend1, j), hj⟩
    match step with
    | .error e => .error e
    | .ok ⟨(acc', pend', k), hk⟩ =>
      have hk : i < k := hk
      if h : (peekAt c lim k).isOp "," = true then
        have : k < c.toks.size := peekAt_lt (ne_eof_of_isOp h)
        Res.lift (by omega) (boundsLoop c d lim allow acc' pend' (k + 1))
      else if !pend'.isEmpty && !allow then
        .error (synErr c (peekAt c lim k) "syntax error, expected \\in")
      else .ok (acc' ++ pend'.map fun b => mkBound b [], ⟨k, by omega⟩)
termination_by (d, 2, c.toks.size - i)

/-- `parse_quantifier`, at `\E`, `\A`, `\EE` or `\AA` (the token `t`). -/
def quantifierP (c : Ctx) (d : Nat) (lim : Option Nat) (t : Token)
    (ht : ColAbove lim t.column) : P (NB c lim) := do
  skip c lim
  let bs ← boundsLoop c d lim true #[] #[]
  expectOp c lim ":"
  let body ← parseExpr c d lim
  pure (mkAt .quant t ht t.text (bs.toList ++ [body]))
termination_by (d, 3, 0)

/-- `parse_choose`, at `CHOOSE`. -/
def chooseP (c : Ctx) (d : Nat) (lim : Option Nat) (t : Token)
    (ht : ColAbove lim t.column) : P (NB c lim) := do
  skip c lim
  let pat ← patternP c lim
  let u ← peek c lim
  let b ← if u.val.isOp "\\in" then do
      skip c lim
      let s ← parseExpr c d lim
      pure (mkBound (PB.ofNode pat) [s])
    else pure (mkBound (PB.ofNode pat) [])
  expectOp c lim ":"
  let body ← parseExpr c d lim
  pure (mkAt .choose t ht "" [b, body])
termination_by (d, 2, 0)

/-- The arms of `parse_case`.  The location of an arm is the token before
its guard; if that is end-of-file (or end-of-item), the guard fails to
parse, with the error computed here directly: the depth error of one of
the three guards, or `unexpected`. -/
def caseLoop (c : Ctx) (d : Nat) (lim : Option Nat) (acc : Array (SNode c lim))
    (i : Nat) : Res (Array (SNode c lim)) i :=
  let u := peekAt c lim i
  if h : u.isKeyword "OTHER" = true then
    have hne := ne_eof_of_isKeyword h
    have : i < c.toks.size := peekAt_lt hne
    match expectOpAt c lim "->" (i + 1) with
    | .error e => .error e
    | .ok _ =>
      match parseExpr c d lim (i + 2) with
      | .error e => .error e
      | .ok (v, ⟨j, hj⟩) =>
        .ok (acc.push (mkAt .caseOther u (peekAt_col hne) "" [v]).1,
          ⟨j, by omega⟩)
  else if hk : u.kind = .endOfFile then
    .error (if d ≤ 2 then depthErr c u else unexpectedErr c u)
  else
    match parseExpr c d lim i with
    | .error e => .error e
    | .ok (g, ⟨j, hj⟩) =>
      match expectOpAt c lim "->" j with
      | .error e => .error e
      | .ok ⟨hl⟩ =>
        match parseExpr c d lim (j + 1) with
        | .error e => .error e
        | .ok (v, ⟨k, hk2⟩) =>
          let acc' := acc.push (mkAt .caseArm u (peekAt_col hk) "" [g, v]).1
          if h2 : (peekAt c lim k).isOp "[]" = true then
            have : k < c.toks.size := peekAt_lt (ne_eof_of_isOp h2)
            Res.lift (by omega) (caseLoop c d lim acc' (k + 1))
          else .ok (acc', ⟨k, by omega⟩)
termination_by (d, 2, c.toks.size - i)

/-- `parse_case`, at `CASE`. -/
def caseP (c : Ctx) (d : Nat) (lim : Option Nat) (t : Token)
    (ht : ColAbove lim t.column) : P (NB c lim) := do
  skip c lim
  let arms ← caseLoop c d lim #[]
  pure (mkAt .case t ht "" arms.toList)
termination_by (d, 3, 0)

/-- The loop of `parse_substitutions`, after `WITH`. -/
def substLoop (c : Ctx) (d : Nat) (lim : Option Nat)
    (acc : Array (String × SNode c lim)) (i : Nat) :
    Res (Array (String × SNode c lim)) i :=
  let t := peekAt c lim i
  if hk : t.kind = .ident then
    have : i < c.toks.size := peekAt_lt (ne_eof_of_ident hk)
    let lt := peekAt c lim (i + 1)
    if !lt.isOp "<" then .error (unexpectedErr c lt)
    else
      let minus := rawPeek c (i + 2)
      if !(minus.isOp "-" && minus.line == lt.line &&
          minus.column == lt.column + 1) then .error (unexpectedErr c lt)
      else
        -- next(); next();
        let k := if (peekAt c lim (i + 2)).kind = .endOfFile then i + 2 else i + 3
        have hk2 : i + 2 ≤ k := by
          simp only [k]; split <;> omega
        match parseExpr c d lim k with
        | .error e => .error e
        | .ok (e, ⟨j, hj⟩) =>
          let acc' := acc.push (t.text, e)
          if h : (peekAt c lim j).isOp "," = true then
            have : j < c.toks.size := peekAt_lt (ne_eof_of_isOp h)
            Res.lift (by omega) (substLoop c d lim acc' (j + 1))
          else .ok (acc', ⟨j, by omega⟩)
  else .error (unexpectedErr c t)
termination_by (d, 2, c.toks.size - i)

/-- `parse_substitutions`: `WITH a <- e, b <- e` if present. -/
def substitutions (c : Ctx) (d : Nat) (lim : Option Nat) :
    P (Array (String × SNode c lim)) := do
  let t ← peek c lim
  if t.val.isKeyword "WITH" then do
    skip c lim
    substLoop c d lim #[]
  else pure #[]
termination_by (d, 3, 0)

/-- `parse_definition(is_local)`, after the name token `nt`. -/
def defRest (c : Ctx) (d : Nat) (lim : Option Nat) (isLocal : Bool)
    (nt : Token) (hnt : ColAbove lim nt.column) : P (SDef c lim) := do
  let t ← peek c lim
  let r1 ← rawPeekP c 1
  let r2 ← rawPeekP c 2
  let (kind, name, params, bounds) ←
    (if t.val.isOp "==" then
      pure (DefKind.operator, nt.text, ([] : List String), ([] : List (SNode c lim)))
    else if t.val.isOp "(" then do
      skip c lim
      let ps ← paramsLoop c lim #[]
      pure (DefKind.operator, nt.text, ps.toList, [])
    else if t.val.isOp "[" then do
      skip c lim
      let bs ← boundsLoop c d lim false #[] #[]
      expectOp c lim "]"
      pure (DefKind.function, nt.text, [], bs.toList)
    else if t.val.kind == .op && (infixPrec t.val.text).isSome &&
        r1.kind == .ident && r2.isOp "==" then do
      -- a infix b == ...
      skip c lim
      let p2 ← expectIdent c lim
      pure (DefKind.operator, t.val.text, [nt.text, p2.val.text], [])
    else if t.val.isOp "^+" || t.val.isOp "^*" || t.val.isOp "^#" then
      fail (unsupErr c t.val "postfix operator definitions")
    else fail (unexpectedErr c t.val) : P (DefKind × String × List String ×
      List (SNode c lim)))
  expectOp c lim "=="
  let u ← peek c lim
  if u.val.isKeyword "INSTANCE" then
    if !params.isEmpty then fail (unsupErr c u.val "INSTANCE with parameters")
    else if kind != .operator then fail (unexpectedErr c u.val)
    else do
      skip c lim
      let m ← expectIdent c lim
      let subs ← substitutions c d lim
      pure (mkDef .inst name params bounds [] isLocal nt hnt m.val.text
        subs.toList)
  else do
    let body ← parseExpr c d lim
    pure (mkDef kind name params bounds [body] isLocal nt hnt "" [])
termination_by (d, 4, 0)

/-- The definitions of `parse_let`, up to `IN`. -/
def letLoop (c : Ctx) (d : Nat) (lim : Option Nat) (acc : Array (SDef c lim))
    (i : Nat) : Res (Array (SDef c lim)) i :=
  let u := peekAt c lim i
  if u.isKeyword "IN" then .ok (acc, ⟨i, Nat.le_refl _⟩)
  else if u.isKeyword "RECURSIVE" then .error (unsupErr c u "RECURSIVE")
  else if hk : u.kind = .ident then
    have : i < c.toks.size := peekAt_lt (ne_eof_of_ident hk)
    match defRest c d lim false u (peekAt_col (ne_eof_of_ident hk)) (i + 1) with
    | .error e => .error e
    | .ok (df, ⟨j, hj⟩) =>
      if df.val.kind == .inst then
        .error (unsupErr c (peekAt c lim j) "INSTANCE in LET")
      else Res.lift (by omega) (letLoop c d lim (acc.push df) j)
  else .error (unexpectedErr c u)
termination_by (d, 5, c.toks.size - i)

/-- `parse_let`, at `LET`. -/
def letP (c : Ctx) (d : Nat) (lim : Option Nat) (t : Token)
    (ht : ColAbove lim t.column) : P (NB c lim) := do
  skip c lim
  let defs ← letLoop c d lim #[]
  if defs.isEmpty then do
    let v ← peek c lim
    fail (synErr c v.val "syntax error, LET without definitions")
  else do
    skip c lim -- IN
    let body ← parseExpr c d lim
    pure (mkLet t ht defs.toList body)
termination_by (d, 6, 0)

/-- `parse_subscript`: `vars`, `M!vars`, `<<a, b>>` or `(e)`.  It has a
depth guard, which bounds the recursion `parse_angle` →
`parse_action_subscript` → `parse_subscript` → `parse_angle`. -/
def subscript (c : Ctx) (d : Nat) (lim : Option Nat) (i : Nat) :
    Res (SNode c lim) i :=
  match d with
  | 0 => .error (depthErr c (peekAt c lim i))
  | d + 1 =>
    let t := peekAt c lim i
    if hk : t.kind = .ident then
      have hne := ne_eof_of_ident hk
      have : i < c.toks.size := peekAt_lt hne
      match instanceSuffix c lim "" (i + 1) with
      | .error e => .error e
      | .ok (s, ⟨j, hj⟩) =>
        .ok ((mkAt .ident t (peekAt_col hne) (t.text ++ s) []).1, ⟨j, by omega⟩)
    else if h : t.isOp "<<" = true then
      have hne := ne_eof_of_isOp h
      have : i < c.toks.size := peekAt_lt hne
      match angleRest c d lim t (peekAt_col hne) (i + 1) with
      | .error e => .error e
      | .ok (n, ⟨j, hj⟩) => .ok (n.1, ⟨j, by omega⟩)
    else if h : t.isOp "(" = true then
      match parseExpr c d lim (i + 1) with
      | .error e => .error e
      | .ok (n, ⟨j, hj⟩) =>
        match expectOpAt c lim ")" j with
        | .error e => .error e
        | .ok _ => .ok ((setParen n).1, ⟨j + 1, by omega⟩)
    else .error (unexpectedErr c t)
termination_by (d, 3, c.toks.size - i)

/-- `parse_action_subscript`: `_vars` (one identifier token), `_M!vars`, or
`_` and a subscript.  (Called after `at_subscript`; if the token is
end-of-file, `next()` does not advance and `parse_subscript` reports it.) -/
def actSub (c : Ctx) (d : Nat) (lim : Option Nat) (i : Nat) :
    Res (SNode c lim) i :=
  let t := peekAt c lim i
  if hk : t.kind = .ident then
    have hne := ne_eof_of_ident hk
    have : i < c.toks.size := peekAt_lt hne
    match instanceSuffix c lim "" (i + 1) with
    | .error e => .error e
    | .ok (s, ⟨j, hj⟩) =>
      .ok ((mkNode .ident ((t.text.drop 1).toString ++ s) [] t.line (t.column + 1)
        (colAbove_succ (peekAt_col hne))).1, ⟨j, by omega⟩)
  else if hk : t.kind = .endOfFile then .error (unexpectedErr c t)
  else
    have : i < c.toks.size := peekAt_lt hk
    Res.lift (by omega) (subscript c d lim (i + 1))
termination_by (d, 3, c.toks.size - i)

/-- `parse_angle`, after `<<` (the token `t`): a tuple or `<<A>>_v`. -/
def angleRest (c : Ctx) (d : Nat) (lim : Option Nat) (t : Token)
    (ht : ColAbove lim t.column) (i : Nat) : Res (NB c lim) i :=
  let step : Except Err {x : Array (SNode c lim) × Nat //
      i < x.2 ∧ i < c.toks.size} :=
    if h : (peekAt c lim i).isOp ">>" = true then
      have : i < c.toks.size := peekAt_lt (ne_eof_of_isOp h)
      .ok ⟨(#[], i + 1), by omega, this⟩
    else
      match exprsSep c d lim #[] i with
      | .error e => .error e
      | .ok (es, ⟨j0, hj0⟩) =>
        match expectOpAt c lim ">>" j0 with
        | .error e => .error e
        | .ok ⟨hl⟩ => .ok ⟨(es, j0 + 1), by omega, by omega⟩
  match step with
  | .error e => .error e
  | .ok ⟨(es, j), hij, hi⟩ =>
    let v := peekAt c lim j
    if atSubscript v then
      match es.toList with
      | [a] =>
        match actSub c d lim j with
        | .error e => .error e
        | .ok (s, ⟨k, hk⟩) =>
          .ok (mkAt .actionAngle t ht "" [a, s], ⟨k, by omega⟩)
      | _ => .error (synErr c v "syntax error, <<A>>_v takes one action")
    else .ok (mkAt .tuple t ht "" es.toList, ⟨j, by omega⟩)
termination_by (d, 3, c.toks.size - i)

/-- `parse_fairness`, at `WF_` or `SF_`. -/
def fairnessP (c : Ctx) (d : Nat) (lim : Option Nat) (t : Token)
    (ht : ColAbove lim t.column) : P (NB c lim) := do
  skip c lim
  let s ← subscript c d lim
  expectOp c lim "("
  let a ← parseExpr c d lim
  expectOp c lim ")"
  pure (mkAt .fairness t ht (if t.text == "WF_" then "WF" else "SF") [s, a])
termination_by (d, 4, 0)

/-- `while(peek().is_op(",")) { next(); push(parse_expr()); }` -/
def commaRest (c : Ctx) (d : Nat) (lim : Option Nat) (acc : Array (SNode c lim))
    (i : Nat) : Res (Array (SNode c lim)) i :=
  if h : (peekAt c lim i).isOp "," = true then
    have : i < c.toks.size := peekAt_lt (ne_eof_of_isOp h)
    match parseExpr c d lim (i + 1) with
    | .error e => .error e
    | .ok (n, ⟨j, hj⟩) => Res.lift (by omega) (commaRest c d lim (acc.push n) j)
  else .ok (acc, ⟨i, Nat.le_refl _⟩)
termination_by (d, 2, c.toks.size - i)

/-- `parse_braces`, at `{`: `{}`, `{a, b}`, `{x \in S : P}`,
`{e : x \in S}`. -/
def bracesP (c : Ctx) (d : Nat) (lim : Option Nat) (t : Token)
    (ht : ColAbove lim t.column) : P (NB c lim) := do
  skip c lim
  let u ← peek c lim
  if u.val.isOp "}" then do
    skip c lim
    pure (mkAt .setEnum t ht "" [])
  else do
    let first ← parseExpr c d lim
    let v ← peek c lim
    if v.val.isOp ":" then do
      skip c lim
      if hf : isFilter first.val = true then do
        let ops := infixOperands first (isFilter_infix hf)
        let bnd := mkNode .bound "" [ops.1, ops.2] first.val.line
          first.val.column (snode_col first)
        let p ← parseExpr c d lim
        expectOp c lim "}"
        pure (mkAt .setFilter t ht "" [bnd.1, p])
      else do
        let bs ← boundsLoop c d lim false #[] #[]
        expectOp c lim "}"
        pure (mkAt .setMap t ht "" (first :: bs.toList))
    else do
      let rest ← commaRest c d lim #[]
      expectOp c lim "}"
      pure (mkAt .setEnum t ht "" (first :: rest.toList))
termination_by (d, 3, 0)

/-- The fields of a record `[a |-> e, ...]` or record set `[a : S, ...]`,
up to and including `]`. -/
def recordLoop (c : Ctx) (d : Nat) (lim : Option Nat) (isSet : Bool)
    (acc : Array (SNode c lim)) (i : Nat) : Res (Array (SNode c lim)) i :=
  let f := peekAt c lim i
  if hk : f.kind = .ident then
    have hne := ne_eof_of_ident hk
    have : i < c.toks.size := peekAt_lt hne
    match expectOpAt c lim (if isSet then ":" else "|->") (i + 1) with
    | .error e => .error e
    | .ok _ =>
      match parseExpr c d lim (i + 2) with
      | .error e => .error e
      | .ok (e, ⟨j, hj⟩) =>
        let acc' := acc.push (mkAt .field f (peekAt_col hne) f.text [e]).1
        if h : (peekAt c lim j).isOp "," = true then
          have : j < c.toks.size := peekAt_lt (ne_eof_of_isOp h)
          Res.lift (by omega) (recordLoop c d lim isSet acc' (j + 1))
        else
          match expectOpAt c lim "]" j with
          | .error e => .error e
          | .ok _ => .ok (acc', ⟨j + 1, by omega⟩)
  else .error (unexpectedErr c f)
termination_by (d, 2, c.toks.size - i)

/-- The path of an EXCEPT update: `[a, b]` and `.f` elements. -/
def exceptPath (c : Ctx) (d : Nat) (lim : Option Nat)
    (acc : Array (SNode c lim)) (i : Nat) : Res (Array (SNode c lim)) i :=
  let p := peekAt c lim i
  if h : p.isOp "[" = true then
    have hne := ne_eof_of_isOp h
    have : i < c.toks.size := peekAt_lt hne
    match exprsSep c d lim #[] (i + 1) with
    | .error e => .error e
    | .ok (es, ⟨j, hj⟩) =>
      match expectOpAt c lim "]" j with
      | .error e => .error e
      | .ok ⟨hl⟩ =>
        Res.lift (by omega) (exceptPath c d lim
          (acc.push (mkAt .exceptIndex p (peekAt_col hne) "" es.toList).1) (j + 1))
  else if h : p.isOp "." = true then
    have : i < c.toks.size := peekAt_lt (ne_eof_of_isOp h)
    let f := peekAt c lim (i + 1)
    if hk : f.kind = .ident then
      Res.lift (by omega) (exceptPath c d lim
        (acc.push (mkAt .exceptField f (peekAt_col (ne_eof_of_ident hk))
          f.text []).1) (i + 2))
    else .error (unexpectedErr c f)
  else .ok (acc, ⟨i, Nat.le_refl _⟩)
termination_by (d, 3, c.toks.size - i)

/-- The updates of `[f EXCEPT ![a] = e, ...]`, up to and including `]`. -/
def exceptLoop (c : Ctx) (d : Nat) (lim : Option Nat)
    (acc : Array (SNode c lim)) (i : Nat) : Res (Array (SNode c lim)) i :=
  let bang := peekAt c lim i
  if hb : bang.isOp "!" = true then
    have hne := ne_eof_of_isOp hb
    have : i < c.toks.size := peekAt_lt hne
    match exceptPath c d lim #[] (i + 1) with
    | .error e => .error e
    | .ok (path, ⟨j, hj⟩) =>
      if path.isEmpty then .error (unexpectedErr c (peekAt c lim j))
      else
        match expectOpAt c lim "=" j with
        | .error e => .error e
        | .ok ⟨hl⟩ =>
          match parseExpr c d lim (j + 1) with
          | .error e => .error e
          | .ok (v, ⟨k, hk⟩) =>
            let upd := (mkAt .exceptUpdate bang (peekAt_col hne) ""
              (path.toList ++ [v])).1
            if h : (peekAt c lim k).isOp "," = true then
              have : k < c.toks.size := peekAt_lt (ne_eof_of_isOp h)
              Res.lift (by omega) (exceptLoop c d lim (acc.push upd) (k + 1))
            else
              match expectOpAt c lim "]" k with
              | .error e => .error e
              | .ok _ => .ok (acc.push upd, ⟨k + 1, by omega⟩)
  else .error (expectedErr c bang "!")
termination_by (d, 4, c.toks.size - i)

/-- `parse_brackets`, at `[`: records, record sets, function sets, EXCEPT,
`[A]_v`, function constructors. -/
def bracketsP (c : Ctx) (d : Nat) (lim : Option Nat) (t : Token)
    (ht : ColAbove lim t.column) : P (NB c lim) := do
  skip c lim
  let r0 ← rawPeekP c 0
  let r1 ← rawPeekP c 1
  if r0.kind == .ident && (r1.isOp "|->" || r1.isOp ":") then do
    if r1.isOp ":" then do
      let fs ← recordLoop c d lim true #[]
      pure (mkAt .recordSet t ht "" fs.toList)
    else do
      let fs ← recordLoop c d lim false #[]
      pure (mkAt .record t ht "" fs.toList)
  else do
    let first ← parseExpr c d lim
    let u ← peek c lim
    if u.val.isOp "->" then do
      skip c lim
      let b ← parseExpr c d lim
      expectOp c lim "]"
      pure (mkAt .funSet t ht "" [first, b])
    else if u.val.isKeyword "EXCEPT" then do
      skip c lim
      let ups ← exceptLoop c d lim #[]
      pure (mkAt .except t ht "" (first :: ups.toList))
    else if u.val.isOp "]" then do
      skip c lim
      let v ← peek c lim
      if !atSubscript v.val then
        fail (synErr c v.val "syntax error, expected subscript after [A]")
      else do
        let s ← actSub c d lim
        pure (mkAt .actionBox t ht "" [first, s])
    else do
      let rest ← commaRest c d lim #[]
      let w ← peek c lim
      if !w.val.isOp "|->" then fail (unexpectedErr c w.val)
      else do
        skip c lim
        match boundsFromItems #[] #[] (first :: rest.toList) with
        | .error e => fail e
        | .ok bs => do
          let body ← parseExpr c d lim
          expectOp c lim "]"
          pure (mkAt .funConstr t ht "" (body :: bs))
termination_by (d, 5, 0)

/-- `parse_primary` without its depth guard. -/
def primaryMain (c : Ctx) (d : Nat) (lim : Option Nat) : P (NB c lim) := do
  let t ← peek c lim
  let tv := t.val
  match hk : tv.kind with
  | .ident => do
    have ht := t.property (ne_eof_of_ident hk)
    skip c lim
    let u ← peek c lim
    let args ← if u.val.isOp "(" then do
        skip c lim
        argsLoop c d lim #[]
      else pure #[]
    let v ← peek c lim
    if v.val.isOp "!" then do
      -- M!Op or M!Op(args)
      let suffix ← instanceSuffixP c lim
      if !args.isEmpty then
        fail (unsupErr c tv "parameterized instance references")
      else do
        let w ← peek c lim
        let args2 ← if w.val.isOp "(" then do
            skip c lim
            argsLoop c d lim #[]
          else pure #[]
        pure (mkAt .ident tv ht (tv.text ++ suffix) args2.toList)
    else pure (mkAt .ident tv ht tv.text args.toList)
  | .number => do
    have ht := t.property (by rw [hk]; decide)
    skip c lim
    if tv.text.contains '.' then fail (unsupErr c tv "real numbers")
    else pure (mkAt .number tv ht tv.text [])
  | .string => do
    have ht := t.property (by rw [hk]; decide)
    skip c lim
    pure (mkAt .string tv ht tv.text [])
  | .keyword => do
    have ht := t.property (by rw [hk]; decide)
    let s := tv.text
    if s == "TRUE" || s == "FALSE" || s == "BOOLEAN" || s == "STRING" then do
      skip c lim
      pure (mkAt .ident tv ht s [])
    else if s == "IF" then do
      skip c lim
      let a ← parseExpr c d lim
      expectKeyword c lim "THEN"
      let b ← parseExpr c d lim
      expectKeyword c lim "ELSE"
      let e ← parseExpr c d lim
      pure (mkAt .ite tv ht "" [a, b, e])
    else if s == "CASE" then caseP c d lim tv ht
    else if s == "LET" then letP c d lim tv ht
    else if s == "CHOOSE" then chooseP c d lim tv ht
    else if s == "WF_" || s == "SF_" then fairnessP c d lim tv ht
    else if s == "LAMBDA" then fail (unsupErr c tv "LAMBDA")
    else if s == "INSTANCE" then fail (unsupErr c tv "INSTANCE in expressions")
    else if s == "ASSUME" then fail (unsupErr c tv "proofs (ASSUME/PROVE)")
    else fail (unexpectedErr c tv)
  | .op => do
    have ht := t.property (by rw [hk]; decide)
    let s := tv.text
    if s == "(" then do
      skip c lim
      let n ← parseExpr c d lim
      expectOp c lim ")"
      pure (setParen n)
    else if s == "{" then bracesP c d lim tv ht
    else if s == "[" then bracketsP c d lim tv ht
    else if s == "<<" then do
      skip c lim
      angleRest c d lim tv ht
    else if s == "@" then do
      skip c lim
      pure (mkAt .at tv ht "@" [])
    else if s == "\\E" || s == "\\A" || s == "\\EE" || s == "\\AA" then
      quantifierP c d lim tv ht
    else fail (unexpectedErr c tv)
  | .proofStep => fail (unsupErr c tv "proofs")
  | _ => fail (unexpectedErr c tv)
termination_by (d, 7, 0)

end

end TlaFrontend.Parser
