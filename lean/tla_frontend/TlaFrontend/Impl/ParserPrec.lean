/-
Module: TLA+ parser, precedence climbing

The data of `parsert::resultt` (an expression with the precedence range of
its outermost operator) and the node constructions of
`parsert::parse_expr_result` (infix nodes, including the flattening of
`/\`, `\/` and `\X` chains), `parsert::parse_prefix` (prefix nodes) and
`parsert::parse_bullets`, with the proofs that they establish the node
invariants of `ParserBase.lean`:

    struct resultt
    {
      tla_nodet node;
      bool has_range = false;
      int low = 0, high = 0;
      std::string op;
    };

The precedence proofs rest on two facts that the parser functions return
about the token at which they stop ("stop facts"):

* `parse_expr_result(min_prec)` stops at a token that is not an infix
  operator with `low ≥ min_prec` (otherwise its loop would have continued
  or reported a conflict);
* hence after an operand parsed with `parse_expr_result(high + 1)`, the next
  infix operator has `low ≤ high` of the operator before it, so if the
  ranges do not overlap, the earlier operator is above the later one.
-/
import TlaFrontend.Impl.ParserBase

namespace TlaFrontend.Parser

/-- The token is an infix operator with `low ≥ m`, i.e. the loop of
`parse_expr_result(m)` would consume it. -/
def InfixGe (m : Nat) (t : Token) : Prop :=
  t.kind = .op ∧ ∃ p, infixPrec t.text = some p ∧ m ≤ p.low

/-- How the range of a `resultt` describes its node: with a range, the node
is the unparenthesized infix or prefix operator `op` of that range; without
one, it is no bare operator.  (The context `c` is not used.) -/
def RInv (_c : Ctx) (n : Node) : Option (Nat × Nat × String) → Prop
  | some (l, h, op) => n.parenthesized = false ∧ n.text = op ∧
      ((n.kind = .infix ∧ ∃ p, infixPrec op = some p ∧ p.low = l ∧ p.high = h) ∨
       (n.kind = .pre ∧ ∃ p, prefixPrec op = some p ∧ p.low = l ∧ p.high = h))
  | none => ¬Bare n

/-- `resultt`: `rng = some (low, high, op)` iff `has_range`. -/
structure R (c : Ctx) (lim : Option Nat) where
  node : SNode c lim
  rng : Option (Nat × Nat × String)
  inv : RInv c node.val rng

/-- The stop fact for the left operand of the infix loop at token `t`. -/
def LeftStopT {c : Ctx} {lim : Option Nat} (r : R c lim) (t : Token) : Prop :=
  (∀ l h op, r.rng = some (l, h, op) → ¬InfixGe (h + 1) t) ∧
  (r.rng = none → Bare r.node.val → ¬InfixGe 0 t)

/-- The infix operator of a result of `parse_expr_result(m)` has
`low ≥ m`. -/
def MinOK {c : Ctx} {lim : Option Nat} (m : Nat) (r : R c lim) : Prop :=
  ∀ l h op, r.rng = some (l, h, op) → r.node.val.kind = .infix → m ≤ l

/-- The conflict check of `parse_expr_result` passed. -/
def ConflictOK {c : Ctx} {lim : Option Nat} (r : R c lim) (t : Token)
    (p : Prec) : Prop :=
  ∀ l h op, r.rng = some (l, h, op) → p.low ≤ h → l ≤ p.high →
    op = t.text ∧ p.assoc = true

/-- The conflict check of `parse_expr_result`:

    if(left.has_range && prec.low <= left.high && left.low <= prec.high)
    {
      bool same_associative = left.op == t.text && prec.associative;
      if(!same_associative) ... error ...
    } -/
def conflictErr {c : Ctx} {lim : Option Nat} (r : R c lim) (t : Token)
    (p : Prec) : Option Err :=
  match r.rng with
  | some (l, h, op) =>
    if p.low ≤ h ∧ l ≤ p.high ∧ ¬(op = t.text ∧ p.assoc = true) then
      if (op == "/\\" || op == "\\/") && (t.text == "/\\" || t.text == "\\/")
      then some (synErr c t
        "ambiguous mix of /\\ and \\/; use parentheses or bullets")
      else some (synErr c t
        ("precedence conflict between `" ++ op ++ "' and `" ++ t.text ++ "'"))
    else none
  | none => none

/-- If the conflict check reports no error, it passed. -/
theorem conflictOK_of {c : Ctx} {lim : Option Nat} {r : R c lim} {t : Token}
    {p : Prec} (h : conflictErr r t p = none) : ConflictOK r t p := by
  intro l hh op hr h1 h2
  simp only [conflictErr, hr] at h
  split at h
  · split at h <;> simp at h
  · rename_i hn
    exact Classical.byContradiction fun hc => hn ⟨h1, h2, hc⟩

/-- The merge condition of `parse_expr_result`:

    is_flattened(op_token.text) && left.has_range &&
    left.op == op_token.text && !left.node.parenthesized &&
    left.node.kind == tla_nodet::kindt::INFIX -/
def mergeable {c : Ctx} {lim : Option Nat} (r : R c lim) (t : Token) : Bool :=
  isFlattened t.text &&
    (match r.rng with
     | some (_, _, op) => op == t.text
     | none => false) &&
    !r.node.val.parenthesized && r.node.val.kind == .infix

/-- A result parsed with `parse_expr_result(h + 1)` is an operand above
`h`. -/
theorem above_of_min {c : Ctx} {lim : Option Nat} {h : Nat} {r : R c lim}
    (hmin : MinOK (h + 1) r) : AboveOK h r.node.val := by
  obtain ⟨node, rng, inv⟩ := r
  cases rng with
  | none => exact fun hbi => absurd (Or.inl hbi) inv
  | some x =>
    obtain ⟨l, hh, op⟩ := x
    obtain ⟨_, htext, hk⟩ := inv
    intro hbi
    rcases hk with ⟨hk, p, hp, hl, _⟩ | ⟨hk, _⟩
    · have := hmin l hh op rfl hk
      exact ⟨p, htext ▸ hp, by omega⟩
    · rw [hbi.2] at hk; exact NodeKind.noConfusion hk

/-- The left operand of a new infix node satisfies `LeftOK`. -/
theorem leftOK_of {c : Ctx} {lim : Option Nat} (left : R c lim) (t : Token)
    (p : Prec) (hp : infixPrec t.text = some p) (hk : t.kind = .op)
    (hconf : ConflictOK left t p) (hst : LeftStopT left t)
    (hm : mergeable left t = false) : LeftOK t.text left.node.val := by
  obtain ⟨node, rng, inv⟩ := left
  have hge : ∀ m, m ≤ p.low → InfixGe m t := fun m hm => ⟨hk, p, hp, hm⟩
  cases rng with
  | none =>
    have hnb : ¬Bare node.val := fun hb => hst.2 rfl hb (hge 0 (Nat.zero_le _))
    exact ⟨fun hb => absurd (Or.inl hb) hnb, fun hb => absurd (Or.inr hb) hnb⟩
  | some x =>
    obtain ⟨l, hh, op⟩ := x
    have hlow : p.low ≤ hh := by
      have := hst.1 l hh op rfl
      exact Classical.byContradiction fun hc => this (hge _ (by omega))
    obtain ⟨hpar, htext, hkind⟩ := inv
    have hc := hconf l hh op rfl hlow
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rcases hkind with ⟨_, pl, hpl, hpl1, _⟩ | ⟨hk2, _⟩
      · refine ⟨p, pl, hp, htext ▸ hpl, ?_⟩
        by_cases hlh : l ≤ p.high
        · obtain ⟨hop, has⟩ := hc hlh
          refine Or.inr ⟨htext.trans hop, has, ?_⟩
          cases hf : isFlattened t.text
          · rfl
          · exfalso
            simp only [mergeable, hf, hop, beq_self_eq_true, hpar, hb.2,
              Bool.not_false, Bool.and_true] at hm
            simp at hm
        · exact Or.inl (by omega)
      · rw [hb.2] at hk2; exact NodeKind.noConfusion hk2
    · rcases hkind with ⟨hk2, _⟩ | ⟨_, pl, hpl, hpl1, _⟩
      · rw [hb.2] at hk2; exact NodeKind.noConfusion hk2
      · refine ⟨p, pl, hp, htext ▸ hpl, ?_⟩
        by_cases hlh : l ≤ p.high
        · obtain ⟨hop, _⟩ := hc hlh
          have h1 : (prefixPrec t.text).isSome := by rw [← hop, hpl]; rfl
          rw [prefixPrec_infixPrec _ h1] at hp
          cases hp
        · omega

/-- The invariant of a new infix node `left op right`. -/
theorem every_infix {c : Ctx} {lim : Option Nat} {lv rv : Node} {o : String}
    {p : Prec} (hp : infixPrec o = some p)
    (hl : Node.Every (NP c lim) (DQ lim) lv)
    (hr : Node.Every (NP c lim) (DQ lim) rv) (hlok : LeftOK o lv)
    (hab : AboveOK p.high rv) :
    Node.Every (NP c lim) (DQ lim)
      (.mk .infix o [lv, rv] lv.line lv.column false []) := by
  refine ⟨⟨fun _ => ⟨p, lv, [rv], hp, rfl, List.cons_ne_nil _ _, hlok⟩, ?_,
    fun h => NodeKind.noConfusion h, snode_col ⟨lv, hl⟩⟩, ⟨hl, hr, trivial⟩,
    trivial⟩
  refine ⟨fun _ => ⟨p, hp, fun y hy => ?_⟩, fun h => NodeKind.noConfusion h⟩
  simp only [Node.operands, List.tail_cons, List.mem_singleton] at hy
  exact hy ▸ hab

/-- The invariant of a flattened infix node with more operands. -/
theorem every_merge {c : Ctx} {lim : Option Nat} {k : NodeKind} {o : String}
    {ops : List Node} {l col : Nat} {par : Bool} {defs : List Definition}
    {rs : List Node} {p : Prec} (hk : k = .infix) (hp : infixPrec o = some p)
    (hv : Node.Every (NP c lim) (DQ lim) (.mk k o ops l col par defs))
    (hr : Node.EveryList (NP c lim) (DQ lim) rs)
    (habove : ∀ y ∈ rs, AboveOK p.high y) :
    Node.Every (NP c lim) (DQ lim)
      (.mk k o (ops ++ rs) l col par defs) := by
  obtain ⟨⟨hleft, habove0, _, hcol⟩, hops, hdefs⟩ := hv
  obtain ⟨po, x, xs, hpo, hops_eq, hne, hlok⟩ := hleft hk
  simp only [Node.operands] at hops_eq
  subst hops_eq
  refine ⟨⟨fun _ => ⟨po, x, xs ++ rs, hpo, rfl, by simp [hne], hlok⟩, ?_,
    fun h => by simp only [Node.kind] at h; rw [hk] at h;
                exact NodeKind.noConfusion h, hcol⟩,
    everyList_append hops hr, hdefs⟩
  refine ⟨fun hk' => ?_, fun hk' => by
    simp only [Node.kind] at hk'; rw [hk] at hk'; exact NodeKind.noConfusion hk'⟩
  obtain ⟨po', hpo', hall⟩ := habove0.1 hk'
  simp only [Node.text] at hpo' ⊢
  rw [hp] at hpo'
  cases hpo'
  refine ⟨p, hp, fun y hy => ?_⟩
  simp only [Node.operands, List.cons_append, List.tail_cons,
    List.mem_append] at hy hall
  rcases hy with hy | hy
  · exact hall y hy
  · exact habove y hy

/-- The facts of the merge condition about the left operand. -/
theorem mergeable_facts {c : Ctx} {lim : Option Nat} {k : NodeKind}
    {o : String} {ops : List Node} {l col : Nat} {par : Bool}
    {defs : List Definition} {hv : Node.Every (NP c lim) (DQ lim)
      (.mk k o ops l col par defs)} {rng : Option (Nat × Nat × String)}
    {inv : RInv c (.mk k o ops l col par defs) rng} {t : Token}
    (hm : mergeable ⟨⟨.mk k o ops l col par defs, hv⟩, rng, inv⟩ t = true) :
    k = .infix ∧ par = false ∧ o = t.text := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [mergeable, Bool.and_eq_true, beq_iff_eq, Node.kind] at hm
    exact hm.2
  · simp only [mergeable, Bool.and_eq_true, Bool.not_eq_true',
      Node.parenthesized] at hm
    exact hm.1.2
  · cases rng with
    | none => simp [mergeable] at hm
    | some x =>
      obtain ⟨_, _, op⟩ := x
      simp only [mergeable, Bool.and_eq_true, beq_iff_eq] at hm
      exact inv.2.1.trans hm.1.1.2

/-- An operand above `h`, as collected by the loop of a flattened chain. -/
abbrev ASNode (c : Ctx) (lim : Option Nat) (h : Nat) :=
  {x : SNode c lim // AboveOK h x.val}

/-- The nodes of a list of collected operands. -/
theorem everyList_asnodes {c : Ctx} {lim : Option Nat} {h : Nat}
    (l : List (ASNode c lim h)) :
    Node.EveryList (NP c lim) (DQ lim) (l.map fun x => x.val.val) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact ⟨x.val.property, ih⟩

/-- The collected operands lie above the operator. -/
theorem asnodes_above {c : Ctx} {lim : Option Nat} {h : Nat}
    (l : List (ASNode c lim h)) :
    ∀ y ∈ l.map (fun x => x.val.val), AboveOK h y := by
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨x, _, rfl⟩ := hy
  exact x.property

/-- The flattened chain `left op r1 op r2 ...`: the operands of `left`
followed by `rs`. -/
def mkMergeR {c : Ctx} {lim : Option Nat} (left : R c lim) (t : Token)
    (p : Prec) (hp : infixPrec t.text = some p) (hm : mergeable left t = true)
    (rs : List (ASNode c lim p.high)) : R c lim :=
  match left, hm with
  | ⟨⟨.mk k o ops l col par defs, hv⟩, _, _⟩, hm =>
    have hf := mergeable_facts hm
    ⟨⟨.mk k o (ops ++ rs.map fun x => x.val.val) l col par defs,
      every_merge hf.1 (hf.2.2 ▸ hp) hv (everyList_asnodes rs)
        (asnodes_above rs)⟩,
      some (p.low, p.high, t.text),
      ⟨hf.2.1, hf.2.2, Or.inl ⟨hf.1, p, hp, rfl, rfl⟩⟩⟩

/-- `mkMergeR` has the range of the operator. -/
theorem mkMergeR_rng {c : Ctx} {lim : Option Nat} (left : R c lim) (t : Token)
    (p : Prec) (hp : infixPrec t.text = some p) (hm : mergeable left t = true)
    (rs : List (ASNode c lim p.high)) :
    (mkMergeR left t p hp hm rs).rng = some (p.low, p.high, t.text) := by
  unfold mkMergeR
  split
  rfl

/-- The new left operand after `left op right` in `parse_expr_result`:
a new INFIX node, or `left` with one more operand if the chain is
flattened. -/
def mkInfixR {c : Ctx} {lim : Option Nat} (left : R c lim) (t : Token)
    (p : Prec) (hp : infixPrec t.text = some p) (hk : t.kind = .op)
    (hconf : ConflictOK left t p) (hst : LeftStopT left t) (right : R c lim)
    (hmin : MinOK (p.high + 1) right) : R c lim :=
  if hm : mergeable left t = true then
    mkMergeR left t p hp hm [⟨right.node, above_of_min hmin⟩]
  else
    ⟨⟨.mk .infix t.text [left.node.val, right.node.val] left.node.val.line
        left.node.val.column false [],
      every_infix hp left.node.property right.node.property
        (leftOK_of left t p hp hk hconf hst (by simpa using hm))
        (above_of_min hmin)⟩,
      some (p.low, p.high, t.text), ⟨rfl, rfl, Or.inl ⟨rfl, p, hp, rfl, rfl⟩⟩⟩

/-- `mkInfixR` has the range of the operator. -/
theorem mkInfixR_rng {c : Ctx} {lim : Option Nat} (left : R c lim) (t : Token)
    (p : Prec) (hp : infixPrec t.text = some p) (hk : t.kind = .op)
    (hconf : ConflictOK left t p) (hst : LeftStopT left t) (right : R c lim)
    (hmin : MinOK (p.high + 1) right) :
    (mkInfixR left t p hp hk hconf hst right hmin).rng =
      some (p.low, p.high, t.text) := by
  unfold mkInfixR
  split
  · exact mkMergeR_rng ..
  · rfl

/-- A PREFIX node: `node(PREFIX, op_token, p.canonical)` with its operand,
and the range of the operator. -/
def mkPrefixR {c : Ctx} {lim : Option Nat} (t : Token)
    (ht : ColAbove lim t.column) (canon : String) (pp : Prec)
    (hpp : prefixPrec canon = some pp) (operand : R c lim)
    (hmin : MinOK (pp.high + 1) operand) : R c lim :=
  ⟨⟨.mk .pre canon [operand.node.val] t.line t.column false [],
    ⟨⟨fun h => NodeKind.noConfusion h,
      ⟨fun h => NodeKind.noConfusion h, fun _ => ⟨pp, hpp, fun y hy => by
          simp only [Node.operands, List.mem_singleton] at hy
          exact hy ▸ above_of_min hmin⟩⟩,
      fun h => NodeKind.noConfusion h, ht⟩,
     ⟨operand.node.property, trivial⟩, trivial⟩⟩,
    some (pp.low, pp.high, canon), ⟨rfl, rfl, Or.inr ⟨rfl, pp, hpp, rfl, rfl⟩⟩⟩

/-- A column right of a column right of the limit is right of the limit. -/
theorem colAbove_trans {lim : Option Nat} {b y : Nat} (hb : ColAbove lim b)
    (hy : b < y) : ColAbove lim y := by
  cases lim <;> simp_all [ColAbove] <;> omega

/-- A BULLETS node with its items, parsed with the column of the first
bullet as the limit. -/
def mkBullets {c : Ctx} {lim : Option Nat} (first : Token)
    (hf : ColAbove lim first.column)
    (items : List (SNode c (some first.column))) (hne : items ≠ []) :
    NB c lim :=
  ⟨⟨.mk .bullets first.text (items.map Subtype.val) first.line first.column
      false [],
    ⟨⟨fun h => NodeKind.noConfusion h,
      ⟨fun h => NodeKind.noConfusion h, fun h => NodeKind.noConfusion h⟩,
      fun _ => ⟨by cases items with
        | nil => exact absurd rfl hne
        | cons _ _ => simp [Node.operands], fun x hx => by
        simp only [Node.operands, List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact Node.Every.mono (fun n hn => hn.2.2.2) (fun d hd => hd) _
          y.property⟩,
      hf⟩,
     Node.EveryList.mono
       (fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, colAbove_trans hf hn.2.2.2⟩)
       (fun d hd => colAbove_trans hf hd) _ (everyList_vals items),
     trivial⟩⟩,
    not_bare_mk (by decide)⟩

end TlaFrontend.Parser
