/-
Module: TLA+ parser, infrastructure

The state of `parsert` in `src/tlalang/tla_parser.cpp` (the token vector,
the index, the `limits` stack and the depth counter), its token access
(`raw_peek`, `peek` with the end-of-item pseudo token, `next`), the error
helpers (`error`, `unsupported`, `unexpected`, `expect_op`,
`expect_keyword`, `expect_ident`), and the node constructors.

Representation:

* The token vector and the file name are a fixed context `Ctx`.  If the
  token array does not end with an `END_OF_FILE` token (the scanner always
  produces one), an `END_OF_FILE` token is assumed after the last token;
  `rawPeek` returns it beyond the end, as `raw_peek` returns
  `tokens.back()`.
* The `limits` stack is scoped: `parse_bullets` pushes the column of the
  bullet before parsing an item and pops it afterwards (an error aborts the
  parse).  Only its innermost element is ever read, so the parser functions
  take it as an argument `lim : Option Nat` (`none` = empty stack).
* The depth counter is scoped as well (`depth_guardt`); the parser
  functions take the remaining budget `max_depth - depth` as an argument
  `d`.  It is also the main component of the termination measure.
* The index is the state of the monad `P`, which also records that the
  index never decreases (`i ≤ j`); loops are well-founded on the number of
  remaining tokens, since every iteration consumes a token.
* The nodes carry their invariants (`SNode`): the precedence and column
  properties of `Spec/ParserProps.lean`.  The constructors below establish
  them; this is where the proofs of `Spec/Parser.lean` are done.
-/
import TlaFrontend.Syntax.Token
import TlaFrontend.Syntax.Tree
import TlaFrontend.Impl.Precedence
import TlaFrontend.Spec.ParserProps

namespace TlaFrontend.Parser

/-! ## Tokens -/

/-- The fixed part of `parsert`: the tokens and the file name.  `last` is
the token returned beyond the end of `toks` (`tokens.back()`), always an
`END_OF_FILE` token. -/
structure Ctx where
  toks : Array Token
  file : String
  last : Token
  hlast : last.kind = .endOfFile

/-- `raw_peek`: the token at index `i`, or the last token. -/
def rawPeek (c : Ctx) (i : Nat) : Token :=
  if h : i < c.toks.size then c.toks[i] else c.last

/-- The end-of-item pseudo token, with the location of the real token. -/
def endOfItem (t : Token) : Token :=
  { kind := .endOfFile, text := "end of bulleted item", line := t.line,
    column := t.column, annotation := "" }

/-- `peek`: the token at index `i`, or end-of-item when the column rule
applies (a token at or left of the innermost bullet column `lim`). -/
def peekAt (c : Ctx) (lim : Option Nat) (i : Nat) : Token :=
  match lim with
  | none => rawPeek c i
  | some l =>
    let t := rawPeek c i
    if t.column ≤ l ∧ t.kind ≠ .endOfFile then endOfItem t else t

/-- `if_neg` without the deprecation. -/
theorem ite_neg' {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by simp [h]

/-- A token that is not end-of-file is a token of the array. -/
theorem rawPeek_lt {c : Ctx} {i : Nat} (h : (rawPeek c i).kind ≠ .endOfFile) :
    i < c.toks.size := by
  unfold rawPeek at h
  split at h
  · assumption
  · exact absurd c.hlast h

/-- A token that is not end-of-file lies right of the limit. -/
theorem peekAt_col {c : Ctx} {lim : Option Nat} {i : Nat}
    (h : (peekAt c lim i).kind ≠ .endOfFile) :
    ColAbove lim (peekAt c lim i).column := by
  cases lim with
  | none => trivial
  | some l =>
    simp only [peekAt] at h ⊢
    split at h
    · simp [endOfItem] at h
    · rename_i hn
      rw [ite_neg' hn]
      simp only [ColAbove]
      exact Classical.byContradiction fun hc => hn ⟨by omega, h⟩

/-- `peek` returns the raw token unless it returns end-of-item. -/
theorem peekAt_eq_raw {c : Ctx} {lim : Option Nat} {i : Nat}
    (h : (peekAt c lim i).kind ≠ .endOfFile) :
    peekAt c lim i = rawPeek c i := by
  cases lim with
  | none => rfl
  | some l =>
    simp only [peekAt] at h ⊢
    split at h
    · simp [endOfItem] at h
    · rename_i hn
      rw [ite_neg' hn]

/-- A token that is not end-of-file exists. -/
theorem peekAt_lt {c : Ctx} {lim : Option Nat} {i : Nat}
    (h : (peekAt c lim i).kind ≠ .endOfFile) : i < c.toks.size :=
  rawPeek_lt (peekAt_eq_raw h ▸ h)

/-- An operator token is not end-of-file. -/
theorem ne_eof_of_isOp {t : Token} {s : String} (h : t.isOp s = true) :
    t.kind ≠ .endOfFile := by
  simp only [Token.isOp, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1]; decide

/-- A keyword token is not end-of-file. -/
theorem ne_eof_of_isKeyword {t : Token} {s : String}
    (h : t.isKeyword s = true) : t.kind ≠ .endOfFile := by
  simp only [Token.isKeyword, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1]; decide

/-- An identifier token is not end-of-file. -/
theorem ne_eof_of_ident {t : Token} (h : t.kind = .ident) :
    t.kind ≠ .endOfFile := by
  rw [h]; decide

/-- A column one further right is still right of the limit. -/
theorem colAbove_succ {lim : Option Nat} {c : Nat} (h : ColAbove lim c) :
    ColAbove lim (c + 1) := by
  cases lim <;> simp_all [ColAbove] <;> omega

/-! ## Errors -/

/-- An error of the parser: exit code 1 (syntax error) or 2 (unsupported). -/
abbrev Err := {e : Error // e.exitCode = 1 ∨ e.exitCode = 2}

/-- `error`: a syntax error at a location. -/
def synErrAt (c : Ctx) (line column : Nat) (msg : String) : Err :=
  ⟨{ file := c.file, line, column, message := msg, exitCode := 1 },
    Or.inl rfl⟩

/-- `error`: a syntax error at a token. -/
def synErr (c : Ctx) (t : Token) (msg : String) : Err :=
  synErrAt c t.line t.column msg

/-- `unsupported`. -/
def unsupErr (c : Ctx) (t : Token) (what : String) : Err :=
  ⟨{ file := c.file, line := t.line, column := t.column,
     message := "unsupported: " ++ what, exitCode := 2 }, Or.inr rfl⟩

/-- `unexpected`. -/
def unexpectedErr (c : Ctx) (t : Token) : Err :=
  if t.kind == .endOfFile then synErr c t ("syntax error, unexpected " ++ t.text)
  else synErr c t ("syntax error, unexpected `" ++ t.text ++ "'")

/-- The error of `expect_op`. -/
def expectedErr (c : Ctx) (t : Token) (op : String) : Err :=
  if t.kind == .endOfFile then
    synErr c t ("syntax error, expected `" ++ op ++ "', got " ++ t.text)
  else synErr c t ("syntax error, expected `" ++ op ++ "', got `" ++ t.text ++ "'")

/-- The error of `depth_guardt`. -/
def depthErr (c : Ctx) (t : Token) : Err :=
  synErr c t "expression nested too deeply"

/-! ## The monad -/

/-- A result at index `i`: a value and an index `j ≥ i`, or an error. -/
abbrev Res (α : Type) (i : Nat) := Except Err (α × {j : Nat // i ≤ j})

/-- The parser monad over the token index. -/
def P (α : Type) : Type := (i : Nat) → Res α i

/-- The state monad over the index, with the bound composed by `bind`. -/
instance : Monad P where
  pure a := fun i => .ok (a, ⟨i, Nat.le_refl _⟩)
  bind m f := fun i =>
    match m i with
    | .error e => .error e
    | .ok (a, ⟨j, h⟩) =>
      match f a j with
      | .error e => .error e
      | .ok (b, ⟨k, h'⟩) => .ok (b, ⟨k, Nat.le_trans h h'⟩)

/-- Fails with an error. -/
def fail (e : Err) : P α := fun _ => .error e

/-- Weakens the bound of a result. -/
@[inline] def Res.lift {i j : Nat} (h : i ≤ j) (r : Res α j) : Res α i :=
  match r with
  | .error e => .error e
  | .ok (a, ⟨k, hk⟩) => .ok (a, ⟨k, Nat.le_trans h hk⟩)

/-- A token from `peek` under limit `lim`: if it is not end-of-file, it
lies right of the limit. -/
abbrev Tok (_c : Ctx) (lim : Option Nat) :=
  {t : Token // t.kind ≠ .endOfFile → ColAbove lim t.column}

/-- `peek(off)`. -/
def peek (c : Ctx) (lim : Option Nat) (off : Nat := 0) : P (Tok c lim) :=
  fun i => .ok (⟨peekAt c lim (i + off), peekAt_col⟩, ⟨i, Nat.le_refl _⟩)

/-- `raw_peek(off)`. -/
def rawPeekP (c : Ctx) (off : Nat := 0) : P Token :=
  fun i => .ok (rawPeek c (i + off), ⟨i, Nat.le_refl _⟩)

/-- `next()` without its result: advances unless at end-of-file (or
end-of-item). -/
def skip (c : Ctx) (lim : Option Nat) : P Unit := fun i =>
  if (peekAt c lim i).kind = .endOfFile then .ok ((), ⟨i, Nat.le_refl _⟩)
  else .ok ((), ⟨i + 1, Nat.le_succ _⟩)

/-- `expect_op`. -/
def expectOp (c : Ctx) (lim : Option Nat) (op : String) : P Unit := do
  let t ← peek c lim
  if t.val.isOp op then skip c lim else fail (expectedErr c t.val op)

/-- `expect_keyword`. -/
def expectKeyword (c : Ctx) (lim : Option Nat) (kw : String) : P Unit := do
  let t ← peek c lim
  if t.val.isKeyword kw then skip c lim
  else fail (synErr c t.val ("syntax error, expected " ++ kw))

/-- An identifier token right of the limit. -/
abbrev IdTok (_c : Ctx) (lim : Option Nat) :=
  {t : Token // t.kind = .ident ∧ ColAbove lim t.column}

/-- `expect_ident`, returning the token. -/
def expectIdent (c : Ctx) (lim : Option Nat) : P (IdTok c lim) := do
  let t ← peek c lim
  if h : t.val.kind = .ident then
    skip c lim
    pure ⟨t.val, h, t.property (ne_eof_of_ident h)⟩
  else fail (unexpectedErr c t.val)

/-- `expect_op` at an explicit index; on success the token exists. -/
def expectOpAt (c : Ctx) (lim : Option Nat) (op : String) (j : Nat) :
    Except Err (PLift (j < c.toks.size)) :=
  if h : (peekAt c lim j).isOp op = true then
    .ok ⟨peekAt_lt (ne_eof_of_isOp h)⟩
  else .error (expectedErr c (peekAt c lim j) op)

/-- `at_subscript`. -/
def atSubscript (t : Token) : Bool :=
  t.isOp "_" ||
    (t.kind == .ident && t.text.utf8ByteSize ≥ 2 && t.text.front == '_')

/-! ## Nodes with invariants -/

/-- The invariant of every node: the precedence properties, the column rule
of bullets, and the position right of the innermost bullet.  (The context
`c` is not used.) -/
def NP (_c : Ctx) (lim : Option Nat) (n : Node) : Prop :=
  LeftLocal n ∧ AboveLocal n ∧ BulletLocal n ∧ ColAbove lim n.column

/-- The invariant of every definition: its position. -/
def DQ (lim : Option Nat) (d : Definition) : Prop := ColAbove lim d.column

/-- A node with its invariants. -/
abbrev SNode (c : Ctx) (lim : Option Nat) :=
  {n : Node // Node.Every (NP c lim) (DQ lim) n}

/-- A definition with its invariants. -/
abbrev SDef (c : Ctx) (lim : Option Nat) :=
  {d : Definition // Definition.Every (NP c lim) (DQ lim) d}

/-- An unparenthesized infix or prefix operator node. -/
def Bare (n : Node) : Prop := n.isBareOp .infix ∨ n.isBareOp .pre

/-- A node that is not a bare operator. -/
abbrev NB (c : Ctx) (lim : Option Nat) := {n : SNode c lim // ¬Bare n.val}

/-- `Node.Every` holds at the root. -/
theorem every_root {p : Node → Prop} {q : Definition → Prop} {n : Node}
    (h : Node.Every p q n) : p n := by
  cases n; exact h.1

/-- A node lies right of the limit. -/
theorem snode_col {c : Ctx} {lim : Option Nat} (n : SNode c lim) :
    ColAbove lim n.val.column :=
  (every_root n.property).2.2.2

/-- The nodes of a list of nodes with invariant. -/
theorem everyList_vals {p : Node → Prop} {q : Definition → Prop}
    (l : List {n : Node // Node.Every p q n}) :
    Node.EveryList p q (l.map Subtype.val) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact ⟨x.property, ih⟩

/-- `Node.EveryList` of an append. -/
theorem everyList_append {p : Node → Prop} {q : Definition → Prop}
    {l1 l2 : List Node} (h1 : Node.EveryList p q l1)
    (h2 : Node.EveryList p q l2) : Node.EveryList p q (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons x xs ih => exact ⟨h1.1, ih h1.2⟩

/-- `Node.EveryList` for a member. -/
theorem everyList_mem {p : Node → Prop} {q : Definition → Prop}
    {l : List Node} (h : Node.EveryList p q l) {x : Node} (hx : x ∈ l) :
    Node.Every p q x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    cases hx with
    | head => exact h.1
    | tail _ hm => exact ih h.2 hm

/-- The definitions of a list of definitions with invariant. -/
theorem defEveryList_vals {p : Node → Prop} {q : Definition → Prop}
    (l : List {d : Definition // Definition.Every p q d}) :
    Definition.EveryList p q (l.map Subtype.val) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact ⟨x.property, ih⟩

/-- The substitutions of a list of substitutions with invariant. -/
theorem everySubst_vals {p : Node → Prop} {q : Definition → Prop}
    (l : List (String × {n : Node // Node.Every p q n})) :
    Node.EverySubst p q (l.map fun s => (s.1, s.2.val)) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact ⟨x.2.property, ih⟩

/-- The invariant of a node whose kind has no precedence or column
obligations. -/
theorem np_plain {c : Ctx} {lim : Option Nat} {k : NodeKind} {t : String}
    {ops : List Node} {l col : Nat} {par : Bool} {defs : List Definition}
    (hk : k ≠ .infix ∧ k ≠ .pre ∧ k ≠ .bullets) (hcol : ColAbove lim col) :
    NP c lim (.mk k t ops l col par defs) := by
  refine ⟨fun h => absurd h hk.1, ⟨fun h => absurd h hk.1,
    fun h => absurd h hk.2.1⟩, fun h => absurd h hk.2.2, hcol⟩

/-- A node of a kind other than infix and prefix is no bare operator. -/
theorem not_bare_mk {k : NodeKind} {t : String} {ops : List Node}
    {l col : Nat} {par : Bool} {defs : List Definition}
    (hk : k ≠ .infix ∧ k ≠ .pre) : ¬Bare (.mk k t ops l col par defs) := by
  intro h
  rcases h with h | h
  · exact hk.1 h.2
  · exact hk.2 h.2

/-- `tla_nodet{kind, text, line, column}` with operands, for a kind other
than infix, prefix and bullets. -/
def mkNode {c : Ctx} {lim : Option Nat} (k : NodeKind) (text : String)
    (ops : List (SNode c lim)) (line col : Nat) (hcol : ColAbove lim col)
    (hk : k ≠ .infix ∧ k ≠ .pre ∧ k ≠ .bullets := by decide) : NB c lim :=
  ⟨⟨.mk k text (ops.map Subtype.val) line col false [],
    ⟨np_plain hk hcol, everyList_vals ops, trivial⟩⟩,
    not_bare_mk ⟨hk.1, hk.2.1⟩⟩

/-- `node(kind, t, text)` with operands, `t` a token right of the limit. -/
def mkAt {c : Ctx} {lim : Option Nat} (k : NodeKind) (t : Token)
    (ht : ColAbove lim t.column) (text : String) (ops : List (SNode c lim))
    (hk : k ≠ .infix ∧ k ≠ .pre ∧ k ≠ .bullets := by decide) : NB c lim :=
  mkNode k text ops t.line t.column ht hk

/-- A LET node with its definitions. -/
def mkLet {c : Ctx} {lim : Option Nat} (t : Token)
    (ht : ColAbove lim t.column) (defs : List (SDef c lim))
    (body : SNode c lim) : NB c lim :=
  ⟨⟨.mk .letIn "" [body.val] t.line t.column false (defs.map Subtype.val),
    ⟨np_plain (by decide) ht, ⟨body.property, trivial⟩,
      defEveryList_vals defs⟩⟩, not_bare_mk (by decide)⟩

/-- `n.parenthesized = true`. -/
def setParen {c : Ctx} {lim : Option Nat} (n : SNode c lim) : NB c lim :=
  match n with
  | ⟨.mk k t ops l col _ defs, h⟩ =>
    ⟨⟨.mk k t ops l col true defs, ⟨h.1, h.2.1, h.2.2⟩⟩, by
      intro hb
      rcases hb with hb | hb <;> exact Bool.noConfusion hb.1⟩

/-- A definition with its invariants. -/
def mkDef {c : Ctx} {lim : Option Nat} (kind : DefKind) (name : String)
    (params : List String) (bounds : List (SNode c lim))
    (body : List (SNode c lim)) (isLocal : Bool) (nt : Token)
    (hnt : ColAbove lim nt.column) (module : String)
    (subst : List (String × SNode c lim)) : SDef c lim :=
  ⟨.mk kind name params (bounds.map Subtype.val) (body.map Subtype.val)
      isLocal nt.line nt.column module (subst.map fun s => (s.1, s.2.val)),
    ⟨hnt, everyList_vals bounds, everyList_vals body, everySubst_vals subst⟩⟩

/-- The operands of a node, with their invariants. -/
def children {c : Ctx} {lim : Option Nat} (n : SNode c lim) :
    List (SNode c lim) :=
  match n with
  | ⟨.mk _ _ ops _ _ _ _, h⟩ =>
    ops.attach.map fun x => ⟨x.val, everyList_mem h.2.1 x.property⟩

/-- The two operands of an infix node (which has at least two). -/
def infixOperands {c : Ctx} {lim : Option Nat} (n : SNode c lim)
    (hk : n.val.kind = .infix) : SNode c lim × SNode c lim :=
  match n, hk with
  | ⟨.mk _ _ ops _ _ _ _, h⟩, hk =>
    match ops, h, (every_root h).1 hk with
    | x :: y :: _, h, _ =>
      (⟨x, h.2.1.1⟩, ⟨y, h.2.1.2.1⟩)
    | [_], _, hl => False.elim (by
        obtain ⟨_, _, _, _, he, hne, _⟩ := hl
        simp only [Node.operands, List.cons.injEq] at he
        exact hne he.2.symm)
    | [], _, hl => False.elim (by
        obtain ⟨_, _, _, _, he, _, _⟩ := hl
        simp [Node.operands] at he)

end TlaFrontend.Parser
