/-
Module: Proof — reading printed labels and acceptance conditions

`Label.toHoa` and `AccCond.toHoa` (`Front/Print.lean`) print trees in the
sense of `Proof/HoaExpr.lean`; so the HOA reader reads a printed label as
a label with the same truth value, and a printed condition as a condition
that holds exactly when the printed one does and names the same sets.

* `Label.reread`, `AccCond.reread`: what the reader reads back;
* `Label.parse_toks`, `Label.eval_reread`, `AccCond.parse_toks`,
  `AccCond.holds_reread`, `AccCond.sets_reread`;
* `Label.lexesTo_toHoa`, `AccCond.lexesTo_toHoa`: the printed text lexes
  to the tokens of the tree.
-/

import Ltl2tgba.Proof.HoaLex
import Ltl2tgba.Proof.HoaExpr

namespace Ltl2tgba
namespace Hoa

/-! ## Labels -/

/-- A label as a printed tree. -/
def _root_.Ltl2tgba.Label.tree : Label → Tree Label
  | .tt => .leaf [.bool true] .tt
  | .ff => .leaf [.bool false] .ff
  | .ap i => .leaf [.int i] (.ap i)
  | .not a => .not a.tree
  | .and a b => .and a.tree b.tree
  | .or a b => .or a.tree b.tree

/-- The meaning of labels: the truth value for each list of propositions
and valuation. -/
def labelSem : ExprSem labelSyntax (List String → Valuation → Bool) where
  sem e := fun aps v => e.eval aps v
  andB f g := fun aps v => f aps v && g aps v
  orB f g := fun aps v => f aps v || g aps v
  notB f := fun aps v => !f aps v
  sem_and _ _ := rfl
  sem_or _ _ := rfl
  sem_neg f h x := by simp [labelSyntax] at h; subst h; rfl
  and_assoc _ _ _ := by funext _ _; simp [Bool.and_assoc]
  or_assoc _ _ _ := by funext _ _; simp [Bool.or_assoc]

theorem _root_.Ltl2tgba.Label.tree_isOr (a : Label) : a.tree.isOr = a.isOr := by
  cases a <;> rfl

theorem _root_.Ltl2tgba.Label.tree_isAndOr (a : Label) : a.tree.isAndOr = a.isAndOr := by
  cases a <;> rfl

theorem _root_.Ltl2tgba.Label.tree_ok (a : Label) : a.tree.Ok labelSyntax := by
  induction a with
  | tt => exact ⟨⟨_, [], rfl, by decide, by decide⟩, fun _ => rfl⟩
  | ff => exact ⟨⟨_, [], rfl, by decide, by decide⟩, fun _ => rfl⟩
  | ap i => exact ⟨⟨_, [], rfl, Token.noConfusion, Token.noConfusion⟩, fun _ => rfl⟩
  | not a ih => exact ⟨rfl, ih⟩
  | and a b iha ihb => exact ⟨iha, ihb⟩
  | or a b iha ihb => exact ⟨iha, ihb⟩

theorem _root_.Ltl2tgba.Label.tree_sem (a : Label) : a.tree.sem labelSem = fun aps v => a.eval aps v := by
  induction a with
  | tt | ff | ap => rfl
  | not a ih => simp only [Label.tree, Tree.sem, ih]; rfl
  | and a b iha ihb => simp only [Label.tree, Tree.sem, iha, ihb]; rfl
  | or a b iha ihb => simp only [Label.tree, Tree.sem, iha, ihb]; rfl

theorem _root_.Ltl2tgba.Label.parse_exists (a : Label) :
    ∃ e, parseExpr labelSyntax a.tree.toks = some e ∧ ∀ aps v, e.eval aps v = a.eval aps v := by
  obtain ⟨e, h1, h2⟩ := parseExpr_toks labelSem a.tree a.tree_ok
  refine ⟨e, h1, fun aps v => ?_⟩
  have := congrFun (congrFun h2 aps) v
  rw [Label.tree_sem] at this
  exact this

/-- The label the reader reads from the printed form of `a`. -/
def _root_.Ltl2tgba.Label.reread (a : Label) : Label := (parseExpr labelSyntax a.tree.toks).getD a

theorem _root_.Ltl2tgba.Label.parse_toks (a : Label) : parseExpr labelSyntax a.tree.toks = some a.reread := by
  obtain ⟨e, h1, _⟩ := a.parse_exists
  simp [Label.reread, h1]

/-- The label read back has the truth value of the printed one. -/
theorem _root_.Ltl2tgba.Label.eval_reread (a : Label) (aps : List String) (v : Valuation) :
    a.reread.eval aps v = a.eval aps v := by
  obtain ⟨e, h1, h2⟩ := a.parse_exists
  simp [Label.reread, h1, h2]

/-! ## Acceptance conditions -/

/-- The tokens of `Inf(i)` or `Fin(i)`. -/
def termToks (name : String) (i : Nat) : List Token :=
  [.ident name, .lparen, .int i, .rparen]

/-- An acceptance condition as a printed tree. -/
def _root_.Ltl2tgba.AccCond.tree : AccCond → Tree AccCond
  | .t => .leaf [.bool true] .t
  | .f => .leaf [.bool false] .f
  | .inf i => .leaf (termToks "Inf" i) (.inf i)
  | .fin i => .leaf (termToks "Fin" i) (.fin i)
  | .and a b => .and a.tree b.tree
  | .or a b => .or a.tree b.tree

/-- The meaning of conditions: when they hold. -/
def accSem : ExprSem accSyntax ((Nat → Prop) → Prop) where
  sem e := fun inf => e.Holds inf
  andB f g := fun inf => f inf ∧ g inf
  orB f g := fun inf => f inf ∨ g inf
  notB f := fun inf => ¬ f inf
  sem_and _ _ := rfl
  sem_or _ _ := rfl
  sem_neg f h := nomatch h
  and_assoc _ _ _ := by funext _; exact propext and_assoc
  or_assoc _ _ _ := by funext _; exact propext or_assoc

/-- The sets a condition names are below `k`. -/
def accSetsSem (k : Nat) : ExprSem accSyntax Prop where
  sem e := ∀ i ∈ e.sets, i < k
  andB p q := p ∧ q
  orB p q := p ∧ q
  notB p := p
  sem_and _ _ := propext (by simp [accSyntax, AccCond.sets, or_imp, forall_and])
  sem_or _ _ := propext (by simp [accSyntax, AccCond.sets, or_imp, forall_and])
  sem_neg f h := nomatch h
  and_assoc _ _ _ := propext and_assoc
  or_assoc _ _ _ := propext and_assoc

theorem _root_.Ltl2tgba.AccCond.tree_isOr (a : AccCond) : a.tree.isOr = a.isOr := by
  cases a <;> rfl

theorem _root_.Ltl2tgba.AccCond.tree_ok (a : AccCond) : a.tree.Ok accSyntax := by
  induction a with
  | t => exact ⟨⟨_, [], rfl, by decide, by decide⟩, fun _ => rfl⟩
  | f => exact ⟨⟨_, [], rfl, by decide, by decide⟩, fun _ => rfl⟩
  | inf i => exact ⟨⟨_, _, rfl, Token.noConfusion, Token.noConfusion⟩, fun _ => rfl⟩
  | fin i => exact ⟨⟨_, _, rfl, Token.noConfusion, Token.noConfusion⟩, fun _ => rfl⟩
  | and a b iha ihb => exact ⟨iha, ihb⟩
  | or a b iha ihb => exact ⟨iha, ihb⟩

theorem _root_.Ltl2tgba.AccCond.tree_sem (a : AccCond) : a.tree.sem accSem = fun inf => a.Holds inf := by
  induction a with
  | t | f | inf | fin => rfl
  | and a b iha ihb => simp only [AccCond.tree, Tree.sem, iha, ihb]; rfl
  | or a b iha ihb => simp only [AccCond.tree, Tree.sem, iha, ihb]; rfl

theorem _root_.Ltl2tgba.AccCond.tree_setsSem (k : Nat) (a : AccCond) :
    a.tree.sem (accSetsSem k) = ∀ i ∈ a.sets, i < k := by
  induction a with
  | t | f | inf | fin => rfl
  | and a b iha ihb =>
    simp only [AccCond.tree, Tree.sem, iha, ihb]
    exact ((accSetsSem k).sem_and a b).symm
  | or a b iha ihb =>
    simp only [AccCond.tree, Tree.sem, iha, ihb]
    exact ((accSetsSem k).sem_or a b).symm

/-- The condition the reader reads from the printed form of `a`. -/
def _root_.Ltl2tgba.AccCond.reread (a : AccCond) : AccCond := (parseExpr accSyntax a.tree.toks).getD a

theorem _root_.Ltl2tgba.AccCond.parse_toks (a : AccCond) : parseExpr accSyntax a.tree.toks = some a.reread := by
  obtain ⟨e, h1, _⟩ := parseExpr_toks accSem a.tree a.tree_ok
  simp [AccCond.reread, h1]

/-- The condition read back holds exactly when the printed one does. -/
theorem _root_.Ltl2tgba.AccCond.holds_reread (a : AccCond) (inf : Nat → Prop) :
    a.reread.Holds inf ↔ a.Holds inf := by
  obtain ⟨e, h1, h2⟩ := parseExpr_toks accSem a.tree a.tree_ok
  rw [AccCond.tree_sem] at h2
  have := congrFun h2 inf
  simp only [AccCond.reread, h1, Option.getD_some]
  exact Iff.of_eq this

/-- The condition read back names sets below `k` when the printed one
does. -/
theorem _root_.Ltl2tgba.AccCond.sets_reread (a : AccCond) (k : Nat) (h : ∀ i ∈ a.sets, i < k) :
    ∀ i ∈ a.reread.sets, i < k := by
  obtain ⟨e, h1, h2⟩ := parseExpr_toks (accSetsSem k) a.tree a.tree_ok
  rw [AccCond.tree_setsSem] at h2
  simp only [AccCond.reread, h1, Option.getD_some]
  exact (h2 ▸ h : (accSetsSem k).sem e)

/-! ## Lexing the printed expressions -/

theorem startsDelim_lit {s : String} {c : Char} {cs : List Char} (h : s.toList = c :: cs)
    (hc : Delim [c]) : StartsDelim s.toList := h ▸ startsDelim_cons hc

theorem lexesAny_paren {s : List Char} {ts : List Token} (h : LexesTo s ts) :
    LexesAny ('(' :: s ++ [')']) (parenT ts) := by
  have := (lexesAny_char_lparen.append h).append_any lexesAny_char_rparen
    (startsDelim_cons (by simp [Delim]))
  exact this.congr (by simp) (by simp [parenT])

theorem lexesTo_paren (b : Bool) {s : String} {ts : List Token} (h : LexesTo s.toList ts) :
    LexesTo (LTL.paren b s).toList (if b then parenT ts else ts) := by
  cases b
  · simpa [LTL.paren] using h
  · simpa [LTL.paren] using (lexesAny_paren h).to

theorem lexesTo_tt : LexesTo "t".toList [.bool true] :=
  (lexesTo_word (w := "t".toList) (by decide)).congr rfl (by decide)

theorem lexesTo_ff : LexesTo "f".toList [.bool false] :=
  (lexesTo_word (w := "f".toList) (by decide)).congr rfl (by decide)

theorem lexesAny_bar_sp : LexesAny " | ".toList [.or] := by
  have := lexesAny_space.append_any (lexesAny_char_or.append_any lexesAny_space)
  exact this.congr rfl rfl

theorem _root_.Ltl2tgba.Label.lexesTo_toHoa (a : Label) : LexesTo a.toHoa.toList a.tree.toks := by
  induction a with
  | tt => exact lexesTo_tt
  | ff => exact lexesTo_ff
  | ap i => exact lexesTo_nat i
  | not a ih =>
    have h := lexesAny_char_not.append (lexesTo_paren a.isAndOr ih)
    refine h.congr (by simp [Label.toHoa]) ?_
    simp [Label.tree, Tree.toks, Label.tree_isAndOr]
  | and a b iha ihb =>
    have hb := lexesAny_char_and.append (lexesTo_paren b.isOr ihb)
    have h := (lexesTo_paren a.isOr iha).append hb (startsDelim_cons (by simp [Delim]))
    refine h.congr (by simp [Label.toHoa]) ?_
    simp [Label.tree, Tree.toks, Label.tree_isOr]
  | or a b iha ihb =>
    have hb := lexesAny_bar_sp.append ihb
    have h := iha.append hb (startsDelim_append (startsDelim_lit (c := ' ') (cs := ['|', ' ']) (by decide)
      (by simp [Delim])))
    refine h.congr (by simp [Label.toHoa]) ?_
    simp [Label.tree, Tree.toks]

theorem lexesTo_term (name : String) (hn : IsWord name.toList)
    (hw : word name.toList = .ident name) (i : Nat) :
    LexesTo (name ++ "(" ++ toString i ++ ")").toList (termToks name i) := by
  have h1 := (lexesAny_char_lparen.append (lexesTo_nat i)).append_any lexesAny_char_rparen
    (startsDelim_cons (by simp [Delim]))
  have h := (lexesTo_word hn).append h1.to (startsDelim_cons (by simp [Delim]))
  refine h.congr (by simp) ?_
  simp [termToks, hw]

theorem _root_.Ltl2tgba.AccCond.lexesTo_toHoa (a : AccCond) : LexesTo a.toHoa.toList a.tree.toks := by
  induction a with
  | t => exact lexesTo_tt
  | f => exact lexesTo_ff
  | inf i =>
    exact (lexesTo_term "Inf" (by decide) (by decide) i).congr
      (by simp only [AccCond.toHoa, toString]; rfl) rfl
  | fin i =>
    exact (lexesTo_term "Fin" (by decide) (by decide) i).congr
      (by simp only [AccCond.toHoa, toString]; rfl) rfl
  | and a b iha ihb =>
    have hb := lexesAny_char_and.append (lexesTo_paren b.isOr ihb)
    have h := (lexesTo_paren a.isOr iha).append hb (startsDelim_cons (by simp [Delim]))
    refine h.congr (by simp [AccCond.toHoa]) ?_
    simp [AccCond.tree, Tree.toks, AccCond.tree_isOr]
  | or a b iha ihb =>
    have hb := lexesAny_char_or.append ihb
    have h := iha.append hb (startsDelim_cons (by simp [Delim]))
    refine h.congr (by simp [AccCond.toHoa]) ?_
    simp [AccCond.tree, Tree.toks]

end Hoa
end Ltl2tgba
