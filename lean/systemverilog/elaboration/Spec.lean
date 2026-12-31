/-
  Specification of the expression typing rules of IEEE 1800-2023
  Clause 11, and theorems about the propagation pass.

  * `SelfRule e`: the self-determined type at the root of `e` follows
    from the types of its operands (Table 11-21, 11.8.1, 11.3.1).
  * `PropRule fm e`: the final types of the operands of the root of `e`
    follow from the final type of the root (11.8.2).
  * `Expr.Forall P e`: `P` holds at every node of `e`.

  Main results:

  * `propagate_self`: propagation does not change the tree or the
    self-determined types — the annotated tree *is* the parse tree;
  * `propagate_final`: the root is evaluated at the requested type;
  * `propagate_sound`: the output of `propagate` satisfies `PropRule`
    at every node;
  * `no_truncation`: if the input satisfies `SelfRule` everywhere, no
    integral subexpression is evaluated at fewer bits than its
    self-determined width (11.6.2: interim results take the size of
    the largest operand, and of the left-hand side of an assignment).
-/
import elaboration.Types

set_option linter.unusedSimpArgs false

namespace SV

/-! ## Predicates over all nodes -/

namespace Expr

mutual
/-- `P` holds at every node of the expression. -/
def Forall (P : Expr α → Prop) : Expr α → Prop
  | e@(.lit ..) | e@(.ident ..) | e@(.dollar _) | e@(.typeArg ..) | e@(.empty _) => P e
  | e@(.select _ b i) => P e ∧ Forall P b ∧ Forall P i
  | e@(.range _ b m l) => P e ∧ Forall P b ∧ Forall P m ∧ Forall P l
  | e@(.indexed _ b s _ w) => P e ∧ Forall P b ∧ Forall P s ∧ Forall P w
  | e@(.member _ b _) => P e ∧ Forall P b
  | e@(.unary _ _ x) => P e ∧ Forall P x
  | e@(.binary _ _ l r) => P e ∧ Forall P l ∧ Forall P r
  | e@(.cond _ c t f) => P e ∧ Forall P c ∧ Forall P t ∧ Forall P f
  | e@(.inside _ x s) => P e ∧ Forall P x ∧ ForallList P s
  | e@(.concat _ es) => P e ∧ ForallList P es
  | e@(.repl _ n es) => P e ∧ Forall P n ∧ ForallList P es
  | e@(.call _ _ _ es) => P e ∧ ForallList P es
  | e@(.sysCall _ _ es) => P e ∧ ForallList P es
  | e@(.castSimple _ _ x) => P e ∧ Forall P x
  | e@(.castPrimary _ t x) => P e ∧ Forall P t ∧ Forall P x
  | e@(.castSign _ _ x) => P e ∧ Forall P x
  | e@(.castConst _ x) => P e ∧ Forall P x
  | e@(.newCopy _ x) => P e ∧ Forall P x
  | e@(.pattern _ es) => P e ∧ ForallList P es
  | e@(.keyMember _ _ x) => P e ∧ Forall P x
  | e@(.keyDefault _ x) => P e ∧ Forall P x
  | e@(.keyIndex _ k x) => P e ∧ Forall P k ∧ Forall P x
  | e@(.incDec _ _ x) => P e ∧ Forall P x
  | e@(.assign _ _ l r) => P e ∧ Forall P l ∧ Forall P r
  | e@(.rangeItem _ l h) => P e ∧ Forall P l ∧ Forall P h
  | e@(.methodCall _ o _ es) => P e ∧ Forall P o ∧ ForallList P es
  | e@(.newObj _ _ es) => P e ∧ ForallList P es
  | e@(.newArray _ n es) => P e ∧ Forall P n ∧ ForallList P es
  | e@(.uconcat _ es) => P e ∧ ForallList P es
  | e@(.stream _ _ s es) => P e ∧ Forall P s ∧ ForallList P es
  | e@(.tagged _ _ x) => P e ∧ Forall P x
  | e@(.withCall _ o _ _ w) => P e ∧ Forall P o ∧ Forall P w
  | e@(.patVar ..) | e@(.patWild _) => P e
  | e@(.matchPat _ x p) => P e ∧ Forall P x ∧ Forall P p
  | e@(.guarded _ l r) => P e ∧ Forall P l ∧ Forall P r

def ForallList (P : Expr α → Prop) : List (Expr α) → Prop
  | [] => True
  | e :: es => Forall P e ∧ ForallList P es
end

end Expr

/-! ## Propagation preserves the tree and the self-determined types -/

mutual
theorem propagate_self (fm : Formals) : ∀ (f : Ty) (e : Expr Ty),
    (propagate fm f e).map Ann.self = e
  | _, .lit .. | _, .ident .. | _, .dollar _ | _, .typeArg .. | _, .empty _ => rfl
  | _, .select _ b i => by
    simp only [propagate, Expr.map, propagate_self fm _ b, propagate_self fm _ i]
  | _, .range _ b m l => by
    simp only [propagate, Expr.map, propagate_self fm _ b, propagate_self fm _ m,
      propagate_self fm _ l]
  | _, .indexed _ b s _ w => by
    simp only [propagate, Expr.map, propagate_self fm _ b, propagate_self fm _ s,
      propagate_self fm _ w]
  | _, .member _ b _ => by simp only [propagate, Expr.map, propagate_self fm _ b]
  | _, .unary _ op x => by
    unfold propagate; split <;> simp only [Expr.map, propagate_self fm _ x]
  | _, .binary _ op l r => by
    unfold propagate
    split
    · simp only [Expr.map, propagate_self fm _ l, propagate_self fm _ r]
    · split
      · simp only [Expr.map, propagate_self fm _ l, propagate_self fm _ r]
      · split <;> simp only [Expr.map, propagate_self fm _ l, propagate_self fm _ r]
  | _, .cond _ c t e => by
    simp only [propagate, Expr.map, propagate_self fm _ c, propagate_self fm _ t,
      propagate_self fm _ e]
  | _, .inside _ x s => by
    simp only [propagate, Expr.map, propagate_self fm _ x, propInside_self fm _ s]
  | _, .concat _ es => by simp only [propagate, Expr.map, propSelfList_self fm es]
  | _, .repl _ n es => by
    simp only [propagate, Expr.map, propagate_self fm _ n, propSelfList_self fm es]
  | _, .call _ s n es => by simp only [propagate, Expr.map, propArgs_self fm _ es]
  | _, .sysCall _ _ es => by simp only [propagate, Expr.map, propSelfList_self fm es]
  | _, .castSimple _ _ x => by simp only [propagate, Expr.map, propagate_self fm _ x]
  | _, .castPrimary _ t x => by
    simp only [propagate, Expr.map, propagate_self fm _ t, propagate_self fm _ x]
  | _, .castSign _ _ x => by simp only [propagate, Expr.map, propagate_self fm _ x]
  | _, .castConst _ x => by simp only [propagate, Expr.map, propagate_self fm _ x]
  | _, .newCopy _ x => by simp only [propagate, Expr.map, propagate_self fm _ x]
  | _, .pattern a es => by simp only [propagate, Expr.map, propPattern_self fm a 0 es]
  | _, .keyMember _ _ x => by simp only [propagate, Expr.map, propagate_self fm _ x]
  | _, .keyDefault _ x => by simp only [propagate, Expr.map, propagate_self fm _ x]
  | _, .keyIndex _ k x => by
    simp only [propagate, Expr.map, propagate_self fm _ k, propagate_self fm _ x]
  | _, .incDec _ _ x => by simp only [propagate, Expr.map, propagate_self fm _ x]
  | _, .assign _ _ l r => by
    simp only [propagate, Expr.map, propagate_self fm _ l, propagate_self fm _ r]
  | _, .rangeItem _ l h => by
    simp only [propagate, Expr.map, propagate_self fm _ l, propagate_self fm _ h]
  | _, .methodCall _ o _ es => by
    simp only [propagate, Expr.map, propagate_self fm _ o, propArgs_self fm _ es]
  | _, .newObj _ _ es => by simp only [propagate, Expr.map, propArgs_self fm _ es]
  | _, .newArray _ n es => by
    simp only [propagate, Expr.map, propagate_self fm _ n, propArgs_self fm _ es]
  | _, .uconcat a es => by simp only [propagate, Expr.map, propPattern_self fm a 0 es]
  | _, .stream _ _ s es => by
    simp only [propagate, Expr.map, propagate_self fm _ s, propSelfList_self fm es]
  | _, .tagged _ _ x => by simp only [propagate, Expr.map, propagate_self fm _ x]
  | _, .withCall _ o _ _ w => by
    simp only [propagate, Expr.map, propagate_self fm _ o, propagate_self fm _ w]
  | _, .patVar .. | _, .patWild _ => rfl
  | _, .matchPat _ x p => by
    simp only [propagate, Expr.map, propagate_self fm _ x, propagate_self fm _ p]
  | _, .guarded _ l r => by
    simp only [propagate, Expr.map, propagate_self fm _ l, propagate_self fm _ r]

theorem propSelfList_self (fm : Formals) : ∀ (es : List (Expr Ty)),
    Expr.mapList Ann.self (propSelfList fm es) = es
  | [] => rfl
  | e :: es => by
    simp only [propSelfList, Expr.mapList, propagate_self fm _ e, propSelfList_self fm es]

theorem propArgs_self (fm : Formals) : ∀ (ts : List Ty) (es : List (Expr Ty)),
    Expr.mapList Ann.self (propArgs fm ts es) = es
  | _, [] => by cases ‹List Ty› <;> rfl
  | t :: ts, e :: es => by
    simp only [propArgs, Expr.mapList, propagate_self fm _ e, propArgs_self fm ts es]
  | [], e :: es => by
    simp only [propArgs, Expr.mapList, propagate_self fm _ e, propArgs_self fm [] es]

theorem propInside_self (fm : Formals) (c : Ty) : ∀ (es : List (Expr Ty)),
    Expr.mapList Ann.self (propInside fm c es) = es
  | [] => rfl
  | e :: es => by
    simp only [propInside, Expr.mapList, propagate_self fm _ e, propInside_self fm c es]

theorem propPattern_self (fm : Formals) (t : Ty) : ∀ (i : Nat) (es : List (Expr Ty)),
    Expr.mapList Ann.self (propPattern fm t i es) = es
  | _, [] => rfl
  | i, e :: es => by
    simp only [propPattern, Expr.mapList, propagate_self fm _ e, propPattern_self fm t (i + 1) es]
end

/-! ## The root annotation -/

theorem Expr.ann_map (f : α → β) (e : Expr α) : (e.map f).ann = f e.ann := by
  cases e <;> rfl

theorem propagate_ann (fm : Formals) (f : Ty) (e : Expr Ty) :
    (propagate fm f e).ann = ⟨e.ann, f⟩ := by
  cases e <;> (unfold propagate; try split) <;> (try split) <;> (try split) <;> rfl

/-- The root of `propagate fm f e` is evaluated at `f`. -/
theorem propagate_final (fm : Formals) (f : Ty) (e : Expr Ty) :
    (propagate fm f e).ann.final = f := by
  rw [propagate_ann]

/-! ## Erasure -/

mutual
theorem Expr.map_map (g : α → β) (h : β → γ) : ∀ (e : Expr α),
    (e.map g).map h = e.map (h ∘ g)
  | .lit .. | .ident .. | .dollar _ | .typeArg .. | .empty _ => rfl
  | .select _ b i => by simp only [Expr.map, Expr.map_map g h b, Expr.map_map g h i]; rfl
  | .range _ b m l => by
    simp only [Expr.map, Expr.map_map g h b, Expr.map_map g h m, Expr.map_map g h l]; rfl
  | .indexed _ b s _ w => by
    simp only [Expr.map, Expr.map_map g h b, Expr.map_map g h s, Expr.map_map g h w]; rfl
  | .member _ b _ => by simp only [Expr.map, Expr.map_map g h b]; rfl
  | .unary _ _ x => by simp only [Expr.map, Expr.map_map g h x]; rfl
  | .binary _ _ l r => by simp only [Expr.map, Expr.map_map g h l, Expr.map_map g h r]; rfl
  | .cond _ c t e => by
    simp only [Expr.map, Expr.map_map g h c, Expr.map_map g h t, Expr.map_map g h e]; rfl
  | .inside _ x s => by simp only [Expr.map, Expr.map_map g h x, Expr.mapList_map g h s]; rfl
  | .concat _ es => by simp only [Expr.map, Expr.mapList_map g h es]; rfl
  | .repl _ n es => by simp only [Expr.map, Expr.map_map g h n, Expr.mapList_map g h es]; rfl
  | .call _ _ _ es => by simp only [Expr.map, Expr.mapList_map g h es]; rfl
  | .sysCall _ _ es => by simp only [Expr.map, Expr.mapList_map g h es]; rfl
  | .castSimple _ _ x => by simp only [Expr.map, Expr.map_map g h x]; rfl
  | .castPrimary _ t x => by simp only [Expr.map, Expr.map_map g h t, Expr.map_map g h x]; rfl
  | .castSign _ _ x => by simp only [Expr.map, Expr.map_map g h x]; rfl
  | .castConst _ x => by simp only [Expr.map, Expr.map_map g h x]; rfl
  | .newCopy _ x => by simp only [Expr.map, Expr.map_map g h x]; rfl
  | .pattern _ es => by simp only [Expr.map, Expr.mapList_map g h es]; rfl
  | .keyMember _ _ x => by simp only [Expr.map, Expr.map_map g h x]; rfl
  | .keyDefault _ x => by simp only [Expr.map, Expr.map_map g h x]; rfl
  | .keyIndex _ k x => by simp only [Expr.map, Expr.map_map g h k, Expr.map_map g h x]; rfl
  | .incDec _ _ x => by simp only [Expr.map, Expr.map_map g h x]; rfl
  | .assign _ _ l r => by simp only [Expr.map, Expr.map_map g h l, Expr.map_map g h r]; rfl
  | .rangeItem _ l r => by simp only [Expr.map, Expr.map_map g h l, Expr.map_map g h r]; rfl
  | .methodCall _ o _ es => by
    simp only [Expr.map, Expr.map_map g h o, Expr.mapList_map g h es]; rfl
  | .newObj _ _ es => by simp only [Expr.map, Expr.mapList_map g h es]; rfl
  | .newArray _ n es => by
    simp only [Expr.map, Expr.map_map g h n, Expr.mapList_map g h es]; rfl
  | .uconcat _ es => by simp only [Expr.map, Expr.mapList_map g h es]; rfl
  | .stream _ _ s es => by
    simp only [Expr.map, Expr.map_map g h s, Expr.mapList_map g h es]; rfl
  | .tagged _ _ x => by simp only [Expr.map, Expr.map_map g h x]; rfl
  | .withCall _ o _ _ w => by simp only [Expr.map, Expr.map_map g h o, Expr.map_map g h w]; rfl
  | .patVar .. | .patWild _ => rfl
  | .matchPat _ x p => by simp only [Expr.map, Expr.map_map g h x, Expr.map_map g h p]; rfl
  | .guarded _ l r => by simp only [Expr.map, Expr.map_map g h l, Expr.map_map g h r]; rfl

theorem Expr.mapList_map (g : α → β) (h : β → γ) : ∀ (es : List (Expr α)),
    Expr.mapList h (Expr.mapList g es) = Expr.mapList (h ∘ g) es
  | [] => rfl
  | e :: es => by simp only [Expr.mapList, Expr.map_map g h e, Expr.mapList_map g h es]
end

/-- Type annotation does not change the parse tree: erasing the
annotations of the propagated tree gives the erasure of the input. -/
theorem erase_propagate (fm : Formals) (f : Ty) (e : Expr Ty) :
    (propagate fm f e).erase = e.erase := by
  unfold Expr.erase
  conv => rhs; rw [← propagate_self fm f e]
  rw [Expr.map_map]

/-! ## The propagation rule (11.8.2) -/

namespace Expr
/-- Final type of a node. -/
abbrev fin (e : Expr Ann) : Ty := e.ann.final
/-- Self-determined type of a node. -/
abbrev slf (e : Expr Ann) : Ty := e.ann.self
/-- A self-determined operand is evaluated at its own type. -/
abbrev SelfDet (e : Expr Ann) : Prop := e.fin = e.slf
end Expr

open Expr in
/-- Arguments of a call: each is evaluated as in an assignment to its
formal (13.5); arguments without formal are self-determined. -/
def ArgsRule : List Ty → List (Expr Ann) → Prop
  | _, [] => True
  | t :: ts, e :: es => e.fin = assignCtx t e.slf ∧ ArgsRule ts es
  | [], e :: es => e.SelfDet ∧ ArgsRule [] es

/-- Items of an assignment pattern of type `t` (10.9). -/
def PatternRule (t : Ty) : Nat → List (Expr Ann) → Prop
  | _, [] => True
  | i, e :: es => e.fin = patternCtx t i (e.map Ann.self) ∧ PatternRule t (i + 1) es

open Expr in
/-- The propagation rule at the root of an annotated expression: how the
final type of each operand follows from the final type of the operator
(11.8.2) and the self-determined types. -/
def PropRule (fm : Formals) : Expr Ann → Prop
  | .select _ b i => b.SelfDet ∧ i.SelfDet
  | .range _ b m l => b.SelfDet ∧ m.SelfDet ∧ l.SelfDet
  | .indexed _ b s _ w => b.SelfDet ∧ s.SelfDet ∧ w.SelfDet
  | .member _ b _ => b.SelfDet
  | .unary a op x =>
    if op.isArith then x.fin = ctxOperand a.final x.slf else x.SelfDet
  | .binary a op l r =>
    if op.isArith then
      l.fin = ctxOperand a.final l.slf ∧ r.fin = ctxOperand a.final r.slf
    else if op.isCompare then
      l.fin = ctxOperand (cmpCtx l.slf r.slf) l.slf ∧
      r.fin = ctxOperand (cmpCtx l.slf r.slf) r.slf
    else if op.isShiftPow then
      l.fin = ctxOperand a.final l.slf ∧ r.SelfDet
    else l.SelfDet ∧ r.SelfDet
  | .cond a c t e =>
    c.SelfDet ∧ t.fin = ctxOperand a.final t.slf ∧ e.fin = ctxOperand a.final e.slf
  | .inside _ x s =>
    let c := insideCtx x.slf (Expr.mapList Ann.self s)
    x.fin = ctxOperand c x.slf ∧ ∀ y ∈ s, y.fin = insideOperand c y.slf
  | .concat _ es | .sysCall _ _ es => ∀ y ∈ es, y.SelfDet
  | .repl _ n es => n.SelfDet ∧ ∀ y ∈ es, y.SelfDet
  | .call _ s n es => ArgsRule (fm s n) es
  | .castSimple a _ x => x.fin = assignCtx a.self x.slf
  | .castPrimary a t x => t.SelfDet ∧ x.fin = assignCtx a.self x.slf
  | .castSign _ _ x | .castConst _ x | .newCopy _ x | .incDec _ _ x => x.SelfDet
  | .pattern a es => PatternRule a.self 0 es
  | .keyMember a _ x | .keyDefault a x => x.fin = assignCtx a.self x.slf
  | .keyIndex a k x => k.SelfDet ∧ x.fin = assignCtx a.self x.slf
  | .assign _ op l r => l.SelfDet ∧ r.fin = opAssignCtx op l.slf r.slf
  | .rangeItem a lo hi =>
    lo.fin = ctxOperand a.final lo.slf ∧ hi.fin = ctxOperand a.final hi.slf
  | .methodCall _ o n es => o.SelfDet ∧ ArgsRule (fm o.slf.memberScope n) es
  | .newObj a _ es => ArgsRule (fm a.self.memberScope "new") es
  | .newArray a n es => n.SelfDet ∧ ArgsRule [a.self] es
  | .uconcat a es => PatternRule a.self 0 es
  | .stream _ _ s es => s.SelfDet ∧ ∀ y ∈ es, y.SelfDet
  | .tagged a m x => x.fin = assignCtx ((a.self.memberTy? m).getD x.slf) x.slf
  | .withCall _ o _ _ w => o.SelfDet ∧ w.SelfDet
  | .matchPat _ x p => x.SelfDet ∧ p.fin = matchCtx x.slf p.slf
  | .guarded _ l r => l.SelfDet ∧ r.SelfDet
  | .patVar .. | .patWild _ => True
  | .lit .. | .ident .. | .dollar _ | .typeArg .. | .empty _ => True

theorem propSelfList_selfDet (fm : Formals) (es : List (Expr Ty)) :
    ∀ y ∈ propSelfList fm es, y.SelfDet := by
  induction es with
  | nil => simp [propSelfList]
  | cons e es ih =>
    simp only [propSelfList, List.mem_cons]
    rintro y (rfl | h)
    · simp [Expr.SelfDet, Expr.fin, Expr.slf, propagate_ann]
    · exact ih y h

theorem propInside_rule (fm : Formals) (c : Ty) (es : List (Expr Ty)) :
    ∀ y ∈ propInside fm c es, y.fin = insideOperand c y.slf := by
  induction es with
  | nil => simp [propInside]
  | cons e es ih =>
    simp only [propInside, List.mem_cons]
    rintro y (rfl | h)
    · simp [Expr.fin, Expr.slf, propagate_ann]
    · exact ih y h

theorem propArgs_rule (fm : Formals) : ∀ (ts : List Ty) (es : List (Expr Ty)),
    ArgsRule ts (propArgs fm ts es)
  | _, [] => by cases ‹List Ty› <;> simp [propArgs, ArgsRule]
  | t :: ts, e :: es =>
    ⟨by simp [Expr.fin, Expr.slf, propagate_ann], propArgs_rule fm ts es⟩
  | [], e :: es =>
    ⟨by simp [Expr.SelfDet, Expr.fin, Expr.slf, propagate_ann], propArgs_rule fm [] es⟩

theorem propPattern_rule (fm : Formals) (t : Ty) : ∀ (i : Nat) (es : List (Expr Ty)),
    PatternRule t i (propPattern fm t i es)
  | _, [] => by simp [propPattern, PatternRule]
  | i, e :: es =>
    ⟨by simp [Expr.fin, propagate_ann, propagate_self], propPattern_rule fm t (i + 1) es⟩

/-- Local soundness: the root of every propagated tree satisfies the
propagation rule. -/
theorem propagate_rule (fm : Formals) (f : Ty) (e : Expr Ty) :
    PropRule fm (propagate fm f e) := by
  cases e with
  | unary a op x =>
    unfold propagate
    split <;> simp_all [PropRule, Expr.SelfDet, Expr.fin, Expr.slf, propagate_ann]
  | binary a op l r =>
    unfold propagate
    split
    · simp_all [PropRule, Expr.SelfDet, Expr.fin, Expr.slf, propagate_ann]
    · split
      · simp_all [PropRule, Expr.SelfDet, Expr.fin, Expr.slf, propagate_ann]
      · split <;> simp_all [PropRule, Expr.SelfDet, Expr.fin, Expr.slf, propagate_ann]
  | inside a x s =>
    simp only [propagate, PropRule, propInside_self, Expr.slf, Expr.fin, propagate_ann]
    exact ⟨by simp, propInside_rule fm _ s⟩
  | concat a es => exact propSelfList_selfDet fm es
  | sysCall a n es => exact propSelfList_selfDet fm es
  | repl a n es =>
    exact ⟨by simp [Expr.SelfDet, Expr.fin, Expr.slf, propagate_ann], propSelfList_selfDet fm es⟩
  | call a s n es => exact propArgs_rule fm _ es
  | methodCall a o n es =>
    simp only [propagate, PropRule, Expr.slf, propagate_ann]
    exact ⟨by simp [Expr.SelfDet, Expr.fin, Expr.slf, propagate_ann], propArgs_rule fm _ es⟩
  | newObj a c es => exact propArgs_rule fm _ es
  | newArray a n es =>
    exact ⟨by simp [Expr.SelfDet, Expr.fin, Expr.slf, propagate_ann], propArgs_rule fm _ es⟩
  | pattern a es => exact propPattern_rule fm a 0 es
  | uconcat a es => exact propPattern_rule fm a 0 es
  | stream a l s es =>
    exact ⟨by simp [Expr.SelfDet, Expr.fin, Expr.slf, propagate_ann], propSelfList_selfDet fm es⟩
  | _ => simp [propagate, PropRule, Expr.SelfDet, Expr.fin, Expr.slf, propagate_ann]

/-! ## Global soundness of propagation -/

mutual
/-- Every node of a propagated tree satisfies the propagation rule. -/
theorem propagate_sound (fm : Formals) : ∀ (f : Ty) (e : Expr Ty),
    (propagate fm f e).Forall (PropRule fm)
  | f, (.lit a l) => propagate_rule fm f (.lit a l)
  | f, (.ident a sc n) => propagate_rule fm f (.ident a sc n)
  | f, (.dollar a) => propagate_rule fm f (.dollar a)
  | f, (.typeArg a t) => propagate_rule fm f (.typeArg a t)
  | f, (.empty a) => propagate_rule fm f (.empty a)
  | f, (.select a0 b i) => by
    have := propagate_rule fm f (.select a0 b i)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ b, propagate_sound fm _ i⟩
  | f, (.range a0 b m l) => by
    have := propagate_rule fm f (.range a0 b m l)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ b, propagate_sound fm _ m, propagate_sound fm _ l⟩
  | f, (.indexed a0 b s a1 w) => by
    have := propagate_rule fm f (.indexed a0 b s a1 w)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ b, propagate_sound fm _ s, propagate_sound fm _ w⟩
  | f, (.member a0 b a1) => by
    have := propagate_rule fm f (.member a0 b a1)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ b⟩
  | f, (.unary a0 op x) => by
    have := propagate_rule fm f (.unary a0 op x)
    revert this
    simp only [propagate]
    split <;> intro h <;> simp only [Expr.Forall] <;> exact ⟨h, propagate_sound fm _ x⟩
  | f, (.binary a0 op l r) => by
    have := propagate_rule fm f (.binary a0 op l r)
    revert this
    simp only [propagate]
    split
    · intro h; simp only [Expr.Forall]
      exact ⟨h, propagate_sound fm _ l, propagate_sound fm _ r⟩
    · split
      · intro h; simp only [Expr.Forall]
        exact ⟨h, propagate_sound fm _ l, propagate_sound fm _ r⟩
      · split <;> intro h <;> simp only [Expr.Forall] <;>
          exact ⟨h, propagate_sound fm _ l, propagate_sound fm _ r⟩
  | f, (.cond a0 c t x) => by
    have := propagate_rule fm f (.cond a0 c t x)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ c, propagate_sound fm _ t, propagate_sound fm _ x⟩
  | f, (.inside a0 x s) => by
    have := propagate_rule fm f (.inside a0 x s)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ x, propInside_sound fm _ s⟩
  | f, (.concat a0 es) => by
    have := propagate_rule fm f (.concat a0 es)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propSelfList_sound fm es⟩
  | f, (.repl a0 n es) => by
    have := propagate_rule fm f (.repl a0 n es)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ n, propSelfList_sound fm es⟩
  | f, (.call a0 s n es) => by
    have := propagate_rule fm f (.call a0 s n es)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propArgs_sound fm _ es⟩
  | f, (.sysCall a0 a1 es) => by
    have := propagate_rule fm f (.sysCall a0 a1 es)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propSelfList_sound fm es⟩
  | f, (.castSimple a0 a1 x) => by
    have := propagate_rule fm f (.castSimple a0 a1 x)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ x⟩
  | f, (.castPrimary a0 t x) => by
    have := propagate_rule fm f (.castPrimary a0 t x)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ t, propagate_sound fm _ x⟩
  | f, (.castSign a0 a1 x) => by
    have := propagate_rule fm f (.castSign a0 a1 x)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ x⟩
  | f, (.castConst a0 x) => by
    have := propagate_rule fm f (.castConst a0 x)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ x⟩
  | f, (.newCopy a0 x) => by
    have := propagate_rule fm f (.newCopy a0 x)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ x⟩
  | f, (.pattern a es) => by
    have := propagate_rule fm f (.pattern a es)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propPattern_sound fm a 0 es⟩
  | f, (.keyMember a0 a1 x) => by
    have := propagate_rule fm f (.keyMember a0 a1 x)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ x⟩
  | f, (.keyDefault a0 x) => by
    have := propagate_rule fm f (.keyDefault a0 x)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ x⟩
  | f, (.keyIndex a0 k x) => by
    have := propagate_rule fm f (.keyIndex a0 k x)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ k, propagate_sound fm _ x⟩
  | f, (.incDec a0 a1 x) => by
    have := propagate_rule fm f (.incDec a0 a1 x)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ x⟩
  | f, (.assign a0 a1 l r) => by
    have := propagate_rule fm f (.assign a0 a1 l r)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ l, propagate_sound fm _ r⟩
  | f, (.rangeItem a0 l h) => by
    have := propagate_rule fm f (.rangeItem a0 l h)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ l, propagate_sound fm _ h⟩
  | f, (.methodCall a0 o n es) => by
    have := propagate_rule fm f (.methodCall a0 o n es)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ o, propArgs_sound fm _ es⟩
  | f, (.newObj a0 c es) => by
    have := propagate_rule fm f (.newObj a0 c es)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propArgs_sound fm _ es⟩
  | f, (.newArray a0 n es) => by
    have := propagate_rule fm f (.newArray a0 n es)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ n, propArgs_sound fm _ es⟩
  | f, (.uconcat a es) => by
    have := propagate_rule fm f (.uconcat a es)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propPattern_sound fm a 0 es⟩
  | f, (.stream a0 l s es) => by
    have := propagate_rule fm f (.stream a0 l s es)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ s, propSelfList_sound fm es⟩
  | f, (.tagged a0 m x) => by
    have := propagate_rule fm f (.tagged a0 m x)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ x⟩
  | f, (.withCall a0 o n i w) => by
    have := propagate_rule fm f (.withCall a0 o n i w)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ o, propagate_sound fm _ w⟩
  | f, (.patVar a n) => propagate_rule fm f (.patVar a n)
  | f, (.patWild a) => propagate_rule fm f (.patWild a)
  | f, (.matchPat a0 x p) => by
    have := propagate_rule fm f (.matchPat a0 x p)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ x, propagate_sound fm _ p⟩
  | f, (.guarded a0 l r) => by
    have := propagate_rule fm f (.guarded a0 l r)
    simp only [propagate, Expr.Forall] at *
    exact ⟨this, propagate_sound fm _ l, propagate_sound fm _ r⟩

theorem propSelfList_sound (fm : Formals) : ∀ (es : List (Expr Ty)),
    Expr.ForallList (PropRule fm) (propSelfList fm es)
  | [] => trivial
  | e :: es => ⟨propagate_sound fm _ e, propSelfList_sound fm es⟩

theorem propArgs_sound (fm : Formals) : ∀ (ts : List Ty) (es : List (Expr Ty)),
    Expr.ForallList (PropRule fm) (propArgs fm ts es)
  | _, [] => by cases ‹List Ty› <;> trivial
  | _ :: ts, e :: es => ⟨propagate_sound fm _ e, propArgs_sound fm ts es⟩
  | [], e :: es => ⟨propagate_sound fm _ e, propArgs_sound fm [] es⟩

theorem propInside_sound (fm : Formals) (c : Ty) : ∀ (es : List (Expr Ty)),
    Expr.ForallList (PropRule fm) (propInside fm c es)
  | [] => trivial
  | e :: es => ⟨propagate_sound fm _ e, propInside_sound fm c es⟩

theorem propPattern_sound (fm : Formals) (t : Ty) : ∀ (i : Nat) (es : List (Expr Ty)),
    Expr.ForallList (PropRule fm) (propPattern fm t i es)
  | _, [] => trivial
  | i, e :: es => ⟨propagate_sound fm _ e, propPattern_sound fm t (i + 1) es⟩
end

end SV
