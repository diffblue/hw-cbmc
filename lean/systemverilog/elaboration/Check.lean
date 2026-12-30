/-
  The run-time check of annotated expressions (translation validation of
  the unverified elaborator).

  For every annotated expression, `exprCheck` decides at every node

  * `SelfRule` (`SelfSpec.lean`): the self-determined type follows the
    standard (Table 11-21, 11.8.1, ...);
  * `DeclRule`: identifiers and function calls have the type of a
    declaration of that name in the design (`DeclTable`);
  * `PropRule` (`Spec.lean`): the final types of the operands follow from
    the final type of the operator (11.8.2), with the formal argument
    types of calls read back from the arguments (`localFormals`);
  * `NT` (`NoTrunc.lean`): no integral operand is evaluated at fewer bits
    than its self-determined width, and no other operand at another type.

  `exprCheck_sound` states what an accepted expression satisfies;
  `propagate_checked` that the check accepts the output of `propagate`
  for an input that follows `SelfRule`, evaluated at an admissible type.
-/
import elaboration.NoTrunc

namespace SV

/-! ## Decidability of the propagation rule -/

/-- Equality of types with a pointer equality test first: the
annotations of a node and of its declaration usually share their types,
and structural comparisons of large structure types are slow. -/
def tyDecEqFast (a b : Ty) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b (fun _ => decEq a b)

local instance (priority := high) : DecidableEq Ty := tyDecEqFast

instance decArgsRule : (ts : List Ty) → (es : List (Expr Ann)) → Decidable (ArgsRule ts es)
  | _, [] => isTrue trivial
  | _ :: ts, _ :: es =>
    have := decArgsRule ts es
    inferInstanceAs (Decidable (_ ∧ _))
  | [], _ :: es =>
    have := decArgsRule [] es
    inferInstanceAs (Decidable (_ ∧ _))

instance decPatternRule (t : Ty) : (i : Nat) → (es : List (Expr Ann)) →
    Decidable (PatternRule t i es)
  | _, [] => isTrue trivial
  | i, _ :: es =>
    have := decPatternRule t (i + 1) es
    inferInstanceAs (Decidable (_ ∧ _))

/-- The common type of an `inside` (and of a case statement, 12.5) is
computed once, not for each operand (linear in the number of operands). -/
instance (fm : Formals) (e : Expr Ann) : Decidable (PropRule fm e) := by
  cases e with
  | inside a x s =>
    exact
      let c := insideCtx x.slf (Expr.mapList Ann.self s)
      inferInstanceAs (Decidable (x.fin = ctxOperand c x.slf ∧ ∀ y ∈ s, y.fin = ctxOperand c y.slf))
  | _ => unfold PropRule; infer_instance

instance (n : Expr Ann) : Decidable (NT n) :=
  if h : n.fin = n.slf then isTrue (by
    unfold NT
    rw [h]
    exact NoTrunc.refl _)
  else by unfold NT NoTrunc; infer_instance

/-! ## Formal argument types read back from a call -/

/-- The formal argument types of the call at the root of `e`, read back
from the final types of its arguments: the formals are not known after
elaboration, but an argument evaluated as in an assignment to a formal
of type `t` is also evaluated as in an assignment to its own final type
(`assignCtx_idem`). -/
def localFormals : Expr Ann → Formals
  | .call _ _ _ es | .methodCall _ _ _ es | .newObj _ _ es => fun _ _ => es.map Expr.fin
  | _ => fun _ _ => []

theorem assignCtx_self (s : Ty) : assignCtx s s = s := by
  unfold assignCtx
  cases hs : s.intInfo? with
  | none => rfl
  | some i => simp

theorem assignCtx_cases (t s : Ty) : assignCtx t s = s ∨
    ∃ si w, s.intInfo? = some si ∧ si.width < w ∧ assignCtx t s = .bv w si.signed si.fs := by
  unfold assignCtx
  split
  · rename_i ti si ht hs
    split
    · exact Or.inl rfl
    · rename_i hlt
      exact Or.inr ⟨si, ti.width, hs, by omega, rfl⟩
  · exact Or.inl rfl

theorem assignCtx_idem (t s : Ty) : assignCtx (assignCtx t s) s = assignCtx t s := by
  rcases assignCtx_cases t s with h | ⟨si, w, hs, hw, h⟩
  · rw [h]; exact assignCtx_self s
  · rw [h]
    have hb := bv_isInt (w := w) (by omega) si.signed si.fs
    simp only [IsInt] at hb
    unfold assignCtx
    simp only [hb, hs]
    rw [ite_neg' (by simp; omega)]

theorem argsRule_local : ∀ (ts : List Ty) (es : List (Expr Ann)),
    ArgsRule ts es → ArgsRule (es.map Expr.fin) es
  | _, [], _ => trivial
  | t :: ts, e :: es, ⟨h1, h2⟩ => by
    refine ⟨?_, argsRule_local ts es h2⟩
    rw [h1, assignCtx_idem]
  | [], e :: es, ⟨h1, h2⟩ => by
    refine ⟨?_, argsRule_local [] es h2⟩
    simp only [Expr.SelfDet] at h1
    rw [h1, assignCtx_self]

/-- The propagation rule with the formals read back from the tree. -/
def LocalPropRule (e : Expr Ann) : Prop := PropRule (localFormals e) e

instance (e : Expr Ann) : Decidable (LocalPropRule e) := by
  unfold LocalPropRule; infer_instance

theorem propRule_local (fm : Formals) (e : Expr Ann) (h : PropRule fm e) : LocalPropRule e := by
  cases e with
  | call a s n es => exact argsRule_local _ es h
  | methodCall a o n es => exact ⟨h.1, argsRule_local _ es h.2⟩
  | newObj a c es => exact argsRule_local _ es h
  | _ => exact h

mutual
theorem Expr.Forall.imp {P Q : Expr α → Prop} (himp : ∀ e, P e → Q e) :
    ∀ (e : Expr α), e.Forall P → e.Forall Q
  | .lit .., hp => himp _ hp
  | .ident .., hp => himp _ hp
  | .dollar .., hp => himp _ hp
  | .typeArg .., hp => himp _ hp
  | .empty .., hp => himp _ hp
  | .select _ b i, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp b h1, Expr.Forall.imp himp i h2⟩
  | .range _ b m l, ⟨hp0, h1, h2, h3⟩ => ⟨himp _ hp0, Expr.Forall.imp himp b h1, Expr.Forall.imp himp m h2, Expr.Forall.imp himp l h3⟩
  | .indexed _ b s _ w, ⟨hp0, h1, h2, h3⟩ => ⟨himp _ hp0, Expr.Forall.imp himp b h1, Expr.Forall.imp himp s h2, Expr.Forall.imp himp w h3⟩
  | .member _ b _, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.Forall.imp himp b h1⟩
  | .unary _ _ x, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.Forall.imp himp x h1⟩
  | .binary _ _ l r, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp l h1, Expr.Forall.imp himp r h2⟩
  | .cond _ c t f, ⟨hp0, h1, h2, h3⟩ => ⟨himp _ hp0, Expr.Forall.imp himp c h1, Expr.Forall.imp himp t h2, Expr.Forall.imp himp f h3⟩
  | .inside _ x s, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp x h1, Expr.ForallList.imp himp s h2⟩
  | .concat _ es, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.ForallList.imp himp es h1⟩
  | .repl _ n es, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp n h1, Expr.ForallList.imp himp es h2⟩
  | .call _ _ _ es, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.ForallList.imp himp es h1⟩
  | .sysCall _ _ es, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.ForallList.imp himp es h1⟩
  | .castSimple _ _ x, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.Forall.imp himp x h1⟩
  | .castPrimary _ t x, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp t h1, Expr.Forall.imp himp x h2⟩
  | .castSign _ _ x, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.Forall.imp himp x h1⟩
  | .castConst _ x, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.Forall.imp himp x h1⟩
  | .newCopy _ x, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.Forall.imp himp x h1⟩
  | .pattern _ es, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.ForallList.imp himp es h1⟩
  | .keyMember _ _ x, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.Forall.imp himp x h1⟩
  | .keyDefault _ x, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.Forall.imp himp x h1⟩
  | .keyIndex _ k x, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp k h1, Expr.Forall.imp himp x h2⟩
  | .incDec _ _ x, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.Forall.imp himp x h1⟩
  | .assign _ _ l r, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp l h1, Expr.Forall.imp himp r h2⟩
  | .rangeItem _ l h, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp l h1, Expr.Forall.imp himp h h2⟩
  | .methodCall _ o _ es, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp o h1, Expr.ForallList.imp himp es h2⟩
  | .newObj _ _ es, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.ForallList.imp himp es h1⟩
  | .newArray _ n es, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp n h1, Expr.ForallList.imp himp es h2⟩
  | .uconcat _ es, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.ForallList.imp himp es h1⟩
  | .stream _ _ s es, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp s h1, Expr.ForallList.imp himp es h2⟩
  | .tagged _ _ x, ⟨hp0, h1⟩ => ⟨himp _ hp0, Expr.Forall.imp himp x h1⟩
  | .withCall _ o _ _ w, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp o h1, Expr.Forall.imp himp w h2⟩
  | .patVar .., hp => himp _ hp
  | .patWild .., hp => himp _ hp
  | .matchPat _ x p, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp x h1, Expr.Forall.imp himp p h2⟩
  | .guarded _ l r, ⟨hp0, h1, h2⟩ => ⟨himp _ hp0, Expr.Forall.imp himp l h1, Expr.Forall.imp himp r h2⟩
theorem Expr.ForallList.imp {P Q : Expr α → Prop} (himp : ∀ e, P e → Q e) :
    ∀ (es : List (Expr α)), Expr.ForallList P es → Expr.ForallList Q es
  | [], _ => trivial
  | e :: es, ⟨h1, h2⟩ => ⟨Expr.Forall.imp himp e h1, Expr.ForallList.imp himp es h2⟩
end

/-! ## Declared types -/

/-- The declarations of the design (built by `Validate.declTable` from
the annotated tree): `ident n t` holds if `t` is the type of a
declaration of the name `n` (a variable, net, parameter, port, enum name
or function), or if `n` has no declaration in the annotated tree (for
example, a name that is only an instance or a loop variable); `ret n t`
likewise for the return types of the functions of the name `n`. -/
structure DeclTable where
  ident : String → Ty → Bool
  ret : String → Ty → Bool

/-- Types of instances, interfaces, arrays of interfaces, blocks and class
handles (`this`, `super`), which are not checked against declarations. -/
def Ty.isScopeLike : Ty → Bool
  | .scope _ | .cls _ => true
  | t => t.intfArr?.isSome

/-- An identifier has the type of a declaration of its name (a variable,
net, parameter or port: its declared type; an enum name: its enum type,
6.19; a genvar: `int`; the name of a function in its body: the return
type, 13.4.1), and a function call the return type of a function of that
name (13.4.1).  The check does not resolve scopes: the type must be that
of some declaration of the name (in the annotated tree, or a member of
an elaborated class specialization, `Validate.check`).  Instances,
interfaces and blocks used
as prefixes of hierarchical names are not checked, nor are names with a
package or class scope (the specializations of classes are not part of
the annotated tree). -/
def DeclRule (D : DeclTable) : Expr Ty → Prop
  | .ident a none n => a.isScopeLike = true ∨ D.ident n a = true
  | .call a none n _ => D.ret n a = true
  | _ => True

instance (D : DeclTable) (e : Expr Ty) : Decidable (DeclRule D e) := by
  cases e <;> unfold DeclRule <;> (try split) <;> infer_instance

/-- No declarations (for the expressions of constant functions, which are
typed during elaboration). -/
def DeclTable.none : DeclTable := { ident := fun _ _ => true, ret := fun _ _ => true }

/-- The expression and the labels of a case statement (12.5): compared
at their common type, as the operands of `inside`; the expression of
a pattern-matching case statement (12.6.1) is self-determined, and each
constant pattern is typed on its own (`matchCtx`). -/
def caseRoot (e : Expr Ann) (labels : List (Expr Ann)) : List (Expr Ann) :=
  if labels.any (fun l => l matches .matchPat .. | .guarded ..) then e :: labels
  else
    let fs := e.slf.fs || labels.any (·.slf.fs)
    [.inside (Ann.same (.bit1 fs)) e labels]

/-! ## The check -/

/-- The rules on the self types at a node. -/
def SelfRules (D : DeclTable) (n : Expr Ty) : Prop := SelfRule n ∧ ReplRule n ∧ DeclRule D n

/-- The rules on the final types at a node. -/
def FinalRules (n : Expr Ann) : Prop := NT n ∧ LocalPropRule n

instance (D : DeclTable) (n : Expr Ty) : Decidable (SelfRules D n) := by
  unfold SelfRules; infer_instance

instance (n : Expr Ann) : Decidable (FinalRules n) := by
  unfold FinalRules; infer_instance

/-- The rule that fails in an expression that the check rejects. -/
def failingRule (D : DeclTable) (e : Expr Ann) : String :=
  let s := e.map Ann.self
  if !decide (s.Forall SelfRule) then
    "SelfRule (the self-determined type, Table 11-21 and 11.8.1)"
  else if !decide (ReplOK s ∧ s.Forall ReplRule) then
    "ReplRule (the type of a replication, 11.4.12.1)"
  else if !decide (s.Forall (DeclRule D)) then
    "DeclRule (the type of an identifier or function call is not that of a declaration)"
  else if !decide (e.Forall NT) then
    "NT (an operand is evaluated at fewer bits than its self-determined width, 11.6.2)"
  else "PropRule (the propagation of the context-determined type, 11.8.2)"

/-- Check an annotated expression (two passes over the tree); the rule
that fails, if any. -/
def exprCheck (D : DeclTable) (e : Expr Ann) : Option String :=
  let s := e.map Ann.self
  if decide (ReplOK s ∧ s.Forall (SelfRules D)) && decide (e.Forall FinalRules) then none
  else some (failingRule D e)

/-- Conjunctions at every node. -/
theorem Expr.Forall.and_left {P Q : Expr α → Prop} {e : Expr α}
    (h : e.Forall (fun n => P n ∧ Q n)) : e.Forall P := Expr.Forall.imp (fun _ h => h.1) e h

theorem Expr.Forall.and_right {P Q : Expr α → Prop} {e : Expr α}
    (h : e.Forall (fun n => P n ∧ Q n)) : e.Forall Q := Expr.Forall.imp (fun _ h => h.2) e h

theorem exprCheck_sound {D : DeclTable} {e : Expr Ann} (h : exprCheck D e = none) :
    (e.map Ann.self).Forall SelfRule ∧ ReplOK (e.map Ann.self) ∧
    (e.map Ann.self).Forall ReplRule ∧ (e.map Ann.self).Forall (DeclRule D) ∧
    e.Forall NT ∧ e.Forall LocalPropRule := by
  unfold exprCheck at h
  simp only [] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hr, hs⟩, hf⟩ := hc
    have hs' : (e.map Ann.self).Forall (fun n => SelfRule n ∧ ReplRule n ∧ DeclRule D n) := hs
    have hf' : e.Forall (fun n => NT n ∧ LocalPropRule n) := hf
    exact ⟨hs'.and_left, hr, hs'.and_right.and_left, hs'.and_right.and_right,
      hf'.and_left, hf'.and_right⟩
  · contradiction

/-- The check accepts every propagated tree of an input that follows
`SelfRule`, evaluated at an admissible type: the parts `NT` and
`PropRule` of the check do not reject correct output of `propagate`. -/
theorem propagate_checked (fm : Formals) (f : Ty) (e : Expr Ty) (hs : e.Forall SelfRule)
    (hf : NoTrunc f e.ann) :
    (propagate fm f e).Forall NT ∧ (propagate fm f e).Forall LocalPropRule ∧
    ((propagate fm f e).map Ann.self).Forall SelfRule :=
  ⟨no_truncation fm f e hs hf,
   Expr.Forall.imp (propRule_local fm) _ (propagate_sound fm f e),
   by rw [propagate_self]; exact hs⟩

end SV
