/-
Module: CTL syntax and semantics

`Formula` has one constructor per case of `bdd_enginet::CTL`
(src/ebmc/bdd_engine.cpp).  `sat` is the standard path semantics of CTL over
the transition relation `R`; it is the reference against which the engine's
BDD computation is proved correct.
-/

import BddEngine.TransitionSystem

namespace BddEngine

variable {S : Type} {A : Type}

/-- CTL formulas.  The constructors mirror, in order, the cases of
`bdd_enginet::CTL`: `expr == true`, `expr == false`, `ID_not`, `ID_implies`,
`ID_and`, `ID_or`, boolean `ID_equal`, `ID_EX` … `ID_AR`, and the final
lookup in `atomic_propositions`.  The engine's n-ary `ID_and`/`ID_or` folds
are covered by `Engine.conjunction_spec`/`Engine.disjunction_spec`. -/
inductive Formula (A : Type) where
  | tru
  | fls
  | atom (a : A)
  | not (f : Formula A)
  | and (f g : Formula A)
  | or (f g : Formula A)
  | implies (f g : Formula A)
  | iff (f g : Formula A)
  | EX (f : Formula A)
  | EF (f : Formula A)
  | EG (f : Formula A)
  | AX (f : Formula A)
  | AF (f : Formula A)
  | AG (f : Formula A)
  | EU (f g : Formula A)
  | AU (f g : Formula A)
  | ER (f g : Formula A)
  | AR (f g : Formula A)

/-! ### Path semantics of the temporal operators -/

/-- `∃` path, `∃` position. -/
def satEF (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  fun s => ∃ π, IsPath R π ∧ π 0 = s ∧ ∃ n, p (π n)

/-- `∃` path, `∀` positions. -/
def satEG (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  fun s => ∃ π, IsPath R π ∧ π 0 = s ∧ ∀ n, p (π n)

/-- `∀` paths, `∃` position. -/
def satAF (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  fun s => ∀ π, IsPath R π → π 0 = s → ∃ n, p (π n)

/-- `∀` paths, `∀` positions. -/
def satAG (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  fun s => ∀ π, IsPath R π → π 0 = s → ∀ n, p (π n)

/-- `∃` path on which `q` eventually holds, with `p` holding strictly before. -/
def satEU (R : S → S → Prop) (p q : StateSet S) : StateSet S :=
  fun s => ∃ π, IsPath R π ∧ π 0 = s ∧ ∃ n, q (π n) ∧ ∀ i, i < n → p (π i)

/-- `∀` paths, `q` eventually holds, with `p` holding strictly before. -/
def satAU (R : S → S → Prop) (p q : StateSet S) : StateSet S :=
  fun s => ∀ π, IsPath R π → π 0 = s → ∃ n, q (π n) ∧ ∀ i, i < n → p (π i)

/-- Release, `∃` path: `q` holds until (and including) a position where `p`
has already held.  This is `¬(¬p U ¬q)` on a single path. -/
def satER (R : S → S → Prop) (p q : StateSet S) : StateSet S :=
  fun s => ∃ π, IsPath R π ∧ π 0 = s ∧ ∀ n, q (π n) ∨ ∃ i, i < n ∧ p (π i)

/-- Release, `∀` paths. -/
def satAR (R : S → S → Prop) (p q : StateSet S) : StateSet S :=
  fun s => ∀ π, IsPath R π → π 0 = s → ∀ n, q (π n) ∨ ∃ i, i < n ∧ p (π i)

/-- The semantics of a CTL formula: the set of states satisfying it. -/
def sat (R : S → S → Prop) (L : A → StateSet S) : Formula A → StateSet S
  | .tru => StateSet.univ
  | .fls => StateSet.empty
  | .atom a => L a
  | .not f => (sat R L f).compl
  | .and f g => sat R L f ∩ sat R L g
  | .or f g => sat R L f ∪ sat R L g
  | .implies f g => (sat R L f).compl ∪ sat R L g
  | .iff f g => fun s => (sat R L f s ↔ sat R L g s)
  | .EX f => pre R (sat R L f)
  | .EF f => satEF R (sat R L f)
  | .EG f => satEG R (sat R L f)
  | .AX f => preAll R (sat R L f)
  | .AF f => satAF R (sat R L f)
  | .AG f => satAG R (sat R L f)
  | .EU f g => satEU R (sat R L f) (sat R L g)
  | .AU f g => satAU R (sat R L f) (sat R L g)
  | .ER f g => satER R (sat R L f) (sat R L g)
  | .AR f g => satAR R (sat R L f) (sat R L g)

/-! ### The universal operators are the duals of the existential ones

These four lemmas justify the one-line definitions in
`bdd_model_checkert` (bdd_model_checker.h):

    mini_bddt AF(mini_bddt f)             { return !EG(!f); }
    mini_bddt AG(mini_bddt f)             { return !EF(!f); }
    mini_bddt ER(mini_bddt f1, mini_bddt f2) { return !AU(!f1, !f2); }
    mini_bddt AR(mini_bddt f1, mini_bddt f2) { return !EU(!f1, !f2); }

They are classical tautologies about the path quantifiers and need no
assumption on `R`. -/

private theorem not_imp' {a b : Prop} (h : ¬(a → b)) : a ∧ ¬ b :=
  ⟨Classical.byContradiction fun ha => h fun x => absurd x ha, fun hb => h fun _ => hb⟩

theorem satAG_eq (R : S → S → Prop) (p : StateSet S) :
    satAG R p = (satEF R p.compl).compl := by
  apply StateSet.ext
  intro s
  constructor
  · intro h ⟨π, hp, h0, n, hnp⟩
    exact hnp (h π hp h0 n)
  · intro h π hp h0 n
    exact Classical.byContradiction fun hnp => h ⟨π, hp, h0, n, hnp⟩

theorem satAF_eq (R : S → S → Prop) (p : StateSet S) :
    satAF R p = (satEG R p.compl).compl := by
  apply StateSet.ext
  intro s
  constructor
  · intro h ⟨π, hp, h0, hall⟩
    obtain ⟨n, hpn⟩ := h π hp h0
    exact hall n hpn
  · intro h π hp h0
    exact Classical.byContradiction fun hn =>
      h ⟨π, hp, h0, fun n hpn => hn ⟨n, hpn⟩⟩

theorem satAR_eq (R : S → S → Prop) (p q : StateSet S) :
    satAR R p q = (satEU R p.compl q.compl).compl := by
  apply StateSet.ext
  intro s
  constructor
  · intro h ⟨π, hp, h0, n, hnq, hbefore⟩
    rcases h π hp h0 n with hq | ⟨i, hlt, hpi⟩
    · exact hnq hq
    · exact hbefore i hlt hpi
  · intro h π hp h0 n
    by_cases hq : q (π n)
    · exact Or.inl hq
    · refine Or.inr ?_
      apply Classical.byContradiction
      intro hno
      refine h ⟨π, hp, h0, n, hq, ?_⟩
      intro i hlt hpi
      exact hno ⟨i, hlt, hpi⟩

theorem satER_eq (R : S → S → Prop) (p q : StateSet S) :
    satER R p q = (satAU R p.compl q.compl).compl := by
  apply StateSet.ext
  intro s
  constructor
  · intro ⟨π, hp, h0, hall⟩ hAU
    obtain ⟨n, hnq, hbefore⟩ := hAU π hp h0
    rcases hall n with hq | ⟨i, hlt, hpi⟩
    · exact hnq hq
    · exact hbefore i hlt hpi
  · intro h
    -- extract a path on which the `AU` requirement fails
    obtain ⟨π, hπ⟩ := Classical.not_forall.1 h
    obtain ⟨hp, hπ'⟩ := not_imp' hπ
    obtain ⟨h0, hno⟩ := not_imp' hπ'
    refine ⟨π, hp, h0, ?_⟩
    intro n
    by_cases hq : q (π n)
    · exact Or.inl hq
    · refine Or.inr ?_
      apply Classical.byContradiction
      intro hnex
      exact hno ⟨n, hq, fun i hlt hpi => hnex ⟨i, hlt, hpi⟩⟩

end BddEngine
