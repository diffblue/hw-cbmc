/-
Module: Specification — CTL

CTL syntax and its semantics `sat`, the reference against which the engine
is proved correct.  `EX`/`AX` are the one-step pre-images; the other temporal
operators quantify over infinite paths.  When `R` has a reachable dead end,
these two readings come apart (an `EX true` state need not satisfy `EF true`),
which is why the engine refuses some formulas then; see `Impl.Engine.engine`.
-/

import BddEngine.Spec.TransitionSystem

namespace BddEngine

variable {S : Type} {A : Type}

/-- CTL formulas.  The constructors mirror the cases of `bdd_enginet::CTL`
(src/ebmc/bdd_engine.cpp): `expr == true`, `expr == false`, `ID_not`,
`ID_implies`, `ID_and`, `ID_or`, boolean `ID_equal`, `ID_EX` … `ID_AR`, and
the final lookup in `atomic_propositions`.  `and` and `or` are binary; an
`ID_and` or `ID_or` with any number of operands is `Impl.Engine.andN` or
`orN`. -/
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

end BddEngine
