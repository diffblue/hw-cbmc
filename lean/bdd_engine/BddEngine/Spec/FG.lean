/-
Module: Specification — fair `EG`, `F G p`, and the properties of the
`F G p` path

The semantics the engine is proved correct against for the properties that
`bdd_enginet::check_FGp_conjunction` decides: `F G p` on all paths, and
conjunctions of that with CTL formulas.  Like the path operators of
`Spec.CTL`, these quantify over infinite paths, so a state without an
infinite path satisfies every `∀`-path property vacuously and no `∃`-path
property.
-/

import BddEngine.Spec.Verdict

namespace BddEngine

variable {S : Type} {A : Type}

/-- Fair `EG`: `∃` an infinite path on which `f` holds at every position and
each set of `fair` holds infinitely often.  For `fair = []` this is
`satEG`. -/
def satEGfair (R : S → S → Prop) (f : StateSet S) (fair : List (StateSet S)) :
    StateSet S :=
  fun s => ∃ π, IsPath R π ∧ π 0 = s ∧ (∀ n, f (π n)) ∧
    ∀ F ∈ fair, ∀ N, ∃ n, N ≤ n ∧ F (π n)

/-- `A F G p`: on every infinite path from the state, `p` holds from some
position on. -/
def satAFG (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  fun s => ∀ π, IsPath R π → π 0 = s → ∃ N, ∀ n, N ≤ n → p (π n)

/-- A conjunct of a property that `check_FGp_conjunction` accepts
(`is_FGp_conjunction`): either `F G p` for a state predicate `p`, or a CTL
formula.  `fg p` stands for the LTL property `F G p` on all paths. -/
inductive FGItem (A : Type) where
  | fg (p : Formula A)
  | ctl (f : Formula A)

/-- The formula inside a conjunct. -/
def FGItem.formula : FGItem A → Formula A
  | .fg p => p
  | .ctl f => f

/-- The semantics of a conjunct. -/
def FGItem.sat (R : S → S → Prop) (L : A → StateSet S) : FGItem A → StateSet S
  | .fg p => satAFG R (BddEngine.sat R L p)
  | .ctl f => BddEngine.sat R L f

/-- Every state in `I` satisfies every conjunct. -/
def HoldsFG (R : S → S → Prop) (L : A → StateSet S) (I : StateSet S)
    (items : List (FGItem A)) : Prop :=
  ∀ s, I s → ∀ it ∈ items, it.sat R L s

end BddEngine
