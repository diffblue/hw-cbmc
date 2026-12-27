/-
Module: Specification — verdicts

What a verdict of the engine is supposed to mean.
-/

import BddEngine.Spec.CTL

namespace BddEngine

variable {S : Type} {A : Type}

/-- The verdicts the engine reports for a property: `property.proved()`,
`property.refuted()`, and `property.failure(...)` for a property the engine
declines to check. -/
inductive Verdict where
  | proved
  | refuted
  | failure
deriving DecidableEq, Repr

/-- A CTL property holds: every state in `I` satisfies it.  For the engine,
`I` is the set of initial states that satisfy the in-state constraints. -/
def Holds (R : S → S → Prop) (L : A → StateSet S) (I : StateSet S)
    (φ : Formula A) : Prop :=
  ∀ s, I s → sat R L φ s

end BddEngine
