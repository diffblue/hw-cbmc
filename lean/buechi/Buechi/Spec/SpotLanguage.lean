/-
Module: Specification — the Spot language contract

This file isolates the only fact required from Spot: the automaton that
`ltl2tgba` prints for the negated property has as ω-language the negation of
the source path property, on paths of the model being checked.  It does not
model Spot's parser, PSL extensions, translation algorithm, optimisations, or
HOA output.  Those remain outside the trusted Lean theorem and must establish
this contract.
-/

import Buechi.Spec.Definitions

namespace Buechi
namespace Spot

/-- The ω-language denoted by a state-based Büchi automaton. -/
def Language (automaton : Automaton Letter State) : Path Letter → Prop :=
  Accepts automaton

/-- The path language that violates a source property. -/
def NegatedPropertyLanguage (property : Path Letter → Prop) :
    Path Letter → Prop :=
  fun word => ¬ property word

/-- The contract required of Spot's translation of the negated property.  It
is restricted to model paths because no other words can affect model checking. -/
def RecognizesNegation (system : TransitionSystem S)
    (automaton : Automaton S Q) (property : Path S → Prop) : Prop :=
  ∀ word, IsPath system word →
    (Language automaton word ↔ NegatedPropertyLanguage property word)

end Spot
end Buechi
