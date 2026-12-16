/-
Module: Specification — model checking with a Büchi automaton

What is to be decided: validity of a path property, and the existence of an
accepting path in the product with an automaton.  `Proof.Specification`
shows that the two agree when the automaton recognises the negation of the
property (`Spec.SpotLanguage`).
-/

import Buechi.Spec.SpotLanguage

namespace Buechi

/-- A path property is valid in a transition system. -/
def Valid (system : TransitionSystem S) (property : Path S → Prop) : Prop :=
  ∀ path, IsPath system path → property path

/-- The product has an infinite path that visits accepting states infinitely
often. -/
def HasAcceptingProductPath (system : TransitionSystem S)
    (automaton : Automaton S Q) : Prop :=
  ∃ path, IsPath (product system automaton) path ∧
    InfinitelyOften (fun n => automaton.accepting ((path n).2))

end Buechi
