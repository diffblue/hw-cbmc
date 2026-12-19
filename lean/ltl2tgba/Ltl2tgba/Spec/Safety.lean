/-
Module: Specification — the safety closure of a language

The safety closure of a language of infinite words is the set of words
every finite prefix of which can be extended to a word of the language.
It is the language of the language's monitor (Spot's `ltl2tgba -M`): an
automaton with acceptance `t` that rejects a word by having no run on it,
that is, on reading a prefix that no word of the language extends.
-/

import Ltl2tgba.Spec.Basic

namespace Ltl2tgba

/-- `w` is in the safety closure of `L`: for every `n`, some word of `L`
starts with the first `n` letters of `w`. -/
def SafetyClosure (L : Word → Prop) (w : Word) : Prop :=
  ∀ n, ∃ u, (∀ i, i < n → u i = w i) ∧ L u

end Ltl2tgba
