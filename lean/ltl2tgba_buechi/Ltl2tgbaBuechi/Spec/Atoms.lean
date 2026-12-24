/-
Module: Specification — atomic propositions on model states

The HOA automaton names its atomic propositions by position in the `AP:`
header.  `ltl_to_buechi` (src/temporal-logic/ltl_to_buechi.cpp) turns
`ap n` into the expression that `ltl_sva_to_string` associated with the
name `aps[n]`.  Here a model state gives every name a truth value through
a valuation map `val : S → Ltl2tgba.Valuation`, and `atom n s` is the
proposition "the name `aps[n]` holds in `s`".  An index beyond the list
names no proposition and is false, as in `Ltl2tgba.Label.eval`.
Nothing here models code.
-/

import Ltl2tgba.Spec.Basic

namespace Ltl2tgbaBuechi

/-- The state predicate denoted by HOA proposition number `n`, for the
`AP:` list `aps` and the valuation map `val`: the proposition named
`aps[n]` holds in `s`. -/
def atomOf {S : Type} (aps : List String) (val : S → Ltl2tgba.Valuation)
    (n : Nat) (s : S) : Prop :=
  ∃ p, aps[n]? = some p ∧ val s p = true

end Ltl2tgbaBuechi
