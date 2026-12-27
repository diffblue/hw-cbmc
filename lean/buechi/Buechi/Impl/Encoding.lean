/-
Module: Implementation — the acceptance obligations of `instrument_buechi`

Models how `instrument_buechi` (src/ebmc/instrument_buechi.cpp) replaces the
property by acceptance obligations over the product:

    if(buechi.liveness_signal != false)
    {
      ...
      // This is the path property FG !live, i.e., no run of the automaton
      // is accepting. CTL's AF AG is not equivalent, since the automaton
      // is nondeterministic.
      property_conjuncts.push_back(
        F_exprt{G_exprt{not_exprt{buechi.liveness_signal}}});
      have_liveness = true;
    }

    if(buechi.error_signal != false)
    {
      // Use LTL when there is a liveness component, as CTL and LTL
      // must not be mixed. Otherwise, CTL is more broadly supported.
      if(have_liveness)
        property_conjuncts.push_back(G_exprt{not_exprt{buechi.error_signal}});
      else
        property_conjuncts.push_back(
          AG_exprt{not_exprt{buechi.error_signal}});
      have_safety = true;
    }
    ...
    if(property_conjuncts.empty())
      property_conjuncts.push_back(AG_exprt{true_exprt{}});

    property.normalized_expr = conjunction(property_conjuncts);

Both conjuncts are emitted directly as path formulas: `F`/`G`, or `AG` for
the error signal when there is no liveness component, which coincides with
`G` on a single path.  `EncodedPath` reads them as `EventuallyAlways`/`∀ n`.
A conjunct that is left out because its signal is `false` would be true on
every path, and so is `AG true`; `EncodedPath` therefore always has both
conjuncts.

The signals are given here by their meaning: `Live` and `CanEnterError`.
`Impl.Hoa` models how `ltl_to_buechi` builds them from the HOA automaton, and
`Proof.Hoa` shows that they have this meaning.
-/

import Buechi.Spec.Specification

namespace Buechi

/-- What `is_error_state` guarantees of every state it selects: the state is
accepting and has an unconditional self-loop. -/
def ErrorStatesSound (automaton : Automaton S Q) (error : Q → Prop) : Prop :=
  ∀ state, error state →
    automaton.accepting state ∧
      ∀ letter, automaton.step state letter state

/-- `ltl_to_buechi` builds a liveness signal unless every accepting state is
an error state (`is_safety_only`). -/
def NeedsLiveness (automaton : Automaton S Q) (error : Q → Prop) : Prop :=
  ∃ state, automaton.accepting state ∧ ¬ error state

/-- The state predicate denoted by `buechi.liveness_signal`. -/
def Live (automaton : Automaton S Q) (error : Q → Prop) (state : Q) : Prop :=
  NeedsLiveness automaton error ∧ automaton.accepting state

/-- The predicate denoted by `buechi.error_signal`: a transition from the
current automaton state, enabled by the current model state, can enter an
error state.  It deliberately does not depend on which nondeterministic
successor the current product path chooses. -/
def CanEnterError (automaton : Automaton S Q) (error : Q → Prop)
    (state : Q) (letter : S) : Prop :=
  ∃ next, automaton.step state letter next ∧ error next

/-- The path condition emitted by the implementation: eventually no live
state is seen again, and no enabled transition can enter an error state. -/
def EncodedPath (automaton : Automaton S Q) (error : Q → Prop)
    (path : Path (S × Q)) : Prop :=
  EventuallyAlways (fun n => ¬ Live automaton error (path n).2) ∧
    ∀ n, ¬ CanEnterError automaton error (path n).2 (path n).1

/-- The implementation requires the encoded condition on every product path. -/
def ImplementationCondition (system : TransitionSystem S)
    (automaton : Automaton S Q) (error : Q → Prop) : Prop :=
  ∀ path, IsPath (product system automaton) path →
    EncodedPath automaton error path

end Buechi
