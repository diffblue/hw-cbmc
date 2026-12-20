/-
Module: Implementation — `EX` and `dead_ends` over the netlist

`bdd_model_checkert::EX`, the forward image `bdd_model_checkert::post` and
the `valid` part of `bdd_model_checkert::dead_ends`, read as sets of states,
and the transition relation `netlistR` that this `EX` induces.  `Impl.EX` models the same
functions at the level of BDD variables, and `Proof.EX` shows that the two
readings agree.
-/

import BddEngine.Spec.Netlist

namespace BddEngine

variable {S : Type}

/-- The transition relation the engine checks.  The current values of the
inputs are those of some `inputEq`-variant `s₀` of `s`, not those of `s`
itself (assumption M7 in README.md): `EX` quantifies them away.  This differs
from `designR`, in which the inputs of `s` determine its successors; see
`Proof.Netlist.designR_ne_netlistR`. -/
def netlistR (N : NetlistSystem S) : S → S → Prop :=
  fun s s' => ∃ s₀, N.inputEq s s₀ ∧ N.constraint s₀ ∧ N.trans s₀ s' ∧
    N.constraint s'

/-- What `bdd_model_checkert::EX` computes:

    f = f & constraint_conjunction;

    if(f.is_false())
      return f;

    hw_bddt p_next = current_to_next(f);

    return apply_schedule(p_next, backward_schedule);

where `backward_schedule` conjoins the transition and the constraint
conjuncts and quantifies `backward_q`: every next-state variable, and the
current-state variable of every input.

Reading the quantifiers: the next-state variables are the successor state
`s'`, and the current-state input variables are the `inputEq`-variants `s₀`
of the state the result is evaluated at.  `Proof.EX.EX_eq_pre` proves this
reading for the model of the code in `Impl.EX`. -/
def EXcode (N : NetlistSystem S) (f : StateSet S) : StateSet S :=
  fun s => ∃ s₀, N.inputEq s s₀ ∧ N.constraint s₀ ∧
    ∃ s', N.trans s₀ s' ∧ N.constraint s' ∧ f s'

/-- What `bdd_model_checkert::post`, the forward image of `check_AGp`,
computes:

    hw_bddt f_latches = mgr.exists(f, input_cube);
    if(f_latches.is_false())
      return f_latches;
    hw_bddt image_next = apply_schedule(f_latches, forward_schedule);
    return next_to_current(image_next) & constraint_conjunction;

where `forward_schedule` conjoins the transition and the constraint
conjuncts and quantifies all current-state variables.  Reading the
quantifiers: `f_latches` holds at the `inputEq`-variants `s₀` of the states
`s` of `f` (the current values of the inputs are chosen by the relation, as
in `EX`), the quantified current-state variables are `s₀`, and the
next-state variables, renamed to current-state ones, are the successor
`s'`.  `Proof.EX.post_eq_postCode` proves this reading for the model of the
code in `Impl.EX`. -/
def postCode (N : NetlistSystem S) (f : StateSet S) : StateSet S :=
  fun s' => ∃ s₀, (∃ s, N.inputEq s s₀ ∧ f s) ∧ N.constraint s₀ ∧
    N.trans s₀ s' ∧ N.constraint s'

/-- `valid` in `bdd_model_checkert::dead_ends`, the state space of the
engine: the states whose latch values satisfy the in-state constraints for
some value of the inputs.

    hw_bddt valid = project_inputs(constraint_conjunction); -/
def validCode (N : NetlistSystem S) : StateSet S :=
  fun s => ∃ s₀, N.inputEq s s₀ ∧ N.constraint s₀

end BddEngine
