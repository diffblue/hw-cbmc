/-
Module: Implementation — `EX` and `dead_ends` over the netlist

`bdd_model_checkert::EX` and the `valid` part of
`bdd_model_checkert::dead_ends`, read as sets of states, and the transition
relation `netlistR` that this `EX` induces.  `Impl.EX` models the same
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

    for(const auto &c : transition_relation.constraint_conjuncts)
      f = f & c;

    mini_bddt p_next = current_to_next(f);
    ...
    conjuncts.push_back(p_next);

    for(const auto &t : transition_relation.transition_conjuncts)
      conjuncts.push_back(t);

    for(const auto &c : transition_relation.constraint_conjuncts)
      conjuncts.push_back(c);

    std::unordered_set<unsigned> quantified_vars;
    for(const auto &v : transition_relation.variables)
    {
      quantified_vars.insert(v.next.var());
      if(v.is_input)
        quantified_vars.insert(v.current.var());
    }

    return conjoin_and_quantify(conjuncts, quantified_vars);

Reading the quantifiers: the next-state variables are the successor state
`s'`, and the current-state input variables are the `inputEq`-variants `s₀`
of the state the result is evaluated at.  `Proof.EX.EX_eq_EXcode` proves this
reading for the model of the code in `Impl.EX`. -/
def EXcode (N : NetlistSystem S) (f : StateSet S) : StateSet S :=
  fun s => ∃ s₀, N.inputEq s s₀ ∧ N.constraint s₀ ∧
    ∃ s', N.trans s₀ s' ∧ N.constraint s' ∧ f s'

/-- `valid` in `bdd_model_checkert::dead_ends`, the state space of the
engine: the states whose latch values satisfy the in-state constraints for
some value of the inputs.

    mini_bddt valid = mgr.True();

    for(const auto &c : transition_relation.constraint_conjuncts)
      valid = valid & c;

    valid = project_inputs(valid); -/
def validCode (N : NetlistSystem S) : StateSet S :=
  fun s => ∃ s₀, N.inputEq s s₀ ∧ N.constraint s₀

end BddEngine
