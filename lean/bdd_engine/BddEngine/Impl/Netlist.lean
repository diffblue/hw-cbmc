/-
Module: Implementation — `EX` and `dead_ends` over the netlist

`bdd_model_checkert::EX` and `dead_ends`, read as sets of states, and the transition
relation `netlistR` that this `EX` induces.  `Impl.EX` models the same
functions at the level of BDD variables, and `Proof.EX` shows that the two
readings agree.
-/

import BddEngine.Spec.Netlist

namespace BddEngine

variable {S : Type}

/-- The transition relation the engine checks.  The inputs that are not
choices are part of the state; the current values of the choices are those
of some `choiceEq`-variant `s₀` of `s`, not those of `s` itself (M7 in
README.md): `EX` quantifies them away.  When no input is a choice this is
`designR` (`Proof.Netlist.netlistR_eq_designR`); otherwise it differs from
`designR`, see `Proof.Netlist.designR_ne_netlistR`. -/
def netlistR (N : NetlistSystem S) : S → S → Prop :=
  fun s s' => ∃ s₀, N.choiceEq s s₀ ∧ N.constraint s₀ ∧ N.trans s₀ s' ∧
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
      if(v.is_choice)
        quantified_vars.insert(v.current.var());
    }

    return conjoin_and_quantify(conjuncts, quantified_vars);

Reading the quantifiers: the next-state variables are the successor state
`s'`, and the current-state variables of the choices are the
`choiceEq`-variants `s₀` of the state the result is evaluated at.  `Proof.EX.EX_eq_EXcode` proves this
reading for the model of the code in `Impl.EX`. -/
def EXcode (N : NetlistSystem S) (f : StateSet S) : StateSet S :=
  fun s => ∃ s₀, N.choiceEq s s₀ ∧ N.constraint s₀ ∧
    ∃ s', N.trans s₀ s' ∧ N.constraint s' ∧ f s'

/-- `valid` in `bdd_model_checkert::dead_ends`, the state space of the
engine: the states, including their inputs, that satisfy the in-state
constraints for some value of the choices.

    mini_bddt valid = mgr.True();

    for(const auto &c : transition_relation.constraint_conjuncts)
      valid = valid & c;

    valid = project_choices(valid); -/
def validCode (N : NetlistSystem S) : StateSet S :=
  fun s => ∃ s₀, N.choiceEq s s₀ ∧ N.constraint s₀

/-- `bdd_model_checkert::dead_ends`:

    // EX true is the set of states, including their inputs, with a
    // successor for some choice.  Inputs are part of the state, so a state
    // is a dead end when its own inputs give no successor.
    return valid & !EX(mgr.True());

`Proof.Netlist.deadEnds_netlist` shows that this is the set of dead ends
of `netlistR` in `validCode`. -/
def deadEndsNetCode (N : NetlistSystem S) : StateSet S :=
  validCode N ∩ (EXcode N StateSet.univ).compl

end BddEngine
