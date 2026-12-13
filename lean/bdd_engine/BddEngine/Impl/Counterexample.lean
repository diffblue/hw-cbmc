/-
Module: Implementation — `compute_counterexample`

Models `bdd_enginet::compute_counterexample` (src/ebmc/bdd_engine.cpp), which
`check_AGp` calls with the loop's `iteration` after it has refuted a property
(or proved a `cover`).  No other property class gets a counterexample:
`check_CTL` and `check_FGp_conjunction` end in `check_states`, which sets the
verdict and nothing else.

The function

    if(!netlist_bmc_supports_property(property.normalized_expr))
      return;

    satcheckt solver{message.get_message_handler()};
    const auto bmc_map = bmc_mapt{netlist, number_of_timeframes, solver};

    ::unwind(netlist, bmc_map, message, solver);
    ...
    property.timeframe_literals =
      ::unwind_property(netlist_property->second.value(), bmc_map);

    // we need the propertyt to fail in one of the timeframes
    bvt clause=property.timeframe_literals;
    for(auto & l : clause) l=!l;
    solver.lcnf(clause);

    switch(solver.prop_solve())
    {
    case P_SATISFIABLE: break; // this is what we want
    case P_UNSATISFIABLE: throw "SAT solver says UNSAT!";
    ...
    }

    property.witness_trace =
      compute_trans_trace(property.timeframe_literals, bmc_map, solver, ns);

is a pure function of the netlist and `number_of_timeframes`, up to the SAT
solver.  The model reads the CNF that `unwind` produces as the predicate
`Unwinds` over the valuations of the timeframes (the SAT oracle, assumption
M10 in README.md): `computeCex` returns a model of the CNF if there is one,
and the error outcome otherwise.  `compute_trans_trace`, which copies the
values of the model into a trace, is not modelled.
-/

import BddEngine.Spec.Counterexample

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

/-- The CNF that `unwind(netlist, bmc_map, message, solver)` asserts for `k`
timeframes, as the predicate on the valuations `σ 0, …, σ (k-1)` of the
timeframes that satisfy it.  A valuation covers the latches and the inputs.

* `initial` are the conjuncts of `netlist.initial`, asserted in timeframe 0:

      for(const auto & n : netlist.initial)
        solver.l_set_to(bmc_map.translate(0, n), true);

* `netConstraints` are the conjuncts of `netlist.constraints`, asserted in
  *every* timeframe. They are the in-state constraints of the netlist, and
  not the `always` assumptions, which `build_BDDs` appends to the BDD engine's
  `constraint_conjuncts` only (`Proof.Counterexample.unwinding_ignores_assumptions`):

      if(options.add_constraints)
        for(const auto &c : netlist.constraints)
          solver.l_set_to(bmc_map.translate(t, c), true);

* `netlist.transition` is asserted in *every* timeframe, the last one
  included:

      for(const auto & c : netlist.transition)
        solver.l_set_to(bmc_map.translate(t, c), true);

  Its literals and the `next` literals of the latches are AIG nodes over the
  valuation of timeframe `t` alone. So the last timeframe needs a successor
  for the `trans` of the netlist (`∃ s', N.trans (σ t) s'`) although there is
  no timeframe `t + 1`.  This is the KNOWNBUG test
  `regression/ebmc/BDD/transition_counterexample1`.

* The latches of timeframe `t + 1` are those that `next` yields in timeframe
  `t`; the inputs of timeframe `t + 1` are free:

      solver.set_equal(bmc_map.translate(t, l_from),
                       bmc_map.translate(t+1, l_to));       // latches only

  The successor `s'` that `trans` relates to `σ t` agrees with `σ (t+1)` on
  all latches, which is `N.inputEq s' (σ (t + 1))`. -/
def Unwinds (N : NetlistSystem S) (initial netConstraints : List (StateSet S))
    (k : Nat) (σ : Nat → S) : Prop :=
  StateSet.allOf initial (σ 0) ∧
  (∀ t, t < k → StateSet.allOf netConstraints (σ t)) ∧
  (∀ t, t < k → ∃ s', N.trans (σ t) s' ∧ (t + 1 < k → N.inputEq s' (σ (t + 1))))

/-- Assumption M9: how the SAT unwinding and the BDD relation read the same
netlist.  Each field follows from the shape of what `build_BDDs` and `unwind`
read, and none is proved:

* `equiv`: `inputEq` is "agree on every latch variable", an equivalence.
* `trans_free`: `trans s s'` does not depend on the inputs of `s'`. In
  `build_BDDs`, the transition conjuncts are `next_l == f_l(s)` for the latches
  `l` and the literals of `netlist.transition`, which are AIG nodes over the
  current state `s`. The next-state variables of inputs occur in none of them.
* `init_free`: `netlist.initial` does not read the inputs. (The engine's
  fixed point relates the initial states to `EX`, which quantifies the inputs
  away, whereas the unwinding fixes one value of them. This is the caveat that
  README.md already makes for the initial states of `check_AGp`.) -/
structure UnwindingFaithful (N : NetlistSystem S) (initial : List (StateSet S)) :
    Prop where
  equiv : Equivalence N.inputEq
  trans_free : ∀ s s' s'', N.trans s s' → N.inputEq s' s'' → N.trans s s''
  init_free : ∀ s s', N.inputEq s s' → StateSet.allOf initial s →
    StateSet.allOf initial s'

/-- The clause that `compute_counterexample` adds:

    bvt clause=property.timeframe_literals;
    for(auto & l : clause) l=!l;
    solver.lcnf(clause);

`pLit` is the set of valuations on which the literal of the property's `p`
(`unwind_property`) is true. -/
def FailsIn (pLit : StateSet S) (k : Nat) (σ : Nat → S) : Prop :=
  ∃ t, t < k ∧ ¬ pLit (σ t)

/-- The outcomes of `compute_counterexample`. -/
inductive CexResult (S : Type) where
  /-- `netlist_bmc_supports_property` is false: the function returns and
  leaves the property without a trace. -/
  | noTrace
  /-- `P_SATISFIABLE`: the property gets the trace of this model. -/
  | trace (σ : Nat → S)
  /-- `P_UNSATISFIABLE`: `throw "SAT solver says UNSAT!"`, which makes the
  engine return `property_checker_resultt::error()`. -/
  | unsat

/-- `compute_counterexample`, given the answer of the SAT solver: a model of
the CNF if the CNF has one, `unsat` otherwise (assumption M10; the solver's
`P_ERROR` outcome is not modelled). -/
noncomputable def computeCex (N : NetlistSystem S)
    (initial netConstraints : List (StateSet S)) (pLit : StateSet S)
    (supported : Bool) (k : Nat) : CexResult S :=
  if supported = false then CexResult.noTrace
  else if h : ∃ σ, Unwinds N initial netConstraints k σ ∧ FailsIn pLit k σ then
    CexResult.trace (Classical.choose h)
  else CexResult.unsat

end BddEngine
