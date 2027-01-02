/-
Module: Implementation — `compute_counterexample`

Models `bdd_enginet::compute_counterexample` (src/ebmc/bdd_engine.cpp), which
`check_AGp` calls with the state predicate `p` of `AG p` and the loop's
`iteration` after it has refuted a property (or proved a `cover`).  A
conjunction `AG p_1 & ... & AG p_n` reaches `check_AGp` as
`AG (p_1 & ... & p_n)` (`AGp_conjunction_to_AGp`, part of the property
normalisation, M5).  No other property class gets a counterexample:
`check_CTL` and `check_FGp_conjunction` end in `check_states`, which sets the
verdict and nothing else.

The function

    p_literal = instantiate_convert(aig_prop, netlist.var_map, p, ...);

    satcheckt solver{message.get_message_handler()};
    const auto bmc_map = bmc_mapt{netlist, number_of_timeframes, solver};

    ::unwind(netlist, bmc_map, message, solver);

    for(std::size_t t = 0; t < number_of_timeframes; t++)
      for(auto l : assumption_literals)
        solver.l_set_to_true(bmc_map.translate(t, l));

    for(std::size_t t = 0; t < number_of_timeframes; t++)
      property.timeframe_literals.push_back(bmc_map.translate(t, p_literal));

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
timeframes that satisfy it, together with the `always` assumptions that
`compute_counterexample` asserts in every timeframe.  A valuation covers the
latches and the inputs.

* `initial` are the conjuncts of `netlist.initial`, asserted in timeframe 0:

      for(const auto & n : netlist.initial)
        solver.l_set_to(bmc_map.translate(0, n), true);

* `constraints` are the conjuncts of `netlist.constraints`, which `unwind`
  asserts, followed by the literals of the `always` assumptions, which
  `compute_counterexample` asserts, in *every* timeframe.  These are the
  in-state constraints of the BDD engine, in the order in which `build_BDDs`
  appends them to `constraint_conjuncts`:

      if(options.add_constraints)
        for(const auto &c : netlist.constraints)
          solver.l_set_to(bmc_map.translate(t, c), true);
      ...
      for(auto l : assumption_literals)
        solver.l_set_to_true(bmc_map.translate(t, l));

* `netlist.transition` is asserted in every timeframe but the last one:

      if(!last)
      {
        if(options.add_transition_constraints)
          unwind_transition_constraints(netlist, bmc_map, solver, t);

        unwind_latches(netlist, bmc_map, solver, t);
      }

  where `unwind_transition_constraints` is

      for(const auto &c : netlist.transition)
        solver.l_set_to(bmc_map.translate(t, c), true);

  Its literals and the `next` literals of the latches are AIG nodes over the
  valuation of timeframe `t` alone, so asserting them in the last timeframe
  would require a successor for the `trans` of the netlist although there
  is no timeframe `t + 1` (`regression/ebmc/BDD/transition_counterexample1`).

* The latches of timeframe `t + 1` are those that `next` yields in timeframe
  `t`; the inputs of timeframe `t + 1` are free:

      solver.set_equal(bmc_map.translate(t, l_from),
                       bmc_map.translate(t+1, l_to));       // latches only

  The successor `s'` that `trans` relates to `σ t` agrees with `σ (t+1)` on
  all latches, which is `N.inputEq s' (σ (t + 1))`. -/
def Unwinds (N : NetlistSystem S) (initial constraints : List (StateSet S))
    (k : Nat) (σ : Nat → S) : Prop :=
  StateSet.allOf initial (σ 0) ∧
  (∀ t, t < k → StateSet.allOf constraints (σ t)) ∧
  (∀ t, t + 1 < k → ∃ s', N.trans (σ t) s' ∧ N.inputEq s' (σ (t + 1)))

/-- Assumption M9: how the SAT unwinding and the BDD relation read the same
netlist.  Each field follows from the shape of what `build_BDDs` and `unwind`
read, and none is proved:

* `equiv`: `inputEq` is "agree on every latch variable", an equivalence.
* `choice_input`: the nondeterministic choices are inputs, so `choiceEq`
  refines `inputEq`: the engine's `netlistR` varies the choices only, the
  unwinding leaves every input free.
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
  choice_input : ∀ s t, N.choiceEq s t → N.inputEq s t
  trans_free : ∀ s s' s'', N.trans s s' → N.inputEq s' s'' → N.trans s s''
  init_free : ∀ s s', N.inputEq s s' → StateSet.allOf initial s →
    StateSet.allOf initial s'

/-- The clause that `compute_counterexample` adds:

    bvt clause=property.timeframe_literals;
    for(auto & l : clause) l=!l;
    solver.lcnf(clause);

`pLit` is the set of valuations on which `p_literal`, the literal that
`instantiate_convert` yields for `p`, is true. -/
def FailsIn (pLit : StateSet S) (k : Nat) (σ : Nat → S) : Prop :=
  ∃ t, t < k ∧ ¬ pLit (σ t)

/-- The outcomes of `compute_counterexample`. -/
inductive CexResult (S : Type) where
  /-- `P_SATISFIABLE`: the property gets the trace of this model. -/
  | trace (σ : Nat → S)
  /-- `P_UNSATISFIABLE`: `throw "SAT solver says UNSAT!"`, which makes the
  engine return `property_checker_resultt::error()`. -/
  | unsat

/-- `compute_counterexample`, given the answer of the SAT solver: a model of
the CNF if the CNF has one, `unsat` otherwise (assumption M10; the solver's
`P_ERROR` outcome is not modelled). -/
noncomputable def computeCex (N : NetlistSystem S)
    (initial constraints : List (StateSet S)) (pLit : StateSet S)
    (k : Nat) : CexResult S :=
  if h : ∃ σ, Unwinds N initial constraints k σ ∧ FailsIn pLit k σ then
    CexResult.trace (Classical.choose h)
  else CexResult.unsat

end BddEngine
