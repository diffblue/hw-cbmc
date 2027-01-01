# Netlist cone of influence

Proofs about `cone_of_influence` in `src/trans-netlist/aig_simplify.cpp`, and its
use in the BDD engine (`src/ebmc/bdd_engine.cpp`), which builds BDDs for the
nodes in the cone only.

## What is proved

`NetlistCoi.coi_sound` (`Proof/Soundness.lean`): if the dropped
initial-state conjuncts are satisfiable, a CTL formula whose atomic
propositions read the cone only holds in the netlist if and only if it holds
in the reduced system.  The verdicts of the BDD engine are therefore those
for the whole netlist, in both directions.

The proof shows that the restriction to the cone is a functional
bisimulation (`bisim`), and that functional bisimulations preserve CTL
(`sat_iff` in `Proof/Bisim.lean`, for `EX`, `EU` and `EG` over infinite
paths, and hence all of CTL).

## Assumptions

* `Cone` in `Impl/Netlist.lean` states the properties that the C++
  establishes, and that are not derived here from a model of the AIG
  traversal: the next-state functions of the latches in the cone, the
  in-state and transition constraints, and the kept initial-state conjuncts
  read variables in the cone only; the dropped conjuncts read no variable in
  the cone.  These follow from closing the cone under the operands of AND
  nodes and under next-state functions, with the constraints as roots, and
  from adding the initial-state conjuncts that share a variable with the
  cone until saturation.
* The fixed initial values of the registers (`registert::init`) are conjuncts
  of the initial-state constraint. Those of the registers outside of the cone
  are among the dropped ones.
* If the dropped conjuncts are unsatisfiable, the netlist has no initial
  state, and the initial-state constraint of the result is false; that case
  is not modelled.
* The satisfiability check of the dropped conjuncts is trusted to be correct.
* Inputs and nondeterministic choices are unconstrained variables of the
  state; the values of the AND nodes are functions of the state.

## Building

    lake build
    LEAN_PATH=.lake/build/lib/lean lean Axioms.lean
