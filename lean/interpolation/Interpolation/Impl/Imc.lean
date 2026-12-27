/-
Module: Model of the interpolation loop

Models `imct` (src/interpolation/interpolation_engine.cpp): the queries it
poses, and what it concludes from their answers.  The SAT solver and the
interpolant are oracles: an answer is a hypothesis that states what the
code takes it to mean.

The states of timeframe 0 that a query starts from (`encode_reach`):

```cpp
bvt disjuncts;
disjuncts.push_back(conjunction(netlist.initial, bmc_map, 0, solver));
for(auto J : reach)
  disjuncts.push_back(reach_aig.encode(J, solver, leaf_literal));
return solver.lor(disjuncts);
```

The query (`imct::query`), with the gates of every timeframe asserted by
`unwind`, and the latches of timeframe `t + 1` joined to the next-state
functions of timeframe `t` for `t < k`:

```cpp
// A: timeframe 0, and the latches of timeframe 1
solver.set_partition(cadical_itpt::partitiont::A);
::unwind(netlist, bmc_map, message, solver, options, 0);
solver.l_set_to(encode_reach(bmc_map, solver), true);
solver.l_set_to(conjunction(netlist.constraints, bmc_map, 0, solver), true);
solver.l_set_to(conjunction(netlist.transition, bmc_map, 0, solver), true);

// B: timeframes 1 to k, with the property failing in one of them
solver.set_partition(cadical_itpt::partitiont::B);
for(std::size_t t = 1; t <= k; t++)
  ::unwind(netlist, bmc_map, message, solver, options, t);

bvt bad;
literalt prefix = const_literal(true);
for(std::size_t t = 1; t <= k; t++)
{
  prefix = solver.land(
    prefix, conjunction(netlist.constraints, bmc_map, t, solver));
  bad.push_back(solver.land(prefix, !bmc_map.translate(t, prop_lit)));
  prefix = solver.land(
    prefix, conjunction(netlist.transition, bmc_map, t, solver));
}
solver.lcnf(bad);
```

The check of the initial state (`initial_state_is_bad`): one timeframe, with
the initial-state and the invariant constraints, and the property false.

The fixpoint check (`is_contained`): `J ∧ ¬R` in one timeframe, with the
input of that timeframe free.

The loop (`imct::operator()`):

```cpp
if(initial_state_is_bad())
  return {resultt::outcomet::REFUTED, 1};
for(std::size_t k = 1; !max_k.has_value() || k <= *max_k; k++)
{
  reach_aig = itp_aigt{};
  reach.clear();
  while(true)
  {
    auto J = query(k);
    if(!J.has_value())
    {
      if(reach.empty())
        return {resultt::outcomet::REFUTED, k + 1};
      else
        break; // spurious, increase the bound
    }
    if(is_contained(*J))
      return {resultt::outcomet::PROVED};
    reach.push_back(*J);
  }
}
```

The trace (`imct::counterexample`): for `n = 1, 2, …`, `n` timeframes with
the initial-state constraint, the invariant constraints in every timeframe,
the transition constraints in all but the last one, and the property false
in the last one.

The netlist encoding is not modelled: that a satisfying assignment of the
CNF of a timeframe is a state and an input, and that the gate literals
denote what the netlist says, is assumed, as is that an interpolant over the
latches of timeframe 1 (the C++ checks that the shared variables are these
latches) denotes a set of states.
-/

import Interpolation.Spec.System

namespace Interpolation

variable (N : Netlist)

/-- `encode_reach`: the initial states, or a state in one of the
interpolants. -/
def Reach (reach : List (N.S → Prop)) (s : N.S) (i : N.I) : Prop :=
  N.init s i ∨ ∃ J ∈ reach, J s

/-- The A part of the query. -/
def QueryA (reach : List (N.S → Prop)) (s : Nat → N.S) (i : Nat → N.I) : Prop :=
  Reach N reach (s 0) (i 0) ∧ N.con (s 0) (i 0) ∧ N.tc (s 0) (i 0) ∧
  s 1 = N.next (s 0) (i 0)

/-- The loop that builds `prefix` and `bad`, after the iterations `1` to
`n`. -/
def badLoop (s : Nat → N.S) (i : Nat → N.I) : Nat → Prop × List Prop
  | 0 => (True, [])
  | n + 1 =>
    let r := badLoop s i n
    ((r.1 ∧ N.con (s (n + 1)) (i (n + 1))) ∧ N.tc (s (n + 1)) (i (n + 1)),
     r.2 ++ [(r.1 ∧ N.con (s (n + 1)) (i (n + 1))) ∧ ¬ N.prop (s (n + 1)) (i (n + 1))])

/-- The B part of the query for the bound `k`: the timeframes `1` to `k`
form a run, and one of the `bad` literals is true. -/
def QueryB (k : Nat) (s : Nat → N.S) (i : Nat → N.I) : Prop :=
  Run N s i 1 k ∧ ∃ b ∈ (badLoop N s i k).2, b

/-- What the code takes an interpolant `J` of an unsatisfiable query to
mean: every state of timeframe 1 of a solution of A is in `J` (A implies
`J`), and no solution of B starts in a state of `J` (`J ∧ B` is
unsatisfiable). -/
structure ItpAnswer (reach : List (N.S → Prop)) (k : Nat) (J : N.S → Prop) : Prop where
  img : ∀ s i, QueryA N reach s i → J (s 1)
  excl : ∀ s i, QueryB N k s i → J (s 1) → False

/-- What the code takes a satisfiable query to mean. -/
def QuerySat (reach : List (N.S → Prop)) (k : Nat) : Prop :=
  ∃ s i, QueryA N reach s i ∧ QueryB N k s i

/-- `initial_state_is_bad` returned false: the query is unsatisfiable. -/
def InitialOk : Prop := ∀ s i, N.init s i → N.con s i → N.prop s i

/-- `is_contained(J)` returned true: `J ∧ ¬R` is unsatisfiable, for any
input. -/
def Contained (reach : List (N.S → Prop)) (J : N.S → Prop) : Prop :=
  ∀ s i, J s → Reach N reach s i

/-- `reach` is what the inner loop has collected for the bound `k`: each
interpolant answers the query from the ones before it. -/
inductive Iterates (k : Nat) : List (N.S → Prop) → Prop
  | nil : Iterates k []
  | snoc {reach : List (N.S → Prop)} {J : N.S → Prop} :
      Iterates k reach → ItpAnswer N reach k J → Iterates k (reach ++ [J])

/-- A run of the engine that ends in `PROVED`: the initial state is not
bad, and for some bound `k ≥ 1` the inner loop has collected `reach` and
then found an interpolant `J` that is contained in `Reach reach`. -/
structure ProvedRun where
  k : Nat
  reach : List (N.S → Prop)
  J : N.S → Prop
  initial : InitialOk N
  pos : 1 ≤ k
  iterates : Iterates N k reach
  answer : ItpAnswer N reach k J
  contained : Contained N reach J

/-- The query of `imct::counterexample` with `n` timeframes. -/
def TraceQuery (n : Nat) (s : Nat → N.S) (i : Nat → N.I) : Prop :=
  Run N s i 0 (n - 1) ∧ N.init (s 0) (i 0) ∧
  (∀ t, t < n → N.con (s t) (i t)) ∧
  (∀ t, t + 1 < n → N.tc (s t) (i t)) ∧
  ¬ N.prop (s (n - 1)) (i (n - 1))

end Interpolation
