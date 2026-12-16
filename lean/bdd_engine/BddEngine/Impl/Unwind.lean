/-
Module: Implementation — unwinding for `compute_counterexample`

Models `unwind` (`src/trans-netlist/unwind_netlist.cpp`), as used by
`bdd_enginet::compute_counterexample` (`src/ebmc/bdd_engine.cpp`) to build the
SAT instance that produces a counterexample once `check_AGp`'s loop has
refuted the property: a finite prefix of `number_of_timeframes` states,
numbered `0 .. n` with `n = number_of_timeframes - 1`.

`compute_counterexample` calls `unwind` with its default options, which
ask for `add_initial_state`, `add_constraints` and
`add_transition_constraints`.  `unwind` asserts the transition constraints
in every timeframe but the last one: the last state is left without the
requirement to have a successor, matching the fact that a finite
counterexample prefix need not continue.

Before #2575, `unwind` asserted the "next" literals of the netlist's
`TRANS` at the last timeframe too, and since nothing joins them to a
further timeframe, this amounted to requiring the last state to have *some*
successor.  `lastTransition` below selects that earlier unwinding, so that
the two can be compared; `unwind` has no option for it.

The theorems about this model are in `Proof.Unwind`.
-/

import BddEngine.Spec.Netlist

namespace BddEngine

variable {S : Type}

/-- The SAT instance `compute_counterexample(property, n + 1)` builds and
hands to the solver, read as a statement about the existence of a sequence
of states `π 0, ..., π n`:

  * `π 0` satisfies the initial-state constraint (`add_initial_state`,
    `netlist.initial`);
  * every `π t` satisfies the in-state constraints (`add_constraints`,
    `netlist.constraints`, and the `always` assumptions, which
    `compute_counterexample` asserts in every timeframe; both are
    `N.constraint`), folded together with the transition constraints
    into `designR` for consecutive frames;
  * consecutive frames are joined by the transition constraints
    (`netlist.transition`), which `unwind`'s "joining the latches between
    timeframe and timeframe+1" code ties to the next frame's current-state
    literals;
  * the last frame needs a successor too when `lastTransition` holds
    (`unwind` before #2575); and
  * the property is violated at the last frame.  The C++ asks for a
    violation in *some* timeframe (`FailsIn` in `Impl/Counterexample.lean`,
    the faithful model of the whole function); the last frame is the case
    `compute_counterexample(property, iteration)` relies on, since
    `iteration` is the least number of timeframes for which `check_AGp`'s
    loop found the target reachable (`Proof.Engine.agpLoop_saturated_sound`
    rules out a violation at any earlier frame). -/
def unwindSat (N : NetlistSystem S) (lastTransition : Prop) (target : StateSet S)
    (n : Nat) : Prop :=
  ∃ π : Nat → S,
    N.init (π 0) ∧
    N.constraint (π 0) ∧
    (∀ t < n, designR N (π t) (π (t + 1))) ∧
    (lastTransition → ∃ s', N.trans (π n) s') ∧
    target (π n)

end BddEngine
