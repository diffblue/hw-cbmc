/-
Module: Soundness of the REFUTED verdict

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_solver.cpp

The engine returns `REFUTED` from `block_frame`:

    if(init_intersects(cube))
    {
      // The cube contains an initial state, and the bad state is
      // depth transitions away: depth + 1 states in total.
      return ic3_resultt::refuted(depth + 1);
    }

This module proves that verdict correct, including the reported length.  The
whole argument rests on one invariant of the obligation queue — every queued
cube reaches a bad state in exactly `depth` transitions — so the module also
isolates what each way of creating an obligation has to establish.  Of the
three, only the predecessor obligation is non-trivial, and what it needs is
`LiftsInto`: the postcondition of `ic3_solvert::lift`.
-/

import IC3.Basic

namespace IC3

variable {S : Type} {ts : TS S}

/-! ## From a reaching path to a counterexample trace -/

/-- A path to a bad state of `d` transitions yields a trace of `d + 1`
states.  This is where the `+ 1` in `refuted(depth + 1)` comes from: the
engine counts *states*, not transitions. -/
theorem trace_of_reachesBad {d : Nat} {s : S} (h : ReachesBadIn ts d s) :
    ∃ (t : S) (l : List S), Trace ts s l t ∧ ts.bad t ∧ l.length = d + 1 := by
  induction h with
  | zero hbad => exact ⟨_, [_], Trace.single _, hbad, rfl⟩
  | succ step _ ih =>
    obtain ⟨t, l, htrace, hbad, hlen⟩ := ih
    exact ⟨t, _ :: l, Trace.cons step htrace, hbad, by simp [hlen]⟩

/-- An initial state that reaches a bad state in `d` transitions is a
counterexample with `d + 1` states. -/
theorem counterexample_of_initial_reachesBad {d : Nat} {s : S}
    (hinit : ts.init s) (h : ReachesBadIn ts d s) : Counterexample ts (d + 1) := by
  obtain ⟨t, l, htrace, hbad, hlen⟩ := trace_of_reachesBad h
  exact ⟨s, t, l, hinit, hbad, htrace, hlen⟩

/-! ## Proof obligations -/

/-- A proof obligation, modelling `proof_obligationt`: a cube, the frame level
at which it must be blocked, and the number of transitions from the cube to
the property-violating state. -/
structure Obligation (S : Type) where
  /-- The states to be blocked. -/
  cube : Pred S
  /-- The frame level at which to block them. -/
  level : Nat
  /-- Transitions from here to the bad state. -/
  depth : Nat

/-- The obligation-queue invariant: every state of the cube reaches a bad
state in exactly `depth` transitions.

Everything the `REFUTED` verdict claims follows from this one property, so
each of the three ways `block_frame` pushes an obligation has to preserve
it. -/
def Obligation.Sound (ts : TS S) (o : Obligation S) : Prop :=
  ∀ s, o.cube s → ReachesBadIn ts o.depth s

namespace Obligation

/-- **Obligation from `solve_bad`.**  `obligations.push({bad_cube.value(), k, 0})`
pushes a cube of bad states at depth 0.  The lifting in `solve_bad` lifts
against the property clause `{prop_current}`, so every state of the cube is
bad; `bad_of_query` in `Lift.lean` derives `hbad` from that query. -/
theorem sound_bad {cube : Pred S} {k : Nat} (hbad : cube ⊆ ts.bad) :
    Obligation.Sound ts ⟨cube, k, 0⟩ :=
  fun s hs => ReachesBadIn.zero (hbad s hs)

/-- The postcondition that `lift` has to deliver for a predecessor cube:
every state of the lifted cube has *some* successor in the target.

`Lift.lean` derives it from the lifting query, which assumes `act`, the
values of the inputs, and the state (`liftsInto_of_query`).  The query proves
that the constraints hold for every state of the cube under these input
values, so the step it speaks about is a transition.
`asserted_tied_input_unsound` and `asserted_dead_end_unsound` show that the
postcondition fails when the constraints are asserted in the lifting solver
instead, as the transition constraints were until #2642. -/
def LiftsInto (ts : TS S) (pred target : Pred S) : Prop :=
  ∀ s, pred s → ∃ s', ts.next s s' ∧ target s'

/-- **Obligation from `solve_relative`.**
`obligations.push({pred.value(), level - 1, depth + 1})` pushes the
predecessor cube one level down and one transition further from the bad
state.  Soundness of the new obligation is precisely `LiftsInto`. -/
theorem sound_predecessor {o : Obligation S} {pred : Pred S}
    (hsound : o.Sound ts) (hlift : LiftsInto ts pred o.cube) :
    Obligation.Sound ts ⟨pred, o.level - 1, o.depth + 1⟩ := by
  intro s hs
  obtain ⟨s', step, htarget⟩ := hlift s hs
  exact ReachesBadIn.succ step (hsound s' htarget)

/-- **Obligation re-queued at a higher level.**  Both
`obligations.push({std::move(cube), level, depth})` (after a predecessor was
found) and `obligations.push({std::move(cube), level + 1, depth})` (after the
cube was blocked) keep the cube and the depth, so they preserve the invariant
for free.  Changing the level cannot affect it — which is the reason the
level-ordered priority queue is a heuristic with no bearing on soundness. -/
theorem sound_requeue {o : Obligation S} (hsound : o.Sound ts) (level : Nat) :
    Obligation.Sound ts ⟨o.cube, level, o.depth⟩ :=
  hsound

end Obligation

/-! ## The verdict -/

/-- **Soundness of `REFUTED`.**  If a sound obligation's cube contains an
initial state, there is a genuine counterexample with `depth + 1` states —
the exact number `block_frame` reports.

In the implementation the initial state is supplied by `init_intersects(cube)`
returning true; here it is the hypothesis `hs` together with `hinit`. -/
theorem counterexample_of_initial_obligation {o : Obligation S} (hsound : o.Sound ts)
    {s : S} (hs : o.cube s) (hinit : ts.init s) : Counterexample ts (o.depth + 1) :=
  counterexample_of_initial_reachesBad hinit (hsound s hs)

/-- **Soundness of the initial-state check in `solve`.**
`if(initial_state_is_bad()) return ic3_resultt::refuted(1);` — a bad initial
state is a counterexample with a single state. -/
theorem counterexample_of_bad_initial_state {s : S}
    (hinit : ts.init s) (hbad : ts.bad s) : Counterexample ts 1 :=
  counterexample_of_initial_reachesBad hinit (ReachesBadIn.zero hbad)

/-- Both verdicts cannot be correct at once: a counterexample refutes
`Safe`.  Together with `safe_of_converged` this says the engine's two exits
are mutually exclusive, so neither theorem is vacuous for want of the
other. -/
theorem not_safe_of_refuted {n : Nat} (h : Counterexample ts n) : ¬ Safe ts :=
  not_safe_of_counterexample h

end IC3
