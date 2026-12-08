/-
Module: Axiom audit

A proof that silently relies on `sorryAx` is no proof, so the headline
results are listed here and their axiom dependencies printed.  Every line of
output must mention only `propext`, `Classical.choice` and `Quot.sound`.

This file is deliberately not part of the `IC3` library; run it with

    lake build && LEAN_PATH=.lake/build/lib/lean lean Axioms.lean

`.github/workflows/lean-proof.yaml` does that and fails if any other axiom
appears.
-/

import IC3

-- The two verdicts, as the engine reports them.
#print axioms IC3.safe_of_run
#print axioms IC3.safe_of_run_after_block
#print axioms IC3.counterexample_of_run
#print axioms IC3.counterexample_of_bad_initial_state

-- The invariants, and that the algorithm's steps maintain them.
#print axioms IC3.Step.preserves_valid
#print axioms IC3.valid_of_reachable
#print axioms IC3.Step.depth_le
#print axioms IC3.Step.frames_shrink
#print axioms IC3.Steps.badBlocked
#print axioms IC3.BadBlocked.of_shrink
#print axioms IC3.safe_of_converged
#print axioms IC3.counterexample_of_initial_obligation
#print axioms IC3.converged_frame_is_inductive_invariant

-- Properties of the frame representation.
#print axioms IC3.Frames.F_mono
#print axioms IC3.Invariant.next_mem_succ
#print axioms IC3.Invariant.of_strengthening
#print axioms IC3.F_succ_subset_of_empty_delta

-- The clauses that generalization stores are justified.
#print axioms IC3.justified_of_core
#print axioms IC3.justified_of_cube
#print axioms IC3.justified_of_unreachable
#print axioms IC3.Justified.mono_down
#print axioms IC3.blocked_of_superset

-- What each way of creating an obligation has to establish.
#print axioms IC3.Obligation.sound_bad
#print axioms IC3.Obligation.sound_predecessor
#print axioms IC3.Obligation.sound_requeue

-- Progress.
#print axioms IC3.Strengthens.shrinks
#print axioms IC3.Strengthens.measure_lt
#print axioms IC3.no_infinite_strengthening
#print axioms IC3.measure_le

-- What the lifting query establishes, for a predecessor and in solve_bad,
-- and why the constraints must not be asserted in the lifting solver.
#print axioms IC3.liftsInto_of_query
#print axioms IC3.bad_of_query
#print axioms IC3.Denotes.bad_has_successor
#print axioms IC3.liftsInto_of_assertedQuery
#print axioms IC3.asserted_tied_input_unsound
#print axioms IC3.asserted_bad_unsound
#print axioms IC3.asserted_dead_end_unsound
#print axioms IC3.predecessorQuery_tied_input
#print axioms IC3.predecessorQuery_dead_end

-- The anti-vacuity obligations: both verdicts are reached by real runs, and
-- two hypotheses are shown to be indispensable.
#print axioms IC3.Sanity.latch_safe_via_run
#print axioms IC3.Sanity.counter_counterexample_via_run
#print axioms IC3.Sanity.latch_block_strengthens
#print axioms IC3.Sanity.counter_frames_almost_invariant
#print axioms IC3.Sanity.liftsInto_is_needed
#print axioms IC3.not_safe_of_counterexample
