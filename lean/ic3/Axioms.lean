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
#print axioms IC3.Step.pop_any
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

-- Answers reused from earlier satisfiable queries (#2699, #2701): the clause
-- log, the pool of counterexamples to induction, and the push witness.
#print axioms IC3.Frames.mem_F_of_addsOnly
#print axioms IC3.Step.addsOnly
#print axioms IC3.LoggedSteps.addsOnly
#print axioms IC3.Steps.logged
#print axioms IC3.le_replay
#print axioms IC3.ok_of_replay_le
#print axioms IC3.replay_append
#print axioms IC3.Stored.inFrames_of_subset
#print axioms IC3.Stored.inFrames_advance
#print axioms IC3.Stored.inFrames_of_run
#print axioms IC3.query_sat_of_hit
#print axioms IC3.not_justified_of_hit
#print axioms IC3.not_pushable_of_hit
#print axioms IC3.predecessorQuery_of_stored
#print axioms IC3.liftsInto_of_stored
#print axioms IC3.liftsInto_of_partial_inputs
#print axioms IC3.not_pushable_of_witness
#print axioms IC3.witness_valid_of_log
#print axioms IC3.witness_of_failed_push
#print axioms IC3.witness_of_model
#print axioms IC3.witness_of_hit

-- The per-query restriction of the decision variables (#2700): every
-- completion of the solver's partial assignment is a model.
#print axioms IC3.Domain.eval_satisfies_gate_clauses
#print axioms IC3.Domain.val_eq_eval_of_det
#print axioms IC3.Domain.completion_is_model
#print axioms IC3.Domain.exists_model
#print axioms IC3.Domain.implied_sound
#print axioms IC3.Domain.implied_holds_in_completion
#print axioms IC3.Domain.init_gate_counterexample
#print axioms IC3.Domain.init_gate_positive
#print axioms IC3.Domain.det_is_not_necessary
#print axioms IC3.Domain.closed_is_needed

-- The counterexample trace of ic3_engine.cpp: the trace query is satisfiable
-- for the length that the solver reports, the fallback trace is cut to an
-- answer of the exact query, and an answer is a path to a violation of the
-- property, whose last state need not have a successor.
#print axioms IC3.unwinding_of_trace
#print axioms IC3.exactQuery_of_counterexample
#print axioms IC3.exactQuery_of_run
#print axioms IC3.exactQuery_of_bad_initial_state
#print axioms IC3.exactQuery_of_anyFrameQuery
#print axioms IC3.path_of_exactQuery
#print axioms IC3.reachesViolation_of_exactQuery
#print axioms IC3.exactQuery_of_reachesViolation
#print axioms IC3.reachesViolation_of_counterexample
#print axioms IC3.counterexample_of_exactQuery
#print axioms IC3.reset_trace_shape
#print axioms IC3.dead_end_trace_shape
#print axioms IC3.deadEndTrace_reachesViolation

-- The anti-vacuity obligations: both verdicts are reached by real runs, and
-- two hypotheses are shown to be indispensable.
#print axioms IC3.Sanity.latch_safe_via_run
#print axioms IC3.Sanity.counter_counterexample_via_run
#print axioms IC3.Sanity.latch_block_strengthens
#print axioms IC3.Sanity.drop_non_head
#print axioms IC3.Sanity.counter_frames_almost_invariant
#print axioms IC3.Sanity.liftsInto_is_needed
#print axioms IC3.not_safe_of_counterexample
#print axioms IC3.Sanity.pool_hit_is_reachable
#print axioms IC3.Sanity.stale_entry_is_wrong
#print axioms IC3.Sanity.replay_retires_stale_entry
#print axioms IC3.Sanity.push_witness_is_reachable
#print axioms IC3.Sanity.pool_witness_is_partial

-- The domain-restricting SAT solver (src/ic3/ic3_domain_sat.h).
#print axioms IC3.DomainSat.val_eq_eval_of_dom
#print axioms IC3.DomainSat.completion_is_model
#print axioms IC3.DomainSat.exists_model
#print axioms IC3.DomainSat.free_assumption_holds
#print axioms IC3.DomainSat.level0_holds
#print axioms IC3.DomainSat.unsat_of_core
#print axioms IC3.DomainSat.other_clauses_must_be_inside
#print axioms IC3.DomainSat.domain_must_be_closed
#print axioms IC3.DomainSat.domainSat_andGate
