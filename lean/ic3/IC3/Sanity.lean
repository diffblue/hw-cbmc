/-
Module: Sanity checks and anti-vacuity obligations

Author: generated for diffblue/hw-cbmc, src/new-ic3/ic3_solver.cpp

A true theorem about an empty set of situations is worthless, and that is the
likeliest way for a development like this one to fail.  This module is the
guard against it:

* both verdicts are instantiated on concrete transition systems — an unsafe
  counter and a safe latch — so the hypotheses of `safe_of_converged` and of
  `counterexample_of_initial_obligation` are demonstrably satisfiable;
* for each of the two main theorems, one hypothesis is shown to be
  indispensable by exhibiting a system where everything else holds and the
  conclusion fails.

Nothing else in the development may depend on this module.
-/

import IC3.Soundness
import IC3.Algorithm
import IC3.Termination
import IC3.Refutation

namespace IC3
namespace Sanity

/-! ## An unsafe system: the counter `0 → 1 → 2 → …` with state 2 bad -/

/-- A counter that increments without bound; state 2 violates the property. -/
def counter : TS Nat where
  init := fun s => s = 0
  next := fun s s' => s' = s + 1
  bad := fun s => s = 2

/-- State 0 reaches the bad state in two transitions. -/
theorem counter_reaches_bad : ReachesBadIn counter 2 0 :=
  ReachesBadIn.succ (s' := 1) rfl (ReachesBadIn.succ (s' := 2) rfl (ReachesBadIn.zero rfl))

/-- The counterexample the engine would report: three states, `0, 1, 2`.
`REFUTED` is therefore a reachable outcome of the model, and the length the
engine prints is the number of states. -/
theorem counter_counterexample : Counterexample counter 3 :=
  counterexample_of_initial_reachesBad (ts := counter) rfl counter_reaches_bad

/-- And it really is a refutation. -/
theorem counter_not_safe : ¬ Safe counter :=
  not_safe_of_counterexample counter_counterexample

/-- The same counterexample, obtained the way `block_frame` obtains it: from a
sound obligation whose cube contains an initial state. -/
theorem counter_counterexample_via_obligation : Counterexample counter 3 :=
  counterexample_of_initial_obligation
    (o := ⟨fun s => s = 0, 7, 2⟩)
    (fun s hs => by subst hs; exact counter_reaches_bad) rfl rfl

/-! ## A safe system: a latch that is reset on every step -/

/-- Every transition drives the state to `false`, and `true` is bad.  The
property holds, and `F_1 = F_2 = {false}` is the inductive invariant. -/
def latch : TS Bool where
  init := fun s => s = false
  next := fun _ s' => s' = false
  bad := fun s => s = true

/-- The frame sequence the engine converges to: a single clause at level 2,
nothing at levels 0 and 1.  The empty delta at level 1 is what `propagate()`
detects. -/
def latchFrames : Frames Bool where
  depth := 2
  lemmas := fun j => if j = 2 then [fun s => s = false] else []
  lemmas_empty_above := by
    intro j hj
    have : j ≠ 2 := by omega
    simp [this]

/-- Membership in the only non-empty delta. -/
private theorem latch_lemma_mem {j : Nat} {c : Pred Bool}
    (hc : c ∈ latchFrames.lemmas j) : j = 2 ∧ c = fun s => s = false := by
  by_cases h : j = 2
  · subst h
    simp [latchFrames] at hc
    exact ⟨rfl, hc⟩
  · simp [latchFrames, h] at hc

theorem latch_invariant : Invariant latchFrames latch where
  lemmas_hold_initially := by
    intro j c hc s hs
    obtain ⟨-, rfl⟩ := latch_lemma_mem hc
    exact hs
  lemmas_relatively_inductive := by
    intro j c hc s s' _ step
    obtain ⟨-, rfl⟩ := latch_lemma_mem hc
    exact step

/-- `block_frame(2)` has blocked every bad state at the top frame. -/
theorem latch_bad_blocked : BadBlocked latchFrames latch := by
  intro s hs hbad
  have hmem : (fun s : Bool => s = false) ∈ latchFrames.lemmas 2 := by simp [latchFrames]
  have : s = false :=
    hs.2 2 (show latchFrames.depth ≤ 2 by simp [latchFrames]) _ hmem
  rw [this] at hbad
  exact Bool.noConfusion hbad

/-- `PROVED` is a reachable outcome of the model, and the invariants that
`safe_of_converged` needs are satisfiable. -/
theorem latch_safe : Safe latch :=
  safe_of_converged latch_invariant latch_bad_blocked (i := 1) (Nat.le_refl 1)
    (show 1 ≤ latchFrames.depth by simp [latchFrames]) (by simp [latchFrames])

/-! ## The step relation admits real runs

`safe_of_run` and `counterexample_of_run` would be worthless if `Step` had no
reachable configurations.  These two runs are the witnesses: a full `PROVED`
run on the latch and a full `REFUTED` run on the counter, built only from the
constructors of `Step`.
-/

/-- Frames with no clauses at all, at a given depth. -/
def emptyFrames (S : Type) (d : Nat) : Frames S where
  depth := d
  lemmas := fun _ => []
  lemmas_empty_above := fun _ _ => rfl

/-- A complete `PROVED` run on the latch: two `new_frame()` calls, one bad
cube from `solve_bad(2)`, one `block` that stores the clause `{false}` at
level 2, and one `is_blocked` drop. -/
theorem latch_run : Steps latch (Config.start Bool) ⟨latchFrames, []⟩ := by
  have s1 : Step latch (Config.start Bool) ⟨emptyFrames Bool 1, []⟩ :=
    Step.newFrame rfl (by intro j d; simp [Config.start, emptyFrames])
  have s2 : Step latch ⟨emptyFrames Bool 1, []⟩ ⟨emptyFrames Bool 2, []⟩ :=
    Step.newFrame rfl (by intro j d; simp [emptyFrames])
  have s3 : Step latch ⟨emptyFrames Bool 2, []⟩
      ⟨emptyFrames Bool 2, [⟨latch.bad, 2, 0⟩]⟩ :=
    Step.pushBad (fun _ h => h)
  have s4 : Step latch ⟨emptyFrames Bool 2, [⟨latch.bad, 2, 0⟩]⟩
      ⟨latchFrames, [⟨latch.bad, 3, 0⟩]⟩ := by
    refine Step.block (o := ⟨latch.bad, 2, 0⟩) (cl := fun s => s = false) (level' := 3)
      rfl ⟨fun _ h => h, ?_⟩ rfl ?_
    · intro j' hj' s s' _ _ step
      exact step
    · intro j d
      by_cases h : j = 2 <;> simp [latchFrames, emptyFrames, h]
  have s5 : Step latch ⟨latchFrames, [⟨latch.bad, 3, 0⟩]⟩ ⟨latchFrames, []⟩ :=
    Step.drop rfl
  exact Steps.tail (Steps.tail (Steps.tail (Steps.tail
    (Steps.tail Steps.refl s1) s2) s3) s4) s5

/-- The `PROVED` verdict, reached by a real run of the step relation. -/
theorem latch_safe_via_run : Safe latch :=
  safe_of_run latch_run latch_bad_blocked (i := 1) (Nat.le_refl 1)
    (show 1 ≤ latchFrames.depth by simp [latchFrames]) (by simp [latchFrames])

/-- A complete `REFUTED` run on the counter: the bad cube `{2}` from
`solve_bad(2)`, then two predecessor obligations from `solve_relative`.  The
third obligation's cube contains the initial state, which is where
`block_frame` reports the counterexample. -/
theorem counter_run :
    Steps counter (Config.start Nat)
      ⟨emptyFrames Nat 0,
       [⟨fun s => s = 0, 0, 2⟩, ⟨fun s => s = 1, 1, 1⟩, ⟨counter.bad, 2, 0⟩]⟩ := by
  have s1 : Step counter (Config.start Nat)
      ⟨emptyFrames Nat 0, [⟨counter.bad, 2, 0⟩]⟩ := by
    have : (Config.start Nat).frames = emptyFrames Nat 0 := rfl
    rw [← this]
    exact Step.pushBad (fun _ h => h)
  have s2 : Step counter ⟨emptyFrames Nat 0, [⟨counter.bad, 2, 0⟩]⟩
      ⟨emptyFrames Nat 0, [⟨fun s => s = 1, 1, 1⟩, ⟨counter.bad, 2, 0⟩]⟩ :=
    Step.pushPredecessor (o := ⟨counter.bad, 2, 0⟩) (pred := fun s => s = 1) rfl
      (fun s hs => ⟨2, by simp [counter, hs], rfl⟩)
  have s3 : Step counter
      ⟨emptyFrames Nat 0, [⟨fun s => s = 1, 1, 1⟩, ⟨counter.bad, 2, 0⟩]⟩
      ⟨emptyFrames Nat 0,
       [⟨fun s => s = 0, 0, 2⟩, ⟨fun s => s = 1, 1, 1⟩, ⟨counter.bad, 2, 0⟩]⟩ :=
    Step.pushPredecessor (o := ⟨fun s => s = 1, 1, 1⟩) (pred := fun s => s = 0) rfl
      (fun s hs => ⟨1, by simp [counter, hs], rfl⟩)
  exact Steps.tail (Steps.tail (Steps.tail Steps.refl s1) s2) s3

/-- The `REFUTED` verdict with its length, reached by a real run. -/
theorem counter_counterexample_via_run : Counterexample counter 3 :=
  counterexample_of_run counter_run (o := ⟨fun s => s = 0, 0, 2⟩) (by simp) rfl rfl

/-! ## The termination measure applies to real steps -/

/-- Two states, so the measure of `Termination.lean` is available. -/
instance : Enumerated Bool where
  elems := [false, true]
  complete := by intro s; cases s <;> simp

/-- The `block` step of `latch_run` is a genuine strengthening: it excludes
the state `true` from `F_2`.  So `Strengthens` is instantiable and
`no_infinite_strengthening` is not a statement about an empty set. -/
theorem latch_block_strengthens :
    Strengthens latch ⟨emptyFrames Bool 2, [⟨latch.bad, 2, 0⟩]⟩
      ⟨latchFrames, [⟨latch.bad, 3, 0⟩]⟩ := by
  have hmem : ∀ j d, d ∈ latchFrames.lemmas j ↔
      (d ∈ (emptyFrames Bool 2).lemmas j ∨ (j = 2 ∧ d = fun s => s = false)) := by
    intro j d
    by_cases h : j = 2 <;> simp [latchFrames, emptyFrames, h]
  refine ⟨?_, rfl, fun j => Frames.F_subset_of_addLemma hmem j, ⟨2, true, Nat.le_refl 2, ?_, ?_⟩⟩
  · refine Step.block (o := ⟨latch.bad, 2, 0⟩) (cl := fun s => s = false) (level' := 3)
      rfl ⟨fun _ h => h, fun _ _ _ _ _ _ step => step⟩ rfl hmem
  · exact ⟨by omega, by intro j hj d hd; exact absurd hd (by simp [emptyFrames])⟩
  · intro hs
    have := hs.2 2 (show latchFrames.depth ≤ 2 by simp [latchFrames]) _
      (show (fun s : Bool => s = false) ∈ latchFrames.lemmas 2 by simp [latchFrames])
    exact Bool.noConfusion this

/-! ## The hypotheses carry weight

Each of the following shows that dropping one hypothesis makes the
corresponding theorem false, so neither theorem is true for trivial reasons.
-/

/-- `BadBlocked` is indispensable.

For the counter, take the empty frame sequence with `depth = 2`.  Both
invariant fields hold vacuously and the delta at level 1 is empty, i.e. every
hypothesis of `safe_of_converged` except `BadBlocked` is in place — and the
system is unsafe. -/
def counterFrames : Frames Nat where
  depth := 2
  lemmas := fun _ => []
  lemmas_empty_above := by intro _ _; rfl

theorem counter_frames_almost_invariant :
    (∀ j, ∀ c ∈ counterFrames.lemmas j, counter.init ⊆ c) ∧
    (∀ j, ∀ c ∈ counterFrames.lemmas (j + 1),
      ∀ s s', counterFrames.F counter j s → counter.next s s' → c s') ∧
    counterFrames.lemmas 1 = [] ∧ ¬ Safe counter :=
  ⟨by intro _ _ hc; simp [counterFrames] at hc,
   by intro _ _ hc; simp [counterFrames] at hc,
   rfl,
   counter_not_safe⟩

/-- `Obligation.LiftsInto` is indispensable: weakening it to "the target is
non-empty", i.e. forgetting that the predecessor must actually *step* into the
target, makes `sound_predecessor` false.

Witness: a system with no transitions at all.  The target is non-empty and
bad, the cube `{false}` is not, and no state reaches anything. -/
def stuck : TS Bool where
  init := fun s => s = false
  next := fun _ _ => False
  bad := fun s => s = true

theorem liftsInto_is_needed :
    ¬ ∀ (o : Obligation Bool) (pred : Pred Bool),
        o.Sound stuck → (∀ s, pred s → ∃ s', o.cube s') →
        Obligation.Sound stuck ⟨pred, o.level - 1, o.depth + 1⟩ := by
  intro h
  have hsound : Obligation.Sound stuck ⟨fun s => s = true, 1, 0⟩ := by
    intro s hs; exact ReachesBadIn.zero hs
  have := h ⟨fun s => s = true, 1, 0⟩ (fun s => s = false) hsound
    (fun _ _ => ⟨true, rfl⟩) false rfl
  cases this with
  | succ step _ => exact step.elim

end Sanity
end IC3
