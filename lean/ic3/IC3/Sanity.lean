/-
Module: Sanity checks and anti-vacuity obligations

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_solver.cpp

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
import IC3.Generalize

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

/-- The clause the engine stores: the negation of the blocked cube, which
here is the whole of `bad`.  Named, so that `simp` cannot normalise it to a
different-looking but equal predicate inside the frames. -/
def latchClause : Pred Bool := fun s => ¬ latch.bad s

/-- The frame sequence the engine converges to: a single clause at level 2,
nothing at levels 0 and 1.  The empty delta at level 1 is what `propagate()`
detects. -/
def latchFrames : Frames Bool where
  depth := 2
  lemmas := fun j => if j = 2 then [latchClause] else []
  lemmas_empty_above := by
    intro j hj
    have : j ≠ 2 := by omega
    simp [this]

/-- Membership in the only non-empty delta. -/
private theorem latch_lemma_mem {j : Nat} {c : Pred Bool}
    (hc : c ∈ latchFrames.lemmas j) : j = 2 ∧ c = latchClause := by
  by_cases h : j = 2
  · subst h
    simp [latchFrames] at hc
    exact ⟨rfl, hc⟩
  · simp [latchFrames, h] at hc

theorem latch_invariant : Invariant latchFrames latch where
  lemmas_hold_initially := by
    intro j c hc s hs
    obtain ⟨-, rfl⟩ := latch_lemma_mem hc
    intro hbad
    rw [show s = false from hs] at hbad
    exact Bool.noConfusion hbad
  lemmas_relatively_inductive := by
    intro j c hc s s' _ step
    obtain ⟨-, rfl⟩ := latch_lemma_mem hc
    intro hbad
    rw [show s' = false from step] at hbad
    exact Bool.noConfusion hbad

/-- `block_frame(2)` has blocked every bad state at the top frame. -/
theorem latch_bad_blocked : BadBlocked latchFrames latch := by
  intro s hs
  -- The stored clause *is* the negation of the bad states.
  exact hs.2 2 (show latchFrames.depth ≤ 2 by simp [latchFrames]) _
    (show latchClause ∈ latchFrames.lemmas 2 by simp [latchFrames])

/-- `PROVED` is a reachable outcome of the model, and the invariants that
`safe_of_converged` needs are satisfiable. -/
theorem latch_safe : Safe latch :=
  safe_of_converged latch_invariant latch_bad_blocked (i := 1) (Nat.le_refl 1)
    (show 1 ≤ latchFrames.depth by simp [latchFrames]) (by simp [latchFrames])

/-! ## The step relation admits real runs

`safe_of_run` and `counterexample_of_run` would be worthless if `Step` had no
reachable configurations.  These two runs are the witnesses: a full `PROVED`
run on the latch and a full `REFUTED` run on the counter.  Both follow
`ic3_solvert::solve` action by action, frame 1 included: a sequence that
merely type-checks against the constructors, say one that appends two frames
without blocking anything in between, is not a run of the engine and would
show less.
-/

/-- Frames with no clauses at all, at a given depth. -/
def emptyFrames (S : Type) (d : Nat) : Frames S where
  depth := d
  lemmas := fun _ => []
  lemmas_empty_above := fun _ _ => rfl

/-- With no clauses stored, every frame above level 0 holds everything. -/
private theorem emptyFrames_mem {S : Type} {ts : TS S} {d : Nat} (j : Nat) (hj : ¬ j = 0)
    (s : S) : (emptyFrames S d).F ts j s :=
  ⟨fun h => absurd h hj, fun _ _ d hd => absurd hd (by simp [emptyFrames])⟩

/-- Frames with a single clause `c`, stored at level 1.  This is what both
runs below have after `block_frame(1)`. -/
def level1Frames {S : Type} (c : Pred S) (d : Nat) (hd : 1 ≤ d) : Frames S where
  depth := d
  lemmas := fun j => if j = 1 then [c] else []
  lemmas_empty_above := by
    intro j hj
    have : j ≠ 1 := by omega
    simp [this]

/-- Membership in the only non-empty delta of `level1Frames`. -/
private theorem level1_lemma_mem {S : Type} {c e : Pred S} {d : Nat} {hd : 1 ≤ d}
    {j : Nat} (he : e ∈ (level1Frames c d hd).lemmas j) : j = 1 ∧ e = c := by
  by_cases h : j = 1
  · subst h
    simp [level1Frames] at he
    exact ⟨rfl, he⟩
  · simp [level1Frames, h] at he

/-- The clause sets after an `add_clause` that stores `c` at level 1 of frames
without clauses. -/
private theorem level1_hmem {S : Type} (c : Pred S) (d : Nat) (hd : 1 ≤ d) :
    ∀ j e, e ∈ (level1Frames c d hd).lemmas j ↔
      (e ∈ (emptyFrames S d).lemmas j ∨ (j = 1 ∧ e = c)) := by
  intro j e
  by_cases h : j = 1 <;> simp [level1Frames, emptyFrames, h]

/-- The clause the latch's `block` steps store is justified at every level
above 0 — and it is `Generalize.justified_of_core` that says so, from the two
query results.  The frames play no part: every transition leads to
`false`. -/
private theorem latch_justified (f : Frames Bool) (j : Nat) :
    Justified latch f latchClause (j + 1) :=
  justified_of_core (cube := latch.bad) (core := latch.bad)
    (fun s hs hbad => by rw [show s = false from hs] at hbad; exact Bool.noConfusion hbad)
    (fun s s' _ _ step hbad => by
      rw [show s' = false from step] at hbad; exact Bool.noConfusion hbad)
    (Pred.subset_refl _) (Pred.subset_refl _)

/-- The second `add_clause` of the latch run stores the clause at level 2 and
deletes the copy at level 1, which it subsumes.  No frame gains a state: this
is the `hshrink` obligation of `Step.block` in the case where it is not
trivial. -/
private theorem latch_shrink :
    ∀ j, latchFrames.F latch j ⊆
      (level1Frames latchClause 2 (by decide)).F latch j := by
  intro j s hs
  refine ⟨hs.1, ?_⟩
  intro j' hj' d hd
  obtain ⟨hj1, rfl⟩ := level1_lemma_mem hd
  exact hs.2 2 (by omega) _ (by simp [latchFrames])

/-- A complete `PROVED` run on the latch, as `solve()` makes it.

Frame 1: `new_frame()`, the bad cube from `solve_bad(1)`, a `block` that
stores the clause at level 1, and the obligation re-queued above the top
frame, which the model drops.  Frame 2: `new_frame()`, the bad cube from
`solve_bad(2)`, a `block` that stores the clause at level 2 and deletes the
level-1 copy, and the drop.  `propagate()` then finds the delta at level 1
empty. -/
theorem latch_run : Steps latch (Config.start Bool) ⟨latchFrames, []⟩ := by
  have s1 : Step latch (Config.start Bool) ⟨emptyFrames Bool 1, []⟩ :=
    Step.newFrame rfl (by intro j d; simp [Config.start, emptyFrames])
  have s2 : Step latch ⟨emptyFrames Bool 1, []⟩
      ⟨emptyFrames Bool 1, [⟨latch.bad, 1, 0⟩]⟩ :=
    Step.pushBad (fun _ h => h)
  have s3 : Step latch ⟨emptyFrames Bool 1, [⟨latch.bad, 1, 0⟩]⟩
      ⟨level1Frames latchClause 1 (by decide), [⟨latch.bad, 2, 0⟩]⟩ :=
    Step.block (o := ⟨latch.bad, 1, 0⟩) (cl := latchClause) (level' := 2) (m := 1)
      rfl (Nat.le_refl _) (latch_justified _ 0) rfl
      (fun j d hd => (level1_hmem latchClause 1 (by decide) j d).1 hd)
      (fun j => Frames.F_subset_of_addLemma (level1_hmem latchClause 1 (by decide)) j)
  have s4 : Step latch
      ⟨level1Frames latchClause 1 (by decide), [⟨latch.bad, 2, 0⟩]⟩
      ⟨level1Frames latchClause 1 (by decide), []⟩ :=
    Step.drop rfl
  have s5 : Step latch ⟨level1Frames latchClause 1 (by decide), []⟩
      ⟨level1Frames latchClause 2 (by decide), []⟩ :=
    Step.newFrame rfl (fun _ _ => Iff.rfl)
  have s6 : Step latch ⟨level1Frames latchClause 2 (by decide), []⟩
      ⟨level1Frames latchClause 2 (by decide), [⟨latch.bad, 2, 0⟩]⟩ :=
    Step.pushBad (fun _ h => h)
  have s7 : Step latch
      ⟨level1Frames latchClause 2 (by decide), [⟨latch.bad, 2, 0⟩]⟩
      ⟨latchFrames, [⟨latch.bad, 3, 0⟩]⟩ :=
    Step.block (o := ⟨latch.bad, 2, 0⟩) (cl := latchClause) (level' := 3) (m := 2)
      rfl (Nat.le_refl _) (latch_justified _ 1) rfl
      (fun j d hd => Or.inr (latch_lemma_mem hd))
      latch_shrink
  have s8 : Step latch ⟨latchFrames, [⟨latch.bad, 3, 0⟩]⟩ ⟨latchFrames, []⟩ :=
    Step.drop rfl
  exact Steps.tail (Steps.tail (Steps.tail (Steps.tail (Steps.tail (Steps.tail
    (Steps.tail (Steps.tail Steps.refl s1) s2) s3) s4) s5) s6) s7) s8

/-- The `PROVED` verdict, reached by a real run of the step relation. -/
theorem latch_safe_via_run : Safe latch :=
  safe_of_run latch_run latch_bad_blocked (i := 1) (Nat.le_refl 1)
    (show 1 ≤ latchFrames.depth by simp [latchFrames]) (by simp [latchFrames])

/-- The clause the counter's `block` step stores: the negation of the bad
cube `{2}`. -/
def counterClause : Pred Nat := fun s => ¬ counter.bad s

/-- The clause is justified at level 1: the only state of `F_0` is the
initial state 0, and its successor is 1. -/
private theorem counter_justified :
    Justified counter (emptyFrames Nat 1) counterClause 1 :=
  justified_of_core (j := 0) (cube := counter.bad) (core := counter.bad)
    (fun s hs hbad => by
      have h0 : s = 0 := hs
      have h2 : s = 2 := hbad
      omega)
    (fun s s' hF _ step hbad => by
      have h0 : s = 0 := hF.1 rfl
      have h1 : s' = s + 1 := step
      have h2 : s' = 2 := hbad
      omega)
    (Pred.subset_refl _) (Pred.subset_refl _)

/-- A complete `REFUTED` run on the counter, as `solve()` makes it.

Frame 1: `new_frame()`, the bad cube `{2}` from `solve_bad(1)`, which has no
predecessor in `F_0 = {0}`, so a `block` stores its negation at level 1, and
the re-queued obligation is dropped.  Frame 2: `new_frame()`, the bad cube
`{2}` from `solve_bad(2)`, then two predecessor obligations from
`solve_relative`, `{1}` at level 1 and `{0}` at level 0.  The last one's cube
contains the initial state, which is where `block_frame` reports the
counterexample. -/
theorem counter_run :
    Steps counter (Config.start Nat)
      ⟨level1Frames counterClause 2 (by decide),
       [⟨fun s => s = 0, 0, 2⟩, ⟨fun s => s = 1, 1, 1⟩, ⟨counter.bad, 2, 0⟩]⟩ := by
  have s1 : Step counter (Config.start Nat) ⟨emptyFrames Nat 1, []⟩ :=
    Step.newFrame rfl (by intro j d; simp [Config.start, emptyFrames])
  have s2 : Step counter ⟨emptyFrames Nat 1, []⟩
      ⟨emptyFrames Nat 1, [⟨counter.bad, 1, 0⟩]⟩ :=
    Step.pushBad (fun _ h => h)
  have s3 : Step counter ⟨emptyFrames Nat 1, [⟨counter.bad, 1, 0⟩]⟩
      ⟨level1Frames counterClause 1 (by decide), [⟨counter.bad, 2, 0⟩]⟩ :=
    Step.block (o := ⟨counter.bad, 1, 0⟩) (cl := counterClause) (level' := 2) (m := 1)
      rfl (Nat.le_refl _) counter_justified rfl
      (fun j d hd => (level1_hmem counterClause 1 (by decide) j d).1 hd)
      (fun j => Frames.F_subset_of_addLemma (level1_hmem counterClause 1 (by decide)) j)
  have s4 : Step counter
      ⟨level1Frames counterClause 1 (by decide), [⟨counter.bad, 2, 0⟩]⟩
      ⟨level1Frames counterClause 1 (by decide), []⟩ :=
    Step.drop rfl
  have s5 : Step counter ⟨level1Frames counterClause 1 (by decide), []⟩
      ⟨level1Frames counterClause 2 (by decide), []⟩ :=
    Step.newFrame rfl (fun _ _ => Iff.rfl)
  have s6 : Step counter ⟨level1Frames counterClause 2 (by decide), []⟩
      ⟨level1Frames counterClause 2 (by decide), [⟨counter.bad, 2, 0⟩]⟩ :=
    Step.pushBad (fun _ h => h)
  have s7 : Step counter
      ⟨level1Frames counterClause 2 (by decide), [⟨counter.bad, 2, 0⟩]⟩
      ⟨level1Frames counterClause 2 (by decide),
       [⟨fun s => s = 1, 1, 1⟩, ⟨counter.bad, 2, 0⟩]⟩ :=
    Step.pushPredecessor (o := ⟨counter.bad, 2, 0⟩) (pred := fun s => s = 1) rfl
      (by decide) (fun s hs => ⟨2, by simp [counter, hs], rfl⟩)
  have s8 : Step counter
      ⟨level1Frames counterClause 2 (by decide),
       [⟨fun s => s = 1, 1, 1⟩, ⟨counter.bad, 2, 0⟩]⟩
      ⟨level1Frames counterClause 2 (by decide),
       [⟨fun s => s = 0, 0, 2⟩, ⟨fun s => s = 1, 1, 1⟩, ⟨counter.bad, 2, 0⟩]⟩ :=
    Step.pushPredecessor (o := ⟨fun s => s = 1, 1, 1⟩) (pred := fun s => s = 0) rfl
      (by decide) (fun s hs => ⟨1, by simp [counter, hs], rfl⟩)
  exact Steps.tail (Steps.tail (Steps.tail (Steps.tail (Steps.tail (Steps.tail
    (Steps.tail (Steps.tail Steps.refl s1) s2) s3) s4) s5) s6) s7) s8

/-- The `REFUTED` verdict with its length, reached by a real run. -/
theorem counter_counterexample_via_run : Counterexample counter 3 :=
  counterexample_of_run counter_run (o := ⟨fun s => s = 0, 0, 2⟩) (by simp) rfl rfl

/-! ## The termination measure applies to real steps -/

/-- Two states, so the measure of `Termination.lean` is available. -/
instance : Enumerated Bool where
  elems := [false, true]
  complete := by intro s; cases s <;> simp

/-- The first `block` step of `latch_run` is a genuine strengthening: it
excludes the state `true` from `F_1`.  So `Strengthens` is instantiable and
`no_infinite_strengthening` is not a statement about an empty set. -/
theorem latch_block_strengthens :
    Strengthens latch ⟨emptyFrames Bool 1, [⟨latch.bad, 1, 0⟩]⟩
      ⟨level1Frames latchClause 1 (by decide), [⟨latch.bad, 2, 0⟩]⟩ := by
  refine ⟨?_, rfl, ⟨1, true, Nat.le_refl 1, emptyFrames_mem 1 (by omega) true, ?_⟩⟩
  · exact Step.block (o := ⟨latch.bad, 1, 0⟩) (cl := latchClause) (level' := 2) (m := 1)
      rfl (Nat.le_refl _) (latch_justified _ 0) rfl
      (fun j d hd => (level1_hmem latchClause 1 (by decide) j d).1 hd)
      (fun j => Frames.F_subset_of_addLemma (level1_hmem latchClause 1 (by decide)) j)
  · -- `true` is bad, and the stored clause excludes exactly the bad states.
    intro hs
    exact hs.2 1 (Nat.le_refl 1) latchClause (by simp [level1Frames]) rfl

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
