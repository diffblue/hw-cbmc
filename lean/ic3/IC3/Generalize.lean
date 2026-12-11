/-
Module: Generalization

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_solver.cpp

`Algorithm.lean` leaves the clause a `block` step stores completely free, as
long as it is `Justified`.  This module discharges that obligation for what
the implementation actually does, which is considerably more than storing the
negation of the obligation's cube:

* `relative_induction` extracts an unsatisfiable core and blocks *that*
  (`core = {l}` in the constant-next-state case, otherwise the core literals
  of `cube'`);
* `repair_init` adds literals back until the result misses the initial states;
* `generalize` runs MIC, dropping literals and re-querying;
* `ctg_down` joins the candidate with a predecessor, and its CTG and EXCTG
  branches block a predecessor, or the predecessor's predecessor, by a query
  against the frame below and store the clause at the level that query
  justifies (`Step.ctg` in `Algorithm.lean`).

Every one of these is an instance of one semantic lemma, `justified_of_core`.
Note the direction of the
inclusions: a cube with *fewer* literals denotes a *larger* set of states, so
dropping literals grows the state set and `repair_init` shrinks it again.
-/

import IC3.Frames

namespace IC3

variable {S : Type} {ts : TS S} {f : Frames S}

/-- A clause justified at level `j` is justified at every lower level: the
relative-induction hypothesis `F_{j'-1} ⊆ F_{j-1}` only gets stronger as the
level drops.

So a clause may always be stored *below* the level its query justifies.
`ctg_down` used to rely on this for a clamped level,
`std::min(level + 1, frame_clauses.size() - 1)`; since #2015 every clause it
stores is at exactly the level its query justifies, and nothing in the engine
needs the lemma, which is kept as a basic fact about `Justified`. -/
theorem Justified.mono_down {c : Pred S} {j j' : Nat} (h : Justified ts f c j)
    (hle : j' ≤ j) : Justified ts f c j' := by
  refine ⟨h.1, ?_⟩
  intro i hi s s' hs hc step
  -- `j' = i + 1 ≤ j`, so `j = i₀ + 1` with `i ≤ i₀`.
  obtain ⟨i₀, rfl⟩ : ∃ i₀, j = i₀ + 1 := ⟨j - 1, by omega⟩
  exact h.2 i₀ rfl s s' (Frames.F_mono (by omega) s hs) hc step

/-- **The unsat core of a relative-induction query justifies the clause it
blocks.**

The query `F_j ∧ ¬cube ∧ T ∧ cube'` coming back unsat gives `hquery`: from a
state of `F_j` outside `cube`, every successor misses `core`, where `core` is
the part of `cube'` that appears in the conflict.  The implementation then
blocks not `cube` but `reduced`, some set between the two.

`cube ⊆ reduced ⊆ core` is the inclusion chain of *state sets*.  Reading it
back into literals: `core` has the fewest literals (it is the conflict core),
`cube` has the most, and `reduced` is what is left after `repair_init` has
added literals back.

The two uses in `ic3_solver.cpp`:
* `core = cube` when the conflict yields nothing (`if(core.empty()) core = cube;`),
  which is the case `reduced = cube`;
* `repair_init(cube, core)` otherwise, which only ever moves `reduced` towards
  `cube`, never past it. -/
theorem justified_of_core {cube reduced core : Pred S} {j : Nat}
    (hinit : ∀ s, ts.init s → ¬ reduced s)
    (hquery : ∀ s s', f.F ts j s → ¬ cube s → ts.next s s' → ¬ core s')
    (hsub : cube ⊆ reduced) (hsup : reduced ⊆ core) :
    Justified ts f (fun s => ¬ reduced s) (j + 1) := by
  refine ⟨hinit, ?_⟩
  intro j' hj' s s' hs hcs step hreduced
  -- `j' = j`, so `hs : F_j s`.
  have hjj : j' = j := by omega
  rw [hjj] at hs
  -- `s` is outside `cube`: it is outside the larger `reduced` by `hcs`, which
  -- is exactly the negated-cube assumption of the query.
  exact hquery s s' hs (fun hcube => hcs (hsub s hcube)) step (hsup s' hreduced)

/-- The degenerate case of `justified_of_core`: blocking exactly the
obligation's cube.  This is `if(core.empty()) core = cube;` — and note that
`repair_init` is deliberately *not* called there, which is sound because the
obligation's own cube was already checked against the initial states by
`block_frame`. -/
theorem justified_of_cube {cube : Pred S} {j : Nat}
    (hinit : ∀ s, ts.init s → ¬ cube s)
    (hquery : ∀ s s', f.F ts j s → ¬ cube s → ts.next s s' → ¬ cube s') :
    Justified ts f (fun s => ¬ cube s) (j + 1) :=
  justified_of_core hinit hquery (Pred.subset_refl cube) (Pred.subset_refl cube)

/-- **The constant-next-state short-circuit.**

    for(auto l : cube)
      if(to_next(l).is_false())
      {
        core = {l};
        repair_init(cube, core);
        return true;
      }

A latch bit whose next-state function is constantly false cannot hold in any
successor state, so the one-literal cube is unreachable outright: the clause
is inductive relative to *every* frame, and the query that the solver would
have run is unnecessary.  `hunreachable` is what `to_next(l).is_false()`
means. -/
theorem justified_of_unreachable {cube reduced : Pred S} {j : Nat}
    (hinit : ∀ s, ts.init s → ¬ reduced s)
    (hunreachable : ∀ s s', ts.next s s' → ¬ cube s')
    (hsup : reduced ⊆ cube) :
    Justified ts f (fun s => ¬ reduced s) (j + 1) :=
  ⟨hinit, fun _ _ _ _ _ _ step hreduced => hunreachable _ _ step (hsup _ hreduced)⟩

/-- **Blocking a superset also blocks the obligation.**

`generalize` hands `add_clause` a cube that is *larger* than the obligation's
(it has dropped literals), and `block_frame` then relies on the obligation
being blocked.  Since the stored clause excludes the larger set, it excludes
the obligation's cube too — which is also why `is_blocked`'s purely syntactic
subsumption test is a sound, if incomplete, approximation. -/
theorem blocked_of_superset {cube wider : Pred S} {p : Pred S}
    (hsub : cube ⊆ wider) (hblocked : ∀ s, p s → ¬ wider s) :
    ∀ s, p s → ¬ cube s :=
  fun s hp hcube => hblocked s hp (hsub s hcube)

end IC3
