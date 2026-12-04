/-
Module: Soundness of the PROVED verdict

Author: generated for diffblue/hw-cbmc, src/new-ic3/ic3_solver.cpp

The engine returns `PROVED` when `propagate()` reports convergence:

    for(std::size_t i = 1; i + 1 < frame_clauses.size(); i++)
    {
      ...
      if(frame_clauses[i].empty())
        return true; // F_i = F_{i+1}: inductive invariant found
    }

This module proves that verdict correct: an empty delta at a level between 1
and `depth` turns `F_i` into an inductive invariant that excludes the bad
states, which is exactly the hypothesis of `safe_of_inductive_invariant`.
-/

import IC3.Frames

namespace IC3

variable {S : Type} {f : Frames S} {ts : TS S}

/-- An empty delta at level `i` collapses `F_{i+1}` into `F_i`.

Together with `Frames.F_mono` this is the equality `F_i = F_{i+1}` that the
comment in `propagate()` claims.  The hypothesis `1 ≤ i` is what makes the
initial-state component of `F_0` irrelevant, and it is why the loop in
`propagate()` starts at `i = 1` rather than at `i = 0`. -/
theorem F_succ_subset_of_empty_delta {i : Nat} (hlow : 1 ≤ i)
    (hconv : f.lemmas i = []) : f.F ts (i + 1) ⊆ f.F ts i := by
  intro s hs
  refine ⟨by omega, ?_⟩
  intro j hj c hc
  -- Either `j = i`, where there are no clauses at all, or `j ≥ i + 1`.
  rcases Nat.lt_or_ge j (i + 1) with hji | hji
  · have : j = i := by omega
    rw [this, hconv] at hc
    exact absurd hc (by simp)
  · exact hs.2 j hji c hc

/-- `F_i` is closed under the transition relation once the delta at level `i`
is empty. -/
theorem closed_of_empty_delta (inv : Invariant f ts) {i : Nat} (hlow : 1 ≤ i)
    (hconv : f.lemmas i = []) : Closed ts (f.F ts i) :=
  fun _ _ hs step =>
    F_succ_subset_of_empty_delta hlow hconv _ (inv.next_mem_succ hs step)

/-- **Soundness of `PROVED`.**  If the invariants hold and some level
`1 ≤ i ≤ depth` has an empty delta, the property holds of the transition
system: no reachable state is bad.

The three hypotheses are discharged by the implementation as follows:
* `inv` — maintained by `add_clause`, `propagate` and the queries that justify
  each clause (see `IC3.Invariant` and `IC3.Algorithm`);
* `hbad` — established by `block_frame(k)` returning without a verdict, i.e.
  by `solve_bad(k)` reporting unsat;
* `1 ≤ i` and `i ≤ depth` — the loop bounds of `propagate()`, which runs `i`
  from 1 while `i + 1 < frame_clauses.size()`;
* `f.lemmas i = []` — the `frame_clauses[i].empty()` test. -/
theorem safe_of_converged (inv : Invariant f ts) (hbad : BadBlocked f ts) {i : Nat}
    (hlow : 1 ≤ i) (hhigh : i ≤ f.depth) (hconv : f.lemmas i = []) : Safe ts :=
  safe_of_inductive_invariant
    (Pred.subset_trans inv.init_subset_F_zero (Frames.F_mono (Nat.zero_le i)))
    (closed_of_empty_delta inv hlow hconv)
    (hbad.excludes_bad hhigh)

/-- The inductive invariant itself, for the certificate the engine could emit:
the converged frame contains the initial states, is closed under transitions,
and excludes the bad states. -/
theorem converged_frame_is_inductive_invariant (inv : Invariant f ts)
    (hbad : BadBlocked f ts) {i : Nat}
    (hlow : 1 ≤ i) (hhigh : i ≤ f.depth) (hconv : f.lemmas i = []) :
    ts.init ⊆ f.F ts i ∧ Closed ts (f.F ts i) ∧ (∀ s, f.F ts i s → ¬ ts.bad s) :=
  ⟨Pred.subset_trans inv.init_subset_F_zero (Frames.F_mono (Nat.zero_le i)),
   closed_of_empty_delta inv hlow hconv,
   hbad.excludes_bad hhigh⟩

end IC3
