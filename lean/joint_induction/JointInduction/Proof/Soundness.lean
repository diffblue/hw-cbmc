/-
Module: Proof — soundness of joint k-induction

The theorem: every property that `induction_step` marks `proved` holds
(`Holds`, Spec/System.lean), under the user's assumptions.

Hypotheses, all of them facts about the other parts of the engine:

* `hbase`: each property of the cluster passed the induction base, that is,
  `bmc` with bound `k` reported it as `PROVED_WITH_BOUND` (the cluster is
  built from exactly those properties);
* `hQ`: each step assumption that is not a user assumption is a property
  proved without bound earlier (`step_assumptions` takes `is_proved()`
  properties only, and not `PROVED_WITH_BOUND` ones);
* the oracle answers according to its specification.

The proof is the usual one for k-induction, with the whole set at once.
Take an infinite path from an initial state that satisfies the assumptions,
and show by strong induction on `j` that every proved property holds in
timeframe `j`.  For `j ≤ k` that is the base.  For `j > k`, the `k + 1`
timeframes ending in `j` form a path that satisfies all assumptions (user
assumptions by hypothesis, earlier proved properties by `hQ`) and all proved
properties in the first `k` timeframes (by the induction hypothesis); the step
query for the set of proved properties is unsatisfiable, so none of them is
violated in timeframe `j`.

Both queries are about paths with one more transition, out of timeframe `k`
(Spec/Checks.lean).  The infinite path has it, so the proof needs no
assumption about states without successor.
-/

import JointInduction.Proof.Step

namespace JointInduction

attribute [local instance] Classical.propDecidable

variable {S ι : Type}

theorem allHold_append {As Qs : List (Pred S)} {s : S}
    (hA : AllHold As s) (hQ : AllHold Qs s) : AllHold (As ++ Qs) s := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hA a h
  · exact hQ a h

/-- Joint k-induction: if every property of `P` passed the base, and the
step is unsatisfiable for `P`, then every property of `P` holds. -/
theorem joint_induction_sound
    (M : System S) (inv : ι → Pred S) (userAs Qs : List (Pred S)) (k : Nat)
    (P : List ι)
    (hbase : ∀ i ∈ P, BaseHolds M userAs k (inv i))
    (hQ : ∀ q ∈ Qs, Holds M userAs q)
    (hstep : StepUnsat M inv (userAs ++ Qs) k P) :
    ∀ i ∈ P, Holds M userAs (inv i) := by
  intro i hi σ hinit hpath hass j
  -- every step assumption holds along σ
  have hass' : ∀ j, AllHold (userAs ++ Qs) (σ j) := fun j =>
    allHold_append (hass j) (fun q hq => hQ q hq σ hinit hpath hass j)
  -- all properties of P hold along σ
  have key : ∀ j, ∀ i ∈ P, inv i (σ j) := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
      intro i hi
      by_cases hj : j ≤ k
      · exact hbase i hi σ hinit (hpath.isPath (k + 1))
          (fun j _ => hass j) j hj
      · -- the window of k + 1 timeframes ending in j
        let τ : Nat → S := fun m => σ (j - k + m)
        have hjk : j - k + k = j := by omega
        refine Classical.byContradiction fun hv => hstep ?_
        refine ⟨τ, fun m _ => hpath (j - k + m), ?_, ?_, i, hi, ?_⟩
        · intro m _
          exact hass' (j - k + m)
        · intro m hm i' hi'
          exact ih (j - k + m) (by omega) i' hi'
        · simp only [τ, hjk]
          exact hv
  exact key j i hi

/-- Soundness of `joint_inductiont::induction_step`, for whatever answers the
decision procedure gives. -/
theorem induction_step_sound
    (M : System S) (inv : ι → Pred S) (userAs Qs : List (Pred S)) (k : Nat)
    (cluster : List ι)
    (hbase : ∀ i ∈ cluster, BaseHolds M userAs k (inv i))
    (hQ : ∀ q ∈ Qs, Holds M userAs q)
    (O : Oracle M inv (userAs ++ Qs) k) :
    ∀ i ∈ (inductionStep O cluster).1, Holds M userAs (inv i) :=
  joint_induction_sound M inv userAs Qs k _
    (fun i hi => hbase i (inductionStep_subset O cluster i hi)) hQ
    (inductionStep_unsat O cluster)

end JointInduction
