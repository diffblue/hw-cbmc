/-
Module: Proofs — `unwind` / `compute_counterexample`

What the `lastTransition` flag (`add_transition_constraints_at_last_timeframe`)
changes in `unwindSat`, and the worked example behind
`regression/ebmc/BDD/transition_counterexample1.desc` that shows why the old
default — always requiring the last state of the counterexample to have a
successor — was wrong.
-/

import BddEngine.Impl.Unwind
import BddEngine.Proof.TransitionSystem

namespace BddEngine

variable {S : Type} {N : NetlistSystem S}

/-! ### A finite path through `R` reaches `Reach`

Generic in `R`; not specific to `unwind` or to netlists. -/

/-- A path of exactly `n` steps through `R`, ending in `p`, witnesses
`Reach R p` at its start.  (`reachWithin`/`Reach` in `Spec.TransitionSystem`
are stated without reference to an explicit path; this is the bridge from
`unwindSat`'s explicit sequence of states to them.  Unlike
`Proof.ModelChecker.reach_of_path`, the path here is finite: `R` need only
hold up to index `n - 1`, which is what `unwindSat` provides.) -/
theorem reach_of_bounded_path {R : S → S → Prop} {p : StateSet S} :
    ∀ (n : Nat) (π : Nat → S),
      (∀ t < n, R (π t) (π (t + 1))) → p (π n) → Reach R p (π 0) := by
  intro n
  induction n with
  | zero => intro π _ hp; exact Reach.base hp
  | succ k ih =>
    intro π hstep hp
    exact Reach.step (hstep 0 (by omega))
      (ih (fun t => π (t + 1)) (fun t ht => hstep (t + 1) (by omega)) hp)

/-! ### `lastTransition` -/

/-- Every counterexample the old encoding (`lastTransition` always asked
for) could find, the new one still finds: dropping a conjunct only weakens
the formula.  So the change cannot turn a found counterexample into a missed
one. -/
theorem unwindSat_true_imp_false {target : StateSet S} {n : Nat}
    (h : unwindSat N True target n) : unwindSat N False target n := by
  obtain ⟨π, hinit, hconstraint, hstep, _, htarget⟩ := h
  exact ⟨π, hinit, hconstraint, hstep, fun h => h.elim, htarget⟩

/-- **Soundness of the relaxed encoding**: if it is satisfiable, a genuine
counterexample exists — some initial, constraint-satisfying state can reach
the target along `designR N`.  This is what justifies reporting the
counterexample once the solver says SATISFIABLE. -/
theorem unwindSat_false_sound {target : StateSet S} {n : Nat}
    (h : unwindSat N False target n) :
    ∃ s0, N.init s0 ∧ N.constraint s0 ∧ Reach (designR N) target s0 := by
  obtain ⟨π, hinit, hconstraint, hstep, _, htarget⟩ := h
  exact ⟨π 0, hinit, hconstraint, reach_of_bounded_path n π hstep htarget⟩

/-- When `N.trans` is left-total, `lastTransition` makes no difference: the
last state always has *some* successor to assert the transition constraints
against, satisfied or not. Only with a reachable deadend can the two
encodings disagree — exactly the situation #2624's dead-end check is also
about. -/
theorem unwindSat_iff_of_leftTotal {target : StateSet S} {n : Nat}
    (hR : LeftTotal N.trans) :
    unwindSat N True target n ↔ unwindSat N False target n :=
  ⟨unwindSat_true_imp_false, fun ⟨π, hinit, hconstraint, hstep, _, htarget⟩ =>
    ⟨π, hinit, hconstraint, hstep, fun _ => hR (π n), htarget⟩⟩

/-! ### The worked example: `transition_counterexample1`

`regression/ebmc/BDD/transition_counterexample1.smv`:

    VAR x : boolean;
    ASSIGN init(x) := TRUE;
    ASSIGN next(x) := FALSE;
    TRANS x | next(x);
    SPEC AG x

There are no inputs, so a state is just the Boolean value of `x`; `x = TRUE`
is the only initial state, and `x = FALSE` is a deadend, since `TRANS` forces
`next(x) := FALSE` to fail there. `AG x` is refuted by the two-state prefix
`x = TRUE, x = FALSE` (one transition, so `n = 1`). -/

namespace Unwind

/-- The netlist of `transition_counterexample1.smv`. -/
def exampleNetlist : NetlistSystem Bool where
  trans s s' := s = true ∧ s' = false
  constraint := StateSet.univ
  init := fun s => s = true
  inputEq := Eq
  inputEq_refl := fun _ => rfl

/-- `x = FALSE` is a deadend. -/
theorem exampleNetlist_deadend : ¬ ∃ s', exampleNetlist.trans false s' := by
  rintro ⟨s', hfalse, -⟩
  simp at hfalse

/-- The states that falsify `AG x`. -/
def exampleTarget : StateSet Bool := fun s => s = false

/-- The two-state path `x = TRUE, x = FALSE`. -/
def examplePath : Nat → Bool
  | 0 => true
  | _ + 1 => false

/-- **The fix**: with `lastTransition = False`, the counterexample is found. -/
theorem exampleNetlist_unwindSat_false_true :
    unwindSat exampleNetlist False exampleTarget 1 := by
  refine ⟨examplePath, rfl, trivial, ?_, fun h => h.elim, rfl⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  exact ⟨trivial, ⟨rfl, rfl⟩, trivial⟩

/-- **The bug**: with `lastTransition = True` — the behaviour before this
change — the same instance is unsatisfiable, not because no counterexample
exists, but because the deadend state `x = FALSE` has no successor to assert
the transition constraints against. -/
theorem exampleNetlist_unwindSat_true_false :
    ¬ unwindSat exampleNetlist True exampleTarget 1 := by
  rintro ⟨π, hinit, hconstraint, hstep, hlast, htarget⟩
  obtain ⟨s', hs'⟩ := hlast trivial
  have htarget' : π 1 = false := htarget
  rw [htarget'] at hs'
  exact exampleNetlist_deadend ⟨s', hs'⟩

/-- A genuine counterexample exists, obtained from the general soundness
theorem applied to the concrete, satisfiable instance. -/
theorem exampleNetlist_reach :
    Reach (designR exampleNetlist) exampleTarget true := by
  obtain ⟨s0, hinit, _, hreach⟩ :=
    unwindSat_false_sound exampleNetlist_unwindSat_false_true
  have hs0 : s0 = true := hinit
  rwa [hs0] at hreach

/-- The point of this PR, stated for this example: a genuine two-state
counterexample exists; the relaxed encoding finds it; the old encoding
could not, solely because of the deadend at the end of the path. -/
theorem fix_matters :
    Reach (designR exampleNetlist) exampleTarget true ∧
      unwindSat exampleNetlist False exampleTarget 1 ∧
      ¬ unwindSat exampleNetlist True exampleTarget 1 :=
  ⟨exampleNetlist_reach, exampleNetlist_unwindSat_false_true,
    exampleNetlist_unwindSat_true_false⟩

end Unwind

end BddEngine
