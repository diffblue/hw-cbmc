/-
Module: Specification — counterexamples

What a counterexample is, for the one kind of property for which the engine
produces one: a top-level `AG p`, with `p` free of temporal operators
(`bdd_enginet::check_AGp`).  The engine reports REFUTED for the other
properties (`check_CTL`, `check_FGp_conjunction`) without a trace, so there
is nothing to specify for them; see "Counterexamples" in README.md.

A counterexample to `AG p` is a finite path of the design that starts in an
initial state, satisfies the in-state constraints in every state, follows the
transition constraints, and ends in a state that violates `p`.  The same
object is the witness for a `cover` property, which the engine normalises to
`always !q`.

Nothing here models code.  The path is over the *design*: the successor of a
state is determined by the state itself, inputs included (`designR` in
`Spec.Netlist`), which is stronger than the relation `netlistR` that the
engine's fixed points use.
-/

import BddEngine.Spec.Netlist

namespace BddEngine

variable {S : Type}

/-- A path of `n` steps (`n + 1` states) of `R`. -/
def IsFinitePath (R : S → S → Prop) (n : Nat) (σ : Nat → S) : Prop :=
  ∀ i, i < n → R (σ i) (σ (i + 1))

/-- `σ` is a counterexample of `n` steps (`n + 1` states) to `AG p`: it
starts in an initial state, all its states satisfy the in-state constraints
`c`, each pair of consecutive states satisfies the transition constraints of
`N`, and the last state violates `p`.

`c` is a parameter, because the engine's constraints are those of the netlist
together with the `always` assumptions, and the SAT unwinding enforces only
the first (`Proof.Counterexample.unwinding_ignores_assumptions`). With
`c = N.constraint`, this is a path of `designR N`
(`isCexAG_designR`). -/
structure IsCexAG (N : NetlistSystem S) (c init p : StateSet S) (n : Nat)
    (σ : Nat → S) : Prop where
  init : init (σ 0)
  constraint : ∀ i, i ≤ n → c (σ i)
  step : ∀ i, i < n → N.trans (σ i) (σ (i + 1))
  violates : ¬ p (σ n)

/-- A counterexample that satisfies all the constraints of the design is a
path of the intended relation `designR`. -/
theorem isCexAG_designR {N : NetlistSystem S} {init p : StateSet S} {n : Nat}
    {σ : Nat → S} (h : IsCexAG N N.constraint init p n σ) :
    IsFinitePath (designR N) n σ :=
  fun i hi => ⟨h.constraint i (Nat.le_of_lt hi), h.step i hi,
    h.constraint (i + 1) hi⟩

end BddEngine
