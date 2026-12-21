/-
Module: The lifting query

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_solver.cpp

`ic3_solvert::lift` widens a state to a cube, and both of its uses hand the
result to the step relation as a hypothesis: `pushPredecessor` takes
`LiftsInto`, and `pushBad` takes `cube ⊆ ts.bad`.  This module derives both
from what the lifting query establishes.  That needs what `TS` hides: the
inputs, which `TS.next` and `TS.bad` quantify away, and the invariant and
transition constraints, which they absorb.

`lift(query_solver, full_state, target_clause)` runs in a solver that holds
the AIG only, i.e., the next-state functions, and asserts no constraint:

    unwind_options.add_constraints = false;
    unwind_options.add_transition_constraints = false;

It assumes the state, the values that the query solver's model gives to the
inputs, and `act → target_clause ∨ ¬constraint_lit`, where `constraint_lit`
is the conjunction of the invariant and the transition constraints.  An
unsatisfiable answer, and the unsatisfiable core that becomes the lifted
cube, therefore establish, for every state of the cube under the fixed
input values: the constraints hold, and the target clause is false.

* For a predecessor the target clause is the negated target cube at the next
  state, so the successor is in the target (`PredecessorQuery`), and
  `liftsInto_of_query` gives `LiftsInto`.
* In `solve_bad` the target clause is the property, so the property fails
  (`BadQuery`), and `bad_of_query` gives `cube ⊆ ts.bad`.

Neither needs the transition relation to be left-total: the constraints are
part of what the query proves, not something it assumes.

Until #2642 the lifting solver asserted the transition constraints instead.
The query then only spoke about the states that satisfy them under the fixed
input values (`AssertedQuery`); every other state of the cube passed it
vacuously, and was neither a predecessor nor a property-violating state:

* `liftsInto_of_assertedQuery` — the asserted form is sound for a cube all of
  whose states satisfy the constraints under the fixed input values, which
  is what nothing guaranteed;
* `asserted_tied_input_unsound` — it fails when a transition constraint ties
  an input to the state.  The state has a successor, but not for the fixed
  input value.  This is the bug behind
  `regression/ebmc/ic3/transition_constraint1`;
* `asserted_bad_unsound` — the same for the lifting in `solve_bad`,
  `regression/ebmc/ic3/transition_constraint2`;
* `asserted_dead_end_unsound` — it also fails for a state that has no
  successor for any input value, where leaving inputs free cannot help.
  This is `regression/ebmc/ic3/transition_constraint3`;
* `predecessorQuery_tied_input`, `predecessorQuery_dead_end` — on the same
  systems, the query with the constraints in the target lifts the genuine
  predecessor and rejects the over-generalized cube.
-/

import IC3.Refutation

namespace IC3

variable {S I : Type}

/-- The netlist with its inputs, as the lifting solver and the lift target
see it.

The base CNF of `ic3_solvert` is the AIG only, which gives every next-state
function as a total function of the latches and the inputs; `step` is that
function.  The constraints are not part of it: they are conjoined into
`constraint_lit`. -/
structure Netlist (S I : Type) where
  /-- The next-state functions: the successor of `s` under the input `i`. -/
  step : S → I → S
  /-- `constraint_lit`: the invariant constraints (`netlist.constraints`) and
  the transition constraints (`netlist.transition`) hold in state `s` under
  the input `i`. -/
  con : S → I → Prop
  /-- The property fails in state `s` under the input `i`. -/
  viol : S → I → Prop

/-- The transition system that a netlist denotes: `TS.next` and `TS.bad` are
the netlist's with the input quantified away and the constraints absorbed.

`bad` mirrors the weakened property `prop_current = ¬c_all ∨ P`: a state is
bad when some input satisfies the constraints and falsifies the property. -/
structure Denotes (ts : TS S) (n : Netlist S I) : Prop where
  /-- A transition is a step under an input that satisfies the constraints. -/
  next : ∀ s s', ts.next s s' ↔ ∃ i, n.con s i ∧ s' = n.step s i
  /-- A bad state falsifies the property under an input that satisfies the
  constraints. -/
  bad : ∀ s, ts.bad s ↔ ∃ i, n.con s i ∧ n.viol s i

/-- A bad state has a successor: the input that falsifies the property
satisfies the transition constraints.  This is as far as a counterexample is
known to extend; see `README.md`. -/
theorem Denotes.bad_has_successor {ts : TS S} {n : Netlist S I}
    (hn : Denotes ts n) {s : S} (hbad : ts.bad s) : ∃ s', ts.next s s' := by
  obtain ⟨i, hcon, -⟩ := (hn.bad s).1 hbad
  exact ⟨n.step s i, (hn.next s _).2 ⟨i, hcon, rfl⟩⟩

/-- What an unsatisfiable lifting query establishes for the lifted
predecessor cube `pred`, with the inputs at `i`: every state of the cube
satisfies the constraints under `i`, and its successor under `i` is in the
target.

The inputs are decision variables, so the query solver's model assigns all
of them.  An input without a value would be left out of the assumptions,
which makes the answer hold for each of its values, and hence for one. -/
def PredecessorQuery (n : Netlist S I) (pred : Pred S) (i : I)
    (target : Pred S) : Prop :=
  ∀ s, pred s → n.con s i ∧ target (n.step s i)

/-- What an unsatisfiable lifting query establishes in `solve_bad`, where the
target clause is the property: every state of the cube satisfies the
constraints under `i` and falsifies the property under `i`. -/
def BadQuery (n : Netlist S I) (cube : Pred S) (i : I) : Prop :=
  ∀ s, cube s → n.con s i ∧ n.viol s i

/-- **The lifting query delivers `LiftsInto`**, the hypothesis `hlift` of
`Step.pushPredecessor`.  No totality is needed: the query proves that the
constraints hold, so the step under `i` is a transition. -/
theorem liftsInto_of_query {ts : TS S} {n : Netlist S I} (hn : Denotes ts n)
    {pred target : Pred S} {i : I} (hquery : PredecessorQuery n pred i target) :
    Obligation.LiftsInto ts pred target := by
  intro s hs
  obtain ⟨hcon, htarget⟩ := hquery s hs
  exact ⟨n.step s i, (hn.next s _).2 ⟨i, hcon, rfl⟩, htarget⟩

/-- **The lifting query in `solve_bad` delivers a cube of bad states**, the
hypothesis `hbad` of `Step.pushBad`. -/
theorem bad_of_query {ts : TS S} {n : Netlist S I} (hn : Denotes ts n)
    {cube : Pred S} {i : I} (hquery : BadQuery n cube i) : cube ⊆ ts.bad :=
  fun s hs => (hn.bad s).2 ⟨i, hquery s hs⟩

/-! ## Asserting the constraints in the lifting solver is unsound -/

/-- The predecessor query with the constraints asserted in the lifting solver
rather than added to the target, as it was for the transition constraints
until #2642: the answer only covers the states that satisfy the constraints
under `i`. -/
def AssertedQuery (n : Netlist S I) (pred : Pred S) (i : I)
    (target : Pred S) : Prop :=
  ∀ s, pred s → n.con s i → target (n.step s i)

/-- The query in `solve_bad` with the constraints asserted in the lifting
solver. -/
def AssertedBadQuery (n : Netlist S I) (cube : Pred S) (i : I) : Prop :=
  ∀ s, cube s → n.con s i → n.viol s i

/-- The asserted form is sound when every state of the cube satisfies the
constraints under the fixed input: `hcon` is the precondition that the
implementation did not have. -/
theorem liftsInto_of_assertedQuery {ts : TS S} {n : Netlist S I}
    (hn : Denotes ts n) {pred target : Pred S} {i : I}
    (hcon : ∀ s, pred s → n.con s i) (hquery : AssertedQuery n pred i target) :
    Obligation.LiftsInto ts pred target :=
  liftsInto_of_query hn (fun s hs => ⟨hcon s hs, hquery s hs (hcon s hs)⟩)

/-- A latch `x` whose next state is a netlist input `i` that a transition
constraint ties to the current state, `i = x`, as for
`TRANS c ? next(x) = x : next(x) = x`: the netlist has a fresh input for
`next(x)`.  The property is `!x`. -/
def tiedInput : Netlist Bool Bool where
  step := fun _ i => i
  con := fun s i => i = s
  viol := fun s _ => s = true

/-- The transition system that `tiedInput` denotes: `x` keeps its value. -/
def tiedInputTS : TS Bool where
  init := fun s => s = false
  next := fun s s' => s' = s
  bad := fun s => s = true

theorem tiedInput_denotes : Denotes tiedInputTS tiedInput where
  next := by
    intro s s'
    constructor
    · intro h; exact ⟨s, rfl, h⟩
    · intro ⟨i, hcon, h⟩; show s' = s; rw [h]; exact hcon
  bad := by
    intro s
    constructor
    · intro h; exact ⟨s, rfl, h⟩
    · intro ⟨_, _, h⟩; exact h

/-- **Asserting a constraint that ties an input to the state breaks the
lifting of a predecessor.**  Every state has a successor, and the asserted
query for the target `x = true` with the input fixed at the value of the
predecessor `x = true` holds for the cube of *all* states, i.e., with the
literal `x` dropped.  But `x = false` has no successor in the target: under
the fixed input it has no successor at all. -/
theorem asserted_tied_input_unsound :
    (∀ s, ∃ s', tiedInputTS.next s s') ∧
    AssertedQuery tiedInput (fun _ => True) true (fun s => s = true) ∧
    ¬ Obligation.LiftsInto tiedInputTS (fun _ => True) (fun s => s = true) := by
  refine ⟨fun s => ⟨s, rfl⟩, ?_, ?_⟩
  · intro s _ _; rfl
  · intro h
    obtain ⟨s', hnext, htarget⟩ := h false trivial
    have : s' = false := hnext
    rw [this] at htarget
    exact Bool.noConfusion htarget

/-- **The same for the lifting in `solve_bad`.**  With the input fixed at
`true`, the asserted query holds for the cube of all states, but
`x = false` is not a bad state. -/
theorem asserted_bad_unsound :
    AssertedBadQuery tiedInput (fun _ => True) true ∧
    ¬ ((fun _ => True) ⊆ tiedInputTS.bad) := by
  refine ⟨?_, ?_⟩
  · intro s _ hcon; exact hcon.symm
  · intro h
    exact Bool.noConfusion (h false trivial)

/-- A latch `x` and a transition constraint `x`: the state `x = false` has no
successor for any input.  There is no input at all, so there is nothing that
`lift` could leave free. -/
def deadEnd : Netlist Bool Unit where
  step := fun _ _ => true
  con := fun s _ => s = true
  viol := fun s _ => s = true

/-- The transition system that `deadEnd` denotes: `x = true` loops, and
`x = false` is a dead end. -/
def deadEndTS : TS Bool where
  init := fun s => s = false
  next := fun s s' => s = true ∧ s' = true
  bad := fun s => s = true

theorem deadEnd_denotes : Denotes deadEndTS deadEnd where
  next := by
    intro s s'
    constructor
    · intro ⟨hs, hs'⟩; exact ⟨(), hs, hs'⟩
    · intro ⟨_, hcon, h⟩; exact ⟨hcon, h⟩
  bad := by
    intro s
    constructor
    · intro h; exact ⟨(), h, h⟩
    · intro ⟨_, h, _⟩; exact h

/-- **Asserting the constraints breaks the lifting for a state without any
successor**, whatever is done about the inputs.  The asserted query for the
target `x = true` holds for the cube of all states, and `x = false` has no
successor. -/
theorem asserted_dead_end_unsound :
    AssertedQuery deadEnd (fun _ => True) () (fun s => s = true) ∧
    ¬ Obligation.LiftsInto deadEndTS (fun _ => True) (fun s => s = true) := by
  refine ⟨?_, ?_⟩
  · intro _ _ _; rfl
  · intro h
    obtain ⟨_, ⟨hs, _⟩, _⟩ := h false trivial
    exact Bool.noConfusion hs

/-! ## With the constraints in the target -/

/-- **The query with the constraints in the target is sound, and not
vacuously so.**  On `tiedInput`, the query for the cube `x = true` holds,
and `liftsInto_of_query` turns it into `LiftsInto`; the query for the cube of
all states, which `asserted_tied_input_unsound` lets through, does not hold,
so the literal `x` cannot be dropped. -/
theorem predecessorQuery_tied_input :
    Obligation.LiftsInto tiedInputTS (fun s => s = true) (fun s => s = true) ∧
    ¬ PredecessorQuery tiedInput (fun _ => True) true (fun s => s = true) := by
  refine ⟨liftsInto_of_query tiedInput_denotes (i := true) ?_, ?_⟩
  · intro s hs; exact ⟨hs.symm, rfl⟩
  · intro h
    exact Bool.noConfusion (h false trivial).1

/-- The same on `deadEnd`: the genuine predecessor `x = true` lifts, and the
cube that contains the dead end is rejected. -/
theorem predecessorQuery_dead_end :
    Obligation.LiftsInto deadEndTS (fun s => s = true) (fun s => s = true) ∧
    ¬ PredecessorQuery deadEnd (fun _ => True) () (fun s => s = true) := by
  refine ⟨liftsInto_of_query deadEnd_denotes (i := ()) ?_, ?_⟩
  · intro s hs; exact ⟨hs, rfl⟩
  · intro h
    exact Bool.noConfusion (h false trivial).1

end IC3
