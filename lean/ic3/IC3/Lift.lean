/-
Module: The lifting query

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_solver.cpp

`Refutation.lean` takes `LiftsInto`, the postcondition of `ic3_solvert::lift`,
as a hypothesis of the `pushPredecessor` step.  This module derives it from
what the lifting query establishes, which needs the inputs that `TS.next`
quantifies away.

`lift(query_solver, full_state, target_clause)` assumes the predecessor's
state, the values that the query solver's model gives to (some of) the
inputs, and `act → target_clause`.  An unsatisfiable answer, and the
unsatisfiable core that becomes the lifted cube `pred`, therefore establish:
for every state of `pred`, every value of the inputs that are *not* fixed,
and every successor, the successor satisfies the target (`QueryUnsat`).

That is a statement about successors that exist.  A state of `pred` that has
no successor under the fixed input values satisfies it vacuously, and is not
a predecessor.  So the query delivers `LiftsInto` exactly when every state
has a successor for the fixed values (`TotalFor`), and the left-totality of
`T` that `AUDIT.md` §3.1 assumes is not enough when some inputs are fixed:

* `liftsInto_of_query` — `TotalFor` and the query answer give `LiftsInto`;
* `totalFor_of_independent` — `TotalFor` follows from left-totality when
  the fixed inputs cannot decide whether a successor exists, which is what
  fixing only the inputs outside the support of the netlist's transition
  constraints provides;
* `liftsInto_of_query_all_free` — with no input fixed, left-totality is
  enough, so dropping the inputs from the query does not break `LiftsInto`;
* `fixed_constrained_input_unsound` — fixing an input that a transition
  constraint ties to the state breaks it: a left-total system in which the
  query is unsatisfiable for a cube that contains a state with no
  successor into the target.  This is the bug behind
  `regression/ebmc/ic3/transition_constraint1`;
* `freed_input_lifts` — with that input left free, the genuine predecessor
  still lifts, and the over-generalized cube no longer does.
-/

import IC3.Refutation

namespace IC3

variable {S A B : Type}

/-- The netlist with its inputs: `step s a b s'` holds when the inputs `a`
and `b` drive `s` to `s'`, i.e., `s'` is the value of the next-state
functions and the transition constraints hold.

The inputs are split into `a`, the inputs whose values `lift` fixes, and `b`,
the inputs it leaves free. -/
abbrev InputStep (S A B : Type) := S → A → B → S → Prop

/-- `ts.next` is `step` with the inputs quantified away. -/
def NextOf (ts : TS S) (step : InputStep S A B) : Prop :=
  ∀ s s', ts.next s s' ↔ ∃ a b, step s a b s'

/-- What an unsatisfiable lifting query establishes for the lifted cube
`pred`, with the fixed inputs at `a`: every successor under `a` and any
value of the free inputs is in the target. -/
def QueryUnsat (step : InputStep S A B) (pred : Pred S) (a : A)
    (target : Pred S) : Prop :=
  ∀ s, pred s → ∀ b s', step s a b s' → target s'

/-- Left-totality, as `AUDIT.md` §3.1 assumes it: every state has a successor
for *some* input. -/
def LeftTotal (step : InputStep S A B) : Prop :=
  ∀ s, ∃ a b s', step s a b s'

/-- Every state has a successor with the fixed inputs at `a`. -/
def TotalFor (step : InputStep S A B) (a : A) : Prop :=
  ∀ s, ∃ b s', step s a b s'

/-- The fixed inputs cannot decide whether a successor exists: for each value
of the free inputs, a state has a successor for one value of the fixed
inputs iff it has one for every value.

This holds when the transition constraints, i.e., the only part of the
netlist that can rule out a successor, do not depend on the fixed inputs:
the next-state functions are total, so the fixed inputs only choose *which*
successor. -/
def Independent (step : InputStep S A B) : Prop :=
  ∀ s a a' b, (∃ s', step s a b s') → ∃ s', step s a' b s'

/-- **The lifting query delivers `LiftsInto`** when every state has a
successor for the fixed input values. -/
theorem liftsInto_of_query {ts : TS S} {step : InputStep S A B}
    (hnext : NextOf ts step) {pred target : Pred S} {a : A}
    (htotal : TotalFor step a) (hquery : QueryUnsat step pred a target) :
    Obligation.LiftsInto ts pred target := by
  intro s hs
  obtain ⟨b, s', hstep⟩ := htotal s
  exact ⟨s', (hnext s s').2 ⟨a, b, hstep⟩, hquery s hs b s' hstep⟩

/-- Left-totality gives `TotalFor` for every value of the fixed inputs when
they cannot decide whether a successor exists. -/
theorem totalFor_of_independent {step : InputStep S A B}
    (htotal : LeftTotal step) (hind : Independent step) (a : A) :
    TotalFor step a := by
  intro s
  obtain ⟨a₀, b, s', hstep⟩ := htotal s
  obtain ⟨s'', hstep'⟩ := hind s a₀ a b ⟨s', hstep⟩
  exact ⟨b, s'', hstep'⟩

/-- **Fixing only inputs that the transition constraints do not depend on is
sound**: with left-totality, the query answer gives `LiftsInto`. -/
theorem liftsInto_of_query_independent {ts : TS S} {step : InputStep S A B}
    (hnext : NextOf ts step) (htotal : LeftTotal step) (hind : Independent step)
    {pred target : Pred S} {a : A} (hquery : QueryUnsat step pred a target) :
    Obligation.LiftsInto ts pred target :=
  liftsInto_of_query hnext (totalFor_of_independent htotal hind a) hquery

/-- **With no input fixed, left-totality is enough.**  The fixed part is
`Unit`, which cannot decide anything. -/
theorem liftsInto_of_query_all_free {ts : TS S} {step : InputStep S Unit B}
    (hnext : NextOf ts step) (htotal : LeftTotal step)
    {pred target : Pred S} (hquery : QueryUnsat step pred () target) :
    Obligation.LiftsInto ts pred target :=
  liftsInto_of_query_independent hnext htotal
    (fun s a a' b h => by cases a; cases a'; exact h) hquery

/-! ## Fixing a constrained input is unsound -/

/-- A latch `x` whose next state is a netlist input `i` that a transition
constraint ties to the current state, `i = x`, as for
`TRANS next(x) = x`: the netlist has a fresh input for `next(x)`, and
`lift` fixes it.  Nothing is left free. -/
def constrainedStep : InputStep Bool Bool Unit :=
  fun s a _ s' => a = s ∧ s' = a

/-- The transition system that `constrainedStep` denotes: `x` keeps its
value. -/
def constrainedTS : TS Bool where
  init := fun s => s = false
  next := fun s s' => s' = s
  bad := fun s => s = true

theorem constrainedTS_next : NextOf constrainedTS constrainedStep := by
  intro s s'
  constructor
  · intro h; exact ⟨s, (), rfl, h⟩
  · intro ⟨a, _, ha, h⟩; show s' = s; rw [h, ha]

theorem constrainedStep_leftTotal : LeftTotal constrainedStep :=
  fun s => ⟨s, (), s, rfl, rfl⟩

/-- **Fixing a constrained input breaks `lift`.**  The system is left-total,
and the predecessor query for the target `x = true` with the input fixed at
the value of the predecessor `x = true` is unsatisfiable for the cube of
*all* states, i.e., with the literal `x` dropped.  But `x = false` has no
successor in the target: under the fixed input it has no successor at all. -/
theorem fixed_constrained_input_unsound :
    LeftTotal constrainedStep ∧
    QueryUnsat constrainedStep (fun _ => True) true (fun s => s = true) ∧
    ¬ Obligation.LiftsInto constrainedTS (fun _ => True) (fun s => s = true) := by
  refine ⟨constrainedStep_leftTotal, ?_, ?_⟩
  · intro s _ _ s' ⟨_, h⟩; exact h
  · intro h
    obtain ⟨s', hnext, htarget⟩ := h false trivial
    have : s' = false := hnext
    rw [this] at htarget
    exact Bool.noConfusion htarget

/-- The same system does not satisfy `TotalFor` for the fixed value: the
hypothesis of `liftsInto_of_query` is the one that fails. -/
theorem constrainedStep_not_totalFor : ¬ TotalFor constrainedStep true := by
  intro h
  obtain ⟨_, _, ha, _⟩ := h false
  exact Bool.noConfusion ha

/-! ## Leaving the constrained input free -/

/-- The netlist of `constrainedStep`, with the constrained input left free,
as `lift` does once the inputs in the support of the transition constraints
are excluded from its assumptions. -/
def freedStep : InputStep Bool Unit Bool :=
  fun s _ b s' => b = s ∧ s' = b

theorem freedTS_next : NextOf constrainedTS freedStep := by
  intro s s'
  constructor
  · intro h; exact ⟨(), s, rfl, h⟩
  · intro ⟨_, b, hb, h⟩; show s' = s; rw [h, hb]

/-- **Leaving the input free is sound, and not vacuously so.**  The query
for the cube `x = true` is unsatisfiable, and `liftsInto_of_query_all_free`
turns it into `LiftsInto`; the query for the cube of all states, which
`fixed_constrained_input_unsound` lets through with the input fixed, is now
satisfiable, so the literal `x` cannot be dropped. -/
theorem freed_input_lifts :
    Obligation.LiftsInto constrainedTS (fun s => s = true) (fun s => s = true) ∧
    ¬ QueryUnsat freedStep (fun _ => True) () (fun s => s = true) := by
  refine ⟨liftsInto_of_query_all_free freedTS_next
    (fun s => ⟨(), s, s, rfl, rfl⟩) ?_, ?_⟩
  · intro s hs b s' ⟨hb, h⟩; rw [h, hb]; exact hs
  · intro h
    exact Bool.noConfusion (h false trivial false false ⟨rfl, rfl⟩)

end IC3
