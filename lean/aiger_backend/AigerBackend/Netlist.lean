/-
Module: EBMC netlist denotational semantics

Author: generated for diffblue/hw-cbmc, src/trans-netlist/netlist.h

This is the source-side specification consumed by the AIGER exporter.  It is
kept separate from general AIGER semantics and from the implementation model.
-/

import AigerBackend.Semantics

namespace AigerBackend

/-- The semantic information exported from an EBMC netlist.  Boolean AIG nodes
have already been interpreted as functions of the current valuation. -/
structure Netlist where
  latchNext : Nat → Option (Aiger.Signal Nat)
  initial : Aiger.Condition Nat
  invarConstraint : Aiger.Condition Nat
  transitionConstraint : Aiger.Condition Nat
  assumptions : Aiger.Condition Nat
  outputs : List (Aiger.Signal Nat)
  properties : List (Aiger.Signal Nat)

/-- An infinite netlist trace. -/
abbrev Trace := Aiger.Trace Nat

/-- Latches follow their next-state functions. -/
def LatchesStep (netlist : Netlist)
    (current next : Aiger.Valuation Nat) : Prop :=
  ∀ var nextValue, netlist.latchNext var = some nextValue →
    next var = nextValue current

/-- Full EBMC netlist semantics, including `netlist.constraints`. -/
def IsTrace (netlist : Netlist) (trace : Trace) : Prop :=
  netlist.initial (trace 0) ∧
    (∀ n, LatchesStep netlist (trace n) (trace (n + 1))) ∧
    (∀ n, netlist.invarConstraint (trace n)) ∧
    (∀ n, netlist.transitionConstraint (trace n)) ∧
    (∀ n, netlist.assumptions (trace n))

/-- The subset of netlist semantics currently serialized by
`output_aiger.cpp`; `netlist.constraints` is absent. -/
def IsExportedTrace (netlist : Netlist) (trace : Trace) : Prop :=
  netlist.initial (trace 0) ∧
    (∀ n, LatchesStep netlist (trace n) (trace (n + 1))) ∧
    (∀ n, netlist.transitionConstraint (trace n)) ∧
    (∀ n, netlist.assumptions (trace n))

/-- All asserted invariant properties hold on a trace. -/
def PropertiesHold (netlist : Netlist) (trace : Trace) : Prop :=
  ∀ property, property ∈ netlist.properties →
    ∀ n, property (trace n) = true

/-- A source invariant property is violated at one time frame. -/
def PropertyViolationAt (netlist : Netlist) (trace : Trace) (n : Nat) : Prop :=
  ∃ property, property ∈ netlist.properties ∧
    property (trace n) = false

/-- The serialized file is not the ambiguous legacy output-only form.  With no
bad entries, AIGER 1.0 readers interpret ordinary outputs as bad properties. -/
def NotLegacyOutputOnly (netlist : Netlist) : Prop :=
  netlist.outputs = [] ∨ netlist.properties ≠ []

/-- The currently omitted invariant constraints are semantically trivial. -/
def InvarConstraintTrivial (netlist : Netlist) : Prop :=
  ∀ valuation, netlist.invarConstraint valuation

/-- Full and exported trace semantics coincide when the omitted constraint is
trivial. -/
theorem isTrace_iff_isExportedTrace_of_invar_trivial
    (netlist : Netlist) (hTrivial : InvarConstraintTrivial netlist)
    (trace : Trace) :
    IsTrace netlist trace ↔ IsExportedTrace netlist trace := by
  constructor
  · rintro ⟨hInit, hLatch, _, hTransition, hAssumption⟩
    exact ⟨hInit, hLatch, hTransition, hAssumption⟩
  · rintro ⟨hInit, hLatch, hTransition, hAssumption⟩
    exact ⟨hInit, hLatch, fun n => hTrivial (trace n),
      hTransition, hAssumption⟩

end AigerBackend
