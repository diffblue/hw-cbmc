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

/-- EBMC netlist semantics.  `invarConstraint` is the conjunction of
`netlist.constraints`, e.g., the equalities that connect the ports of module
instances, and `transitionConstraint` is the conjunction of
`netlist.transition`. -/
def IsTrace (netlist : Netlist) (trace : Trace) : Prop :=
  netlist.initial (trace 0) ∧
    (∀ n, LatchesStep netlist (trace n) (trace (n + 1))) ∧
    (∀ n, netlist.invarConstraint (trace n)) ∧
    (∀ n, netlist.transitionConstraint (trace n)) ∧
    (∀ n, netlist.assumptions (trace n))

/-- Finite-prefix netlist semantics: the time frames `0` to `k` of `trace`
are a valid execution.  The initial condition holds in frame `0`, the latches
step for every frame before `k`, and the constraints and assumptions hold in
every frame up to and including `k`.  This is the semantics of a bounded
model checking counterexample of length `k + 1`, and it does not require the
execution to extend to an infinite trace. -/
def IsPrefix (netlist : Netlist) (trace : Trace) (k : Nat) : Prop :=
  netlist.initial (trace 0) ∧
    (∀ n, n < k → LatchesStep netlist (trace n) (trace (n + 1))) ∧
    (∀ n, n ≤ k → netlist.invarConstraint (trace n)) ∧
    (∀ n, n ≤ k → netlist.transitionConstraint (trace n)) ∧
    (∀ n, n ≤ k → netlist.assumptions (trace n))

/-- All asserted invariant properties hold on a trace. -/
def PropertiesHold (netlist : Netlist) (trace : Trace) : Prop :=
  ∀ property, property ∈ netlist.properties →
    ∀ n, property (trace n) = true

/-- A source invariant property is violated at one time frame. -/
def PropertyViolationAt (netlist : Netlist) (trace : Trace) (n : Nat) : Prop :=
  ∃ property, property ∈ netlist.properties ∧
    property (trace n) = false

/-- Some finite execution ends in a frame that violates a source invariant
property. -/
def PropertyViolationReachable (netlist : Netlist) : Prop :=
  ∃ trace k, IsPrefix netlist trace k ∧ PropertyViolationAt netlist trace k

/-- The serialized file is not the ambiguous legacy output-only form.  With no
bad entries, AIGER 1.0 readers interpret ordinary outputs as bad properties. -/
def NotLegacyOutputOnly (netlist : Netlist) : Prop :=
  netlist.outputs = [] ∨ netlist.properties ≠ []

end AigerBackend
