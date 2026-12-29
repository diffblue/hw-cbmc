/-
Module: Model of the netlist, decomposed into SCCs

A netlist has a state `S` (the values of the latches) and inputs `ι` (the
primary inputs and the nondeterministic AIG variables).  The next state is
a function of the state and the inputs (`step`); the in-state and transition
constraints (`netlist.constraints`, `netlist.transition`) restrict the
transitions (`constraint`).

The latches are partitioned into the SCCs of the latch dependency graph
(`ldgt`), numbered `0, ..., k-1` in topological order, as computed by
`compute_sccs` in `src/trans-netlist/compute_ct.cpp`.  `proj i s` is the
valuation of the latches of SCC `i` in state `s`; the state is the
combination of these (`ext`).  The next-state functions of the latches of
SCC `i` read the latches of SCC `i`, the latches of SCCs earlier in the
topological order, and inputs (`proj_step`, `next_reads_upstream`).
-/

import CompletenessThreshold.Spec.System

namespace CompletenessThreshold

structure Netlist (S ι β : Type) where
  /-- the initial-state constraint `netlist.initial` -/
  init : S → Prop
  /-- the next-state functions of all latches -/
  step : S → ι → S
  /-- the in-state and transition constraints -/
  constraint : S → ι → Prop
  /-- the number of SCCs -/
  k : Nat
  /-- the values of the latches of SCC `i` -/
  proj : Nat → S → β
  /-- the next-state functions of the latches of SCC `i`, given the values
  of the latches of all SCCs -/
  next : Nat → (Nat → β) → ι → β
  proj_step : ∀ i s x, i < k → proj i (step s x) = next i (fun j => proj j s) x
  /-- SCC `i` reads only itself and SCCs earlier in the topological order.
  The proofs do not need this; it makes the rule of `SccReach` the one that
  the code implements, see there. -/
  next_reads_upstream :
    ∀ i v w x, (∀ j, j ≤ i → v j = w j) → next i v x = next i w x
  /-- a state is given by the values of the latches of the SCCs -/
  ext : ∀ s t, (∀ i, i < k → proj i s = proj i t) → s = t

variable {S ι β : Type}

/-- the transition system of the netlist -/
def Netlist.system (N : Netlist S ι β) : System S where
  init := N.init
  trans s t := ∃ x, N.constraint s x ∧ t = N.step s x

end CompletenessThreshold
