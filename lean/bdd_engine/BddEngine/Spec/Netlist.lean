/-
Module: Specification — the netlist as a transition system

A netlist, as the BDD engine receives it: a transition relation over current
and next states, an in-state constraint, and the initial states.  A state is
a valuation of the latches *and* the inputs.

This module says which transition system the netlist is meant to denote,
`designR`.  It models no code: the relation that the engine's `EX` actually
induces is `Impl.Netlist.netlistR`, and `Proof.Netlist` relates the two.
-/

import BddEngine.Spec.TransitionSystem

namespace BddEngine

variable {S : Type}

/-- The netlist as the BDD engine sees it.  A state is a valuation of all BDD
variables, i.e. of the latches *and* the inputs. -/
structure NetlistSystem (S : Type) where
  /-- The next-state functions of the latches together with any `TRANS`
  constraints.  `TRANS` can remove all successors of a state, so `trans` need
  not be left-total. -/
  trans : S → S → Prop
  /-- The netlist constraints (INVAR) plus the supported `always p`
  assumptions. -/
  constraint : StateSet S
  /-- The initial states. -/
  init : StateSet S
  /-- Two valuations that agree on every latch variable, differing at most on
  the input variables. -/
  inputEq : S → S → Prop
  inputEq_refl : ∀ s, inputEq s s

/-- The transition system the netlist is meant to denote: the inputs of a
state are part of the state, and they, together with its latches, determine
its successors.  Both ends satisfy the in-state constraints. -/
def designR (N : NetlistSystem S) : S → S → Prop :=
  fun s s' => N.constraint s ∧ N.trans s s' ∧ N.constraint s'

end BddEngine
