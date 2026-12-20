/-
Module: Specification — the liveness properties of a netlist

What `bdd_enginet::check_fair_cycle_free` and the `F G p` checks are meant
to decide, for the transition system `designR` of the netlist: a path is a
sequence of states *with their inputs*, and the inputs of a state are those
of its outgoing transition.

  * `FairCycleFree`: no constrained initial state starts an infinite
    `designR` path on which each `p_i` holds infinitely often.  This is the
    AIGER semantics of a justice property `!(G F p1 & ... & G F pn)`.

The module also names the notions about inputs that the proofs use:
input-invariant sets (`InputInv`), the projection that quantifies the
current-state inputs (`projInputs`), and the two properties of the netlist
that the input-free fixed points rely on (`InputEquiv`, `NextInputFree`,
assumption M11 in README.md).
-/

import BddEngine.Spec.Netlist
import BddEngine.Spec.FG

namespace BddEngine

variable {S : Type}

/-- `inputEq` is an equivalence: it is "agree on every latch variable".
(`NetlistSystem` only requires reflexivity.) -/
structure InputEquiv (N : NetlistSystem S) : Prop where
  symm : ∀ s t, N.inputEq s t → N.inputEq t s
  trans : ∀ s t u, N.inputEq s t → N.inputEq t u → N.inputEq s u

/-- Assumption M11: the transition relation does not constrain the inputs
of the successor state.  The successor's inputs are those of its own
outgoing transition, which the transition into it knows nothing about. -/
def NextInputFree (N : NetlistSystem S) : Prop :=
  ∀ s s' s'', N.trans s s' → N.inputEq s' s'' → N.trans s s''

/-- `f` does not depend on the inputs: `inputEq`-variants agree on it. -/
def InputInv (N : NetlistSystem S) (f : StateSet S) : Prop :=
  ∀ s t, N.inputEq s t → (f s ↔ f t)

/-- `∃ inputs. f`: the states some `inputEq`-variant of which is in `f`. -/
def projInputs (N : NetlistSystem S) (f : StateSet S) : StateSet S :=
  fun s => ∃ s₀, N.inputEq s s₀ ∧ f s₀

/-- A set of initial states that is closed under changing the inputs, as
long as the constraints still hold.  This holds for `init ∧ constraints`
when the initial-state predicate does not read the inputs (as in AIGER,
where only latches have reset values). -/
def IClosed (N : NetlistSystem S) (I : StateSet S) : Prop :=
  ∀ s t, I s → N.inputEq s t → N.constraint t → I t

/-- **The justice property `!(G F p1 & ... & G F pn)` holds** in the
initial states `I`: none of them starts an infinite `designR` path on which
every `p_i` holds infinitely often. -/
def FairCycleFree (N : NetlistSystem S) (I : StateSet S)
    (fair : List (StateSet S)) : Prop :=
  ∀ s, I s → ¬ satEGfair (designR N) StateSet.univ fair s

end BddEngine
