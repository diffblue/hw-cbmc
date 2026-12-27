/-
Module: Specification — inputs and the liveness properties of a netlist

The fair `EG` that `bdd_model_checkert::EG_fair` is meant to compute, and
hence `F G p`, is about the transition system `designR` of the netlist: a
path is a sequence of states *with their inputs*, and the inputs of a state
are those of its outgoing transition.

This module names the notions about inputs that the proofs use:
input-invariant sets (`InputInv`), the projection that quantifies the
current-state inputs (`projInputs`), sets of initial states that are closed
under changing the inputs (`IClosed`), and the two properties of the
netlist that relate `netlistR` to `designR` (`InputEquiv`, `NextInputFree`,
assumption M11 in README.md).

`HoldsFGdesign` is what an `F G p` conjunction is meant to mean on a
netlist: the `F G p` conjuncts on the infinite paths of `designR`, and the
CTL conjuncts over a relation `R` (the engine's CTL is over `netlistR`,
M7).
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

/-- The semantics of a conjunct of an `F G p` conjunction on the netlist
`N`: `F G p` on every infinite `designR` path, a CTL formula over `R`. -/
def FGItem.satDesign {A : Type} (N : NetlistSystem S) (R : S → S → Prop)
    (L : A → StateSet S) : FGItem A → StateSet S
  | .fg p => satAFG (designR N) (BddEngine.sat R L p)
  | .ctl f => BddEngine.sat R L f

/-- Every state in `I` satisfies every conjunct. -/
def HoldsFGdesign {A : Type} (N : NetlistSystem S) (R : S → S → Prop)
    (L : A → StateSet S) (I : StateSet S) (items : List (FGItem A)) : Prop :=
  ∀ s, I s → ∀ it ∈ items, it.satDesign N R L s

end BddEngine
