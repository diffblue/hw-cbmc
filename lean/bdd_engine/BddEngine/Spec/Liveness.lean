/-
Module: Specification — choices and the liveness properties of a netlist

The fair `EG` that `bdd_model_checkert::EG_fair` is meant to compute, and
hence `F G p`, is about the transition system `designR` of the netlist: a
path is a sequence of states *with their choices*, and the choices of a
state are those of its outgoing transition.  (The inputs that are not
choices are part of the state in `netlistR` too.)

This module names the notions about choices that the proofs use:
choice-invariant sets (`ChoiceInv`), the projection that quantifies the
current-state choices (`projChoices`), sets of initial states that are
closed under changing the choices (`ChoiceClosed`), and the two properties
of the netlist that relate `netlistR` to `designR` (`ChoiceEquiv`,
`NextChoiceFree`, assumption M11 in README.md).

`HoldsFGdesign` is what an `F G p` conjunction is meant to mean on a
netlist: the `F G p` conjuncts on the infinite paths of `designR`, and the
CTL conjuncts over a relation `R` (the engine's CTL is over `netlistR`,
M7).
-/

import BddEngine.Spec.Netlist
import BddEngine.Spec.FG

namespace BddEngine

variable {S : Type}

/-- `choiceEq` is an equivalence: it is "agree on every variable but the
choices".  (`NetlistSystem` only requires reflexivity.) -/
structure ChoiceEquiv (N : NetlistSystem S) : Prop where
  symm : ∀ s t, N.choiceEq s t → N.choiceEq t s
  trans : ∀ s t u, N.choiceEq s t → N.choiceEq t u → N.choiceEq s u

/-- Assumption M11: the transition relation does not constrain the choices
of the successor state.  The successor's choices are those of its own
outgoing transition, which the transition into it knows nothing about. -/
def NextChoiceFree (N : NetlistSystem S) : Prop :=
  ∀ s s' s'', N.trans s s' → N.choiceEq s' s'' → N.trans s s''

/-- `f` does not depend on the choices: `choiceEq`-variants agree on it. -/
def ChoiceInv (N : NetlistSystem S) (f : StateSet S) : Prop :=
  ∀ s t, N.choiceEq s t → (f s ↔ f t)

/-- `∃ choices. f`: the states some `choiceEq`-variant of which is in
`f`. -/
def projChoices (N : NetlistSystem S) (f : StateSet S) : StateSet S :=
  fun s => ∃ s₀, N.choiceEq s s₀ ∧ f s₀

/-- A set of initial states that is closed under changing the choices, as
long as the constraints still hold.  This holds for `init ∧ constraints`
when the initial-state predicate does not read a choice. -/
def ChoiceClosed (N : NetlistSystem S) (I : StateSet S) : Prop :=
  ∀ s t, I s → N.choiceEq s t → N.constraint t → I t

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
