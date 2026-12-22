/-
Module: AIGER front-end anti-vacuity checks

These checks distinguish the corrected AIGER property interpretation from the
three historical bugs covered by the AIGER KNOWNBUG tests.
-/

import AigerBackend.Frontend

namespace AigerFrontend
namespace Sanity

/-- A signal that is permanently true. -/
def trueSignal : Aiger.Signal Unit := fun _ => true

/-- The single all-false valuation trace; `trueSignal` ignores it. -/
def constantTrace : Aiger.Trace Unit := fun _ _ => false

/-- A model with one justice set containing a permanently true signal. -/
def witnessedModel : Aiger.Model Unit where
  latch _ := none
  constraint _ := True
  outputs := []
  bad := []
  fairness := []
  justice := [[trueSignal]]

/-- The acceptance condition itself is true on the witness. -/
theorem acceptance_holds_on_witness :
    Sat constantTrace (acceptance [trueSignal]) 0 := by
  apply (sat_acceptance_iff constantTrace [trueSignal]).2
  intro signal hMember
  simp at hMember
  subst signal
  intro n
  exact ⟨n, Nat.le_refl n, rfl⟩

/-- The AIGER property is its negation, so it is false on that witness.  This
is the polarity distinction missed by the old C++ front end. -/
theorem justice_polarity_matters :
    Sat constantTrace (acceptance [trueSignal]) 0 ∧
      ¬ Sat constantTrace
        (justiceProperty witnessedModel [trueSignal]) 0 := by
  constructor
  · exact acceptance_holds_on_witness
  · intro hProperty
    exact hProperty acceptance_holds_on_witness

/-- A fairness-only model contributes no property. -/
def fairnessOnlyModel : Aiger.Model Unit where
  latch _ := none
  constraint _ := True
  outputs := []
  bad := []
  fairness := [trueSignal]
  justice := []

/-- Fairness is not fabricated as a standalone universal obligation. -/
theorem fairness_is_not_a_property :
    properties fairnessOnlyModel = [] := by
  exact fairness_only_has_no_properties fairnessOnlyModel rfl rfl rfl

/-- Outputs coexist with justice only as observables. -/
def outputAndJusticeModel : Aiger.Model Unit where
  latch _ := none
  constraint _ := True
  outputs := [trueSignal]
  bad := []
  fairness := []
  justice := [[trueSignal]]

/-- A justice entry disables legacy output-as-property behavior. -/
theorem output_with_justice_is_observable :
    ¬ OutputsAreProperties outputAndJusticeModel := by
  exact justice_disables_legacy_output_properties
    outputAndJusticeModel (by simp [outputAndJusticeModel])

/-- An output-only model has the output as its one property, so that
`properties_of_output_only` is not vacuous. -/
def outputOnlyModel : Aiger.Model Unit where
  latch _ := none
  constraint _ := True
  outputs := [trueSignal]
  bad := []
  fairness := []
  justice := []

/-- The output of an output-only model is checked as a safety property, and
it is violated, since the signal is permanently true. -/
theorem output_only_is_checked :
    properties outputOnlyModel = [badProperty trueSignal] ∧
      ¬ Sat constantTrace (badProperty trueSignal) 0 := by
  constructor
  · rw [properties_of_output_only outputOnlyModel rfl rfl (by simp [outputOnlyModel])]
    rfl
  · intro h
    have := (sat_badProperty_iff constantTrace trueSignal).1 h 0
    simp [trueSignal] at this

end Sanity
end AigerFrontend
