/-
Module: Proofs — product emptiness

The standard product-emptiness reduction, without reference to the
representation used by EBMC.
-/

import Buechi.Spec.Specification
import Buechi.Proof.Product

namespace Buechi

/-- Every model path lifts through a complete automaton product.  This is why
adding one property's automaton does not remove paths needed by later
properties. -/
theorem every_path_lifts_to_complete_product
    (system : TransitionSystem S) (automaton : Automaton S Q)
    (hInitial : HasInitial automaton) (hComplete : Complete automaton)
    (word : Path S) (hWord : IsPath system word) :
    ∃ path, IsPath (product system automaton) path ∧
      systemPath path = word := by
  let run := completeRun automaton hInitial hComplete word
  refine ⟨pairPath word run,
    isPath_pairPath system automaton hWord
      (complete_has_run automaton hInitial hComplete word), ?_⟩
  rfl

/-- Product with a complete automaton preserves validity of properties that
observe only the original system path. -/
theorem valid_lift_complete_product_iff
    (system : TransitionSystem S) (automaton : Automaton S Q)
    (hInitial : HasInitial automaton) (hComplete : Complete automaton)
    (property : Path S → Prop) :
    Valid (product system automaton) (fun path => property (systemPath path)) ↔
      Valid system property := by
  constructor
  · intro hProduct word hWord
    obtain ⟨path, hPath, hProjection⟩ :=
      every_path_lifts_to_complete_product
        system automaton hInitial hComplete word hWord
    rw [← hProjection]
    exact hProduct path hPath
  · intro hSystem path hPath
    exact hSystem (systemPath path)
      ((isPath_product_iff system automaton path).1 hPath).1

/-- Product non-emptiness is exactly acceptance of a model path. -/
theorem hasAcceptingProductPath_iff
    (system : TransitionSystem S) (automaton : Automaton S Q) :
    HasAcceptingProductPath system automaton ↔
      ∃ word, IsPath system word ∧ Accepts automaton word := by
  constructor
  · rintro ⟨path, hPath, hAccepting⟩
    have hProjected :=
      (isPath_product_iff system automaton path).1 hPath
    exact ⟨systemPath path, hProjected.1,
      automatonRun path, hProjected.2, hAccepting⟩
  · rintro ⟨word, hWord, run, hRun, hAccepting⟩
    exact ⟨pairPath word run,
      isPath_pairPath system automaton hWord hRun,
      hAccepting⟩

/-- **Specification theorem.** If the automaton recognises the negation, the
source property is valid exactly when the synchronous product has no accepting
path. -/
theorem product_emptiness_correct
    (system : TransitionSystem S) (automaton : Automaton S Q)
    (property : Path S → Prop)
    (hRecognizes : Spot.RecognizesNegation system automaton property) :
    Valid system property ↔
      ¬ HasAcceptingProductPath system automaton := by
  rw [hasAcceptingProductPath_iff]
  constructor
  · intro hValid ⟨word, hWord, hAccepts⟩
    exact (hRecognizes word hWord).1 hAccepts (hValid word hWord)
  · intro hEmpty word hWord
    apply Classical.byContradiction
    intro hViolation
    apply hEmpty
    exact ⟨word, hWord, (hRecognizes word hWord).2 hViolation⟩

end Buechi
