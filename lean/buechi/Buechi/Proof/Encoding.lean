/-
Module: Proofs — the acceptance obligations

The liveness/error split of `Impl.Encoding` is equivalent to the absence of
an accepting product path, and hence, under the Spot contract, to validity.
-/

import Buechi.Impl.Encoding
import Buechi.Proof.Specification

namespace Buechi

/-- If an error transition is enabled on a product path, nondeterminism can
choose it and then remain in the accepting error state forever. -/
theorem canEnterError_yields_acceptingProductPath
    (system : TransitionSystem S) (automaton : Automaton S Q)
    (error : Q → Prop) (hError : ErrorStatesSound automaton error)
    (path : Path (S × Q)) (hPath : IsPath (product system automaton) path)
    (n : Nat)
    (hCanEnter : CanEnterError automaton error (path n).2 (path n).1) :
    HasAcceptingProductPath system automaton := by
  obtain ⟨errorState, hEnter, hIsError⟩ := hCanEnter
  have hProjected := (isPath_product_iff system automaton path).1 hPath
  let run : Path Q := fun k =>
    if k ≤ n then (path k).2 else errorState
  have hRun : IsRun automaton (systemPath path) run := by
    constructor
    · simpa [run, automatonRun] using hProjected.2.1
    · intro k
      by_cases hBefore : k < n
      · have hk : k ≤ n := Nat.le_of_lt hBefore
        have hkNext : k + 1 ≤ n := by omega
        simpa [run, automatonRun, hk, hkNext] using hProjected.2.2 k
      · by_cases hAt : k = n
        · subst k
          have hNotNext : ¬ n + 1 ≤ n := by omega
          simpa [run, systemPath, hNotNext] using hEnter
        · have hAfter : n < k := by omega
          have hNotK : ¬ k ≤ n := by omega
          have hNotNext : ¬ k + 1 ≤ n := by omega
          simpa [run, hNotK, hNotNext] using
            (hError errorState hIsError).2 (systemPath path k)
  have hAccepting : InfinitelyOften (fun k => automaton.accepting (run k)) := by
    intro k
    refine ⟨k + n + 1, by omega, ?_⟩
    have hAfter : ¬ k + n + 1 ≤ n := by omega
    simp [run, hAfter, (hError errorState hIsError).1]
  exact ⟨pairPath (systemPath path) run,
    isPath_pairPath system automaton hProjected.1 hRun,
    hAccepting⟩

/-- The liveness/error decomposition is equivalent to absence of an accepting
product path. -/
theorem implementationCondition_iff_noAcceptingProductPath
    (system : TransitionSystem S) (automaton : Automaton S Q)
    (error : Q → Prop) (hError : ErrorStatesSound automaton error) :
    ImplementationCondition system automaton error ↔
      ¬ HasAcceptingProductPath system automaton := by
  classical
  constructor
  · intro hEncoded ⟨path, hPath, hAccepting⟩
    have hPathEncoded := hEncoded path hPath
    by_cases hNeeds : NeedsLiveness automaton error
    · have hLive : InfinitelyOften (fun n => Live automaton error (path n).2) :=
        infinitelyOften_mono hAccepting (fun _ hAccept => ⟨hNeeds, hAccept⟩)
      obtain ⟨start, hAfter⟩ := hPathEncoded.1
      obtain ⟨position, hFrom, hAt⟩ := hLive start
      exact hAfter position hFrom hAt
    · have hAcceptingIsError :
          ∀ state, automaton.accepting state → error state := by
        intro state hAccept
        apply Classical.byContradiction
        intro hNotError
        exact hNeeds ⟨state, hAccept, hNotError⟩
      obtain ⟨position, _, hAccept⟩ := hAccepting 0
      have hIsError := hAcceptingIsError (path position).2 hAccept
      apply hPathEncoded.2 position
      exact ⟨(path position).2,
        (hError (path position).2 hIsError).2 (path position).1,
        hIsError⟩
  · intro hNoAccepting path hPath
    constructor
    · apply (not_infinitelyOften_iff_eventuallyAlways_not
        (fun n => Live automaton error (path n).2)).1
      intro hLive
      apply hNoAccepting
      exact ⟨path, hPath,
        infinitelyOften_mono hLive (fun _ h => h.2)⟩
    · intro n hCanEnter
      exact hNoAccepting
        (canEnterError_yields_acceptingProductPath
          system automaton error hError path hPath n hCanEnter)

/-- **Implementation theorem.** Subject to the translator contract and the
error-state check, the path condition emitted by `instrument_buechi` is true
on every product path exactly when the source property is valid. -/
theorem instrumentation_correct
    (system : TransitionSystem S) (automaton : Automaton S Q)
    (error : Q → Prop) (property : Path S → Prop)
    (hRecognizes : Spot.RecognizesNegation system automaton property)
    (hError : ErrorStatesSound automaton error) :
    Valid system property ↔
      ImplementationCondition system automaton error := by
  exact (product_emptiness_correct system automaton property hRecognizes).trans
    (implementationCondition_iff_noAcceptingProductPath
      system automaton error hError).symm

end Buechi
