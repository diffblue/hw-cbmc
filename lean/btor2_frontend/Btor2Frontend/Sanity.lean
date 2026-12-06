/-
Module: BTOR2 property-lowering anti-vacuity checks
-/

import Btor2Frontend.Frontend

namespace Btor2Frontend
namespace Sanity

/-- Positive recurrence and its property-polarity negation are distinguishable. -/
theorem fair_polarity_matters (trace : Btor2.Trace Node)
    (signal : Btor2.Signal Node)
    (hRecurring : Btor2.InfinitelyOften
      (fun n => signal (trace n) = true)) :
    Sat trace (recurrent signal) 0 ∧
      ¬ Sat trace (fairProperty signal) 0 := by
  have hSat := (sat_recurrent_iff trace signal).2 hRecurring
  exact ⟨hSat, fun hNot => hNot hSat⟩

/-- Per-signal recurrence does not require simultaneous truth.  This is the
semantic distinction between the corrected justice encoding and the old
`G F (and signals)` encoding. -/
theorem generalized_justice_is_not_simultaneous
    (trace : Btor2.Trace Node) (left right : Btor2.Signal Node)
    (hLeft : Btor2.InfinitelyOften
      (fun n => left (trace n) = true))
    (hRight : Btor2.InfinitelyOften
      (fun n => right (trace n) = true))
    (hNeverTogether : ∀ n,
      ¬ (left (trace n) = true ∧ right (trace n) = true)) :
    Sat trace (justiceAcceptance [left, right]) 0 ∧
      ¬ Sat trace
        (recurrent (fun valuation => left valuation && right valuation)) 0 := by
  constructor
  · apply (sat_justiceAcceptance_iff trace [left, right]).2
    intro signal hMember
    simp at hMember
    rcases hMember with rfl | rfl
    · exact hLeft
    · exact hRight
  · intro hSimultaneous
    obtain ⟨n, _, hBoth⟩ :=
      (sat_recurrent_iff trace
        (fun valuation => left valuation && right valuation)).1
        hSimultaneous 0
    have hAnd : left (trace n) = true ∧ right (trace n) = true := by
      cases hLeftValue : left (trace n) <;>
        cases hRightValue : right (trace n) <;>
        simp [hLeftValue, hRightValue] at hBoth ⊢
    exact hNeverTogether n hAnd

end Sanity
end Btor2Frontend
