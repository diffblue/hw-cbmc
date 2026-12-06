/-
Module: Correctness of EBMC's BTOR2 property lowering

Models the corrected fair/justice polarity in
`src/btor/btor_ebmc_language.cpp`.
-/

import Btor2Frontend.Semantics

namespace Btor2Frontend

inductive Formula (Node : Type)
  | truth
  | atom (signal : Btor2.Signal Node)
  | not (operand : Formula Node)
  | and (left right : Formula Node)
  | globally (operand : Formula Node)
  | eventually (operand : Formula Node)

def Sat (trace : Btor2.Trace Node) : Formula Node → Nat → Prop
  | .truth, _ => True
  | .atom signal, n => signal (trace n) = true
  | .not operand, n => ¬ Sat trace operand n
  | .and left right, n => Sat trace left n ∧ Sat trace right n
  | .globally operand, n => ∀ m, n ≤ m → Sat trace operand m
  | .eventually operand, n => ∃ m, n ≤ m ∧ Sat trace operand m

/-- Universal property semantics used by EBMC. -/
def Holds (model : Btor2.Model Node) (formula : Formula Node) : Prop :=
  ∀ trace, model.isTrace trace → Sat trace formula 0

def conjunction : List (Formula Node) → Formula Node
  | [] => .truth
  | formula :: rest => .and formula (conjunction rest)

theorem sat_conjunction (trace : Btor2.Trace Node)
    (formulas : List (Formula Node)) (n : Nat) :
    Sat trace (conjunction formulas) n ↔
      ∀ formula, formula ∈ formulas → Sat trace formula n := by
  induction formulas with
  | nil => simp [conjunction, Sat]
  | cons formula rest ih => simp [conjunction, Sat, ih]

def recurrent (signal : Btor2.Signal Node) : Formula Node :=
  .globally (.eventually (.atom signal))

theorem sat_recurrent_iff (trace : Btor2.Trace Node)
    (signal : Btor2.Signal Node) :
    Sat trace (recurrent signal) 0 ↔
      Btor2.InfinitelyOften (fun n => signal (trace n) = true) := by
  constructor
  · intro h n
    exact h n (Nat.zero_le n)
  · intro h n _
    exact h n

def badProperty (signal : Btor2.Signal Node) : Formula Node :=
  .globally (.not (.atom signal))

def fairProperty (signal : Btor2.Signal Node) : Formula Node :=
  .not (recurrent signal)

def justiceAcceptance (signals : List (Btor2.Signal Node)) : Formula Node :=
  conjunction (signals.map recurrent)

def justiceProperty (signals : List (Btor2.Signal Node)) : Formula Node :=
  .not (justiceAcceptance signals)

/-- Bad lowering is correct: the universal property holds exactly when no
valid trace reaches the bad signal. -/
theorem badProperty_correct (model : Btor2.Model Node)
    (signal : Btor2.Signal Node) :
    Holds model (badProperty signal) ↔
      ¬ ∃ trace, model.isTrace trace ∧
        ∃ n, signal (trace n) = true := by
  constructor
  · intro h ⟨trace, hTrace, n, hBad⟩
    exact h trace hTrace n (Nat.zero_le n) hBad
  · intro h trace hTrace n _ hBad
    exact h ⟨trace, hTrace, n, hBad⟩

/-- Fair lowering has witness polarity: the property holds exactly when no
valid trace satisfies the recurrence condition. -/
theorem fairProperty_correct (model : Btor2.Model Node)
    (signal : Btor2.Signal Node) :
    Holds model (fairProperty signal) ↔
      ¬ Btor2.FairWitness model signal := by
  constructor
  · intro h ⟨trace, hTrace, hRecurring⟩
    exact h trace hTrace ((sat_recurrent_iff trace signal).2 hRecurring)
  · intro h trace hTrace hRecurring
    apply h
    exact ⟨trace, hTrace, (sat_recurrent_iff trace signal).1 hRecurring⟩

/-- The generated conjunction is generalized-Buechi acceptance: each signal
recurs, without requiring simultaneous truth. -/
theorem sat_justiceAcceptance_iff (trace : Btor2.Trace Node)
    (signals : List (Btor2.Signal Node)) :
    Sat trace (justiceAcceptance signals) 0 ↔
      ∀ signal, signal ∈ signals →
        Btor2.InfinitelyOften (fun n => signal (trace n) = true) := by
  rw [justiceAcceptance, sat_conjunction]
  constructor
  · intro h signal hMember
    apply (sat_recurrent_iff trace signal).1
    exact h (recurrent signal) (List.mem_map.mpr ⟨signal, hMember, rfl⟩)
  · intro h formula hMember
    rw [List.mem_map] at hMember
    obtain ⟨signal, hSignal, rfl⟩ := hMember
    exact (sat_recurrent_iff trace signal).2 (h signal hSignal)

/-- Justice lowering is correct: its negation holds universally exactly when
there is no generalized-Buechi witness. -/
theorem justiceProperty_correct (model : Btor2.Model Node)
    (signals : List (Btor2.Signal Node)) :
    Holds model (justiceProperty signals) ↔
      ¬ Btor2.JusticeWitness model signals := by
  constructor
  · intro h ⟨trace, hTrace, hWitness⟩
    exact h trace hTrace ((sat_justiceAcceptance_iff trace signals).2 hWitness)
  · intro h trace hTrace hAcceptance
    apply h
    exact ⟨trace, hTrace,
      (sat_justiceAcceptance_iff trace signals).1 hAcceptance⟩

end Btor2Frontend
