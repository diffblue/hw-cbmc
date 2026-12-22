/-
Module: BTOR2 denotational transition and property semantics

This module is independent of EBMC.  BTOR2 node expressions have already been
elaborated into Boolean signals; bit-vector and array operator correctness is a
separate obligation.
-/

namespace Btor2

abbrev Valuation (Node : Type) := Node → Bool
abbrev Signal (Node : Type) := Valuation Node → Bool
abbrev Trace (Node : Type) := Nat → Valuation Node

/-- An elaborated BTOR2 transition system and its property declarations. -/
structure Model (Node : Type) where
  isTrace : Trace Node → Prop
  bad : List (Signal Node)
  fair : List (Signal Node)
  justice : List (List (Signal Node))

/-- A predicate holds infinitely often. -/
def InfinitelyOften (p : Nat → Prop) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ p m

/-- One fair signal has a valid infinite witness. -/
def FairWitness (model : Model Node) (signal : Signal Node) : Prop :=
  ∃ trace, model.isTrace trace ∧
    InfinitelyOften (fun n => signal (trace n) = true)

/-- Every signal of one justice set recurs on one valid infinite witness. -/
def JusticeWitness (model : Model Node)
    (justice : List (Signal Node)) : Prop :=
  ∃ trace, model.isTrace trace ∧
    ∀ signal, signal ∈ justice →
      InfinitelyOften (fun n => signal (trace n) = true)

end Btor2
