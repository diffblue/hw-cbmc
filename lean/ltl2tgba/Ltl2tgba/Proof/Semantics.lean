/-
Module: Proofs — languages of the implementation's automata

Runs and languages of symbolic (`SAut`) and explicit (`GAut`) automata
over index words, with the same acceptance as `Spec/Omega.lean`: every
acceptance set is visited infinitely often, where a state mark counts for
the edge that leaves the state.
-/

import Ltl2tgba.Impl.Explore
import Ltl2tgba.Impl.Nnf
import Ltl2tgba.Spec.Basic

namespace Ltl2tgba

namespace SAut

variable {σ : Type}

/-- `s` and `e` form a run of `A` on `w`. -/
def IsRun (A : SAut σ) (w : IWord) (s : Nat → σ) (e : Nat → σ × Bdd × List Nat) : Prop :=
  s 0 = A.init ∧
    ∀ i, e i ∈ A.succ (s i) ∧ (e i).1 = s (i + 1) ∧ (e i).2.1.eval (w i) = true

/-- Every acceptance set is visited infinitely often. -/
def AcceptingRun (A : SAut σ) (s : Nat → σ) (e : Nat → σ × Bdd × List Nat) : Prop :=
  ∀ j, j < A.numSets →
    InfinitelyOften (fun i => j ∈ (e i).2.2 ∨ j ∈ A.smarks (s i))

/-- The language of a symbolic automaton. -/
def Accepts (A : SAut σ) (w : IWord) : Prop :=
  ∃ s e, A.IsRun w s e ∧ A.AcceptingRun s e

end SAut

namespace GAut

/-- `q` and `e` form a run of `A` on `w`. -/
def IsRun (A : GAut) (w : IWord) (q : Nat → Nat) (e : Nat → IEdge) : Prop :=
  q 0 = A.start ∧
    ∀ i, e i ∈ A.out (q i) ∧ (e i).dst = q (i + 1) ∧ (e i).label.eval (w i) = true

/-- Every acceptance set is visited infinitely often. -/
def AcceptingRun (A : GAut) (q : Nat → Nat) (e : Nat → IEdge) : Prop :=
  ∀ j, j < A.numSets → InfinitelyOften (fun i => j ∈ (e i).marks ∨ j ∈ A.marksOf (q i))

/-- The language of an explicit automaton. -/
def Accepts (A : GAut) (w : IWord) : Prop :=
  ∃ q e, A.IsRun w q e ∧ A.AcceptingRun q e

end GAut

end Ltl2tgba
