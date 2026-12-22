/-
Module: Specification, what a bounded model checking run at bound `k` refutes

This module models no code.  It states which counterexamples a bounded model
checker with bound `k` (`k` transitions, `k + 1` timeframes) is required to
find.  The proof's assumption about `bmc` is exactly this: if one of these
witnesses exists, `bmc` does not report the property as proved with bound.

* A *finite refutation* is a prefix of `k + 1` letters of some infinite path of
  the system such that every infinite word with that prefix violates the
  property, for example a state at which `G p` fails.
* A *lasso refutation* is an ultimately periodic path that closes its loop
  within `k + 1` letters and violates the property, for example a loop on
  which `F p` never holds.

`bmc` may report more than this.  A prefix that cannot be extended to an
infinite path (a dead end) may be reported as a counterexample; that makes the
verdict REFUTED instead of PROVED and cannot make an unsound PROVED, so this
proof needs no assumption about dead ends.
-/

import CompletenessThreshold.Spec.System

namespace CompletenessThreshold

variable {S I : Type}

/-- The first `k + 1` letters of the infinite path `π` already refute `Q`. -/
def FiniteRefutation (sys : System S I) (k : Nat) (Q : Word (S × I) → Prop) :
    Prop :=
  ∃ π, IsPath sys π ∧ ∀ w : Word (S × I), (∀ t, t ≤ k → w t = π t) → ¬ Q w

/-- A path that repeats with period `p` from position `l` on, where the loop
`l .. l + p - 1` fits into the `k + 1` timeframes, and violates `Q`. -/
def LassoRefutation (sys : System S I) (k : Nat) (Q : Word (S × I) → Prop) :
    Prop :=
  ∃ π l p, IsPath sys π ∧ ¬ Q π ∧ 0 < p ∧ l + p ≤ k + 1 ∧
    ∀ u, l ≤ u → π (u + p) = π u

/-- The counterexamples that bounded model checking with bound `k` finds. -/
def Refutable (sys : System S I) (k : Nat) (Q : Word (S × I) → Prop) : Prop :=
  FiniteRefutation sys k Q ∨ LassoRefutation sys k Q

/-- `Q` is violated by an infinite path of the system. -/
def HasCounterexample (sys : System S I) (Q : Word (S × I) → Prop) : Prop :=
  ∃ π, IsPath sys π ∧ ¬ Q π

end CompletenessThreshold
