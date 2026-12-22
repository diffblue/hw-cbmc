/-
Module: Specification — lasso counterexamples to `F G p`

What a lasso-shaped counterexample to `F G p` is: a finite stem from the start
state, followed by a loop that returns to its first state and contains a state
that violates `p`.  Repeating the loop forever gives an ultimately periodic
infinite path on which `!p` holds infinitely often, the witness of the
negation of `satAFG`.

Nothing here models code.  The C++ engine does not produce a counterexample
for `F G p` (README.md, "Counterexamples"); this is what such a counterexample
would be.  The relation `R` is a parameter; for the engine it is `netlistR`.
-/

import BddEngine.Spec.FG
import BddEngine.Spec.Counterexample

namespace BddEngine

variable {S : Type}

/-- `π` is a lasso counterexample to `F G p` from `s`, with the loop starting
at position `i` and closing at position `j`: `π 0 … π j` is a path of `R` of
`j` steps from `s`, the loop `π i … π j` has at least one step and returns to
`π i`, and some state of the loop, at a position `k` with `i ≤ k < j`,
violates `p`.  The stem is `π 0 … π i`. -/
structure IsLassoFG (R : S → S → Prop) (p : StateSet S) (s : S) (i j : Nat)
    (π : Nat → S) : Prop where
  start : π 0 = s
  step : IsFinitePath R j π
  loop_nonempty : i < j
  closes : π i = π j
  violates : ∃ k, i ≤ k ∧ k < j ∧ ¬ p (π k)

/-- The infinite path that a lasso denotes: the stem, then the loop repeated
forever. -/
def lassoPath (i j : Nat) (π : Nat → S) (n : Nat) : S :=
  if n < j then π n else π (i + (n - j) % (j - i))

end BddEngine
