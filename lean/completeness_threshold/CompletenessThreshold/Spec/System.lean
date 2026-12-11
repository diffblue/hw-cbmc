/-
Module: Specification, transition systems and their infinite paths

This module models no code.  It says what a transition system is, what an
infinite path of it is, and what it means for the state space to be small.

A *letter* is the valuation of one timeframe: the counted state `s : S`
together with the uncounted inputs `i : I`.  The state `S` is the part of the
design that `recurrence_diameter` (src/ebmc/completeness_threshold.cpp) counts:
the state variables, and the inputs that are mentioned in the initial
constraint or have a next-state constraint.  The uncounted inputs `I` are free
in every timeframe, so they are chosen by the path, one value per letter.
-/

namespace CompletenessThreshold

/-- An infinite word over `A`. -/
abbrev Word (A : Type) := Nat → A

/-- The suffix of `w` that starts at position `t`. -/
def shift {A : Type} (t : Nat) (w : Word A) : Word A := fun u => w (t + u)

/-- A transition system.  `valid` holds the constraints on one timeframe, and
`trans` is the transition relation from a letter to the next state. -/
structure System (S I : Type) where
  init : S → Prop
  valid : S × I → Prop
  trans : S × I → S → Prop

variable {S I : Type}

/-- An infinite path: it starts in an initial state, and every letter is valid
and has a transition to the state of the next letter. -/
structure IsPath (sys : System S I) (π : Word (S × I)) : Prop where
  init : sys.init (π 0).1
  valid : ∀ u, sys.valid (π u)
  trans : ∀ u, sys.trans (π u) (π (u + 1)).1

/-- `s` is the state after `t` transitions of some prefix of a path. -/
def ReachAt (sys : System S I) (t : Nat) (s : S) : Prop :=
  ∃ v : Word (S × I),
    sys.init (v 0).1 ∧
    (∀ u, u ≤ t → sys.valid (v u)) ∧
    (∀ u, u < t → sys.trans (v u) (v (u + 1)).1) ∧
    (v t).1 = s

/-- The same system, started in the states reachable in exactly `t`
transitions.  The suffix of a path of `sys` is a path of `sys.after t`. -/
def System.after (sys : System S I) (t : Nat) : System S I :=
  { sys with init := ReachAt sys t }

/-- The state space has at most `n` states: `S` is the type of the valuations of
the counted bits, so `n = 2 ^ bits`. -/
def StateBound (S : Type) (n : Nat) : Prop :=
  ∃ f : S → Nat, (∀ s s', f s = f s' → s = s') ∧ ∀ s, f s < n

end CompletenessThreshold
