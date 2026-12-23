/-
Module: Specification — transition systems

The notions the theorems are stated in: pre-images, infinite paths,
reachability, left-totality and dead ends.  Nothing here models code.

`R` is the transition relation that the engine effectively checks; for a
netlist it is `Impl.Netlist.netlistR`.
-/

import BddEngine.Basic.StateSets

namespace BddEngine

variable {S : Type}

/-! ### Pre-images -/

/-- Existential pre-image: the states with a successor in `p`. -/
def pre (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  fun s => ∃ s', R s s' ∧ p s'

/-- Universal pre-image: the states all of whose successors are in `p`. -/
def preAll (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  fun s => ∀ s', R s s' → p s'

/-- Image (post-image): the successors of the states in `p`. -/
def post (R : S → S → Prop) (p : StateSet S) : StateSet S :=
  fun s' => ∃ s, p s ∧ R s s'

/-! ### Paths -/

/-- An infinite path. -/
def IsPath (R : S → S → Prop) (π : Nat → S) : Prop := ∀ n, R (π n) (π (n + 1))

/-! ### Reachability -/

/-- The states reachable from `I` (the forward closure of `I`). -/
inductive Reachable (R : S → S → Prop) (I : StateSet S) : S → Prop
  | init {s : S} : I s → Reachable R I s
  | step {s s' : S} : Reachable R I s → R s s' → Reachable R I s'

/-- The states from which `p` can be reached (the backward closure of `p`),
along a finite path. -/
inductive Reach (R : S → S → Prop) (p : StateSet S) : S → Prop
  | base {s : S} : p s → Reach R p s
  | step {s s' : S} : R s s' → Reach R p s' → Reach R p s

/-- A path of exactly `n` steps from `s` to `t`. -/
inductive PathN (R : S → S → Prop) : Nat → S → S → Prop
  | refl (s : S) : PathN R 0 s s
  | step {n : Nat} {s s' t : S} : R s s' → PathN R n s' t → PathN R (n + 1) s t

/-- Some state in `I` reaches some state in `T` in exactly `n` steps. -/
def PathOfLength (R : S → S → Prop) (I T : StateSet S) (n : Nat) : Prop :=
  ∃ s t, I s ∧ T t ∧ PathN R n s t

/-- The shortest path from `I` to `T` has exactly `n` steps. -/
def ShortestPath (R : S → S → Prop) (I T : StateSet S) (n : Nat) : Prop :=
  PathOfLength R I T n ∧ ∀ m, m < n → ¬ PathOfLength R I T m

/-- The states that can reach `p` in at most `n` steps. -/
def reachWithin (R : S → S → Prop) (p : StateSet S) : Nat → StateSet S
  | 0 => p
  | n + 1 => p ∪ pre R (reachWithin R p n)

/-! ### Left-totality and dead ends

Terminology, for a relation `R ⊆ S × S`:

* `R` is *left-total* (serial) if every state has a successor;
* `R` is *right-total* (surjective) if every state has a predecessor;
* `R` is *total* if it is both.

Only left-totality matters here; no theorem needs right-totality. -/

/-- `R` is left-total: every state has a successor. -/
def LeftTotal (R : S → S → Prop) : Prop := ∀ s, ∃ s', R s s'

/-- Every state in `Z` has a successor. -/
def LeftTotalOn (R : S → S → Prop) (Z : StateSet S) : Prop :=
  ∀ s, Z s → ∃ s', R s s'

/-- Successors of states in `Z` are in `Z`. -/
def ForwardClosed (R : S → S → Prop) (Z : StateSet S) : Prop :=
  ∀ s s', Z s → R s s' → Z s'

/-- A dead end: a state in the state space `valid` without a successor. -/
def DeadEnd (R : S → S → Prop) (valid : StateSet S) : StateSet S :=
  fun s => valid s ∧ ¬ ∃ s', R s s'

/-- Some dead end is reachable from `I`. -/
def DeadEndReachable (R : S → S → Prop) (valid I : StateSet S) : Prop :=
  ∃ z, Reachable R I z ∧ DeadEnd R valid z

end BddEngine
