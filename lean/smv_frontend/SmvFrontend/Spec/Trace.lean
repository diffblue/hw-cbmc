/-
Module: counterexample traces

Specification.  In ebmc, a safety property such as `AG p` is refuted by a
finite path from an initial state to a violation, whether or not the path
extends to an infinite one (finite reachability, see `AGENTS.md`).
`Property.Proved` (`Spec/Logic.lean`) is over infinite paths instead, so
that refuting it needs an infinite path.  An infinite path that a program
can print is a lasso: a finite list of states, after the last of which the
path continues at the state with index `loop`.

ebmc prints a counterexample for an invariant, `AG p` or `G p` with a
state formula `p`, as the states from the initial state up to the first
state that violates `p`.  `Refutes` says what such a counterexample is:
the lasso is a path from an initial state, and `p` fails in its state
`k`.  The lasso is what makes the counterexample infinite; the states
after `k` are not printed.  Under finite reachability the prefix up to `k`
would suffice; a violation in a dead end, which has no lasso, refutes the
property in ebmc but not here.

`Proof/Trace.lean` shows that a counterexample refutes the property in
the sense of `Property.Proved`, and that the executable `checkRefutes`
(`Impl/Trace.lean`) accepts only counterexamples.
-/

import SmvFrontend.Spec.Logic

namespace Smv

/-- A lasso: the path visits `states` in order and then continues at
`states[loop]`. -/
structure Lasso where
  states : List State
  loop : Nat

namespace Lasso

/-- the state with index `j`; `none` everywhere if there is none -/
def get (l : Lasso) (j : Nat) : State := l.states.getD j fun _ => none

/-- the index of the state after the state with index `j` -/
def next (l : Lasso) (j : Nat) : Nat :=
  if j + 1 < l.states.length then j + 1 else l.loop

/-- the index of the state at position `i` of the path -/
def idx (l : Lasso) : Nat → Nat
  | 0 => 0
  | i + 1 => l.next (l.idx i)

/-- the infinite path -/
def path (l : Lasso) (i : Nat) : State := l.get (l.idx i)

/-- The lasso is a path of the model: `loop` is the index of a state, and
every state has a transition to the next one, the last one to the state
`loop`. -/
def Steps (M : Model) (l : Lasso) : Prop :=
  l.loop < l.states.length ∧
  ∀ j, j < l.states.length → M.Trans (l.get j) (l.get (l.next j))

end Lasso

/-- `l` is a counterexample for the invariant `e`: an infinite path from
an initial state that violates `e` in its state `k`. -/
structure Refutes (M : Model) (l : Lasso) (e : TExpr) (k : Nat) : Prop where
  steps : l.Steps M
  initial : M.Initial (l.path 0)
  fails : ¬ Holds (Env.at1 (l.path k)) e

end Smv
