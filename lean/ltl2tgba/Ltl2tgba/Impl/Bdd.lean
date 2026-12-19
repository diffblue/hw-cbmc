/-
Module: Implementation — edge labels

Edge labels are Boolean functions over numbered propositions, kept as
reduced ordered decision trees (BDDs without node sharing).  Labels in
LTL-to-automata translation mention few propositions, so the missing
sharing costs little, and tree recursion keeps every operation structural.

Correctness of the operations is with respect to `eval` only: neither
ordering nor reducedness is needed for the language results, they only
keep the trees small.
-/

namespace Ltl2tgba

/-- Decision trees: `node v lo hi` tests proposition `v`. -/
inductive Bdd where
  | tt
  | ff
  | node (v : Nat) (lo hi : Bdd)
  deriving Repr, Inhabited, DecidableEq, Hashable

namespace Bdd

/-- The value of a label under a valuation of the propositions. -/
def eval (f : Nat → Bool) : Bdd → Bool
  | .tt => true
  | .ff => false
  | .node v lo hi => if f v then hi.eval f else lo.eval f

/-- A node, unless both branches agree. -/
def mk (v : Nat) (lo hi : Bdd) : Bdd :=
  if lo = hi then lo else .node v lo hi

/-- Proposition `p` (when `pos`) or its negation. -/
def lit (p : Nat) (pos : Bool) : Bdd :=
  if pos then .node p .ff .tt else .node p .tt .ff

/-- Negation. -/
def not : Bdd → Bdd
  | .tt => .ff
  | .ff => .tt
  | .node v lo hi => .node v lo.not hi.not

/-- Conjunction. -/
def and : Bdd → Bdd → Bdd
  | .ff, _ => .ff
  | _, .ff => .ff
  | .tt, b => b
  | a, .tt => a
  | .node v l h, .node v' l' h' =>
      if v = v' then mk v (and l l') (and h h')
      else if v < v' then mk v (and l (.node v' l' h')) (and h (.node v' l' h'))
      else mk v' (and (.node v l h) l') (and (.node v l h) h')

/-- Disjunction. -/
def or : Bdd → Bdd → Bdd
  | .tt, _ => .tt
  | _, .tt => .tt
  | .ff, b => b
  | a, .ff => a
  | .node v l h, .node v' l' h' =>
      if v = v' then mk v (or l l') (or h h')
      else if v < v' then mk v (or l (.node v' l' h')) (or h (.node v' l' h'))
      else mk v' (or (.node v l h) l') (or (.node v l h) h')

/-- `a` and not `b`, without building the negation of `b`. -/
def andNot : Bdd → Bdd → Bdd
  | .ff, _ => .ff
  | _, .tt => .ff
  | a, .ff => a
  | .tt, b => b.not
  | .node v l h, .node v' l' h' =>
      if v = v' then mk v (andNot l l') (andNot h h')
      else if v < v' then mk v (andNot l (.node v' l' h')) (andNot h (.node v' l' h'))
      else mk v' (andNot (.node v l h) l') (andNot (.node v l h) h')

/-- The paths to `tt`, each as a list of (proposition, value) tests.  The
label is the disjunction of these cubes. -/
def cubes : Bdd → List (List (Nat × Bool))
  | .tt => [[]]
  | .ff => []
  | .node v lo hi =>
      (lo.cubes.map fun c => (v, false) :: c) ++
        (hi.cubes.map fun c => (v, true) :: c)

/-- The propositions a label tests. -/
def vars : Bdd → List Nat
  | .tt | .ff => []
  | .node v lo hi => v :: (lo.vars ++ hi.vars)

end Bdd

end Ltl2tgba
