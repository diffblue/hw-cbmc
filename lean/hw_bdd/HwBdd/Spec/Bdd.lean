/-
Module: Specification — BDDs with complement edges, and well-formedness

A BDD is modelled as a tree, without sharing: an `Edge` is either the
terminal edge, or an edge to a node `(var, low, high)`; each edge carries a
complement flag.  This is the C++ representation `(node index << 1) |
complement`, with the node index replaced by the node itself.  Edge `0`
(true) is `term false`, edge `1` (false) is `term true`.  That two edges are
equal as C++ integers iff they are equal as trees is assumption H of the
README (hash-consing by the unique table).

The variable order is an `Order`: the level of each variable (`var_level`)
and the variable at each level (`level_var`), mutually inverse.

`WF O e` is the claim that `e` is a reduced, ordered BDD in
complement-edge normal form with respect to `O`:

* *ordered*: the level of a node is strictly smaller than the level of the
  top node of each child (the terminal is below every level);
* *reduced*: the two children of a node differ;
* *normal form*: the high edge of a node is never complemented.

The canonicity theorem (`Proof/Canon.lean`) shows that this makes the
representation unique.
-/

import HwBdd.Spec.Bool

namespace HwBdd

/-- An edge: the terminal, or a node `(var, low, high)`; the `Bool` is the
complement flag of the edge. -/
inductive Edge where
  | term (c : Bool)
  | node (c : Bool) (v : Nat) (lo hi : Edge)
  deriving DecidableEq, Repr, Inhabited

namespace Edge

/-- Edge `0`, the constant true. -/
def tt : Edge := term false

/-- Edge `1`, the constant false. -/
def ff : Edge := term true

/-- The complement flag, `e & 1`. -/
def compl : Edge → Bool
  | term c => c
  | node c _ _ _ => c

/-- `e ^ b`: flip the complement flag if `b`. -/
def cx : Edge → Bool → Edge
  | term c, b => term (c ^^ b)
  | node c v lo hi, b => node (c ^^ b) v lo hi

/-- `e ^ 1`, the negation. -/
def neg (e : Edge) : Edge := e.cx true

/-- The number of nodes of the tree, counting the terminal at each leaf. -/
def size : Edge → Nat
  | term _ => 1
  | node _ _ lo hi => lo.size + hi.size + 1

/-- The variables occurring in the tree (with repetitions). -/
def vars : Edge → List Nat
  | term _ => []
  | node _ v lo hi => v :: (lo.vars ++ hi.vars)

/-- The denotation: an edge with complement flag `c` to a node `(v, lo,
hi)` denotes `c xor (if v then hi else lo)`; the terminal edge with flag
`c` denotes `!c`. -/
def eval : Edge → BoolFun
  | term c, _ => !c
  | node c v lo hi, a => c ^^ (if a v then hi.eval a else lo.eval a)

end Edge

/-- The variable order: `lv` is `var_level`, `var` is `level_var`. -/
structure Order where
  lv : Nat → Nat
  var : Nat → Nat
  var_lv : ∀ v, var (lv v) = v
  lv_var : ∀ n, lv (var n) = n

/-- The level of the top node of an edge, `top_level`; `none` is the
terminal level, below every variable (`terminal_level = 0xffffffff`). -/
def top (O : Order) : Edge → Option Nat
  | .term _ => none
  | .node _ v _ _ => some (O.lv v)

/-- `<` on levels, with `none` (the terminal level) the largest. -/
def lvLt : Option Nat → Option Nat → Bool
  | some a, some b => decide (a < b)
  | some _, none => true
  | none, _ => false

/-- `std::min` on levels, with `none` the largest. -/
def lvMin : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (Nat.min a b)

/-- Reduced, ordered, and high edges regular. -/
def WF (O : Order) : Edge → Prop
  | .term _ => True
  | .node _ v lo hi =>
      WF O lo ∧ WF O hi ∧ hi.compl = false ∧ lo ≠ hi ∧
      lvLt (some (O.lv v)) (top O lo) = true ∧
      lvLt (some (O.lv v)) (top O hi) = true

/-- A cube: a positive conjunction of variables, as built by
`hw_bdd_mgrt::cube` (`mk(v, 1, rest)`): each node has the false edge as its
low child and the rest of the cube as its high child; ordered. -/
def IsCube (O : Order) : Edge → Prop
  | .term c => c = false
  | .node c v lo hi =>
      c = false ∧ lo = Edge.ff ∧ IsCube O hi ∧
      lvLt (some (O.lv v)) (top O hi) = true

/-- The variables of a cube, from the top. -/
def cubeVars : Edge → List Nat
  | .term _ => []
  | .node _ v _ hi => v :: cubeVars hi

end HwBdd
