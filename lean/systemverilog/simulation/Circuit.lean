/-
  Boolean circuits for the constraints of `randomize` (Clause 18 of IEEE
  1800-2023).

  * `Aig`: an and-inverter graph, and its semantics `Aig.val`: the values
    of the nodes for given values of the inputs.
  * `Bits`: the operators of SystemVerilog on vectors of literals.

  `CircuitProof.lean` proves that the operators compute what they should.
-/

import Std.Data.HashMap

namespace SV.Sim.Rand

/-- A literal: twice the index of a node, plus 1 if negated.  Node 0 is
the constant false. -/
abbrev Lit := Nat

def lnot (l : Nat) : Nat := l ^^^ 1
def lfalse : Lit := 0
def ltrue : Lit := 1
def ofBool (b : Bool) : Nat := if b then 1 else 0

/-- An and-inverter graph.  The operands of a node are earlier nodes; the
operands of an input (and of node 0) are `(0, 0)`. -/
structure Aig where
  nodes : Array (Nat × Nat) := #[(0, 0)]
  hash  : Std.HashMap (Nat × Nat) Nat := {}
  deriving Inhabited

/-! ### Semantics -/

/-- The value of a literal, given the values of the nodes. -/
def litv (τ : Nat → Bool) (l : Nat) : Bool := τ (l / 2) != (l % 2 == 1)

theorem lnot_cases (l : Nat) : lnot l / 2 = l / 2 ∧ lnot l % 2 = 1 - l % 2 := by
  have h := Nat.div_add_mod l 2
  have h1 : lnot l / 2 = l / 2 := by
    apply Nat.eq_of_testBit_eq; intro i
    have : Nat.testBit 1 (i + 1) = false := by
      rw [Nat.testBit_succ]; simp
    simp [lnot, Nat.testBit_div_two, Nat.testBit_xor, this]
  refine ⟨h1, ?_⟩
  have h2 := Nat.testBit_xor l 1 0
  simp only [Nat.testBit_zero] at h2
  unfold lnot
  rcases Nat.mod_two_eq_zero_or_one (l ^^^ 1) with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one l with b | b <;> simp [a, b] at h2 ⊢

theorem lnot_div (l : Nat) : lnot l / 2 = l / 2 := (lnot_cases l).1
theorem lnot_mod (l : Nat) : lnot l % 2 = 1 - l % 2 := (lnot_cases l).2

@[simp] theorem litv_lnot (τ : Nat → Bool) (l : Nat) : litv τ (lnot l) = !(litv τ l) := by
  unfold litv
  rw [lnot_div, lnot_mod]
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [h]

/-- The operands of the node `n`, if it is a conjunction. -/
def Aig.gate? (g : Aig) (n : Nat) : Option (Nat × Nat) :=
  let (a, b) := g.nodes[n]!
  if n != 0 && !(a == 0 && b == 0) && a / 2 < n && b / 2 < n then some (a, b) else none

theorem Aig.gate?_lt {g : Aig} {n : Nat} {a b : Nat} (h : g.gate? n = some (a, b)) :
    a / 2 < n ∧ b / 2 < n := by
  unfold gate? at h
  split at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases h
    exact ⟨hc.1.2, hc.2⟩
  · cases h

/-- The value of the node `n`; `env` gives the values of the inputs. -/
def Aig.val (g : Aig) (env : Nat → Bool) (n : Nat) : Bool :=
  if n = 0 then false else
  match h : g.gate? n with
  | some (a, b) =>
    have := Aig.gate?_lt h
    (g.val env (a / 2) != (a % 2 == 1)) && (g.val env (b / 2) != (b % 2 == 1))
  | none => env n
termination_by n
decreasing_by
  · exact this.1
  · exact this.2

theorem val_zero (g : Aig) (env : Nat → Bool) : g.val env 0 = false := by
  rw [Aig.val]; simp

theorem val_gate {g : Aig} {n : Nat} {a b : Nat} (env : Nat → Bool) (h : g.gate? n = some (a, b)) :
    g.val env n = (litv (g.val env) a && litv (g.val env) b) := by
  have hn : n ≠ 0 := by have := Aig.gate?_lt h; omega
  rw [Aig.val, ite_eq_right hn]
  split
  · rename_i h'
    rw [h] at h'; cases h'; rfl
  · rename_i h'; rw [h] at h'; cases h'

theorem val_input {g : Aig} {n : Nat} (env : Nat → Bool) (h0 : n ≠ 0) (h : g.gate? n = none) :
    g.val env n = env n := by
  rw [Aig.val, ite_eq_right h0]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rfl

/-! ### Construction -/

abbrev GM := StateM Aig

def input : GM Lit := modifyGet fun g => (2 * g.nodes.size, { g with nodes := g.nodes.push (0, 0) })

def mkAnd (a b : Nat) : GM Lit := do
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  if a == 0 || a == lnot b then return 0
  if a == 1 || a == b then return b
  match (← get).hash.get? (a, b) with
  | some l => return l
  | none => modifyGet fun g =>
    let l := 2 * g.nodes.size
    (l, { nodes := g.nodes.push (a, b), hash := g.hash.insert (a, b) l })

def mkOr (a b : Lit) : GM Lit := return lnot (← mkAnd (lnot a) (lnot b))
def mkXor (a b : Lit) : GM Lit := do
  if a ≤ 1 then return if a == 1 then lnot b else b
  if b ≤ 1 then return if b == 1 then lnot a else a
  mkOr (← mkAnd a (lnot b)) (← mkAnd (lnot a) b)
def mkIte (c t e : Lit) : GM Lit := do
  if t == e then return t
  mkOr (← mkAnd c t) (← mkAnd (lnot c) e)
def mkImp (a b : Lit) : GM Lit := mkOr (lnot a) b

def andAll (ls : Array Lit) : GM Lit := ls.foldlM mkAnd ltrue
def orAll (ls : Array Lit) : GM Lit := ls.foldlM mkOr lfalse

/-- `f (n - 1) (... (f 1 (f 0 a)))` -/
@[specialize] def loop (n : Nat) (a : α) (f : Nat → α → GM α) : GM α := go n 0 a
where
  go : Nat → Nat → α → GM α
    | 0, _, a => pure a
    | k + 1, i, a => do go k (i + 1) (← f i a)

/-! ### Vectors, least significant bit first -/

abbrev Bits := Array Lit

namespace Bits

def ofNat (w n : Nat) : Bits := (Array.range w).map fun i => ofBool (n.testBit i)

/-- The value of a constant vector. -/
def const? (x : Bits) : Option Nat :=
  if x.all (· ≤ 1) then some (x.foldr (fun b n => 2 * n + b) 0) else none

def resize (x : Bits) (w : Nat) (signed : Bool) : Bits :=
  if w ≤ x.size then x.extract 0 w
  else x ++ Array.replicate (w - x.size) (if signed then x.back?.getD 0 else 0)

/-- The vector of width `w` with the bits `f i`. -/
@[inline] def build (w : Nat) (f : Nat → GM Lit) : GM Bits :=
  loop w #[] fun i out => return out.push (← f i)

/-- `x + y + c`, of the width of `x`. -/
def addc (x y : Bits) (c : Lit) : GM Bits :=
  return (← loop x.size (#[], c) fun i (out, c) => do
    let a := x[i]!
    let b := y[i]!
    let p ← mkXor a b
    let o ← mkXor p c
    let c ← mkOr (← mkAnd a b) (← mkAnd p c)
    return (out.push o, c)).1

def not (x : Bits) : Bits := x.map lnot
def add (x y : Bits) : GM Bits := addc x y 0
def sub (x y : Bits) : GM Bits := addc x (not y) 1
def neg (x : Bits) : GM Bits := addc (x.map fun _ => 0) (not x) 1

/-- `f` on the bits of two vectors of the same width. -/
def zipM (f : Lit → Lit → GM Lit) (x y : Bits) : GM Bits :=
  build x.size fun i => f x[i]! y[i]!

def ite (c : Lit) (x y : Bits) : GM Bits := zipM (mkIte c) x y

def mul (x y : Bits) : GM Bits :=
  loop x.size (ofNat x.size 0) fun i acc => do
    if y[i]! == 0 then return acc
    add acc (← build x.size fun j => if j < i then pure 0 else mkAnd y[i]! x[j - i]!)

def eq (x y : Bits) : GM Lit :=
  loop x.size ltrue fun i r => do mkAnd r (lnot (← mkXor x[i]! y[i]!))

/-- `x < y`. -/
def lt (x y : Bits) (signed : Bool) : GM Lit :=
  loop x.size lfalse fun i r => do
    let (a, b) := if signed && i + 1 == x.size then (y[i]!, x[i]!) else (x[i]!, y[i]!)
    mkIte (← mkXor a b) b r

/-- Quotient and remainder of unsigned vectors (`y` is not 0). -/
def udivmod (x y : Bits) : GM (Bits × Bits) := do
  let w := x.size
  let y' := y.push 0
  let (q, r) ← loop w (#[], ofNat (w + 1) 0) fun i (q, r) => do
    let r := #[x[w - 1 - i]!] ++ r.extract 0 w
    let ge := lnot (← lt r y' false)
    let r ← ite ge (← sub r y') r
    return (q.push ge, r)
  return (q.reverse, r.extract 0 w)

/-- Quotient and remainder (11.4.3): the quotient is truncated towards
zero, the remainder has the sign of `x`. -/
def divmod (x y : Bits) (signed : Bool) : GM (Bits × Bits) := do
  if !signed || x.isEmpty then return ← udivmod x y
  let sx := x.back?.getD 0
  let sy := y.back?.getD 0
  let (q, r) ← udivmod (← ite sx (← neg x) x) (← ite sy (← neg y) y)
  return (← ite (← mkXor sx sy) (← neg q) q, ← ite sx (← neg r) r)

/-- Shift by the unsigned amount `n`; `fill` is shifted in. -/
def shift (x n : Bits) (left : Bool) (fill : Lit) : GM Bits := do
  let w := x.size
  let (x, big) ← loop n.size (x, lfalse) fun k (x, big) => do
    if 2 ^ (min k 64) ≥ w then return (x, ← mkOr big n[k]!)
    let d := 2 ^ k
    let y := (Array.range w).map fun i =>
      if left then (if i < d then fill else x[i - d]!) else (if i + d < w then x[i + d]! else fill)
    return (← ite n[k]! y x, big)
  ite big (Array.replicate w fill) x

/-- The number of ones, as a vector of width `w`. -/
def count (x : Bits) (w : Nat) : GM Bits :=
  loop x.size (ofNat w 0) fun i acc => addc acc (ofNat w 0) x[i]!

end Bits

end SV.Sim.Rand
