/-
Module: Implementation model — netlists and their cone of influence

Models `cone_of_influence` in src/trans-netlist/aig_simplify.cpp and its use in
src/ebmc/bdd_engine.cpp.

A state assigns a value to every variable `V` (the latches, the inputs and
the nondeterministic choices).  The next value of a latch is a function of
the current state; inputs are unconstrained.  The in-state constraints and
the transition constraints restrict the steps, and the initial-state
constraint is a list of conjuncts.

`cone_of_influence` computes a set `K` of variables (the variable nodes in the
cone) and partitions the initial-state conjuncts into the kept and the
dropped ones.  `Cone` records what the C++ establishes: the next-state
functions of the latches in `K`, the constraints and the kept conjuncts read
variables in `K` only, since the cone is closed under the operands of AND
nodes and under next-state functions; the dropped conjuncts read no variable
in `K`, since conjuncts that share a variable with the cone join the cone,
until saturation.
-/

import NetlistCoi.Spec.CTL

namespace NetlistCoi

variable {V : Type}

/-- `f` reads only the variables in `K`: states that agree on `K` give the
same result -/
def ReadsOnly (K : V → Bool) {B : Type} (f : (V → Bool) → B) : Prop :=
  ∀ s t, (∀ v, K v = true → s v = t v) → f s = f t

structure Netlist (V : Type) where
  /-- whether the variable is a latch; the others are inputs -/
  latch : V → Bool
  /-- the next-state functions of the latches -/
  next : (V → Bool) → V → Bool
  /-- the in-state constraints -/
  constraint : (V → Bool) → Prop
  /-- the transition constraints -/
  transition : (V → Bool) → (V → Bool) → Prop
  /-- the conjuncts of the initial-state constraint -/
  initial : List ((V → Bool) → Prop)

/-- the transition system of a netlist -/
def Netlist.system (n : Netlist V) : System (V → Bool) where
  init s := ∀ c, c ∈ n.initial → c s
  trans s s' := n.constraint s ∧ n.transition s s' ∧
    ∀ v, n.latch v = true → s' v = n.next s v

/-- the output of `cone_of_influence`: the variables `K` in the cone, and the
initial-state conjuncts, split into the kept and the dropped ones -/
structure Cone (n : Netlist V) where
  K : V → Bool
  kept : List ((V → Bool) → Prop)
  dropped : List ((V → Bool) → Prop)
  partition : ∀ c, c ∈ n.initial ↔ c ∈ kept ∨ c ∈ dropped
  next_reads : ∀ v, K v = true → n.latch v = true →
    ReadsOnly K (fun s => n.next s v)
  constraint_reads : ReadsOnly K n.constraint
  transition_reads : ∀ s s' t t', (∀ v, K v = true → s v = t v) →
    (∀ v, K v = true → s' v = t' v) → (n.transition s s' ↔ n.transition t t')
  kept_reads : ∀ c, c ∈ kept → ReadsOnly K c
  dropped_reads : ∀ c, c ∈ dropped → ReadsOnly (fun v => !K v) c

/-- the states of the reduced system assign values to the variables in the
cone only -/
abbrev Cone.State {n : Netlist V} (c : Cone n) := {v // c.K v = true} → Bool

/-- the restriction of a state to the cone -/
def Cone.proj {n : Netlist V} (c : Cone n) (s : V → Bool) : c.State :=
  fun v => s v.1

/-- the extension of a state of the cone with values `d` for the other
variables -/
def Cone.ext {n : Netlist V} (c : Cone n) (t : c.State) (d : V → Bool) :
    V → Bool :=
  fun v => if h : c.K v = true then t ⟨v, h⟩ else d v

/-- the reduced system, with the BDDs for the nodes in the cone and the kept
initial-state conjuncts only; the variables outside of the cone are read as
`false`, which the conditions in `Cone` make irrelevant -/
def Cone.system {n : Netlist V} (c : Cone n) : System c.State where
  init t := ∀ i, i ∈ c.kept → i (c.ext t (fun _ => false))
  trans t t' := n.constraint (c.ext t (fun _ => false)) ∧
    n.transition (c.ext t (fun _ => false)) (c.ext t' (fun _ => false)) ∧
    ∀ v (h : c.K v = true), n.latch v = true →
      t' ⟨v, h⟩ = n.next (c.ext t (fun _ => false)) v

end NetlistCoi
