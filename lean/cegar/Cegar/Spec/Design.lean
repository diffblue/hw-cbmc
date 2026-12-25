/-
Module: Specification — netlists, runs, and abstract models

A netlist is modelled by its latches `L` and its inputs `ι`; a state is a
valuation of the latches.  `ι` collects everything that is free in a
timeframe: the primary inputs, the nondeterministic AIG variables, and the
values of the wires.

* `init` is the initial-state constraint, which is imposed in timeframe 0
  only (`netlist.initial`);
* `cons` is the conjunction of the constraints that are imposed in every
  timeframe: the in-state constraints (`netlist.constraints`), the
  transition constraints (`netlist.transition`), and the assumptions;
* `next l` is the next-state function of the latch `l`;
* `prop` is the body `p` of the property `G p`.

All four may depend on the inputs of the timeframe.

The abstract model with the set `V` of visible latches is the netlist in
which only the latches in `V` are joined with their next-state function;
the other latches are free in every timeframe but 0, where the initial-state
constraint restricts them.  This is `bmc_cegart::unwind_timeframe`.  The
concrete model is the abstract model in which all latches are visible
(`bmc_cegart::simulate`).

As in the bit-level BMC engine, a counterexample is a finite run that ends
in a state that violates the property.
-/

namespace Cegar

/-- A state is a valuation of the latches. -/
abbrev State (L : Type) := L → Bool

structure Design (L ι : Type) where
  /-- the initial-state constraint, imposed in timeframe 0 -/
  init : State L → ι → Prop
  /-- the constraints and assumptions, imposed in every timeframe -/
  cons : State L → ι → Prop
  /-- the next-state function of each latch -/
  next : L → State L → ι → Bool
  /-- the body of the property `G p` -/
  prop : State L → ι → Prop

variable {L ι : Type}

/-- The states `σ 0, ..., σ k` with inputs `χ 0, ..., χ k` are a run with
`k` transitions of the model in which the latches in `V` are joined. There
is no initial-state constraint. -/
def IsRun (D : Design L ι) (V : L → Prop) (σ : Nat → State L) (χ : Nat → ι)
    (k : Nat) : Prop :=
  (∀ t, t ≤ k → D.cons (σ t) (χ t)) ∧
  (∀ t, t < k → ∀ l, V l → σ (t + 1) l = D.next l (σ t) (χ t))

/-- A run that starts in an initial state. -/
def IsInitRun (D : Design L ι) (V : L → Prop) (σ : Nat → State L)
    (χ : Nat → ι) (k : Nat) : Prop :=
  D.init (σ 0) (χ 0) ∧ IsRun D V σ χ k

/-- A counterexample with length `k`. -/
def IsCex (D : Design L ι) (V : L → Prop) (σ : Nat → State L) (χ : Nat → ι)
    (k : Nat) : Prop :=
  IsInitRun D V σ χ k ∧ ¬ D.prop (σ k) (χ k)

/-- The concrete model: all latches are visible. -/
def allLatches : L → Prop := fun _ => True

/-- The property holds in the model with visible latches `V`. -/
def Holds (D : Design L ι) (V : L → Prop) : Prop :=
  ∀ σ χ k, ¬ IsCex D V σ χ k

/-- The property holds in the concrete model. -/
def HoldsConcrete (D : Design L ι) : Prop := Holds D allLatches

/-- The concrete model has no counterexample with length at most `k`. -/
def HoldsUpTo (D : Design L ι) (k : Nat) : Prop :=
  ∀ σ χ j, j ≤ k → ¬ IsCex D allLatches σ χ j

/-- Two states agree on the visible latches. -/
def SameVisible (V : L → Prop) (s s' : State L) : Prop :=
  ∀ l, V l → s l = s' l

/-- The visible parts of the states in timeframes `a, ..., k` are pairwise
different. -/
def Simple (V : L → Prop) (σ : Nat → State L) (a k : Nat) : Prop :=
  ∀ i j, a ≤ i → i < j → j ≤ k → ¬ SameVisible V (σ i) (σ j)

end Cegar
