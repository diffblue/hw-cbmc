/-
Module: Implementation — the cone-of-influence reduction

Models the effect of `bdd_enginet::cone_of_influence`
(src/ebmc/bdd_engine.cpp), which `allocate_vars` calls when `coi` is on (the
default; `--bdd-no-coi` switches it off).  It computes the set `V` of
variables (latches and inputs) that the roots reach through the AIG, closing
over the next-state function of every reached latch:

    for(auto l : bdd_roots())     // atomic propositions, constraints,
      traverse(l);                // TRANS, assumptions
    ...
    if(!v_it->second->second.is_input)
    {
      literalt next = netlist.var_map.get_next(v_it->second->first);
      if(!next.is_constant())
        stack.push_back(next.var_no());
    }

then keeps an initial-state literal if it is not a single AIG variable or its
negation (and adds its cone), or if it is a single-variable literal whose
variable is in the cone, or if the single-variable literals are inconsistent
(`x` and `!x`); the others are dropped:

    if(
      !consistent || v_it == aig_to_var.end() ||
      in_cone.count(v_it->second->first) != 0)
    {
      kept[i] = 1;
      traverse(l);
    }

and finally erases the variables outside `V` from `vars`, so that they get
no BDD variables and no transition conjunct.

The netlist is modelled over named variables `X` (`VarNetlist`): a state is
a valuation `X → Bool`, every latch has a next-state function, and TRANS,
the constraints and the initial states are lists of predicates.  The reduced
netlist (`VarNetlist.reduce`) lives on the valuations of the variables in
`V`; its predicates are the original ones, read with the removed variables
set to `false` (they do not depend on them).  The traversal itself is not
modelled: `CoiOK` states the properties of its result that the proof uses
(assumption M14 in README.md).
-/

import BddEngine.Spec.Netlist

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {X : Type} {A : Type}

/-- A netlist over named variables: the latches (the other variables are
inputs) with their next-state functions, the TRANS literals over current
and next state, the constraints and the initial-state literals. -/
structure VarNetlist (X : Type) where
  isLatch : X → Prop
  next : X → (X → Bool) → Bool
  trans : List ((X → Bool) → (X → Bool) → Prop)
  constraints : List (StateSet (X → Bool))
  initial : List (StateSet (X → Bool))

/-- The netlist as the engine sees it (`Spec.Netlist.NetlistSystem`): a
transition sets every latch to its next-state function and satisfies TRANS;
`inputEq` varies the inputs. -/
def VarNetlist.system (N : VarNetlist X) : NetlistSystem (X → Bool) where
  trans := fun s s' => (∀ x, N.isLatch x → s' x = N.next x s) ∧ ∀ t ∈ N.trans, t s s'
  constraint := StateSet.allOf N.constraints
  init := StateSet.allOf N.initial
  inputEq := fun s s₀ => ∀ x, N.isLatch x → s x = s₀ x
  inputEq_refl := fun _ _ _ => rfl

/-- The projection onto the variables in `V`. -/
def coiProj (V : X → Prop) (s : X → Bool) : {x // V x} → Bool := fun x => s x.1

/-- A reduced valuation, read as a full one with the removed variables set to
`false`. -/
noncomputable def coiExt (V : X → Prop) (v : {x // V x} → Bool) : X → Bool :=
  fun y => if h : V y then v ⟨y, h⟩ else false

/-- The netlist after `cone_of_influence`: the variables in `V`, the
next-state functions of the latches in `V`, and the initial literals
`kept` (`initial_literals`). -/
noncomputable def VarNetlist.reduce (N : VarNetlist X) (V : X → Prop)
    (kept : List (StateSet (X → Bool))) : VarNetlist {x // V x} where
  isLatch := fun x => N.isLatch x.1
  next := fun x v => N.next x.1 (coiExt V v)
  trans := N.trans.map fun t v v' => t (coiExt V v) (coiExt V v')
  constraints := N.constraints.map fun c v => c (coiExt V v)
  initial := kept.map fun i v => i (coiExt V v)

/-- `p` depends on the variables in `V` only. -/
def DepOn (V : X → Prop) (p : StateSet (X → Bool)) : Prop :=
  ∀ s t, (∀ y, V y → s y = t y) → (p s ↔ p t)

/-- What `cone_of_influence` establishes about `V`, the kept initial
literals `kept` and the dropped ones `dropped` (as pairs of a variable and
its value).  Not proved for the traversal (M14): the AIG is not modelled.

* every root (atomic proposition, constraint, TRANS literal) and every kept
  initial literal depends only on `V`: the traversal adds the variables of
  their cones;
* the next-state function of a latch in `V` depends only on `V`: the
  traversal follows the next-state function of every latch it reaches;
* the initial states are the conjunction of the kept and the dropped
  literals; a dropped literal is a single variable outside `V` or its
  negation, and the dropped literals are consistent (`consistent` in the
  C++; if it is false, nothing is dropped). -/
structure CoiOK (N : VarNetlist X) (V : X → Prop) (L : A → StateSet (X → Bool))
    (kept : List (StateSet (X → Bool))) (dropped : List (X × Bool)) : Prop where
  labels_dep : ∀ a, DepOn V (L a)
  next_dep : ∀ x, V x → N.isLatch x → ∀ s t : X → Bool, (∀ y, V y → s y = t y) →
    N.next x s = N.next x t
  trans_dep : ∀ t ∈ N.trans, ∀ s₁ s₁' s₂ s₂' : X → Bool,
    (∀ y, V y → s₁ y = s₂ y ∧ s₁' y = s₂' y) → (t s₁ s₁' ↔ t s₂ s₂')
  constraints_dep : ∀ c ∈ N.constraints, DepOn V c
  kept_dep : ∀ i ∈ kept, DepOn V i
  initial : ∀ s, StateSet.allOf N.initial s ↔
    StateSet.allOf kept s ∧ ∀ d ∈ dropped, s d.1 = d.2
  dropped_out : ∀ d ∈ dropped, ¬ V d.1
  dropped_consistent : ∀ d ∈ dropped, ∀ d' ∈ dropped, d.1 = d'.1 → d.2 = d'.2

end BddEngine
