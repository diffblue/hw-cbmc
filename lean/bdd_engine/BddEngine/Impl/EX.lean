/-
Module: Implementation — `EX` over BDD variables

Models `bdd_model_checkert::EX` (with and without `on_transition`) and
`EX_monolithic`
(src/ebmc/bdd_model_checker.cpp) at the level of BDD variables: a BDD
denotes a set of valuations `Nat → Bool` of the BDD variables
(`EarlyQuant.Valuation`), `exists(bdd, var)` is `EarlyQuant.existsVar`, and
`substitute(bdd, var, g)` replaces a variable by `g`.

`Proof.EX` shows that `EX` and `EX_monolithic` compute
`Impl.Netlist.EXcode`, and therefore the pre-image of `netlistR`, and that
`EX` with `on_transition` computes the input projection of the pre-image of
`designR` restricted to the transitions that satisfy the conditions, for the
netlist that the transition relation denotes (`toNetlist`).
-/

import BddEngine.Impl.Netlist
import BddEngine.Impl.EarlyQuantification

namespace BddEngine

namespace BddEX

open EarlyQuant

/-- `bdd_transition_relationt::variable_pairt`: the indices of the BDD
variables `current` and `next`, and `is_input`. -/
structure VarPair where
  cur : Nat
  nxt : Nat
  isInput : Bool
  /-- `variable_pairt::is_choice`: a nondeterministic choice, whose
  current-state copy `EX` quantifies. -/
  isChoice : Bool

/-- `bdd_transition_relationt`. -/
structure TransitionRelation where
  variables : List VarPair
  transitionConjuncts : List (StateSet Valuation)
  constraintConjuncts : List (StateSet Valuation)

/-- `x = x & c` for every conjunct `c` of a list, in order. -/
def conjoinAll (x : StateSet Valuation) (l : List (StateSet Valuation)) :
    StateSet Valuation :=
  l.foldl (fun a c => a ∩ c) x

/-- `substitute(tmp, v.current.var(), v.next)`, where `v.next` is the BDD of
the single variable `w`. -/
def substituteVar (b : StateSet Valuation) (v w : Nat) : StateSet Valuation :=
  fun σ => b (update σ v (σ w))

/-- `bdd_model_checkert::current_to_next`:

    mini_bddt tmp = bdd;

    for(const auto &v : transition_relation.variables)
      tmp = substitute(tmp, v.current.var(), v.next);

    return tmp; -/
def currentToNext (vars : List VarPair) (b : StateSet Valuation) :
    StateSet Valuation :=
  vars.foldl (fun tmp v => substituteVar tmp v.cur v.nxt) b

/-- `bdd_model_checkert::project_next`:

    for(const auto &v : transition_relation.variables)
      tmp = exists(tmp, v.next.var()); -/
def projectNext (vars : List VarPair) (b : StateSet Valuation) :
    StateSet Valuation :=
  vars.foldl (fun tmp v => existsVar v.nxt tmp) b

/-- `bdd_model_checkert::project_inputs`:

    for(const auto &v : transition_relation.variables)
      if(v.is_input)
        tmp = exists(tmp, v.current.var()); -/
def projectInputs (vars : List VarPair) (b : StateSet Valuation) :
    StateSet Valuation :=
  vars.foldl (fun tmp v => if v.isInput then existsVar v.cur tmp else tmp) b

/-- `bdd_model_checkert::project_choices`:

    for(const auto &v : transition_relation.variables)
      if(v.is_choice)
        tmp = exists(tmp, v.current.var()); -/
def projectChoices (vars : List VarPair) (b : StateSet Valuation) :
    StateSet Valuation :=
  vars.foldl (fun tmp v => if v.isChoice then existsVar v.cur tmp else tmp) b

/-- `p_next` in `EX` and `EX_monolithic`:

    for(const auto &c : transition_relation.constraint_conjuncts)
      f = f & c;

    mini_bddt p_next = current_to_next(f); -/
def pNext (tr : TransitionRelation) (f : StateSet Valuation) :
    StateSet Valuation :=
  currentToNext tr.variables (conjoinAll f tr.constraintConjuncts)

/-- `bdd_model_checkert::EX_monolithic`:

    mini_bddt conjunction = p_next;

    for(const auto &t : transition_relation.transition_conjuncts)
      conjunction = conjunction & t;

    for(const auto &c : transition_relation.constraint_conjuncts)
      conjunction = conjunction & c;

    return project_choices(project_next(conjunction)); -/
def EXmonolithic (tr : TransitionRelation) (f : StateSet Valuation) :
    StateSet Valuation :=
  projectChoices tr.variables
    (projectNext tr.variables
      (conjoinAll (conjoinAll (pNext tr f) tr.transitionConjuncts)
        tr.constraintConjuncts))

/-- The conjuncts that `EX` passes to `conjoin_and_quantify`:
`p_next`, then the transition conjuncts, then the constraint conjuncts. -/
def exConjuncts (tr : TransitionRelation) (f : StateSet Valuation) :
    List (StateSet Valuation) :=
  pNext tr f :: (tr.transitionConjuncts ++ tr.constraintConjuncts)

/-- `quantified_vars` in `EX`: all next-state variables and the current-state
variables of the choices:

    quantified_vars.insert(v.next.var());
    if(v.is_choice)
      quantified_vars.insert(v.current.var());
  The C++ uses an `unordered_set`; the order of this
list does not matter (`Proof.EX`). -/
def quantifiedVars (tr : TransitionRelation) : List Nat :=
  tr.variables.map VarPair.nxt ++
    (tr.variables.filter VarPair.isChoice).map VarPair.cur

/-- `bdd_model_checkert::EX`.  `quantifyAfter` is the `quantify_after`
vector that `conjoin_and_quantify` computes from `last_use`; its computation
is not modelled, and `Proof.EX` states what it must satisfy. -/
def EX (tr : TransitionRelation) (f : StateSet Valuation)
    (quantifyAfter : List (List Nat)) : StateSet Valuation :=
  conjoinAndQuantify ((exConjuncts tr f).zip quantifyAfter)

/-- `EX` with `on_transition`: the conditions are conjuncts over the
current-state variables, added to the list after the transition conjuncts
and before the constraint conjuncts,

    for(const auto &t : transition_relation.transition_conjuncts)
      conjuncts.push_back(t);

    for(const auto &c : on_transition)
      conjuncts.push_back(c);

    for(const auto &c : transition_relation.constraint_conjuncts)
      conjuncts.push_back(c);

This is the list of `EX` for the transition relation `withOnTransition`. -/
def withOnTransition (tr : TransitionRelation)
    (onTransition : List (StateSet Valuation)) : TransitionRelation :=
  { tr with transitionConjuncts := tr.transitionConjuncts ++ onTransition }

/-- `bdd_model_checkert::EX(f, on_transition)`.  `quantifyAfter` is as for
`EX`.  `Proof.EX.EXon_eq_projChoices` shows that this is the choice
projection of the pre-image of `designR` restricted to the transitions that satisfy
`onTransition`. -/
def EXon (tr : TransitionRelation) (f : StateSet Valuation)
    (onTransition : List (StateSet Valuation))
    (quantifyAfter : List (List Nat)) : StateSet Valuation :=
  EX (withOnTransition tr onTransition) f quantifyAfter

/-! ### The netlist that a transition relation denotes -/

/-- The valuation whose current-state variables are those of `σ` and whose
next-state variables hold the current-state values of `σ'`. -/
def combine : List VarPair → Valuation → Valuation → Valuation
  | [], σ, _ => σ
  | v :: vs, σ, σ' => update (combine vs σ σ') v.nxt (σ' v.cur)

/-- The current-state variables of the inputs. -/
def inputCurs (vars : List VarPair) : List Nat :=
  (vars.filter VarPair.isInput).map VarPair.cur

/-- The current-state variables of the choices. -/
def choiceCurs (vars : List VarPair) : List Nat :=
  (vars.filter VarPair.isChoice).map VarPair.cur

/-- The next-state variables of the choices. -/
def choiceNxts (vars : List VarPair) : List Nat :=
  (vars.filter VarPair.isChoice).map VarPair.nxt


/-- The netlist that `tr` and the initial-state conjuncts denote.  A state is
a valuation; the transition conjuncts relate the current-state variables of
`s` to the next-state variables, which hold the current-state values of
`s'`. -/
def toNetlist (tr : TransitionRelation) (initial : List (StateSet Valuation)) :
    NetlistSystem Valuation where
  trans := fun s s' => StateSet.allOf tr.transitionConjuncts (combine tr.variables s s')
  constraint := StateSet.allOf tr.constraintConjuncts
  init := StateSet.allOf initial
  inputEq := fun s s₀ => ∀ w, w ∉ inputCurs tr.variables → s w = s₀ w
  inputEq_refl := fun _ _ _ => rfl
  choiceEq := fun s s₀ => ∀ w, w ∉ choiceCurs tr.variables → s w = s₀ w
  choiceEq_refl := fun _ _ _ => rfl

end BddEX

end BddEngine
