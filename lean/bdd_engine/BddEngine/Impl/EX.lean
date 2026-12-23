/-
Module: Implementation — `EX` over BDD variables

Models `bdd_model_checkert::EX`, `EX_monolithic` and `post`, and the helpers
`current_to_next`, `next_to_current`, `project_next`, `project_inputs` and
the parts of `prepare()` they use (src/ebmc/bdd_model_checker.cpp), at the
level of BDD variables: a BDD denotes a set of valuations `Nat → Bool` of
the BDD variables (`EarlyQuant.Valuation`), `mgr.exists(bdd, cube)` is
`EarlyQuant.existsVars`, and `mgr.rename(bdd, map)` is `rename`.

`Proof.EX` shows that `EX` and `EX_monolithic` compute
`Impl.Netlist.EXcode`, and therefore the pre-image of `netlistR`, and that
`post` computes `Impl.Netlist.postCode`, the image of `netlistR`, for the
netlist that the transition relation denotes (`toNetlist`).
-/

import BddEngine.Impl.Netlist
import BddEngine.Impl.EarlyQuantification

namespace BddEngine

namespace BddEX

open EarlyQuant

attribute [local instance] Classical.propDecidable

/-- `bdd_transition_relationt::variable_pairt`: the indices of the BDD
variables `current` and `next`, and `is_input`. -/
structure VarPair where
  cur : Nat
  nxt : Nat
  isInput : Bool

/-- `bdd_transition_relationt`. -/
structure TransitionRelation where
  variables : List VarPair
  transitionConjuncts : List (StateSet Valuation)
  constraintConjuncts : List (StateSet Valuation)

/-- `x = x & c` for every conjunct `c` of a list, in order. -/
def conjoinAll (x : StateSet Valuation) (l : List (StateSet Valuation)) :
    StateSet Valuation :=
  l.foldl (fun a c => a ∩ c) x

/-- `mgr.rename(bdd, map)`: every variable `v` is replaced by `map v`, so the
result holds at `σ` iff `bdd` holds at the valuation that gives each `v`
the value `σ (map v)`. -/
def rename (m : Nat → Nat) (b : StateSet Valuation) : StateSet Valuation :=
  fun σ => b (fun v => σ (m v))

/-- A renaming map, as `prepare()` builds it: the identity, overwritten with
`map[a] = b` for each pair `(a, b)` in turn. -/
def renameMap (l : List (Nat × Nat)) : Nat → Nat :=
  l.foldl (fun m p => fun w => if w = p.1 then p.2 else m w) id

/-- `c2n` in `prepare()`:

    for(unsigned v = 0; v < mgr.number_of_vars(); v++)
      c2n[v] = n2c[v] = v;
    for(const auto &v : transition_relation.variables)
    {
      c2n[v.current.var()] = v.next.var();
      n2c[v.next.var()] = v.current.var();
    } -/
def curToNxtMap (vars : List VarPair) : Nat → Nat :=
  renameMap (vars.map fun v => (v.cur, v.nxt))

/-- `n2c` in `prepare()`; see `curToNxtMap`. -/
def nxtToCurMap (vars : List VarPair) : Nat → Nat :=
  renameMap (vars.map fun v => (v.nxt, v.cur))

/-- `bdd_model_checkert::current_to_next`:

    return mgr.rename(bdd, rename_cur_to_next); -/
def currentToNext (vars : List VarPair) (b : StateSet Valuation) :
    StateSet Valuation :=
  rename (curToNxtMap vars) b

/-- `bdd_model_checkert::next_to_current`:

    return mgr.rename(bdd, rename_next_to_cur); -/
def nextToCurrent (vars : List VarPair) (b : StateSet Valuation) :
    StateSet Valuation :=
  rename (nxtToCurMap vars) b

/-- The current-state variables of the inputs (`input_vars` in
`prepare()`). -/
def inputCurs (vars : List VarPair) : List Nat :=
  (vars.filter VarPair.isInput).map VarPair.cur

/-- `bdd_model_checkert::project_next`:

    return mgr.exists(bdd, next_cube); -/
def projectNext (vars : List VarPair) (b : StateSet Valuation) :
    StateSet Valuation :=
  existsVars (vars.map VarPair.nxt) b

/-- `bdd_model_checkert::project_inputs`:

    return mgr.exists(bdd, input_cube); -/
def projectInputs (vars : List VarPair) (b : StateSet Valuation) :
    StateSet Valuation :=
  existsVars (inputCurs vars) b

/-- `constraint_conjunction` in `prepare()`:

    constraint_conjunction = mgr.True();
    for(const auto &c : transition_relation.constraint_conjuncts)
      constraint_conjunction = constraint_conjunction & c; -/
def constraintConjunction (tr : TransitionRelation) : StateSet Valuation :=
  conjoinAll StateSet.univ tr.constraintConjuncts

/-- `p_next` in `EX_monolithic`:

    for(const auto &c : transition_relation.constraint_conjuncts)
      f = f & c;

    hw_bddt p_next = current_to_next(f); -/
def pNext (tr : TransitionRelation) (f : StateSet Valuation) :
    StateSet Valuation :=
  currentToNext tr.variables (conjoinAll f tr.constraintConjuncts)

/-- `bdd_model_checkert::EX_monolithic`:

    hw_bddt conjunction = p_next;

    for(const auto &t : transition_relation.transition_conjuncts)
      conjunction = conjunction & t;

    for(const auto &c : transition_relation.constraint_conjuncts)
      conjunction = conjunction & c;

    return project_inputs(project_next(conjunction)); -/
def EXmonolithic (tr : TransitionRelation) (f : StateSet Valuation) :
    StateSet Valuation :=
  projectInputs tr.variables
    (projectNext tr.variables
      (conjoinAll (conjoinAll (pNext tr f) tr.transitionConjuncts)
        tr.constraintConjuncts))

/-- `conjuncts` in `prepare()`, from which both schedules are made: the
transition conjuncts, then the constraint conjuncts. -/
def imageConjuncts (tr : TransitionRelation) : List (StateSet Valuation) :=
  tr.transitionConjuncts ++ tr.constraintConjuncts

/-- `backward_q` in `prepare()`: all next-state variables and the
current-state variables of the inputs.  The C++ uses an `unordered_set`;
the theorems hold for every list with these members. -/
def quantifiedVars (tr : TransitionRelation) : List Nat :=
  tr.variables.map VarPair.nxt ++ inputCurs tr.variables

/-- `forward_q` in `prepare()`: all current-state variables. -/
def forwardVars (tr : TransitionRelation) : List Nat :=
  tr.variables.map VarPair.cur

/-- `bdd_model_checkert::EX`:

    f = f & constraint_conjunction;

    if(f.is_false())
      return f;

    hw_bddt p_next = current_to_next(f);

    return apply_schedule(p_next, backward_schedule);

where `backward_schedule = make_schedule(conjuncts, backward_q)`.  `ordered`
is the result of `order_conjuncts` on `imageConjuncts tr`, and `Q` lists
`backward_q`; `Proof.EX` assumes only that `ordered` is a permutation of
`imageConjuncts tr` and that `Q` has the members of `quantifiedVars tr`. -/
noncomputable def EX (P : ImageParams) (ordered : List (StateSet Valuation)) (Q : List Nat)
    (tr : TransitionRelation) (f : StateSet Valuation) : StateSet Valuation :=
  if f ∩ constraintConjunction tr = StateSet.empty then f ∩ constraintConjunction tr
  else
    applySchedule P (currentToNext tr.variables (f ∩ constraintConjunction tr))
      (makeSchedule P ordered Q)

/-- `q` in `EX_with_inputs`: the next-state variables only. -/
def nextVars (tr : TransitionRelation) : List Nat :=
  tr.variables.map VarPair.nxt

/-- `bdd_model_checkert::EX_with_inputs`:

    if(!with_inputs_prepared)
    {
      // as in prepare(), but the current-state inputs are kept
      std::unordered_set<unsigned> q;
      for(const auto &v : transition_relation.variables)
        q.insert(v.next.var());
      std::vector<hw_bddt> conjuncts;   // transition, then constraint conjuncts
      ...
      backward_with_inputs_schedule = make_schedule(conjuncts, q);
      with_inputs_prepared = true;
    }

    f = f & constraint_conjunction;
    if(f.is_false())
      return f;
    return apply_schedule(current_to_next(f), backward_with_inputs_schedule);

`ordered` is the list of conjuncts the schedule is made from (the C++ passes
`imageConjuncts tr` itself, without `order_conjuncts`; `Proof.EX` assumes
only a permutation), and `Q` lists `q` (`nextVars tr`, in any order).
`Proof.EX.EXwithInputs_eq_pre` shows that this is the pre-image of `designR`. -/
noncomputable def EXwithInputs (P : ImageParams) (ordered : List (StateSet Valuation))
    (Q : List Nat) (tr : TransitionRelation) (f : StateSet Valuation) : StateSet Valuation :=
  if f ∩ constraintConjunction tr = StateSet.empty then f ∩ constraintConjunction tr
  else
    applySchedule P (currentToNext tr.variables (f ∩ constraintConjunction tr))
      (makeSchedule P ordered Q)

/-- `bdd_model_checkert::post`, the forward image:

    // the current-state values of the inputs are chosen by the relation
    hw_bddt f_latches = mgr.exists(f, input_cube);

    if(f_latches.is_false())
      return f_latches;

    hw_bddt image_next = apply_schedule(f_latches, forward_schedule);

    return next_to_current(image_next) & constraint_conjunction;

where `forward_schedule = make_schedule(conjuncts, forward_q)`; `ordered`
and `Q` are as for `EX`, for `forward_q` (`forwardVars tr`). -/
noncomputable def postImg (P : ImageParams) (ordered : List (StateSet Valuation))
    (Q : List Nat) (tr : TransitionRelation) (f : StateSet Valuation) :
    StateSet Valuation :=
  if existsVars (inputCurs tr.variables) f = StateSet.empty then
    existsVars (inputCurs tr.variables) f
  else
    nextToCurrent tr.variables
        (applySchedule P (existsVars (inputCurs tr.variables) f) (makeSchedule P ordered Q)) ∩
      constraintConjunction tr

/-! ### The netlist that a transition relation denotes -/

/-- The next-state variables of the inputs. -/
def inputNxts (vars : List VarPair) : List Nat :=
  (vars.filter VarPair.isInput).map VarPair.nxt



/-- The valuation whose current-state variables are those of `σ` and whose
next-state variables hold the current-state values of `σ'`. -/
def combine : List VarPair → Valuation → Valuation → Valuation
  | [], σ, _ => σ
  | v :: vs, σ, σ' => update (combine vs σ σ') v.nxt (σ' v.cur)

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

end BddEX

end BddEngine
