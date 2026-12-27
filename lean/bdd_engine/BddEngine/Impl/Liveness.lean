/-
Module: Implementation — fair `EG` with fairness conditions on inputs

Models, read as sets of states of the netlist `N`
(src/ebmc/bdd_model_checker.cpp and src/ebmc/bdd_engine.cpp):

  * `bdd_model_checkert::EX(f, on_transition)` -> `EXonCode`
  * `bdd_model_checkert::depends_on_inputs` -> `dependsOnInputs`
  * `bdd_model_checkert::EG_fair`           -> `tauEGfairTrans`, `EGfairCode`
  * `bdd_enginet::FGp`                      -> `FGcode`
  * `bdd_enginet::FGp_conjunction`,
    `check_FGp_conjunction` on a netlist    -> `evalItemNet`, `engineFGnet`

`EX` is `pre (netlistR N)` (`Impl.Netlist.EXcode`,
`Proof.Netlist.EXcode_eq_pre`) and `EX(f, on_transition)` is the input
projection of `pre (designR N)` restricted to `on_transition`
(`EXonCode`); the models below use `pre`, and `EUsym` for `EU`, directly.
`Impl.EX.EXon` models `EX(f, on_transition)` at the level of BDD variables
(`Proof.EX.EXon_eq_projInputs`).  The proofs are in `Proof.Liveness`.
-/

import BddEngine.Impl.Engine
import BddEngine.Impl.Netlist
import BddEngine.Spec.Liveness

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

/-- What `bdd_model_checkert::EX(f, on_transition)` computes: the states
with a transition into `f` that satisfies the conditions `on`, with the
inputs of the state quantified like in `EX`,

    conjuncts.push_back(p_next);
    for(const auto &t : transition_relation.transition_conjuncts)
      conjuncts.push_back(t);
    for(const auto &c : on_transition)
      conjuncts.push_back(c);
    for(const auto &c : transition_relation.constraint_conjuncts)
      conjuncts.push_back(c);

The conditions are over the current-state variables, including the inputs,
so they are evaluated on the transition that the state takes.  Without
conditions this is `EXcode`. -/
def EXonCode (N : NetlistSystem S) (f : StateSet S)
    (on : List (StateSet S)) : StateSet S :=
  projInputs N (pre (designR N) f ∩ StateSet.allOf on)

/-- `bdd_model_checkert::depends_on_inputs`:

    const auto vars = support(f);
    for(const auto &v : transition_relation.variables)
      if(v.is_input && vars.find(v.current.var()) != vars.end())
        return true;
    return false;

The support of a reduced ordered BDD is the set of variables it depends on
(M1, M3), so this is "`f` is not input-invariant"
(`BddEX.toNetlist_inputInv_iff` in `Proof.Liveness`, for the netlist of a
transition relation). -/
noncomputable def dependsOnInputs (N : NetlistSystem S) (f : StateSet S) : Bool :=
  decide (¬ InputInv N f)

/-- `g` in `EG_fair` with fairness on transitions: the states with a
transition in `fair` into `z`,

    mini_bddt g = EX(z, {fair}); -/
def fairInto (N : NetlistSystem S) (z F : StateSet S) : StateSet S :=
  projInputs N (pre (designR N) z ∩ F)

/-- The step of `EG_fair` when some fairness condition depends on the
inputs, the Emerson-Lei fixed point with fairness on transitions
`Z = f & AND_i E[f U (Z & G_i)]`:

    mini_bddt result = f;

    for(const auto &fair : fairness)
    {
      mini_bddt g = EX(z, {fair});
      result = result & EU(f, z & g);
    }

    return result; -/
noncomputable def tauEGfairTrans [Enumerated S] (N : NetlistSystem S) (f : StateSet S)
    (fair : List (StateSet S)) (z : StateSet S) : StateSet S :=
  fair.foldl (fun result F => result ∩ EUsym (netlistR N) f (z ∩ fairInto N z F)) f

/-- `bdd_model_checkert::EG_fair`:

    PRECONDITION(!depends_on_inputs(f));

    if(fairness.empty())
      return EG(f);

    bool fair_with_inputs = false;
    for(const auto &fair : fairness)
      fair_with_inputs = fair_with_inputs || depends_on_inputs(fair);

    if(fair_with_inputs)
    {
      return fixedpoint(
        [this, f, &fairness](mini_bddt z) { ... tauEGfairTrans ... }, f);
    }

    return fixedpoint(
      [this, f, &fairness](mini_bddt z) { ... tauEGfair ... }, f);

The branch without inputs is the unchanged `EGfairsym (netlistR N)`.  The
precondition is a hypothesis of the theorems (`InputInv N f`). -/
noncomputable def EGfairCode [Enumerated S] (N : NetlistSystem S) (f : StateSet S)
    (fair : List (StateSet S)) : StateSet S :=
  match fair with
  | [] => EGsym (netlistR N) f
  | _ :: _ =>
    if fair.any (dependsOnInputs N) then gfpPost (tauEGfairTrans N f fair) f
    else gfpPost (tauEGfair (netlistR N) f fair) f

/-- `bdd_enginet::FGp`, for the BDD `p` of the state predicate:

    return !mc.EG_fair(mgr.True(), {!CTL(p, mc)});

For a `p` that does not depend on the inputs this is `FGsym (netlistR N)`
of `Impl.Engine` (`Proof.Liveness.FGcode_eq_FGsym`). -/
noncomputable def FGcode [Enumerated S] (N : NetlistSystem S) (p : StateSet S) :
    StateSet S :=
  (EGfairCode N StateSet.univ [p.compl]).compl

/-- The BDD of one conjunct of an `F G p` conjunction on the netlist `N`:
`FGp(op)` for `F G p`, `CTL(op)` otherwise.  `Impl.Engine.evalItem` with
`R = netlistR N` is the same for an input-free `p`
(`Proof.Liveness.FGcode_eq_FGsym`). -/
noncomputable def evalItemNet [Enumerated S] {A : Type} (N : NetlistSystem S)
    (L : A → StateSet S) : FGItem A → StateSet S
  | .fg p => FGcode N (eval (netlistR N) L p)
  | .ctl f => eval (netlistR N) L f

/-- `engineFG` on the netlist `N` (`reject_dead_ends`, then
`check_FGp_conjunction`, which conjoins the BDDs of the conjuncts as
`FGp_conjunction` does and passes the result to `check_states`), with
`FGp` as `FGcode`. -/
noncomputable def engineFGnet [Enumerated S] {A : Type} (N : NetlistSystem S)
    (L : A → StateSet S) (initial constraints : List (StateSet S))
    (items : List (FGItem A)) : Verdict :=
  if needsLeftTotalItems items = true ∧
      deadEndReachableCode (netlistR N) (validCode N) initial constraints
  then Verdict.failure
  else checkStates initial constraints (conjunction (items.map (evalItemNet N L)))

end BddEngine
