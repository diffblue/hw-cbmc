/-
Module: Implementation — the liveness checks

Models, read as sets of states of the netlist `N`:

  * `bdd_model_checkert::EX_with_inputs`  -> `EXinputsCode`
  * `bdd_model_checkert::depends_on_inputs` -> `dependsOnInputs`
  * `bdd_model_checkert::EG_fair`          -> `tauELstate`, `tauELtrans`,
                                              `egLoop`, `EGfairCode`
  * `bdd_enginet::reach_step`              -> `reachNext`
  * `bdd_enginet::check_fair_cycle_free`   -> `checkFairCycleFree`
  * `bdd_enginet::FGp`                     -> `FGcode`

(src/ebmc/bdd_model_checker.cpp and src/ebmc/bdd_engine.cpp).  `EX` is
`pre (netlistR N)` (`Impl.Netlist.EXcode`, `Proof.Netlist.EXcode_eq_pre`),
`EX_with_inputs` is `pre (designR N)` (`EXinputsCode_eq_pre`), and `post`
is `post (netlistR N)` (`Impl.Netlist.postCode`); the models below use
`pre` and `post` directly.  `Impl.EX.EXwithInputs` models `EX_with_inputs`
at the level of BDD variables.  The proofs are in `Proof.Liveness`.
-/

import BddEngine.Impl.Engine
import BddEngine.Impl.Netlist
import BddEngine.Spec.Liveness

namespace BddEngine

attribute [local instance] Classical.propDecidable

set_option linter.unusedVariables false

variable {S : Type}

/-! ### `EX_with_inputs` and `depends_on_inputs` -/

/-- What `bdd_model_checkert::EX_with_inputs` computes:

    f = f & constraint_conjunction;
    if(f.is_false())
      return f;
    return apply_schedule(current_to_next(f), backward_with_inputs_schedule);

where `backward_with_inputs_schedule` conjoins the transition and the
constraint conjuncts and quantifies the next-state variables only: unlike
`EX`, the current-state inputs are kept, so they are the inputs of the
state the result is evaluated at. -/
def EXinputsCode (N : NetlistSystem S) (f : StateSet S) : StateSet S :=
  fun s => N.constraint s ∧ ∃ s', N.trans s s' ∧ N.constraint s' ∧ f s'

/-- `bdd_model_checkert::depends_on_inputs`:

    for(auto v : mgr.support(f))
      if(input_var_set.count(v) != 0)
        return true;
    return false;

The support of a reduced ordered BDD is the set of variables it depends on
(M1), so this is "`f` is not input-invariant". -/
noncomputable def dependsOnInputs (N : NetlistSystem S) (f : StateSet S) : Bool :=
  decide (¬ InputInv N f)

/-! ### `EG_fair` -/

/-- The options of `EG_fair` and of the `backward_lfp` calls in it:
`frontier`, `restrict` are `options.frontier` and
`options.frontier_restrict`, `rc` is `mgr.restrict_care`, `iterate` is
`options.fair_until_within_iterate` and `onTransitions` is
`options.fair_on_transitions`. -/
structure LivenessOptions (S : Type) where
  frontier : Bool
  restrict : Bool
  rc : RestrictCare S
  iterate : Bool
  onTransitions : Bool

/-- `const hw_bddt &within = options.fair_until_within_iterate ? z : f;` -/
def withinSet (iterate : Bool) (f z : StateSet S) : StateSet S :=
  if iterate then z else f

/-- One iteration of the `while(true)` loop of `EG_fair`, when the sets are
sets of states (`!on_transitions`), with `R` the relation of `ex`:
`designR N` if `with_inputs` (`EX_with_inputs`), `netlistR N` otherwise
(`EX`):

    hw_bddt next = f;
    if(fairness.empty())
      next = next & ex(z);
    for(const auto &fair : fairness)
    {
      const hw_bddt &within = options.fair_until_within_iterate ? z : f;
      ...
        next = next & ex(backward_lfp(z & fair, within, with_inputs));
    } -/
noncomputable def tauELstate [Enumerated S] (R : S → S → Prop) (o : LivenessOptions S)
    (f : StateSet S) (fair : List (StateSet S)) (z : StateSet S) : StateSet S :=
  fair.foldl
    (fun next F =>
      next ∩ pre R (backwardLfp R o.frontier o.restrict o.rc (z ∩ F) (withinSet o.iterate f z)))
    (if fair.isEmpty then f ∩ pre R z else f)

/-- `g` in `EG_fair` with fairness on transitions: the states with a
transition in `fair` into `z`,

    hw_bddt g = mgr.and_exists(EX_with_inputs(z), fair, input_cube); -/
def fairInto (N : NetlistSystem S) (z F : StateSet S) : StateSet S :=
  projInputs N (pre (designR N) z ∩ F)

/-- One iteration of the loop of `EG_fair` with fairness on transitions
(`on_transitions`, hence `!with_inputs` and `ex` is `EX`):

    hw_bddt next = f;
    if(fairness.empty())
      next = next & ex(z);
    for(const auto &fair : fairness)
    {
      const hw_bddt &within = options.fair_until_within_iterate ? z : f;
      hw_bddt g = mgr.and_exists(EX_with_inputs(z), fair, input_cube);
      next = next & backward_lfp(z & g, within);
    } -/
noncomputable def tauELtrans [Enumerated S] (N : NetlistSystem S) (o : LivenessOptions S)
    (f : StateSet S) (fair : List (StateSet S)) (z : StateSet S) : StateSet S :=
  fair.foldl
    (fun next F =>
      next ∩ backwardLfp (netlistR N) o.frontier o.restrict o.rc (z ∩ fairInto N z F)
        (withinSet o.iterate f z))
    (if fair.isEmpty then f ∩ pre (netlistR N) z else f)

/-- The early exit of `EG_fair`: `care.is_initialized() && (z & care).is_false()`;
`none` is an uninitialised `care`. -/
def careStop (care : Option (StateSet S)) (z : StateSet S) : Prop :=
  match care with
  | none => False
  | some c => z ∩ c = StateSet.empty

/-- One call of `bdd_enginet::reach_step`, on the state
`(reach_reached, reach_frontier)`:

    if(!reach_frontier->is_false())
    {
      BDD reached = *reach_reached, frontier = *reach_frontier;
      BDD from = bdd_options.frontier_restrict
                   ? mgr.restrict_care(frontier, frontier | !reached)
                   : frontier;
      BDD new_frontier = mc.post(from) & !reached;
      // commit only once complete
      reach_reached = reached | new_frontier;
      reach_frontier = new_frontier;
    }
    if(reach_frontier->is_false())
      reachable_states = *reach_reached;
    return reachable_states;

The state is a member of `bdd_enginet`, kept across calls of `EG_fair` and
across properties; `reachable_states` is `reach_reached` once the frontier
is empty.  The first call initialises the state to `(init, init)` with
`init = constraints() & initial_BDDs`; the model starts from an initialised
state (an abandoned initialisation is an abandoned call).  `post R` is
`mc.post` (`R = netlistR N`).  The call returns the set iff the new frontier
is empty. -/
noncomputable def reachNext (R : S → S → Prop) (restrict : Bool) (rc : RestrictCare S)
    (reached frontier : StateSet S) : StateSet S × StateSet S :=
  if frontier = StateSet.empty then (reached, frontier)
  else (reached ∪ agpFrontier (post R) restrict rc frontier reached,
    agpFrontier (post R) restrict rc frontier reached)

/-- What the work budgets of `EG_fair` decide, as arbitrary choices: every
theorem holds for all of them.

* `reachFirst n` is `reach_work <= iteration_work` before the `n`-th
  completed action (a step of `reach_step` or an iteration), while the
  iteration is not yet restricted.  The work counters count BDD operations
  and are not modelled.
* `abandons n` is the number of attempts abandoned by the step budget
  (`budget_exceededt`) before the `n`-th completed action.  An abandoned
  `reach_step` leaves the reachability state unchanged (it commits only on
  completion), and an abandoned iteration leaves `z` unchanged; only the
  work counters, i.e. the later choices, change.  That the number is finite
  is A12: the budgets grow with the work of the other side. -/
structure EGChoices where
  reachFirst : Nat → Bool
  abandons : Nat → Nat

/-- The `while(true)` loop of `EG_fair`, for the step `τ f z` (the step
depends on `f`, which the restriction changes):

    while(true)
    {
      if(!restricted && reach_work <= iteration_work)
      {
        ... // budget
        try
        {
          auto reachable = reach_step();
          ...
          if(reachable.has_value())
          {
            restricted = true;
            f = f & *reachable;
            z = z & *reachable;
          }
        }
        catch(const hw_bdd_mgrt::budget_exceededt &) { ... reach_work += budget; }
        continue;
      }

      ... // next = iteration(), with a budget unless restricted;
          // abandoned: iteration_work += budget; continue;

      if(next.e == z.e)
        return z;
      z = next;
      if(care.is_initialized() && (z & care).is_false())
        return z;
    }

`n` counts the completed actions, `a` is the number of attempts still to
be abandoned before the next one completes.  As for `gfpPost`, the branch
for `¬ τ f z ⊆ z` exists only so that Lean accepts the definition; the loop
never takes it (`Proof.Liveness.egLoop_spec`).  The measure is lexicographic:
`card z`, plus, while not restricted, the states not yet reached and two;
then `a`. -/
noncomputable def egLoop [Enumerated S] (τ : StateSet S → StateSet S → StateSet S)
    (care : Option (StateSet S)) (R : S → S → Prop) (restrict : Bool) (rc : RestrictCare S)
    (ch : EGChoices) (n : Nat) (f z reached frontier : StateSet S) (restricted : Bool)
    (a : Nat) : StateSet S :=
  match a with
  | a + 1 => egLoop τ care R restrict rc ch n f z reached frontier restricted a
  | 0 =>
    if hr : restricted = false ∧ ch.reachFirst n = true then
      if hn : (reachNext R restrict rc reached frontier).2 = StateSet.empty then
        egLoop τ care R restrict rc ch (n + 1) (f ∩ (reachNext R restrict rc reached frontier).1)
          (z ∩ (reachNext R restrict rc reached frontier).1)
          (reachNext R restrict rc reached frontier).1
          (reachNext R restrict rc reached frontier).2 true (ch.abandons (n + 1))
      else
        egLoop τ care R restrict rc ch (n + 1) f z
          (reachNext R restrict rc reached frontier).1
          (reachNext R restrict rc reached frontier).2 false (ch.abandons (n + 1))
    else
      if h : τ f z ⊆ z then
        if h' : τ f z = z then z
        else if careStop care (τ f z) then τ f z
        else egLoop τ care R restrict rc ch (n + 1) f (τ f z) reached frontier restricted
          (ch.abandons (n + 1))
      else z
termination_by (card z + (if restricted = true then 0 else card reached.compl + 2), a)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    rw [hr.1]
    have := card_mono (fun s (hs : (z ∩ (reachNext R restrict rc reached frontier).1) s) => hs.1)
    simp only [ite_true, ite_false, Bool.false_eq_true]
    omega
  · apply Prod.Lex.left
    rw [hr.1]
    simp only [ite_false, Bool.false_eq_true]
    have hfr : ¬ frontier = StateSet.empty := by
      intro he
      apply hn
      simp only [reachNext, ite_yes he]
      exact he
    have hne : ¬ agpFrontier (post R) restrict rc frontier reached = StateSet.empty := by
      intro he
      apply hn
      simp only [reachNext, ite_no hfr]
      exact he
    obtain ⟨s, hs⟩ := StateSet.ne_empty_iff.1 hne
    have := card_compl_union_lt (x := reached) hs hs.2
    simp only [reachNext, ite_no hfr]
    omega
  · apply Prod.Lex.left
    obtain ⟨s, hs, hns⟩ := StateSet.exists_mem_diff h (fun he => h' he.symm)
    have := card_lt_card h hs hns
    omega

/-- The start of the loop of `EG_fair`: `hw_bddt z = f;` and
`bool restricted = !reach_step;`, with the reachability state `reach`
(`none` for a null `reach_step`). -/
noncomputable def egStart [Enumerated S] (τ : StateSet S → StateSet S → StateSet S)
    (care : Option (StateSet S)) (R : S → S → Prop) (restrict : Bool) (rc : RestrictCare S)
    (ch : EGChoices) (f : StateSet S) (reach : Option (StateSet S × StateSet S)) :
    StateSet S :=
  match reach with
  | none => egLoop τ care R restrict rc ch 0 f f StateSet.empty StateSet.empty true (ch.abandons 0)
  | some (r, fr) => egLoop τ care R restrict rc ch 0 f f r fr false (ch.abandons 0)

/-- `bdd_model_checkert::EG_fair(f, fairness, care, reach_step)`:

    const bool f_with_inputs = depends_on_inputs(f);
    bool fair_with_inputs = false;
    for(const auto &fair : fairness)
      fair_with_inputs = fair_with_inputs || depends_on_inputs(fair);

    const bool on_transitions =
      !f_with_inputs && fair_with_inputs && options.fair_on_transitions;
    const bool with_inputs =
      f_with_inputs || (fair_with_inputs && !on_transitions);
    ...
    hw_bddt z = f;
    std::size_t iteration_work = 0, reach_work = 0;
    bool restricted = !reach_step;
    while(true) ...

The three modes: `with_inputs` (Emerson-Lei over `designR`), `on_transitions`
(fairness on the transitions), and neither (Emerson-Lei over `netlistR`);
they are fixed by the `f` passed in, and not recomputed when `f` is
restricted.  `reach` is `none` for a null `reach_step`, and otherwise the
current state `(reach_reached, reach_frontier)` of the reachability. -/
noncomputable def EGfairCode [Enumerated S] (N : NetlistSystem S) (o : LivenessOptions S)
    (f : StateSet S) (fair : List (StateSet S)) (care : Option (StateSet S))
    (reach : Option (StateSet S × StateSet S)) (ch : EGChoices) : StateSet S :=
  let fW := dependsOnInputs N f
  let fairW := fair.any (dependsOnInputs N)
  let onTr := !fW && fairW && o.onTransitions
  let withI := fW || (fairW && !onTr)
  let τ : StateSet S → StateSet S → StateSet S := fun f' z =>
    if onTr then tauELtrans N o f' fair z
    else tauELstate (if withI then designR N else netlistR N) o f' fair z
  egStart τ care (netlistR N) o.restrict o.rc ch f reach

/-- `bdd_enginet::check_fair_cycle_free`, for the BDDs `fair` of the `p_i`:

    BDD care;
    if(early_exit)
    {
      care = model_checker.constraints();
      for(const auto &i : initial_BDDs)
        care = care & i;
    }

    check_states(
      property,
      !model_checker.EG_fair(
        mgr.True(), fairness, care, fair_reach_step(model_checker)));

`fair_reach_step` is null unless `reach_restrict`; `reach` is `none` then,
and otherwise the state of the reachability (`reachNext`). -/
noncomputable def checkFairCycleFree [Enumerated S] (N : NetlistSystem S)
    (o : LivenessOptions S) (earlyExit : Bool) (initial constraints : List (StateSet S))
    (fair : List (StateSet S)) (reach : Option (StateSet S × StateSet S)) (ch : EGChoices) :
    Verdict :=
  checkStates initial constraints
    (EGfairCode N o StateSet.univ fair
      (if earlyExit then some (conjunction (constraints ++ initial)) else none) reach ch).compl

/-- `bdd_enginet::FGp`, for the BDD `p` of the state predicate:

    return !mc.EG_fair(
      mgr.True(),
      {!CTL(p, mc)},
      BDD(),
      FGp_within_reachable ? fair_reach_step(mc) : nullptr);

`FGp_within_reachable` is set by `check_FGp_conjunction` only (not for
`--show-bdds`); `reach` is `none` when it is not set or `reach_restrict` is
off. -/
noncomputable def FGcode [Enumerated S] (N : NetlistSystem S) (o : LivenessOptions S)
    (p : StateSet S) (reach : Option (StateSet S × StateSet S)) (ch : EGChoices) :
    StateSet S :=
  (EGfairCode N o StateSet.univ [p.compl] none reach ch).compl

end BddEngine
