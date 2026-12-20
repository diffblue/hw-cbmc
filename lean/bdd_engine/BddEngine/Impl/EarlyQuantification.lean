/-
Module: Implementation — schedules for early quantification

Models `bdd_model_checkert::make_schedule`, `apply_schedule` and
`conjoin_and_quantify` (src/ebmc/bdd_model_checker.cpp), over BDD variables:
a BDD denotes a set of valuations, `mgr.exists(f, cube)` is `existsVars`,
and `mgr.and_exists(f, g, cube)` is `andExists`.

What is left to heuristics or to the BDD package is modelled by arbitrary
choices, and every theorem holds for all of them:

* `order_conjuncts` returns some permutation of the conjuncts (or the
  conjuncts unchanged, if `options.order_conjuncts` is false): the model takes
  the reordered list `ordered`, and the theorems assume only that it is a
  permutation (`List.Perm`) of the conjuncts;
* the clustering test of `bounded_and` is an arbitrary predicate `small` of
  the position and of the two operands: it depends on their sizes, on the
  size of their conjunction, and on whether the conjunction completes within
  its step budget, i.e. on the state of the BDD package, which is not
  modelled.  An abandoned conjunction (`budget_exceededt` within the nested
  limit) only makes the test fail; one that exceeds an enclosing limit
  abandons the enclosing operation, which A12 covers;
* `mgr.support` is an arbitrary function `support`, and the theorems assume
  M3 (`SupportOK`): a BDD does not depend on a variable outside its
  support.

`Proof.EarlyQuantification.applySchedule_eq` shows that `apply_schedule`
with the schedule that `make_schedule` builds is the monolithic
`∃ Q. (first ∧ conjuncts)`.
-/

import BddEngine.Spec.EarlyQuantification

namespace BddEngine

namespace EarlyQuant

attribute [local instance] Classical.propDecidable

/-- The loop of `apply_schedule` without the early exit on `false`, from an
accumulator; `Proof.EarlyQuantification.applyLoop_eq_run` shows that the
early exit changes nothing. -/
def run (acc : StateSet Valuation) : List Entry → StateSet Valuation
  | [] => acc
  | (c, vs) :: rest => run (existsVars vs (acc ∩ c)) rest

/-- `mgr.and_exists(f, g, cube)`: `exists cube . f & g`, computed without
building `f & g`.  This is the meaning the BDD package gives it (M1). -/
def andExists (f g : StateSet Valuation) (cube : List Nat) : StateSet Valuation :=
  existsVars cube (f ∩ g)

/-- The options of `bdd_optionst` that `make_schedule` and `apply_schedule`
read, together with the oracles that stand for the BDD package.
`options.order_conjuncts` is not here: its effect is the argument
`ordered` of `makeSchedule`. -/
structure ImageParams where
  /-- `options.early_quantification` -/
  earlyQuantification : Bool
  /-- `options.and_exists` -/
  andExists : Bool
  /-- `options.cluster_threshold != 0` -/
  cluster : Bool
  /-- `bounded_and(current, conjuncts[i]).has_value()`, for position `i` -/
  small : Nat → StateSet Valuation → StateSet Valuation → Bool
  /-- `mgr.support` -/
  support : StateSet Valuation → List Nat

/-- `bdd_model_checkert::schedulet`: the conjuncts, for each conjunct the
cube of the variables to quantify after it, and `cube_before`. -/
structure Schedule where
  conjuncts : List (StateSet Valuation)
  cubes : List (List Nat)
  before : List Nat

/-- The clustering loop of `make_schedule`, from position `i` and `current`:

    for(std::size_t i = 1; i < conjuncts.size(); i++)
    {
      auto candidate = bounded_and(current, conjuncts[i]);
      if(candidate.has_value())
        current = *candidate;
      else
      {
        clusters.push_back(current);
        current = conjuncts[i];
      }
    }
    clusters.push_back(current);

where `bounded_and(a, b)` returns `a & b` if both operands have at most
`cluster_threshold` nodes and the conjunction completes within
`100 * cluster_threshold` steps with at most `cluster_threshold` nodes, and
nothing otherwise.  When it returns a value, that value is `a & b` (M1);
whether it does is the oracle `small i a b`. -/
def clusterLoop (small : Nat → StateSet Valuation → StateSet Valuation → Bool) :
    Nat → StateSet Valuation → List (StateSet Valuation) → List (StateSet Valuation)
  | _, current, [] => [current]
  | i, current, c :: cs =>
    if small i current c then clusterLoop small (i + 1) (current ∩ c) cs
    else current :: clusterLoop small (i + 1) c cs

/-- `if(options.cluster_threshold != 0 && !conjuncts.empty())`, with
`hw_bddt current = conjuncts.front();` -/
def cluster (on : Bool) (small : Nat → StateSet Valuation → StateSet Valuation → Bool) :
    List (StateSet Valuation) → List (StateSet Valuation)
  | [] => []
  | c :: cs => if on then clusterLoop small 1 c cs else c :: cs

/-- The `last_use` loop of `make_schedule`, from conjunct index `i`:

    for(std::size_t i = 0; i < conjuncts.size(); i++)
      for(auto var : mgr.support(conjuncts[i]))
        if(quantified_vars.find(var) != quantified_vars.end())
          last_use[var] = i; // later conjuncts overwrite earlier ones

The map is a function; `none` means that the variable is not in the map. -/
def lastUseLoop (support : StateSet Valuation → List Nat) (Q : List Nat) :
    Nat → List (StateSet Valuation) → (Nat → Option Nat) → (Nat → Option Nat)
  | _, [], lu => lu
  | i, c :: cs, lu =>
    lastUseLoop support Q (i + 1) cs
      (fun v => if v ∈ support c ∧ v ∈ Q then some i else lu v)

/-- `quantify_after` without early quantification: every entry cleared, and
`quantify_after.back() = all`. -/
def lastOnly (Q : List Nat) : List (StateSet Valuation) → List (List Nat)
  | [] => []
  | [_] => [Q]
  | _ :: c :: cs => [] :: lastOnly Q (c :: cs)

/-- The second half of `bdd_model_checkert::make_schedule(conjuncts,
quantified_vars)`, where `ordered` (see `makeSchedule`) is `conjuncts` after `order_conjuncts` and `Q` lists
`quantified_vars` in the order in which the C++ iterates over the
`unordered_set`.  `scheduleOf` is the part after clustering, for the
clustered conjuncts `cl`:

    std::vector<unsigned> before;
    for(auto var : quantified_vars)
    {
      auto it = last_use.find(var);
      if(it == last_use.end())
        before.push_back(var);
      else
        quantify_after[it->second].push_back(var);
    }

    if(!options.early_quantification)
    {
      std::vector<unsigned> all(quantified_vars.begin(), quantified_vars.end());
      for(auto &q : quantify_after)
        q.clear();
      before.clear();
      if(!conjuncts.empty())
        quantify_after.back() = all;
      else
        before = all;
    }

    schedule.cube_before = mgr.cube(before);
    for(const auto &q : quantify_after)
      schedule.cubes.push_back(mgr.cube(q)); -/
def scheduleOf (P : ImageParams) (Q : List Nat) (cl : List (StateSet Valuation)) :
    Schedule :=
  if P.earlyQuantification then
    let lu := lastUseLoop P.support Q 0 cl (fun _ => none)
    { conjuncts := cl
      cubes := (List.range cl.length).map fun i => Q.filter fun v => lu v = some i
      before := Q.filter fun v => lu v = none }
  else
    { conjuncts := cl
      cubes := lastOnly Q cl
      before := if cl.isEmpty then Q else [] }

/-- `make_schedule`: `order_conjuncts` (the argument `ordered`), clustering,
then `scheduleOf`. -/
def makeSchedule (P : ImageParams) (ordered : List (StateSet Valuation))
    (Q : List Nat) : Schedule :=
  scheduleOf P Q (cluster P.cluster P.small ordered)

/-- The loop of `apply_schedule`, from the accumulator `result`:

    for(std::size_t i = 0; i < schedule.conjuncts.size(); i++)
    {
      if(options.and_exists)
        result =
          mgr.and_exists(result, schedule.conjuncts[i], schedule.cubes[i]);
      else
        result = mgr.exists(result & schedule.conjuncts[i], schedule.cubes[i]);

      if(result.is_false())
        break;
    } -/
noncomputable def applyLoop (fused : Bool) (acc : StateSet Valuation) :
    List Entry → StateSet Valuation
  | [] => acc
  | (c, vs) :: rest =>
    let r := if fused then andExists acc c vs else existsVars vs (acc ∩ c)
    if r = StateSet.empty then r else applyLoop fused r rest

/-- `bdd_model_checkert::apply_schedule(first, schedule)`:

    hw_bddt result = mgr.exists(first, schedule.cube_before);
    for(...) ... -/
noncomputable def applySchedule (P : ImageParams) (first : StateSet Valuation)
    (sch : Schedule) : StateSet Valuation :=
  applyLoop P.andExists (existsVars sch.before first) (sch.conjuncts.zip sch.cubes)

/-- `bdd_model_checkert::conjoin_and_quantify(conjuncts, quantified_vars)`,
for `conjuncts = first :: rest`; `ordered` is `rest` after `order_conjuncts`:

    std::vector<hw_bddt> rest(conjuncts.begin() + 1, conjuncts.end());
    auto schedule = make_schedule(rest, quantified_vars);
    return apply_schedule(conjuncts.front(), schedule); -/
noncomputable def conjoinAndQuantify (P : ImageParams) (first : StateSet Valuation)
    (ordered : List (StateSet Valuation)) (Q : List Nat) : StateSet Valuation :=
  applySchedule P first (makeSchedule P ordered Q)

end EarlyQuant

end BddEngine
