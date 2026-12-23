/*******************************************************************\

Module: BDD-based CTL Model Checker

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "bdd_model_checker.h"

#include <util/invariant.h>

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

bdd_model_checkert::bdd_model_checkert(
  hw_bdd_mgrt &_mgr,
  const bdd_transition_relationt &_transition_relation,
  const bdd_optionst &_options)
  : mgr(_mgr), transition_relation(_transition_relation), options(_options)
{
}

void bdd_model_checkert::prepare()
{
  if(prepared)
    return;

  // An operation below may be abandoned when a step limit is reached
  // (hw_bdd_mgrt::budget_exceededt); 'prepared' is set only once
  // everything is complete, so that the next call starts over.

  // the variable maps for renaming
  std::vector<unsigned> c2n(mgr.number_of_vars()), n2c(mgr.number_of_vars());
  for(unsigned v = 0; v < mgr.number_of_vars(); v++)
    c2n[v] = n2c[v] = v;
  for(const auto &v : transition_relation.variables)
  {
    c2n[v.current.var()] = v.next.var();
    n2c[v.next.var()] = v.current.var();
  }
  rename_cur_to_next = mgr.register_rename(c2n);
  rename_next_to_cur = mgr.register_rename(n2c);

  constraint_conjunction = mgr.True();
  for(const auto &c : transition_relation.constraint_conjuncts)
    constraint_conjunction = constraint_conjunction & c;

  std::vector<unsigned> next_vars, input_vars;
  std::unordered_set<unsigned> backward_q, forward_q;
  for(const auto &v : transition_relation.variables)
  {
    next_vars.push_back(v.next.var());
    backward_q.insert(v.next.var());
    forward_q.insert(v.current.var());
    if(v.is_input)
    {
      input_vars.push_back(v.current.var());
      backward_q.insert(v.current.var());
    }
  }
  input_var_set =
    std::unordered_set<unsigned>(input_vars.begin(), input_vars.end());
  next_cube = mgr.cube(next_vars);
  input_cube = mgr.cube(input_vars);

  std::vector<hw_bddt> conjuncts;
  for(const auto &t : transition_relation.transition_conjuncts)
    conjuncts.push_back(t);
  for(const auto &c : transition_relation.constraint_conjuncts)
    conjuncts.push_back(c);

  backward_schedule = make_schedule(conjuncts, backward_q);
  forward_schedule = make_schedule(conjuncts, forward_q);

  prepared = true;
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.currentToNext
// Lean theorems:
//   Proof/EX.lean: BddEX.currentToNext_iff
hw_bddt bdd_model_checkert::current_to_next(const hw_bddt &bdd) const
{
  return mgr.rename(bdd, rename_cur_to_next);
}

// Lean model: Impl/EX.lean: BddEX.nextToCurrent
hw_bddt bdd_model_checkert::next_to_current(const hw_bddt &bdd) const
{
  return mgr.rename(bdd, rename_next_to_cur);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.projectNext
// Lean theorems:
//   Proof/EX.lean: BddEX.projectNext_eq
hw_bddt bdd_model_checkert::project_next(const hw_bddt &bdd) const
{
  return mgr.exists(bdd, next_cube);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.projectInputs
// Lean theorems:
//   Proof/EX.lean: BddEX.projectInputs_eq
hw_bddt bdd_model_checkert::project_inputs(const hw_bddt &bdd) const
{
  if(!prepared)
    const_cast<bdd_model_checkert *>(this)->prepare();
  return mgr.exists(bdd, input_cube);
}

hw_bddt bdd_model_checkert::constraints()
{
  prepare();
  return constraint_conjunction;
}

/// Order the conjuncts greedily, such that the variables to be
/// quantified can be quantified early: pick next the conjunct that
/// allows quantifying the most variables, and, among those, the one
/// that adds the fewest variables to the support of the product.
static void order_conjuncts(
  hw_bdd_mgrt &mgr,
  std::vector<hw_bddt> &conjuncts,
  const std::unordered_set<unsigned> &quantified_vars)
{
  const std::size_t n = conjuncts.size();
  if(n <= 1 || n > 4000)
    return;

  std::vector<std::vector<unsigned>> supports(n);
  std::unordered_map<unsigned, std::size_t> occurrences;
  for(std::size_t i = 0; i < n; i++)
  {
    supports[i] = mgr.support(conjuncts[i]);
    for(auto v : supports[i])
      if(quantified_vars.count(v) != 0)
        occurrences[v]++;
  }

  std::vector<char> in_product(mgr.number_of_vars(), 0);
  std::vector<char> done(n, 0);
  std::vector<hw_bddt> result;
  result.reserve(n);

  for(std::size_t step = 0; step < n; step++)
  {
    std::size_t best = n;
    long best_score = 0;
    for(std::size_t i = 0; i < n; i++)
    {
      if(done[i])
        continue;
      long quantifiable = 0, added = 0;
      for(auto v : supports[i])
      {
        auto it = occurrences.find(v);
        if(it != occurrences.end() && it->second == 1)
          quantifiable++;
        if(!in_product[v])
          added++;
      }
      long score = quantifiable * 4 - added;
      if(best == n || score > best_score)
      {
        best = i;
        best_score = score;
      }
    }
    done[best] = 1;
    for(auto v : supports[best])
    {
      in_product[v] = 1;
      auto it = occurrences.find(v);
      if(it != occurrences.end())
        it->second--;
    }
    result.push_back(conjuncts[best]);
  }

  conjuncts.swap(result);
}

// Lean model, in lean/bdd_engine/BddEngine: the oracle
//   ImageParams.small of Impl/EarlyQuantification.lean: EarlyQuant.clusterLoop
//   (when it returns a value, it is a & b; an abandon of an enclosing
//   operation is A12)
// Lean theorems:
//   Proof/EarlyQuantification.lean: EarlyQuant.allOf_cluster
/// The conjunction of \p a and \p b if it has at most cluster_threshold
/// nodes. The conjunction of two large BDDs may be far larger than
/// either, so its computation is abandoned after a number of steps
/// proportional to the threshold.
std::optional<hw_bddt>
bdd_model_checkert::bounded_and(const hw_bddt &a, const hw_bddt &b) const
{
  const std::size_t threshold = options.cluster_threshold;
  if(a.size() > threshold || b.size() > threshold)
    return {};

  const std::size_t outer_limit = mgr.get_step_limit();
  const std::size_t start = mgr.number_of_steps();
  const std::size_t limit = start + 100 * threshold;
  mgr.set_step_limit(std::min(outer_limit, limit));

  try
  {
    hw_bddt candidate = a & b;
    mgr.set_step_limit(outer_limit);
    if(candidate.size() <= threshold)
      return candidate;
    return {};
  }
  catch(const hw_bdd_mgrt::budget_exceededt &)
  {
    mgr.set_step_limit(outer_limit);
    // the enclosing limit, if reached, abandons the enclosing operation
    if(mgr.number_of_steps() > outer_limit)
      throw;
    return {};
  }
}

// The greedy order_conjuncts is not modelled: assumption M13 (it returns a
// permutation). Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EarlyQuantification.lean: EarlyQuant.makeSchedule, cluster,
//     lastUseLoop
// Lean theorems:
//   Proof/EarlyQuantification.lean: EarlyQuant.scheduleOK_lastUse,
//     EarlyQuant.applySchedule_eq
bdd_model_checkert::schedulet bdd_model_checkert::make_schedule(
  std::vector<hw_bddt> conjuncts,
  const std::unordered_set<unsigned> &quantified_vars) const
{
  if(options.order_conjuncts)
    order_conjuncts(mgr, conjuncts, quantified_vars);

  // clustering: conjoin consecutive conjuncts while small enough
  if(options.cluster_threshold != 0 && !conjuncts.empty())
  {
    std::vector<hw_bddt> clusters;
    hw_bddt current = conjuncts.front();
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
    conjuncts.swap(clusters);
  }

  schedulet schedule;
  schedule.conjuncts = conjuncts;

  // For each conjunct, the quantified variables whose last occurrence
  // is in that conjunct. The quantified variables that occur in no
  // conjunct are quantified before the first conjunct.
  std::vector<std::vector<unsigned>> quantify_after(conjuncts.size());
  std::unordered_map<unsigned, std::size_t> last_use;

  for(std::size_t i = 0; i < conjuncts.size(); i++)
    for(auto var : mgr.support(conjuncts[i]))
      if(quantified_vars.find(var) != quantified_vars.end())
        last_use[var] = i; // later conjuncts overwrite earlier ones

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
    // quantify everything at the end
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
    schedule.cubes.push_back(mgr.cube(q));

  return schedule;
}

/// Early variable quantification as described in
/// Burch, Clarke, McMillan, Dill, Hwang:
/// "Symbolic Model Checking for Sequential Circuit Verification" (1992).
/// Computes exists quantified_vars . (first & conjuncts[0] & ...),
/// quantifying each variable immediately after the last conjunct that
/// mentions it has been conjoined.
// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EarlyQuantification.lean: EarlyQuant.applySchedule, applyLoop
// Lean theorems:
//   Proof/EarlyQuantification.lean: EarlyQuant.applySchedule_eq
//   Proof/EX.lean: BddEX.EX_eq_EXmonolithic
hw_bddt bdd_model_checkert::apply_schedule(
  const hw_bddt &first,
  const schedulet &schedule) const
{
  hw_bddt result = mgr.exists(first, schedule.cube_before);

  for(std::size_t i = 0; i < schedule.conjuncts.size(); i++)
  {
    if(options.and_exists)
      result = mgr.and_exists(result, schedule.conjuncts[i], schedule.cubes[i]);
    else
      result = mgr.exists(result & schedule.conjuncts[i], schedule.cubes[i]);

    if(result.is_false())
      break;
  }

  return result;
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EarlyQuantification.lean: EarlyQuant.conjoinAndQuantify
// Lean theorems:
//   Proof/EarlyQuantification.lean: EarlyQuant.conjoinAndQuantify_eq
hw_bddt bdd_model_checkert::conjoin_and_quantify(
  const std::vector<hw_bddt> &conjuncts,
  const std::unordered_set<unsigned> &quantified_vars) const
{
  PRECONDITION(!conjuncts.empty());
  std::vector<hw_bddt> rest(conjuncts.begin() + 1, conjuncts.end());
  auto schedule = make_schedule(rest, quantified_vars);
  return apply_schedule(conjuncts.front(), schedule);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Fixedpoint.lean: lfpFrom, gfpFrom, gfpPost
// Lean theorems:
//   Proof/Fixedpoint.lean: lfpFrom_isFixed, lfpFrom_least, gfpFrom_isFixed,
//     gfpFrom_greatest, gfpPost_isFixed, gfpPost_greatest
hw_bddt
bdd_model_checkert::fixedpoint(std::function<hw_bddt(hw_bddt)> tau, hw_bddt x)
{
  while(true)
  {
    hw_bddt image = tau(x);

    if(image.e == x.e)
      return x;

    x = image;
  }
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.EX
//   Impl/Netlist.lean: EXcode
// Lean theorems:
//   Proof/EX.lean: BddEX.EX_eq_pre
//   Proof/Netlist.lean: EXcode_eq_pre
hw_bddt bdd_model_checkert::EX(hw_bddt f)
{
  prepare();
  images++;

  f = f & constraint_conjunction;

  if(f.is_false())
    return f;

  hw_bddt p_next = current_to_next(f);

  // The result is over current-state variables only: all next-state
  // variables and the current-state copies of the inputs are
  // existentially quantified.
  return apply_schedule(p_next, backward_schedule);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.EXwithInputs
//   Impl/Liveness.lean: EXinputsCode
// Lean theorems:
//   Proof/EX.lean: BddEX.EXwithInputs_eq_pre
//   Proof/Liveness.lean: EXinputsCode_eq_pre
hw_bddt bdd_model_checkert::EX_with_inputs(hw_bddt f)
{
  prepare();

  if(!with_inputs_prepared)
  {
    // as in prepare(), but the current-state inputs are kept
    std::unordered_set<unsigned> q;
    for(const auto &v : transition_relation.variables)
      q.insert(v.next.var());

    std::vector<hw_bddt> conjuncts;
    for(const auto &t : transition_relation.transition_conjuncts)
      conjuncts.push_back(t);
    for(const auto &c : transition_relation.constraint_conjuncts)
      conjuncts.push_back(c);

    // assigned only once complete, as the construction may be abandoned
    backward_with_inputs_schedule = make_schedule(conjuncts, q);
    with_inputs_prepared = true;
  }

  images++;

  f = f & constraint_conjunction;

  if(f.is_false())
    return f;

  return apply_schedule(current_to_next(f), backward_with_inputs_schedule);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Liveness.lean: dependsOnInputs
// Lean theorems:
//   Proof/Liveness.lean: dependsOnInputs_eq_false_iff
bool bdd_model_checkert::depends_on_inputs(const hw_bddt &f)
{
  prepare();
  for(auto v : mgr.support(f))
    if(input_var_set.count(v) != 0)
      return true;
  return false;
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.postImg
//   Impl/Netlist.lean: postCode
// Lean theorems:
//   Proof/EX.lean: BddEX.postImg_eq_post, BddEX.postImg_eq_postCode
//   Proof/Netlist.lean: postCode_eq_post
hw_bddt bdd_model_checkert::post(hw_bddt f)
{
  prepare();
  images++;

  // the current-state values of the inputs are chosen by the relation
  hw_bddt f_latches = mgr.exists(f, input_cube);

  if(f_latches.is_false())
    return f_latches;

  hw_bddt image_next = apply_schedule(f_latches, forward_schedule);

  return next_to_current(image_next) & constraint_conjunction;
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.EXmonolithic
// Lean theorems:
//   Proof/EX.lean: BddEX.EXmonolithic_eq_EXcode, BddEX.EXmonolithic_eq_pre
hw_bddt bdd_model_checkert::EX_monolithic(hw_bddt f)
{
  prepare();

  for(const auto &c : transition_relation.constraint_conjuncts)
    f = f & c;

  hw_bddt p_next = current_to_next(f);

  hw_bddt conjunction = p_next;

  for(const auto &t : transition_relation.transition_conjuncts)
    conjunction = conjunction & t;

  for(const auto &c : transition_relation.constraint_conjuncts)
    conjunction = conjunction & c;

  return project_inputs(project_next(conjunction));
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Frontier.lean: backwardLfp, frontierLoop, fromSet
//   (with_inputs: the relation is designR instead of netlistR)
// Lean theorems:
//   Proof/Frontier.lean: backwardLfp_eq_EUsym, fromSet_between
hw_bddt bdd_model_checkert::backward_lfp(
  const hw_bddt &init,
  const hw_bddt &guard,
  bool with_inputs)
{
  auto ex = [this, with_inputs](const hw_bddt &x)
  { return with_inputs ? EX_with_inputs(x) : EX(x); };

  if(!options.frontier)
  {
    return fixedpoint(
      [ex, init, guard](hw_bddt x) { return x | init | (guard & ex(x)); },
      init);
  }

  hw_bddt x = init;
  hw_bddt frontier = init;

  while(!frontier.is_false())
  {
    // any set between the frontier and x has the same image, up to the
    // states already in x
    hw_bddt from = options.frontier_restrict
                     ? mgr.restrict_care(frontier, frontier | !x)
                     : frontier;
    hw_bddt image = guard & ex(from);
    frontier = image & !x;
    x = x | frontier;
  }

  return x;
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Frontier.lean: EFcode; reference Impl/ModelChecker.lean: EFsym
// Lean theorems:
//   Proof/Frontier.lean: EFcode_eq_EFsym
//   Proof/ModelChecker.lean: EFsym_eq_reach
hw_bddt bdd_model_checkert::EF(hw_bddt f)
{
  return backward_lfp(f, mgr.True());
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/ModelChecker.lean: EGsym, tauEG
// Lean theorems:
//   Proof/ModelChecker.lean: EGsym_eq_satEG
hw_bddt bdd_model_checkert::EG(hw_bddt f)
{
  return fixedpoint([this](hw_bddt x) { return x & EX(x); }, f);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Liveness.lean: EGfairCode, egStart, egLoop, EGChoices,
//     tauELstate, tauELtrans, fairInto, careStop
//   (the earlier version: Impl/ModelChecker.lean: tauEGfair, EGfairsym)
// Lean theorems:
//   Proof/LivenessEngine.lean: EGfairCode_withInputs, EGfairCode_exists_iff,
//     egHyps_state, egHyps_trans
//   Proof/Liveness.lean: egLoop_spec, egStart_agree, satEGfair_netlistR_eq,
//     satEGfair_inter_domain
//   Proof/FairEG.lean: exists_fair_path, EGfairsym_eq_satEGfair
hw_bddt bdd_model_checkert::EG_fair(
  hw_bddt f,
  const std::vector<hw_bddt> &fairness,
  const hw_bddt &care,
  const std::function<std::optional<hw_bddt>()> &reach_step)
{
  // The paths of the design are sequences of states with their inputs,
  // and the inputs of a state are those of its outgoing transition. EX
  // does not tie the two together, which matters only when f or a
  // fairness condition depends on the inputs.
  //
  // * If f does, the sets below are sets of pairs of a state and its
  //   inputs, with EX_with_inputs as the predecessor operator.
  // * If only a fairness condition does, it is a condition on the
  //   transitions, and the sets stay sets of states: the states with a
  //   fair transition into z are computed with EX_with_inputs once per
  //   iteration.
  // * Otherwise, the two coincide.
  const bool f_with_inputs = depends_on_inputs(f);
  bool fair_with_inputs = false;
  for(const auto &fair : fairness)
    fair_with_inputs = fair_with_inputs || depends_on_inputs(fair);

  const bool on_transitions =
    !f_with_inputs && fair_with_inputs && options.fair_on_transitions;
  const bool with_inputs =
    f_with_inputs || (fair_with_inputs && !on_transitions);

  auto ex = [this, with_inputs](const hw_bddt &x)
  { return with_inputs ? EX_with_inputs(x) : EX(x); };

  // Emerson-Lei: the greatest fixpoint of
  //   Z = f & AND_i EX E[f U (Z & fairness_i)]
  // or, with fair_until_within_iterate, of
  //   Z = f & AND_i EX E[Z U (Z & fairness_i)]
  // which has the same greatest fixpoint. With fairness on transitions,
  //   Z = f & AND_i E[Z U (Z & G_i)]
  // where G_i is the set of states with a transition in fairness_i
  // into Z. The iterates decrease, and the greatest fixpoint is
  // contained in each of them.
  hw_bddt z = f;

  // The work of the iterations and of the steps of reach_step so far.
  // A step gets a budget of twice the larger of the work of the
  // iterations and a minimum; when abandoned, it is charged the budget.
  std::size_t iteration_work = 0, reach_work = 0;
  bool restricted = !reach_step;

  while(true)
  {
    if(!restricted && reach_work <= iteration_work)
    {
      const std::size_t start = mgr.number_of_steps();
      const std::size_t budget =
        2 * std::max(iteration_work, std::size_t(1000000));
      const std::size_t outer_limit = mgr.get_step_limit();
      mgr.set_step_limit(std::min(outer_limit, start + budget));
      mgr.set_count_reorder_steps(true);
      try
      {
        auto reachable = reach_step();
        mgr.set_step_limit(outer_limit);
        mgr.set_count_reorder_steps(false);
        reach_work += mgr.number_of_steps() - start;
        if(reachable.has_value())
        {
          // The greatest fixpoint within the reachable states is
          // contained in z, and the iteration continues from there.
          restricted = true;
          f = f & *reachable;
          z = z & *reachable;
        }
      }
      catch(const hw_bdd_mgrt::budget_exceededt &)
      {
        mgr.set_step_limit(outer_limit);
        mgr.set_count_reorder_steps(false);
        if(mgr.number_of_steps() > outer_limit)
          throw;
        reach_work += budget;
      }
      continue;
    }

    auto iteration = [&]()
    {
      hw_bddt next = f;

      if(fairness.empty())
        next = next & ex(z);

      for(const auto &fair : fairness)
      {
        const hw_bddt &within = options.fair_until_within_iterate ? z : f;
        if(on_transitions)
        {
          hw_bddt g = mgr.and_exists(EX_with_inputs(z), fair, input_cube);
          next = next & backward_lfp(z & g, within);
        }
        else
          next = next & ex(backward_lfp(z & fair, within, with_inputs));
      }

      return next;
    };

    const std::size_t start = mgr.number_of_steps();
    hw_bddt next;

    if(restricted)
      next = iteration();
    else
    {
      // Symmetrically, an iteration that takes more than twice the work
      // of the steps of reach_step is abandoned, leaving z unchanged.
      const std::size_t budget = 2 * std::max(reach_work, std::size_t(1000000));
      const std::size_t outer_limit = mgr.get_step_limit();
      mgr.set_step_limit(std::min(outer_limit, start + budget));
      try
      {
        next = iteration();
        mgr.set_step_limit(outer_limit);
      }
      catch(const hw_bdd_mgrt::budget_exceededt &)
      {
        mgr.set_step_limit(outer_limit);
        if(mgr.number_of_steps() > outer_limit)
          throw;
        iteration_work += budget;
        continue;
      }
    }

    iteration_work += mgr.number_of_steps() - start;

    if(next.e == z.e)
      return z;

    z = next;

    if(care.is_initialized() && (z & care).is_false())
      return z;
  }
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Frontier.lean: EUcode; reference Impl/ModelChecker.lean: EUsym
// Lean theorems:
//   Proof/Frontier.lean: EUcode_eq_EUsym
//   Proof/ModelChecker.lean: EUsym_eq_euntil
hw_bddt bdd_model_checkert::EU(hw_bddt f1, hw_bddt f2)
{
  return backward_lfp(f2, f1);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/ModelChecker.lean: AUsym, tauAU
// Lean theorems:
//   Proof/ModelChecker.lean: AUsym_eq_auntil
hw_bddt bdd_model_checkert::AU(hw_bddt f1, hw_bddt f2)
{
  return fixedpoint(
    [this, f1, f2](hw_bddt x) { return x | f2 | (f1 & AX(x)); }, f2);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: deadEndsCode
//   Impl/Netlist.lean: validCode
// Lean theorems:
//   Proof/Engine.lean: deadEndsCode_eq
//   Proof/Netlist.lean: deadEnds_netlist
hw_bddt bdd_model_checkert::dead_ends()
{
  prepare();

  // The states that have at least one choice of inputs that satisfies
  // the constraints.
  hw_bddt valid = project_inputs(constraint_conjunction);

  // EX true is the set of states with a successor.
  return valid & !EX(mgr.True());
}
