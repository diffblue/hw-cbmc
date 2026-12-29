/*******************************************************************\

Module: BDD-based CTL Model Checker

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "bdd_model_checker.h"

#include <util/invariant.h>

#include <unordered_map>
#include <unordered_set>

bdd_model_checkert::bdd_model_checkert(
  const bdd_transition_relationt &_transition_relation)
  : transition_relation(_transition_relation)
{
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.currentToNext
// Lean theorems:
//   Proof/EX.lean: BddEX.currentToNext_iff
mini_bddt bdd_model_checkert::current_to_next(const mini_bddt &bdd) const
{
  // Map the current-state variables to their next-state partners.
  std::unordered_map<unsigned, unsigned> var_map;

  for(const auto &v : transition_relation.variables)
    var_map.emplace(v.current.var(), v.next.var());

  mini_bdd_mgrt *mgr = bdd.node->mgr;

  // Relabel the BDD in a single memoized pass. This replaces one
  // substitute() call per variable, each of which traverses the BDD
  // twice (plus apply operations), by one traversal in total.
  //
  // The relabeling preserves the variable ordering as long as only
  // current-state variables occur in 'bdd', which is the case for the
  // state sets the model checker operates on: the current->next
  // mapping is strictly order-preserving, both for the engine's
  // interleaved current/next ordering and for separated orderings.
  // Should a variable occur for which the mapping breaks the ordering,
  // we fall back to the apply-based implementation below, which is
  // valid for any BDD.
  bool ordering_ok = true;
  std::unordered_map<unsigned, mini_bddt> memo;

  auto relabel = [&](auto &&self, const mini_bddt &f) -> mini_bddt
  {
    if(f.is_constant())
      return f;

    auto memo_it = memo.find(f.node_number());
    if(memo_it != memo.end())
      return memo_it->second;

    auto var_it = var_map.find(f.var());
    const unsigned new_var = var_it == var_map.end() ? f.var() : var_it->second;

    mini_bddt low = self(self, f.low());
    mini_bddt high = self(self, f.high());

    if(!ordering_ok)
      return f;

    // mini_bdd_mgrt::mk requires the children to be below the node.
    if(low.var() <= new_var || high.var() <= new_var)
    {
      ordering_ok = false;
      return f;
    }

    mini_bddt result = mgr->mk(new_var, low, high);
    memo.emplace(f.node_number(), result);
    return result;
  };

  mini_bddt result = relabel(relabel, bdd);

  if(!ordering_ok)
  {
    result = bdd;

    for(const auto &v : transition_relation.variables)
      result = substitute(result, v.current.var(), v.next);
  }

  return result;
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.projectNext
// Lean theorems:
//   Proof/EX.lean: BddEX.projectNext_eq
mini_bddt bdd_model_checkert::project_next(const mini_bddt &bdd) const
{
  mini_bddt tmp = bdd;

  for(const auto &v : transition_relation.variables)
    tmp = exists(tmp, v.next.var());

  return tmp;
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.projectInputs
// Lean theorems:
//   Proof/EX.lean: BddEX.projectInputs_eq
mini_bddt bdd_model_checkert::project_inputs(const mini_bddt &bdd) const
{
  mini_bddt tmp = bdd;

  for(const auto &v : transition_relation.variables)
    if(v.is_input)
      tmp = exists(tmp, v.current.var());

  return tmp;
}

// Not modelled in Lean: assumption M3 in lean/bdd_engine/README.md.
/// Collect the set of BDD variable indices appearing in a BDD.
/// The visited set must be keyed on node numbers, not variable indices:
/// two distinct nodes may carry the same variable but have different
/// subgraphs, and skipping one of them would under-approximate the support.
static void support(
  const mini_bddt &bdd,
  std::unordered_set<unsigned> &visited,
  std::unordered_set<unsigned> &vars)
{
  if(bdd.is_constant())
    return;
  if(!visited.insert(bdd.node_number()).second)
    return; // already visited
  vars.insert(bdd.var());
  support(bdd.low(), visited, vars);
  support(bdd.high(), visited, vars);
}

static std::unordered_set<unsigned> support(const mini_bddt &bdd)
{
  std::unordered_set<unsigned> visited, vars;
  support(bdd, visited, vars);
  return vars;
}

/// Early variable quantification as described in
/// Burch, Clarke, McMillan, Dill, Hwang:
/// "Symbolic Model Checking for Sequential Circuit Verification" (1992).
/// Computes ∃ quantified_vars. (conjuncts[0] & ... & conjuncts[n-1]).
/// Instead of building the monolithic conjunction and then quantifying,
/// we interleave conjunction and quantification: a variable is
/// quantified out immediately after the last conjunct that mentions it
/// has been conjoined. This can reduce intermediate BDD sizes from
/// exponential to polynomial.
// The computation of last_use is not modelled; see BddEX.LastUseOK.
// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EarlyQuantification.lean: EarlyQuant.conjoinAndQuantify
// Lean theorems:
//   Proof/EarlyQuantification.lean: EarlyQuant.conjoinAndQuantify_eq
//   Proof/EX.lean: BddEX.EX_eq_EXmonolithic
mini_bddt bdd_model_checkert::conjoin_and_quantify(
  const std::vector<mini_bddt> &conjuncts,
  const std::unordered_set<unsigned> &quantified_vars) const
{
  PRECONDITION(!conjuncts.empty());

  // For each conjunct, the quantified variables whose last occurrence
  // is in that conjunct. Variables that occur in no conjunct need not
  // be quantified at all.
  std::vector<std::vector<unsigned>> quantify_after(conjuncts.size());

  {
    std::unordered_map<unsigned, std::size_t> last_use;

    for(std::size_t i = 0; i < conjuncts.size(); i++)
      for(auto var : support(conjuncts[i]))
        if(quantified_vars.find(var) != quantified_vars.end())
          last_use[var] = i; // later conjuncts overwrite earlier ones

    for(const auto &[var, i] : last_use)
      quantify_after[i].push_back(var);
  }

  mini_bddt result = conjuncts.front();

  for(std::size_t i = 0; i < conjuncts.size(); i++)
  {
    if(i != 0)
      result = result & conjuncts[i];

    for(auto var : quantify_after[i])
      result = exists(result, var);
  }

  return result;
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Fixedpoint.lean: lfpFrom, gfpFrom, gfpPost
// Lean theorems:
//   Proof/Fixedpoint.lean: lfpFrom_isFixed, lfpFrom_least, gfpFrom_isFixed,
//     gfpFrom_greatest, gfpPost_isFixed, gfpPost_greatest
mini_bddt bdd_model_checkert::fixedpoint(
  std::function<mini_bddt(mini_bddt)> tau,
  mini_bddt x)
{
  while(true)
  {
    mini_bddt image = tau(x);

    if((image == x).is_true())
      return x;

    x = image;
  }
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.EX, BddEX.EXon (with on_transition)
//   Impl/Netlist.lean: EXcode
//   Impl/Liveness.lean: EXonCode (with on_transition)
// Lean theorems:
//   Proof/EX.lean: BddEX.EX_eq_pre, BddEX.EXon_eq_projInputs
//   Proof/Netlist.lean: EXcode_eq_pre
//   Proof/Liveness.lean: EXonCode_nil, fairInto_eq_EXonCode
mini_bddt
bdd_model_checkert::EX(mini_bddt f, const std::vector<mini_bddt> &on_transition)
{
  for(const auto &c : transition_relation.constraint_conjuncts)
    f = f & c;

  mini_bddt p_next = current_to_next(f);

  // Collect all conjuncts for early quantification.
  std::vector<mini_bddt> conjuncts;
  conjuncts.reserve(
    1 + transition_relation.transition_conjuncts.size() +
    transition_relation.constraint_conjuncts.size() + on_transition.size());

  conjuncts.push_back(p_next);

  for(const auto &t : transition_relation.transition_conjuncts)
    conjuncts.push_back(t);

  // Conditions on the transition: they are over current-state variables
  // only, and so they are evaluated before the inputs are quantified.
  for(const auto &c : on_transition)
    conjuncts.push_back(c);

  for(const auto &c : transition_relation.constraint_conjuncts)
    conjuncts.push_back(c);

  // The result is over current-state variables only: all next-state
  // variables and the current-state copies of the inputs are
  // existentially quantified.
  std::unordered_set<unsigned> quantified_vars;
  for(const auto &v : transition_relation.variables)
  {
    quantified_vars.insert(v.next.var());
    if(v.is_input)
      quantified_vars.insert(v.current.var());
  }

  return conjoin_and_quantify(conjuncts, quantified_vars);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Liveness.lean: dependsOnInputs
// Lean theorems:
//   Proof/Liveness.lean: dependsOnInputs_eq_false_iff,
//     BddEX.toNetlist_inputInv_iff
bool bdd_model_checkert::depends_on_inputs(const mini_bddt &f) const
{
  const auto vars = support(f);
  for(const auto &v : transition_relation.variables)
    if(v.is_input && vars.find(v.current.var()) != vars.end())
      return true;
  return false;
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/EX.lean: BddEX.EXmonolithic
// Lean theorems:
//   Proof/EX.lean: BddEX.EXmonolithic_eq_EXcode, BddEX.EXmonolithic_eq_pre
mini_bddt bdd_model_checkert::EX_monolithic(mini_bddt f)
{
  for(const auto &c : transition_relation.constraint_conjuncts)
    f = f & c;

  mini_bddt p_next = current_to_next(f);

  mini_bddt conjunction = p_next;

  for(const auto &t : transition_relation.transition_conjuncts)
    conjunction = conjunction & t;

  for(const auto &c : transition_relation.constraint_conjuncts)
    conjunction = conjunction & c;

  return project_inputs(project_next(conjunction));
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/ModelChecker.lean: EFsym, tauEF
// Lean theorems:
//   Proof/ModelChecker.lean: EFsym_eq_reach
mini_bddt bdd_model_checkert::EF(mini_bddt f)
{
  return fixedpoint([this](mini_bddt x) { return x | EX(x); }, f);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/ModelChecker.lean: EGsym, tauEG
// Lean theorems:
//   Proof/ModelChecker.lean: EGsym_eq_satEG
mini_bddt bdd_model_checkert::EG(mini_bddt f)
{
  return fixedpoint([this](mini_bddt x) { return x & EX(x); }, f);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Liveness.lean: EGfairCode, tauEGfairTrans, fairInto
//   Impl/ModelChecker.lean: tauEGfair, EGfairsym
//   Impl/Fixedpoint.lean: gfpPost
// Lean theorems:
//   Proof/Liveness.lean: EGfairCode_eq_projInputs, EGfairCode_trans,
//     EGfairCode_inputFree, gfpPost_tauEGfairTrans, satEGfair_netlistR_eq
//   Proof/FairEG.lean: EGfairsym_eq_satEGfair, exists_fair_path
//   Proof/Fixedpoint.lean: gfpPost_isFixed, gfpPost_greatest, gfpPost_inv
mini_bddt
bdd_model_checkert::EG_fair(mini_bddt f, const std::vector<mini_bddt> &fairness)
{
  // The paths of the design are sequences of states with their inputs,
  // and the inputs of a state are those of the transition it takes. EX
  // does not tie the two together. This matters when a fairness
  // condition depends on the inputs: it is then a condition on the
  // transitions. The callers pass an f that does not depend on the
  // inputs.
  PRECONDITION(!depends_on_inputs(f));

  if(fairness.empty())
    return EG(f);

  bool fair_with_inputs = false;
  for(const auto &fair : fairness)
    fair_with_inputs = fair_with_inputs || depends_on_inputs(fair);

  if(fair_with_inputs)
  {
    // Emerson-Lei with fairness on transitions:
    //   Z = f & AND_i E[f U (Z & G_i)]
    // where G_i is the set of states with a transition in fairness_i
    // into Z.
    return fixedpoint(
      [this, f, &fairness](mini_bddt z)
      {
        mini_bddt result = f;

        for(const auto &fair : fairness)
        {
          mini_bddt g = EX(z, {fair});
          result = result & EU(f, z & g);
        }

        return result;
      },
      f);
  }

  // Emerson-Lei: the greatest fixpoint of
  //   Z = f & AND_i EX E[f U (Z & fairness_i)]
  return fixedpoint(
    [this, f, &fairness](mini_bddt z)
    {
      mini_bddt result = f;

      for(const auto &fair : fairness)
        result = result & EX(EU(f, z & fair));

      return result;
    },
    f);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/ModelChecker.lean: EUsym, tauEU
// Lean theorems:
//   Proof/ModelChecker.lean: EUsym_eq_euntil
mini_bddt bdd_model_checkert::EU(mini_bddt f1, mini_bddt f2)
{
  return fixedpoint(
    [this, f1, f2](mini_bddt x) { return x | f2 | (f1 & EX(x)); }, f2);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/ModelChecker.lean: AUsym, tauAU
// Lean theorems:
//   Proof/ModelChecker.lean: AUsym_eq_auntil
mini_bddt bdd_model_checkert::AU(mini_bddt f1, mini_bddt f2)
{
  return fixedpoint(
    [this, f1, f2](mini_bddt x) { return x | f2 | (f1 & AX(x)); }, f2);
}

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: deadEndsCode
//   Impl/Netlist.lean: validCode
// Lean theorems:
//   Proof/Engine.lean: deadEndsCode_eq
//   Proof/Netlist.lean: deadEnds_netlist
mini_bddt bdd_model_checkert::dead_ends(const mini_bdd_mgrt &mgr)
{
  // The states that have at least one choice of inputs that satisfies
  // the constraints.
  mini_bddt valid = mgr.True();

  for(const auto &c : transition_relation.constraint_conjuncts)
    valid = valid & c;

  valid = project_inputs(valid);

  // EX true is the set of states with a successor.
  return valid & !EX(mgr.True());
}
