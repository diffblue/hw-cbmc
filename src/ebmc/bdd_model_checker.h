/*******************************************************************\

Module: BDD-based CTL Model Checker

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_EBMC_BDD_MODEL_CHECKER_H
#define CPROVER_EBMC_BDD_MODEL_CHECKER_H

#include "hw_bdd.h"

#include <cstddef>
#include <functional>
#include <optional>
#include <unordered_set>
#include <vector>

/// Represents a transition relation for BDD-based model checking.
/// Contains the current/next BDD variable pairs and the conjuncts
/// that define the transition relation and state constraints.
struct bdd_transition_relationt
{
  struct variable_pairt
  {
    hw_bddt current;
    hw_bddt next;
    bool is_input = false;
  };

  std::vector<variable_pairt> variables;
  std::vector<hw_bddt> transition_conjuncts;
  std::vector<hw_bddt> constraint_conjuncts;
};

/// The optimisations of the image computation, each of which can be
/// switched off separately, for measurement.
struct bdd_optionst
{
  /// quantify each variable after the last conjunct that mentions it
  bool early_quantification = true;
  /// conjoin and quantify in one pass (relational product)
  bool and_exists = true;
  /// merge transition conjuncts into clusters of up to this many nodes;
  /// 0 disables clustering
  std::size_t cluster_threshold = 5000;
  /// order the conjuncts before clustering so that variables can be
  /// quantified early
  bool order_conjuncts = true;
  /// in the least fixed points, take the image of the new states only
  bool frontier = true;
  /// simplify the frontier with the reached states as don't-cares
  bool frontier_restrict = true;
  /// in the fair EG, compute the until within the current iterate
  /// instead of within f
  bool fair_until_within_iterate = true;
  /// in the fair EG, treat fairness conditions that depend on the inputs
  /// as conditions on the transitions
  bool fair_on_transitions = true;
};

/// BDD-based CTL model checking.
/// Provides functions for each CTL operator, computing the set of
/// states (as a BDD) that satisfies the given formula.
class bdd_model_checkert
{
public:
  bdd_model_checkert(
    hw_bdd_mgrt &,
    const bdd_transition_relationt &,
    const bdd_optionst & = bdd_optionst());

  // CTL operators
  hw_bddt EX(hw_bddt);
  hw_bddt EX_monolithic(hw_bddt);
  hw_bddt EF(hw_bddt);
  hw_bddt EG(hw_bddt);

  /// Emerson-Lei fair EG: the states with a path along which \p f holds
  /// globally, and each of the \p fairness sets holds infinitely often.
  /// The iteration stops early once the iterate has no state in \p care;
  /// the result then agrees with the fair EG on \p care only.
  ///
  /// If given, \p reach_step computes a forward-closed superset of
  /// \p care, typically the reachable states, a step at a time: each
  /// call either completes a step, and returns the set once complete, or
  /// is abandoned by the step limit, leaving its state unchanged. The
  /// steps are interleaved with the iterations, with similar work for
  /// both; once the set is complete, the iteration continues within it.
  /// The result then agrees with the fair EG on that set.
  hw_bddt EG_fair(
    hw_bddt f,
    const std::vector<hw_bddt> &fairness,
    const hw_bddt &care = hw_bddt(),
    const std::function<std::optional<hw_bddt>()> &reach_step = nullptr);
  hw_bddt EU(hw_bddt, hw_bddt);
  hw_bddt AU(hw_bddt, hw_bddt);

  /// The image: the successors of the states in \p f, under the relation
  /// that EX is the pre-image of. The current-state values of the inputs
  /// in \p f are ignored, as EX ignores them.
  hw_bddt post(hw_bddt f);

  /// The states that satisfy the in-state constraints (for some value of
  /// the inputs) but have no successor, i.e., that violate the
  /// left-totality (seriality) of the transition relation.
  /// These states need not be reachable from the initial states; the
  /// caller must intersect with the reachable states if that matters.
  /// The result is over the current-state variables of the latches.
  hw_bddt dead_ends();

  /// the conjunction of the in-state constraints
  hw_bddt constraints();

  /// quantify the current-state input variables
  hw_bddt project_inputs(const hw_bddt &) const;

  // Lean model, in lean/bdd_engine/BddEngine:
  //   Impl/ModelChecker.lean: AXsym, AFsym, AGsym, ERsym, ARsym
  // Lean theorems:
  //   Proof/ModelChecker.lean: AXsym_eq_preAll
  //   Proof/CTL.lean: satAF_eq, satAG_eq, satER_eq, satAR_eq

  // clang-format off
  hw_bddt AX(hw_bddt f) { return !EX(!f); }
  hw_bddt AF(hw_bddt f) { return !EG(!f); }
  hw_bddt AG(hw_bddt f) { return !EF(!f); }
  hw_bddt ER(hw_bddt f1, hw_bddt f2) { return !AU(!f1, !f2); }
  hw_bddt AR(hw_bddt f1, hw_bddt f2) { return !EU(!f1, !f2); }
  // clang-format on

  std::size_t number_of_images() const
  {
    return images;
  }

protected:
  hw_bdd_mgrt &mgr;
  const bdd_transition_relationt &transition_relation;
  const bdd_optionst options;

  hw_bddt current_to_next(const hw_bddt &) const;
  hw_bddt next_to_current(const hw_bddt &) const;
  hw_bddt project_next(const hw_bddt &) const;

  /// A schedule for early quantification: the conjuncts, and for each
  /// conjunct the cube of the variables to quantify after it.
  struct schedulet
  {
    std::vector<hw_bddt> conjuncts;
    std::vector<hw_bddt> cubes;
    /// the quantified variables that occur in no conjunct
    hw_bddt cube_before;
  };

  std::optional<hw_bddt> bounded_and(const hw_bddt &, const hw_bddt &) const;

  schedulet make_schedule(
    std::vector<hw_bddt> conjuncts,
    const std::unordered_set<unsigned> &quantified_vars) const;

  /// exists cube_before . exists ... (first & conjuncts[0]) ...
  hw_bddt apply_schedule(const hw_bddt &first, const schedulet &) const;

  hw_bddt conjoin_and_quantify(
    const std::vector<hw_bddt> &conjuncts,
    const std::unordered_set<unsigned> &quantified_vars) const;

  hw_bddt fixedpoint(std::function<hw_bddt(hw_bddt)>, hw_bddt);

  /// The least fixed point of x = init | EX(x) & guard, computed with the
  /// image of the new states only, which is the same as the fixed point of
  /// x | init | (guard & EX(x)) since EX distributes over union.
  /// With \p with_inputs, EX is EX_with_inputs.
  hw_bddt backward_lfp(
    const hw_bddt &init,
    const hw_bddt &guard,
    bool with_inputs = false);

  /// The predecessors of \p f as pairs of a state and the inputs that
  /// take it into \p f; unlike EX, the current-state inputs are not
  /// quantified. This is the relation of the design (designR in the Lean
  /// model), whereas EX lets a state take the transitions of any state
  /// that differs from it in its inputs only (netlistR).
  hw_bddt EX_with_inputs(hw_bddt f);

  /// whether \p f depends on a current-state input variable
  bool depends_on_inputs(const hw_bddt &f);

  bool with_inputs_prepared = false;
  schedulet backward_with_inputs_schedule;
  std::unordered_set<unsigned> input_var_set;

  void prepare();
  bool prepared = false;
  unsigned rename_cur_to_next = 0, rename_next_to_cur = 0;
  schedulet backward_schedule, forward_schedule;
  hw_bddt constraint_conjunction;
  hw_bddt next_cube, input_cube;
  std::size_t images = 0;
};

#endif // CPROVER_EBMC_BDD_MODEL_CHECKER_H
