/*******************************************************************\

Module: BDD-based CTL Model Checker

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_EBMC_BDD_MODEL_CHECKER_H
#define CPROVER_EBMC_BDD_MODEL_CHECKER_H

#include <solvers/bdd/miniBDD/miniBDD.h>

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
    mini_bddt current;
    mini_bddt next;
    bool is_input = false;

    /// A nondeterministic choice rather than an input of the state:
    /// EX quantifies the current-state copy of such a variable, but not
    /// that of an input, whose value is part of the state.
    bool is_choice = false;
  };

  std::vector<variable_pairt> variables;
  std::vector<mini_bddt> transition_conjuncts;
  std::vector<mini_bddt> constraint_conjuncts;
};

/// BDD-based CTL model checking.
/// Provides functions for each CTL operator, computing the set of
/// states (as a BDD) that satisfies the given formula.
class bdd_model_checkert
{
public:
  explicit bdd_model_checkert(const bdd_transition_relationt &);

  // CTL operators
  mini_bddt EX(mini_bddt, std::optional<mini_bddt> guard = {});

  /// The states with a transition into \p f that satisfies \p guard,
  /// which is over the current state and the inputs.
  mini_bddt EX_monolithic(mini_bddt);
  mini_bddt EF(mini_bddt);
  mini_bddt EG(mini_bddt);

  /// Emerson-Lei fair EG: the states with a path along which \p f holds
  /// globally, and each of the \p fairness sets holds infinitely often.
  /// The fairness sets are over the current state and the inputs, and
  /// are satisfied by the transitions of the path.
  mini_bddt EG_fair(mini_bddt f, const std::vector<mini_bddt> &fairness);
  mini_bddt EU(mini_bddt, mini_bddt);
  mini_bddt AU(mini_bddt, mini_bddt);

  /// The states that satisfy the in-state constraints (for some value of
  /// the inputs) but have no successor, i.e., that violate the
  /// left-totality (seriality) of the transition relation.
  /// These states need not be reachable from the initial states; the
  /// caller must intersect with the reachable states if that matters.
  /// The result is over the current-state variables of the latches.
  mini_bddt dead_ends(const mini_bdd_mgrt &);

  // clang-format off
  mini_bddt AX(mini_bddt f) { return !EX(!f); }
  mini_bddt AF(mini_bddt f) { return !EG(!f); }
  mini_bddt AG(mini_bddt f) { return !EF(!f); }
  mini_bddt ER(mini_bddt f1, mini_bddt f2) { return !AU(!f1, !f2); }
  mini_bddt AR(mini_bddt f1, mini_bddt f2) { return !EU(!f1, !f2); }
  // clang-format on

protected:
  const bdd_transition_relationt &transition_relation;

  mini_bddt current_to_next(const mini_bddt &) const;
  mini_bddt project_inputs(const mini_bddt &) const;
  mini_bddt project_next(const mini_bddt &) const;
  mini_bddt conjoin_and_quantify(
    const std::vector<mini_bddt> &conjuncts,
    const std::unordered_set<unsigned> &quantified_vars) const;
  mini_bddt fixedpoint(std::function<mini_bddt(mini_bddt)>, mini_bddt);
};

#endif // CPROVER_EBMC_BDD_MODEL_CHECKER_H
