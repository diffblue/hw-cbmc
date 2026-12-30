/*******************************************************************\

Module: Ranking Function Check

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Ranking Function Check

#include "ranking_function.h"

#include <util/std_expr.h>

#include <langapi/language.h>
#include <langapi/mode.h>
#include <temporal-logic/ctl.h>
#include <temporal-logic/ltl.h>
#include <temporal-logic/temporal_logic.h>
#include <trans-word-level/instantiate_word_level.h>
#include <trans-word-level/trans_trace_word_level.h>
#include <trans-word-level/unwind.h>
#include <verilog/sva_expr.h>

#include "ebmc_error.h"
#include "ebmc_solver_factory.h"
#include "property_checker.h"
#include "report_results.h"

#include <algorithm>

exprt parse_ranking_function(
  const std::string &string_to_be_parsed,
  const transition_systemt &transition_system,
  message_handlert &message_handler)
{
  auto language = get_language_from_mode(transition_system.main_symbol->mode);
  exprt expr;

  const namespacet ns{transition_system.symbol_table};

  if(language->to_expr(
       string_to_be_parsed,
       id2string(transition_system.main_symbol->module),
       expr,
       ns,
       message_handler))
  {
    throw ebmc_errort() << "failed to parse ranking function";
  }

  // needs to have some numerical type
  if(expr.type().id() != ID_signedbv && expr.type().id() != ID_unsignedbv)
    throw ebmc_errort() << "ranking function must have integral bitvector type";

  std::string expr_as_string;
  language->from_expr(expr, expr_as_string, ns);
  messaget message(message_handler);
  message.debug() << "Ranking function: " << expr_as_string << messaget::eom;
  message.debug() << "Mode: " << transition_system.main_symbol->mode
                  << messaget::eom;

  return expr;
}

ebmc_propertiest::propertyt &find_property(ebmc_propertiest &properties)
{
  // Assumptions are not checked; they constrain the paths.
  const auto is_candidate = [](const ebmc_propertiest::propertyt &p)
  { return !p.is_disabled() && !p.is_assumed(); };

  std::size_t count = 0;
  for(auto &p : properties.properties)
  {
    if(is_candidate(p))
      count++;
  }

  if(count == 0)
    throw ebmc_errort() << "no property given";

  if(count >= 2)
    throw ebmc_errort() << "multiple properties are given -- please pick one";

  for(auto &p : properties.properties)
  {
    if(is_candidate(p))
      return p;
  }

  UNREACHABLE;
}

/// \return q if \p expr is an invariant assumption 'always q' or 'G q'
/// with a state predicate q
static std::optional<exprt> invariant_assumption(const exprt &expr)
{
  if(expr.id() == ID_sva_always || expr.id() == ID_G)
  {
    auto &q = to_unary_expr(expr).op();
    if(!has_temporal_operator(q))
      return q;
  }

  return {};
}

/// \return q if \p expr is a fairness assumption 'always s_eventually q'
/// or 'G F q' with a state predicate q
static std::optional<exprt> fairness_assumption(const exprt &expr)
{
  if(expr.id() == ID_sva_always || expr.id() == ID_G)
  {
    auto &op = to_unary_expr(expr).op();
    if(op.id() == ID_sva_s_eventually || op.id() == ID_F)
    {
      auto &q = to_unary_expr(op).op();
      if(!has_temporal_operator(q))
        return q;
    }
  }

  return {};
}

// Lean model, in lean/ranking_function/RankingFunction:
//   Impl/Assumptions.lean: invariants, fairnessConditions
//   Impl/Engine.lean: rankingCheck, engine
// Lean theorems:
//   Proof/Engine.lean: engine_sound, engine_sound_AF,
//     rankingCheck_inconclusive_iff
int do_ranking_function(
  const transition_systemt &transition_system,
  const cmdlinet &cmdline,
  message_handlert &message_handler)
{
  // parse the ranking function
  if(!cmdline.isset("ranking-function"))
    throw ebmc_errort() << "no candidate ranking function given";

  const auto ranking_function = parse_ranking_function(
    cmdline.get_value("ranking-function"), transition_system, message_handler);

  // find the property
  auto properties = ebmc_propertiest::from_command_line(
    cmdline, transition_system, message_handler);

  auto &property = find_property(properties);

  // Collect the assumptions. Ignoring an assumption is sound, as the
  // check never refutes: a ranking function that is valid on more paths
  // remains valid on fewer.
  exprt::operandst invariants, fairness_conditions;

  for(auto &p : properties.properties)
  {
    if(!p.is_assumed())
      continue;

    if(auto q = fairness_assumption(p.normalized_expr))
      fairness_conditions.push_back(*q);
    else if(auto q = invariant_assumption(p.normalized_expr))
      invariants.push_back(*q);
    else
      p.unsupported("assumption not supported by ranking function check");
  }

  auto solver_factory = ebmc_solver_factory(cmdline);

  auto result = is_ranking_function(
    transition_system,
    property.normalized_expr,
    ranking_function,
    invariants,
    fairness_conditions,
    solver_factory,
    message_handler);

  property.witness_trace = std::move(result.second);

  if(result.first.is_true())
  {
    property.proved();
  }
  else
  {
    property.inconclusive();
  }

  const namespacet ns(transition_system.symbol_table);
  property_checker_resultt checker_result{properties};
  report_results(cmdline, false, checker_result, ns, message_handler);
  return checker_result.exit_code();
}

std::pair<tvt, std::optional<trans_tracet>> is_ranking_function(
  const transition_systemt &transition_system,
  const exprt &property,
  const exprt &ranking_function,
  const ebmc_solver_factoryt &solver_factory,
  message_handlert &message_handler)
{
  return is_ranking_function(
    transition_system,
    property,
    ranking_function,
    {},
    {},
    solver_factory,
    message_handler);
}

/// Renames all symbols in \p expr, to obtain a copy of the design that is
/// independent of the original. Copy 0 is the original.
static exprt rename_copy(exprt expr, std::size_t copy)
{
  if(copy == 0)
    return expr;

  const auto suffix = "#" + std::to_string(copy);

  expr.visit_pre(
    [&suffix](exprt &node)
    {
      if(
        node.id() == ID_symbol || node.id() == ID_next_symbol ||
        node.id() == ID_nondet_symbol)
      {
        node.set(ID_identifier, id2string(node.get(ID_identifier)) + suffix);
      }
    });

  return expr;
}

// Lean model, in lean/ranking_function/RankingFunction:
//   Impl/Query.lean: Step, QueryCex, QueryUnsat
// Lean theorems:
//   Proof/Ranking.lean: ranking_sound, ranking_sound_AF,
//     queryUnsat_of_nil, queryUnsat_of_mem
std::pair<tvt, std::optional<trans_tracet>> is_ranking_function(
  const transition_systemt &transition_system,
  const exprt &property,
  const exprt &ranking_function,
  const exprt::operandst &invariants,
  const exprt::operandst &fairness_conditions,
  const ebmc_solver_factoryt &solver_factory,
  message_handlert &message_handler)
{
  const namespacet ns{transition_system.symbol_table};
  auto solver_wrapper = solver_factory(ns, message_handler);
  auto &solver = solver_wrapper.decision_procedure();

  const auto p = [&property]() -> exprt
  {
    if(property.id() == ID_AF)
    {
      return to_AF_expr(property).op();
    }
    else if(
      property.id() == ID_sva_always &&
      to_unary_expr(property).op().id() == ID_sva_s_eventually)
    {
      return to_sva_s_eventually_expr(to_sva_always_expr(property).op()).op();
    }
    else
    {
      throw ebmc_errort()
        << "unsupported property - only SVA s_eventually or AF implemented";
    }
  }();

  // AF p holds if, for every transition from timeframe 0 to 1,
  // a) p holds in timeframe 0, or
  // b) p holds in timeframe 1, or
  // c) the ranking function decreases from timeframe 0 to 1.
  //
  // With fairness conditions q_1, ..., q_n, c) is replaced by
  // c') the ranking function does not increase, and for every value v of
  //     the ranking function there is a q_i such that the ranking function
  //     decreases on all transitions from a state with value v in which
  //     q_i holds.
  // On a path on which p never holds, the ranking function never increases,
  // and thus eventually remains at some value v. This contradicts that the
  // q_i for v holds infinitely often.
  //
  // To refute c'), we need one transition for each q_i, all from states
  // with the same value v. We hence use one copy of the design per fairness
  // condition. A transition on which the ranking function increases
  // refutes c') on its own; the other copies can then do the same
  // transition.
  const std::size_t number_of_copies =
    std::max<std::size_t>(fairness_conditions.size(), 1);

  // *no* initial state, two time frames
  word_level_unwind_optionst unwind_options;
  unwind_options.add_initial_state = false;

  const exprt r_at_0 = instantiate(ranking_function, 0, 2);
  const exprt r_at_1 = instantiate(ranking_function, 1, 2);

  // the conjuncts of 'no fairness condition enforces a decrease'
  exprt::operandst no_decrease;

  for(std::size_t copy = 0; copy < number_of_copies; copy++)
  {
    unwind(
      to_trans_expr(rename_copy(transition_system.trans_expr, copy)),
      message_handler,
      solver,
      2,
      ns,
      unwind_options);

    // The invariant assumptions hold in both timeframes.
    for(auto &invariant : invariants)
    {
      const exprt invariant_copy = rename_copy(invariant, copy);
      solver.set_to_true(instantiate(invariant_copy, 0, 2));
      solver.set_to_true(instantiate(invariant_copy, 1, 2));
    }

    const exprt p_copy = rename_copy(p, copy);
    solver.set_to_false(instantiate(p_copy, 0, 2));
    solver.set_to_false(instantiate(p_copy, 1, 2));

    const exprt r_copy = rename_copy(ranking_function, copy);
    const exprt r_copy_at_0 = instantiate(r_copy, 0, 2);
    const exprt r_copy_at_1 = instantiate(r_copy, 1, 2);

    // all copies start with the same value of the ranking function
    if(copy != 0)
      no_decrease.push_back(equal_exprt{r_copy_at_0, r_at_0});

    if(!fairness_conditions.empty())
    {
      no_decrease.push_back(
        instantiate(rename_copy(fairness_conditions[copy], copy), 0, 2));
    }

    no_decrease.push_back(not_exprt{less_than_exprt{r_copy_at_1, r_copy_at_0}});
  }

  solver.set_to_true(
    or_exprt{less_than_exprt{r_at_0, r_at_1}, conjunction(no_decrease)});

  decision_proceduret::resultt dec_result = solver();

  messaget message(message_handler);

  switch(dec_result)
  {
  case decision_proceduret::resultt::D_SATISFIABLE:
    message.result()
      << "SAT: inductive proof failed, ranking function check is inconclusive"
      << messaget::eom;

    {
      // With multiple fairness conditions, this is the transition for the
      // first one.
      exprt::operandst timeframe_handles{true_exprt(), false_exprt()};

      auto witness_trace = compute_trans_trace(
        timeframe_handles,
        solver,
        2, // number of timeframes
        ns,
        transition_system.main_symbol->name);

      return {tvt::unknown(), witness_trace};
    }

  case decision_proceduret::resultt::D_UNSATISFIABLE:
    message.result()
      << "UNSAT: inductive proof successful, function is a ranking function"
      << messaget::eom;
    return {tvt(true), std::nullopt};

  case decision_proceduret::resultt::D_ERROR:
    throw ebmc_errort() << "Error from decision procedure";

  default:
    throw ebmc_errort() << "Unexpected result from decision procedure";
  }
}
