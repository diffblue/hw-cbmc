/*******************************************************************\

Module: Bounded Model Checking

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "bmc.h"

#include <solvers/prop/literal_expr.h>
#include <trans-word-level/cone_of_influence.h>
#include <trans-word-level/instantiate_word_level.h>
#include <trans-word-level/lasso.h>
#include <trans-word-level/property.h>
#include <trans-word-level/trans_trace_word_level.h>
#include <trans-word-level/unwind.h>

#include "dead_end_check.h"
#include "ebmc_error.h"

#include <chrono>
#include <fstream>
#include <optional>

void bmc_with_assumptions(
  std::size_t bound,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  decision_proceduret &solver,
  message_handlert &message_handler)
{
  messaget message(message_handler);
  const namespacet ns(transition_system.symbol_table);

  // Use assumptions to check the properties separately

  for(auto &property : properties.properties)
  {
    if(property.is_disabled() || property.is_failure() || property.is_assumed())
    {
      continue;
    }

    message.status() << "Checking " << property.name << messaget::eom;

    auto assumption = not_exprt{conjunction(property.timeframe_handles)};

    decision_proceduret::resultt dec_result = solver(assumption);

    switch(dec_result)
    {
    case decision_proceduret::resultt::D_SATISFIABLE:
      if(property.is_exists_path())
      {
        property.proved();
        message.result() << "SAT: path found" << messaget::eom;
      }
      else // universal path property
      {
        property.refuted();
        message.result() << "SAT: counterexample found" << messaget::eom;
      }

      property.witness_trace = compute_trans_trace(
        property.timeframe_handles,
        solver,
        bound + 1,
        ns,
        transition_system.main_symbol->name);
      break;

    case decision_proceduret::resultt::D_UNSATISFIABLE:
      if(property.is_exists_path())
      {
        message.result() << "UNSAT: No path found within bound"
                         << messaget::eom;
        property.refuted_with_bound(bound);
      }
      else // universal path property
      {
        message.result() << "UNSAT: No counterexample found within bound"
                         << messaget::eom;
        property.proved_with_bound(bound);
      }
      break;

    case decision_proceduret::resultt::D_ERROR:
      message.error() << "Error from decision procedure" << messaget::eom;
      property.failure();
      break;

    default:
      property.failure();
      throw ebmc_errort() << "Unexpected result from decision procedure";
    }
  }
}

/// VMCAI 2009 Query-driven program testing,
/// "iterative constraint strengthening"
void bmc_with_iterative_constraint_strengthening(
  std::size_t bound,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  decision_proceduret &solver,
  message_handlert &message_handler)
{
  messaget message(message_handler);
  const namespacet ns(transition_system.symbol_table);

  auto trace_found = [&solver](const ebmc_propertiest::propertyt &property)
  {
    for(auto &h : property.timeframe_handles)
      if(solver.get(h) == false)
        return true;
    return false;
  };

  while(true)
  {
    // At least one of the remaining properties
    // should be falsified.
    exprt::operandst disjuncts;

    for(auto &property : properties.properties)
    {
      if(property.is_unknown())
      {
        for(auto &h : property.timeframe_handles)
          disjuncts.push_back(not_exprt{h});
      }
    }

    // This constraint is strenthened in each iteration.
    solver.set_to_true(disjunction(disjuncts));

    decision_proceduret::resultt dec_result = solver();

    switch(dec_result)
    {
    case decision_proceduret::resultt::D_SATISFIABLE:
      // Found a trace for at least one further property with unknown state
      message.result() << "SAT: path found" << messaget::eom;

      for(auto &property : properties.properties)
      {
        if(property.is_unknown() && trace_found(property))
        {
          if(property.is_exists_path())
            property.proved();
          else // universal path property
            property.refuted();

          property.witness_trace = compute_trans_trace(
            property.timeframe_handles,
            solver,
            bound + 1,
            ns,
            transition_system.main_symbol->name);
        }
      }
      break; // next iteration of while loop

    case decision_proceduret::resultt::D_UNSATISFIABLE:
      message.result() << "UNSAT: No path found within bound" << messaget::eom;

      for(auto &property : properties.properties)
      {
        if(property.is_unknown())
        {
          if(property.is_exists_path())
            property.refuted_with_bound(bound);
          else // universal path property
            property.proved_with_bound(bound);
        }
      }
      return;

    case decision_proceduret::resultt::D_ERROR:
      for(auto &property : properties.properties)
      {
        if(property.is_unknown())
          property.failure();
      }
      message.error() << "Error from decision procedure" << messaget::eom;
      return;

    default:
      for(auto &property : properties.properties)
      {
        if(property.is_unknown())
          property.failure();
      }
      throw ebmc_errort() << "Unexpected result from decision procedure";
    }
  }
}

/// Extension of solver.handle(...) from expressions to vectors of expressions
static exprt::operandst
handles(const exprt::operandst &exprs, decision_proceduret &solver)
{
  exprt::operandst result;
  result.reserve(exprs.size());
  for(auto &expr : exprs)
    result.push_back(solver.handle(expr));
  return result;
}

static bool have_supported_property(ebmc_propertiest &properties)
{
  bool have_supported = false;

  for(auto &property : properties.properties)
  {
    if(property.is_disabled() || property.is_failure())
      continue;

    // Is it supported by the BMC engine?
    if(bmc_supports_property(property.normalized_expr))
      have_supported = true;
    else
      property.failure("property not supported by BMC engine");
  }

  return have_supported;
}

/// Re-check the properties in \p to_check, requiring the counterexample
/// to extend by \p depth transitions beyond the bound that satisfy the
/// in-state constraints, the transition constraints and the assumptions
/// 'always p'. A property without such a counterexample has no
/// counterexample of length bound+1 that extends to an infinite path that
/// satisfies the assumptions.
static void bmc_with_lookahead(
  std::size_t bound,
  std::size_t depth,
  const transt &trans_expr,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  const std::vector<ebmc_propertiest::propertyt *> &to_check,
  const ebmc_solver_factoryt &solver_factory,
  message_handlert &message_handler)
{
  messaget message(message_handler);
  const namespacet ns(transition_system.symbol_table);

  auto solver_wrapper = solver_factory(ns, message_handler);
  auto &solver = solver_wrapper.decision_procedure();

  const std::size_t no_timeframes = bound + 1;
  const std::size_t no_timeframes_with_lookahead = no_timeframes + depth;

  word_level_unwind_optionst unwind_options;
  unwind_options.add_initial_state = true;
  ::unwind(
    trans_expr,
    message_handler,
    solver,
    no_timeframes_with_lookahead,
    ns,
    unwind_options);

  bool requires_lasso_constraints = false;

  // The assumptions hold up to the bound, and the assumptions
  // 'always p' also in the timeframes after the bound.
  for(auto &property : properties.properties)
  {
    if(!property.is_assumed())
      continue;

    auto obligations = ::property(
      property.normalized_expr, true, message_handler, no_timeframes);

    if(uses_lasso_symbol(obligations))
      requires_lasso_constraints = true;

    solver.set_to_true(conjunction(obligations));

    auto p = always_state_predicate(property.normalized_expr);
    if(p != nullptr)
    {
      for(std::size_t t = no_timeframes; t < no_timeframes_with_lookahead; t++)
        solver.set_to_true(instantiate(*p, t, no_timeframes_with_lookahead));
    }
  }

  std::vector<exprt::operandst> property_handles;

  for(auto property_ptr : to_check)
  {
    auto obligations = ::property(
      property_ptr->normalized_expr, true, message_handler, no_timeframes);

    if(uses_lasso_symbol(obligations))
      requires_lasso_constraints = true;

    property_handles.push_back(handles(obligations, solver));
  }

  if(requires_lasso_constraints)
  {
    lasso_constraints(
      solver, no_timeframes, ns, transition_system.main_symbol->name);
  }

  // Iterative constraint strengthening, as in the main loop: each
  // solver call finds counterexamples for one or more properties.
  std::vector<bool> done(to_check.size(), false);

  auto falsified = [&solver](const exprt::operandst &handles)
  {
    for(auto &h : handles)
      if(solver.get(h) == false)
        return true;
    return false;
  };

  message.status() << "Checking for counterexamples that extend by " << depth
                   << " transitions" << messaget::eom;

  while(true)
  {
    exprt::operandst disjuncts;

    for(std::size_t i = 0; i < to_check.size(); i++)
      if(!done[i])
        for(auto &h : property_handles[i])
          disjuncts.push_back(not_exprt{h});

    if(disjuncts.empty())
      return;

    solver.set_to_true(disjunction(disjuncts));

    switch(solver())
    {
    case decision_proceduret::resultt::D_SATISFIABLE:
      message.result() << "SAT: counterexample found" << messaget::eom;
      for(std::size_t i = 0; i < to_check.size(); i++)
      {
        if(!done[i] && falsified(property_handles[i]))
        {
          done[i] = true;
          to_check[i]->refuted();
          to_check[i]->witness_trace = compute_trans_trace(
            property_handles[i],
            solver,
            no_timeframes,
            ns,
            transition_system.main_symbol->name);
        }
      }
      break;

    case decision_proceduret::resultt::D_UNSATISFIABLE:
      message.result()
        << "UNSAT: every counterexample within the bound leads to a dead end"
        << messaget::eom;
      for(std::size_t i = 0; i < to_check.size(); i++)
      {
        if(!done[i])
        {
          to_check[i]->proved_with_bound(bound);
          to_check[i]->witness_trace.reset();
        }
      }
      return;

    case decision_proceduret::resultt::D_ERROR:
      message.error() << "Error from decision procedure" << messaget::eom;
      for(std::size_t i = 0; i < to_check.size(); i++)
        if(!done[i])
          to_check[i]->failure();
      return;

    default:
      for(std::size_t i = 0; i < to_check.size(); i++)
        if(!done[i])
          to_check[i]->failure();
      throw ebmc_errort() << "Unexpected result from decision procedure";
    }
  }
}

property_checker_resultt bmc(
  std::size_t bound,
  bool convert_only,
  bool bmc_with_assumptions,
  bool cone_of_influence,
  const transition_systemt &transition_system,
  const ebmc_propertiest &properties_in,
  const ebmc_solver_factoryt &solver_factory,
  message_handlert &message_handler,
  std::size_t dead_end_depth)
{
  // copy
  ebmc_propertiest properties = properties_in;

  messaget message(message_handler);

  // exit early if there is no supported property
  if(!have_supported_property(properties))
  {
    message.status() << "No supported property" << messaget::eom;
    return property_checker_resultt{std::move(properties)};
  }

  // Reduce the transition system to the cone of influence
  // of the properties, if asked to do so.
  const auto trans_expr = [&]() -> transt
  {
    if(!cone_of_influence)
      return transition_system.trans_expr;

    auto coi_result = ::cone_of_influence(
      transition_system.trans_expr, properties.active_expressions());
    coi_result.report(message);
    return std::move(coi_result.trans);
  }();

  message.status() << "Generating Decision Problem" << messaget::eom;

  // convert the transition system
  const namespacet ns(transition_system.symbol_table);

  auto solver_wrapper = solver_factory(ns, message_handler);
  auto &solver = solver_wrapper.decision_procedure();
  auto no_timeframes = bound + 1;

  word_level_unwind_optionst unwind_options;
  unwind_options.add_initial_state = true;
  ::unwind(
    trans_expr, message_handler, solver, no_timeframes, ns, unwind_options);

  // convert the properties
  message.status() << "Properties" << messaget::eom;

  bool requires_lasso_constraints = false;

  for(auto &property : properties.properties)
  {
    if(property.is_disabled() || property.is_failure())
      continue;

    // Is it supported by the BMC engine?
    if(!bmc_supports_property(property.normalized_expr))
    {
      property.failure("property not supported by BMC engine");
      continue;
    }

    auto obligations = ::property(
      property.normalized_expr,
      !property.is_exists_path(),
      message_handler,
      no_timeframes);

    if(uses_lasso_symbol(obligations))
      requires_lasso_constraints = true;

    property.timeframe_handles = handles(obligations, solver);

    // If it's an assumption, then add it as constraint.
    if(property.is_assumed())
      solver.set_to_true(conjunction(property.timeframe_handles));
  }

  // lasso constraints, if needed
  if(requires_lasso_constraints)
  {
    message.status() << "Adding lasso constraints" << messaget::eom;
    lasso_constraints(
      solver, no_timeframes, ns, transition_system.main_symbol->name);
  }

  if(convert_only)
  {
    // At least one property must be violated in at least one
    // timeframe.
    exprt::operandst disjuncts;

    for(const auto &property : properties.properties)
    {
      if(property.is_assumed())
      {
        // already added as constraint above
      }
      else if(!property.is_disabled())
      {
        for(auto &h : property.timeframe_handles)
          disjuncts.push_back(not_exprt{h});
      }
    }

    solver.set_to_true(disjunction(disjuncts));

    // Call decision_proceduret::dec_solve to finish the conversion
    // process.
    (void)solver();
  }
  else
  {
    message.status() << "Solving with " << solver.decision_procedure_text()
                     << messaget::eom;

    auto sat_start_time = std::chrono::steady_clock::now();

    if(bmc_with_assumptions)
    {
      ::bmc_with_assumptions(
        bound, transition_system, properties, solver, message_handler);
    }
    else
    {
      ::bmc_with_iterative_constraint_strengthening(
        bound, transition_system, properties, solver, message_handler);
    }

    auto sat_stop_time = std::chrono::steady_clock::now();

    message.statistics()
      << "Solver time: "
      << std::chrono::duration<double>(sat_stop_time - sat_start_time).count()
      << messaget::eom;

    // A counterexample is a real one only if it extends to an infinite
    // path that satisfies the assumptions. Check that it extends by
    // dead_end_depth transitions, unless every state has a successor.
    if(
      dead_end_depth != 0 &&
      may_have_dead_ends(trans_expr, transition_system, properties))
    {
      auto dead_end_start_time = std::chrono::steady_clock::now();

      std::optional<dead_end_checkert> dead_end_checker;
      std::vector<ebmc_propertiest::propertyt *> to_check;

      for(auto &property : properties.properties)
      {
        if(
          !property.is_refuted() || property.is_exists_path() ||
          !property.has_witness_trace())
        {
          continue;
        }

        // Build the unwinding only when there is a counterexample.
        if(!dead_end_checker.has_value())
        {
          message.status() << "Checking that counterexamples extend by "
                           << dead_end_depth << " transitions" << messaget::eom;
          dead_end_checker.emplace(
            dead_end_depth,
            trans_expr,
            transition_system,
            properties,
            solver_factory,
            message_handler);
        }

        // Once one counterexample leads to a dead end, the others likely
        // do as well. Re-check them all with the lookahead instead of
        // checking them one by one.
        if(!to_check.empty())
          to_check.push_back(&property);
        else if(!dead_end_checker->trace_extends(*property.witness_trace))
        {
          message.result() << "The counterexample for " << property.name
                           << " leads to a dead-end state" << messaget::eom;
          to_check.push_back(&property);
        }
      }

      // Look for other counterexamples, which do extend.
      if(!to_check.empty())
      {
        bmc_with_lookahead(
          bound,
          dead_end_depth,
          trans_expr,
          transition_system,
          properties,
          to_check,
          solver_factory,
          message_handler);
      }

      auto dead_end_stop_time = std::chrono::steady_clock::now();

      message.statistics() << "Dead-end check time: "
                           << std::chrono::duration<double>(
                                dead_end_stop_time - dead_end_start_time)
                                .count()
                           << messaget::eom;
    }
  }

  return property_checker_resultt{std::move(properties)};
}
