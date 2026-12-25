/*******************************************************************\

Module: CEGAR for BMC: Abstract Model Checking

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <solvers/sat/satcheck_minisat2.h>
#include <trans-netlist/bmc_map.h>
#include <trans-netlist/unwind_netlist.h>

#include "bmc_cegar.h"

void bmc_cegart::unwind_timeframe(
  const latch_sett &latches,
  bool add_initial_state,
  bmc_mapt &bmc_map,
  cnft &solver,
  std::size_t t)
{
  PRECONDITION(t + 1 == bmc_map.get_no_timeframes());

  // Join the given latches with the previous timeframe.
  // The other latches are free.
  if(t != 0)
  {
    for(auto v : latches)
    {
      auto &bit = latch_bits.at(v);
      solver.set_equal(
        bmc_map.translate(t - 1, bit.next), bmc_map.translate(t, bit.current));
    }
  }

  // AND gates, the initial state, and the constraints
  unwind_optionst options;
  options.add_initial_state = add_initial_state;
  ::unwind(netlist, bmc_map, message, solver, options, t);

  for(auto a : assumptions)
    solver.l_set_to_true(bmc_map.translate(t, a));
}

/// Adds the constraint that the visible state in timeframe \p t differs
/// from the visible states in the timeframes \p from, ..., t-1.
/// \return false if there are no visible latches, i.e., if the
///   constraint is unsatisfiable
bool bmc_cegart::add_simple_path_constraint(
  const bmc_mapt &bmc_map,
  cnft &solver,
  std::size_t from,
  std::size_t t)
{
  for(std::size_t i = from; i < t; i++)
  {
    if(visible.empty())
      return false;

    bvt clause;
    clause.reserve(visible.size());

    for(auto v : visible)
    {
      auto &bit = latch_bits.at(v);
      clause.push_back(solver.lxor(
        bmc_map.translate(i, bit.current), bmc_map.translate(t, bit.current)));
    }

    solver.lcnf(clause);
  }

  return true;
}

/// BMC on the abstract model, in which the latches that are not visible
/// are free. The bound k is increased until
/// 1) there is an abstract counterexample with length k, or
/// 2) there is no path with length k on which the states in
///    timeframes 1, ..., k are pairwise different, or
/// 3) the property is k-inductive on the abstract model, strengthened
///    with the constraint that the states on the path are pairwise
///    different.
/// Timeframe 0 is excluded from the constraint in 2), as the
/// initial-state constraints restrict the latches that are not visible
/// in timeframe 0 only, and hence, the abstract transition relation is
/// uniform from timeframe 1 onwards only. The shortest path to a state
/// that violates the property has pairwise different states in the
/// timeframes 1, 2, ..., and hence, both 2) and 3) are sound criteria
/// once there is no counterexample with length 0, ..., k.
bmc_cegart::abstract_resultt bmc_cegart::verify(literalt p)
{
  message.status() << "Checking abstract model" << messaget::eom;

  // No preprocessing, as clauses are added incrementally.
  // The base case, starting from the initial states.
  satcheck_minisat_no_simplifiert base_solver{message.get_message_handler()};
  bmc_mapt base_map{netlist, 1, base_solver};

  // The step case, starting from any state.
  satcheck_minisat_no_simplifiert step_solver{message.get_message_handler()};
  bmc_mapt step_map{netlist, 1, step_solver};

  for(std::size_t bound = 0;; bound++)
  {
    message.status() << "Abstract BMC with bound " << bound << messaget::eom;

    if(bound != 0)
    {
      base_map.add_timeframe(netlist, base_solver);
      step_map.add_timeframe(netlist, step_solver);
    }

    unwind_timeframe(visible, true, base_map, base_solver, bound);
    unwind_timeframe(visible, false, step_map, step_solver, bound);

    // 2) Is there a simple path with this length?
    if(
      !add_simple_path_constraint(base_map, base_solver, 1, bound) ||
      solve(base_solver, {}) == propt::resultt::P_UNSATISFIABLE)
    {
      message.status() << "No simple path with length " << bound
                       << messaget::eom;
      return {abstract_resultt::statust::PROVED, bound};
    }

    // 1) Is there a counterexample with this length?
    switch(solve(base_solver, {!base_map.translate(bound, p)}))
    {
    case propt::resultt::P_SATISFIABLE:
      message.status() << "Abstract counterexample with length " << bound
                       << messaget::eom;
      return {abstract_resultt::statust::COUNTEREXAMPLE, bound};

    case propt::resultt::P_UNSATISFIABLE:
      break;

    case propt::resultt::P_ERROR:
      return {abstract_resultt::statust::ERROR, bound};
    }

    // 3) Is the property inductive?
    // The property holds in timeframes 0, ..., bound-1.
    if(bound != 0)
      step_solver.l_set_to_true(step_map.translate(bound - 1, p));

    if(
      !add_simple_path_constraint(step_map, step_solver, 0, bound) ||
      solve(step_solver, {!step_map.translate(bound, p)}) ==
        propt::resultt::P_UNSATISFIABLE)
    {
      message.status() << "Property is " << bound << "-inductive"
                       << messaget::eom;
      return {abstract_resultt::statust::PROVED, bound};
    }

    if(max_bound.has_value() && bound >= *max_bound)
      return {abstract_resultt::statust::BOUNDED, bound};
  }
}

propt::resultt bmc_cegart::solve(cnft &solver, const bvt &assumptions)
{
  auto result = solver.prop_solve(assumptions);

  switch(result)
  {
  case propt::resultt::P_SATISFIABLE:
  case propt::resultt::P_UNSATISFIABLE:
    return result;

  case propt::resultt::P_ERROR:
  default:
    message.error() << "Error from SAT solver" << messaget::eom;
    return propt::resultt::P_ERROR;
  }
}
