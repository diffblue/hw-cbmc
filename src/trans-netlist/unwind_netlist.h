/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_TRANS_UNWIND_NETLIST_GRAPH_H
#define CPROVER_TRANS_UNWIND_NETLIST_GRAPH_H

#include <util/message.h>

#include <solvers/sat/cnf.h>

#include "bmc_map.h"
#include "netlist.h"

struct unwind_optionst
{
  /// assert the initial-state constraint at timeframe 0
  bool add_initial_state = true;
  /// assert the in-state AIG constraints (netlist.constraints)
  bool add_constraints = true;
  /// assert the transition constraints (netlist.transition)
  bool add_transition_constraints = true;
  /// assert the transition constraints (netlist.transition) at the last
  /// timeframe, where there is no successor state
  bool add_transition_constraints_at_last_timeframe = true;
};

void unwind(
  const netlistt &netlist,
  const bmc_mapt &bmc_map,
  messaget &message,
  cnft &solver,
  unwind_optionst options = {});

// unwind timeframes individually
void unwind(
  const netlistt &netlist,
  const bmc_mapt &bmc_map,
  messaget &message,
  cnft &solver,
  unwind_optionst options,
  std::size_t timeframe);

/// Assert the transition constraints (netlist.transition) of timeframe
/// \p t, which constrain the transition from \p t to \p t + 1
void unwind_transition_constraints(
  const netlistt &netlist,
  const bmc_mapt &bmc_map,
  cnft &solver,
  std::size_t t);

/// Join the latches between timeframe \p t and \p t + 1
void unwind_latches(
  const netlistt &netlist,
  const bmc_mapt &bmc_map,
  cnft &solver,
  std::size_t t);

// Is the property supported?
bool netlist_bmc_supports_property(const class exprt &);

// unwind a netlist property
bvt unwind_property(const exprt &, const bmc_mapt &);

#endif
