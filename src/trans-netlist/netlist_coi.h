/*******************************************************************\

Module: Cone of Influence of Netlist Literals

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// The cone of influence of netlist literals: the AIG nodes that the
/// literals depend on in some timeframe. Engines use it to skip the parts of
/// the netlist that cannot affect a property, without changing the netlist,
/// and hence, without changing the variable numbering or the traces.

#ifndef CPROVER_TRANS_NETLIST_NETLIST_COI_H
#define CPROVER_TRANS_NETLIST_NETLIST_COI_H

#include "netlist.h"

#include <vector>

struct netlist_coit
{
  /// whether the node is in the cone, indexed by node number
  std::vector<bool> nodes;

  /// the conjuncts of the initial-state constraint that the engine must
  /// use; they mention variables in the cone only
  bvt initial;

  bool contains(literalt l) const
  {
    return l.is_constant() || nodes[l.var_no()];
  }

  std::size_t number_of_nodes() const;
};

/// The cone of influence of the given literals (e.g., the atomic
/// propositions of the properties and the assumptions): the smallest set of
/// nodes that contains the given literals, the in-state constraints and the
/// transition constraints, that is closed under the operands of AND nodes and
/// under the next-state functions of the latches in the set, and that
/// contains the conjuncts of the initial-state constraint that share a
/// variable with the set.
///
/// The conjuncts of the initial-state constraint that share no variable
/// with the cone are dropped if they are satisfiable; the behaviours of the
/// variables in the cone are then exactly those of the netlist. Otherwise,
/// there is no initial state, and the cone is the whole netlist.
netlist_coit netlist_coi(const netlistt &, const bvt &roots);

#endif // CPROVER_TRANS_NETLIST_NETLIST_COI_H
