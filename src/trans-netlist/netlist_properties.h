/*******************************************************************\

Module: Netlists for Properties

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_TRANS_NETLIST_NETLIST_PROPERTIES_H
#define CPROVER_TRANS_NETLIST_NETLIST_PROPERTIES_H

#include <util/expr.h>

#include <map>

class netlist_boolbvt;
class netlistt;

/// Converts the given properties, which include the assumptions, using
/// \p solver, which adds to \p dest. This sets dest.properties and
/// dest.atomic_propositions.
void convert_properties(
  const std::map<irep_idt, exprt> &properties,
  netlist_boolbvt &solver,
  netlistt &dest);

#endif // CPROVER_TRANS_NETLIST_NETLIST_PROPERTIES_H
