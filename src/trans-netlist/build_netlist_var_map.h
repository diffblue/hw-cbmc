/*******************************************************************\

Module: var_map for Netlist

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_TRANS_NETLIST_BUILD_NETLIST_VAR_MAP_H
#define CPROVER_TRANS_NETLIST_BUILD_NETLIST_VAR_MAP_H

#include <util/symbol_table_base.h>

#include "var_map.h"

class transt;

/// The variables of \p module. An input whose next-state value occurs in
/// \p trans is a latch.
var_mapt build_netlist_var_map(
  symbol_table_baset &,
  const irep_idt &module,
  const transt &trans);

#endif
