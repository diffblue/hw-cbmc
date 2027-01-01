/*******************************************************************\

Module: Symbols of a Netlist

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_TRANS_NETLIST_NETLIST_SYMBOLS_H
#define CPROVER_TRANS_NETLIST_NETLIST_SYMBOLS_H

#include <util/type.h>

#include <solvers/prop/literal.h>

#include <map>

/// A variable of the design, and the literals of its bits in the AIG
struct netlist_symbolt
{
  enum class kindt
  {
    REGISTER,
    INPUT,
    OUTPUT,
    WIRE
  };

  kindt kind;
  typet type;

  /// The variable is an output port of the module. This is independent
  /// of the kind: an `output reg` is a REGISTER.
  bool is_output_port = false;

  /// the value in the current state, least significant bit first
  bvt bits;

  bool is_register() const
  {
    return kind == kindt::REGISTER;
  }
};

/// Orders identifiers alphabetically, as opposed to irep_idt's operator<,
/// whose order differs between runs.
struct netlist_identifier_ordert
{
  bool operator()(const irep_idt &a, const irep_idt &b) const
  {
    return a.compare(b) < 0;
  }
};

/// The variables of the design, by identifier. This is for word-level values
/// in traces, for the printers and for the AIGER writer. The engines use the
/// registers and inputs of the AIG instead.
using netlist_symbolst =
  std::map<irep_idt, netlist_symbolt, netlist_identifier_ordert>;

class var_mapt;

/// The symbols of a completed \p var_map
netlist_symbolst netlist_symbols(const var_mapt &var_map);

#endif // CPROVER_TRANS_NETLIST_NETLIST_SYMBOLS_H
