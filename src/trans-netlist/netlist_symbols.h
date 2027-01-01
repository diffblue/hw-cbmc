/*******************************************************************\

Module: Symbols of a Netlist

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_TRANS_NETLIST_NETLIST_SYMBOLS_H
#define CPROVER_TRANS_NETLIST_NETLIST_SYMBOLS_H

#include <util/type.h>

#include <solvers/prop/literal.h>

#include <map>

class symbol_table_baset;
class transt;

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

  /// Is the value given by a definition in terms of the other variables?
  bool is_net() const
  {
    return kind == kindt::WIRE || kind == kindt::OUTPUT;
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

/// The variables of \p module, without the literals for their bits. An input
/// is a register if \p trans refers to its value in the next state.
netlist_symbolst netlist_symbols(
  const symbol_table_baset &,
  const irep_idt &module,
  const transt &trans);

#endif // CPROVER_TRANS_NETLIST_NETLIST_SYMBOLS_H
