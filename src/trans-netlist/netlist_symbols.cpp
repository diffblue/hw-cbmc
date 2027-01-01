/*******************************************************************\

Module: Symbols of a Netlist

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "netlist_symbols.h"

#include "var_map.h"

static std::optional<netlist_symbolt::kindt>
symbol_kind(var_mapt::vart::vartypet vartype)
{
  using vartypet = var_mapt::vart::vartypet;
  using kindt = netlist_symbolt::kindt;

  switch(vartype)
  {
  case vartypet::LATCH:
    return kindt::REGISTER;
  case vartypet::INPUT:
    return kindt::INPUT;
  case vartypet::OUTPUT:
    return kindt::OUTPUT;
  case vartypet::WIRE:
    return kindt::WIRE;
  case vartypet::NONDET:
  case vartypet::UNDEF:
    return {}; // not a variable of the design
  }

  UNREACHABLE;
}

netlist_symbolst netlist_symbols(const var_mapt &var_map)
{
  netlist_symbolst result;

  for(const auto &[identifier, var] : var_map.map)
  {
    const auto kind = symbol_kind(var.vartype);
    if(!kind.has_value())
      continue;

    auto &symbol = result[identifier];
    symbol.kind = *kind;
    symbol.type = var.type;
    symbol.is_output_port = var.is_output_port;
    symbol.bits.reserve(var.bits.size());

    for(const auto &bit : var.bits)
      symbol.bits.push_back(bit.current);
  }

  return result;
}
