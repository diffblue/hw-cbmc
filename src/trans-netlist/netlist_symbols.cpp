/*******************************************************************\

Module: Symbols of a Netlist

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "netlist_symbols.h"

#include <util/mathematical_expr.h>
#include <util/namespace.h>
#include <util/std_types.h>
#include <util/symbol_table_base.h>

#include <solvers/flattening/boolbv_width.h>
#include <verilog/verilog_types.h>

/// Whether the type is an array, possibly multi-dimensional, of module
/// instances, e.g., of the instances of an interface, sif i[1:0]().
static bool is_module_instance_array(const typet &type)
{
  if(type.id() != ID_array)
    return false;

  const typet *element_type = &to_array_type(type).element_type();
  while(element_type->id() == ID_array)
    element_type = &to_array_type(*element_type).element_type();

  return element_type->id() == ID_verilog_module_instance;
}

netlist_symbolst netlist_symbols(
  const symbol_table_baset &symbol_table,
  const irep_idt &module,
  const transt &trans)
{
  const namespacet ns{symbol_table};
  boolbv_widtht boolbv_width(ns);
  netlist_symbolst result;

  auto add_symbol = [&result, &boolbv_width](const symbolt &symbol)
  {
    netlist_symbolt::kindt kind;

    if(symbol.is_property)
      return; // ignore properties
    else if(
      symbol.type.id() == ID_verilog_sva_named_sequence ||
      symbol.type.id() == ID_verilog_sva_named_property)
    {
      return; // ignore sequence/property declarations
    }
    else if(
      symbol.type.id() == ID_natural || symbol.type.id() == ID_integer ||
      symbol.type.id() == ID_verilog_genvar)
    {
      return; // ignore
    }
    else if(symbol.type.id() == ID_smv_set)
    {
      return; // ignore
    }
    else if(
      symbol.type.id() == ID_module ||
      symbol.type.id() == ID_verilog_module_instance ||
      symbol.type.id() == ID_primitive_module_instance ||
      symbol.type.id() == ID_smv_module_instance)
    {
      return; // ignore modules
    }
    else if(is_module_instance_array(symbol.type))
    {
      return; // ignore arrays of module instances, e.g., of interfaces
    }
    else if(symbol.type.id() == ID_named_block)
    {
      return; // ignore Verilog named blocks
    }
    else if(is_unbounded_array_type(symbol.type))
    {
      return; // not supported, and not part of the state
    }
    else if(symbol.is_type)
      return; // ignore types
    else if(symbol.is_input)
      kind = netlist_symbolt::kindt::INPUT;
    else if(symbol.is_state_var)
      kind = netlist_symbolt::kindt::REGISTER;
    else if(symbol.is_output)
      kind = netlist_symbolt::kindt::OUTPUT;
    else
      kind = netlist_symbolt::kindt::WIRE;

    std::size_t size = boolbv_width(symbol.type);

    if(size == 0)
      return;

    auto &netlist_symbol = result[symbol.name];
    netlist_symbol.kind = kind;
    netlist_symbol.type = symbol.type;
    netlist_symbol.is_output_port = symbol.is_output;
    netlist_symbol.bits.resize(size, const_literal(false));
  };

  for(const auto &symbol_it : symbol_table.symbols)
    if(symbol_it.second.module == module)
      add_symbol(symbol_it.second);

  // An input has a new value in every state, and its value in the next state
  // is not a function of the current state. When the transition relation
  // refers to that value, e.g., next(rst) = 0, which --reset adds, the input
  // is a register without initial value. Its next-state function is given by
  // that constraint, or is otherwise a nondeterministic choice.
  trans.visit_pre(
    [&result](const exprt &expr)
    {
      if(expr.id() == ID_next_symbol)
      {
        auto it = result.find(expr.get(ID_identifier));
        if(
          it != result.end() &&
          it->second.kind == netlist_symbolt::kindt::INPUT)
        {
          it->second.kind = netlist_symbolt::kindt::REGISTER;
        }
      }
    });

  return result;
}
