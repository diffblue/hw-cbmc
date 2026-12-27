/*******************************************************************\

Module: var_map for Netlist

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "build_netlist_var_map.h"

#include <util/namespace.h>
#include <util/std_types.h>

#include <ebmc/ebmc_error.h>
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

var_mapt
build_netlist_var_map(symbol_table_baset &symbol_table, const irep_idt &module)
{
  const namespacet ns{symbol_table};
  boolbv_widtht boolbv_width(ns);
  var_mapt var_map;

  auto update_dest_var_map = [&var_map, &boolbv_width](const symbolt &symbol)
  {
    var_mapt::vart::vartypet vartype;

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
    else if(symbol.type.id() == ID_verilog_untyped)
    {
      return; // ignore untyped ports of sequences and properties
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
      vartype = var_mapt::vart::vartypet::INPUT;
    else if(symbol.is_state_var)
      vartype = var_mapt::vart::vartypet::LATCH;
    else if(symbol.is_output)
      vartype = var_mapt::vart::vartypet::OUTPUT;
    else
      vartype = var_mapt::vart::vartypet::WIRE;

    // e.g., a BTOR2 array, which the front-end gives an infinite size
    auto size_opt = boolbv_width.get_width_opt(symbol.type);
    if(!size_opt.has_value())
      throw ebmc_errort{} << "netlist engines do not support "
                          << symbol.display_name()
                          << ": it has no finite bit width";

    std::size_t size = *size_opt;

    if(size == 0)
      return;

    var_mapt::vart &var = var_map.map[symbol.name];
    var.vartype = vartype;
    var.type = symbol.type;
    var.mode = symbol.mode;
    var.is_output_port = symbol.is_output;
    var.bits.resize(size);
  };

  for(const auto &symbol_it : symbol_table.symbols)
    if(symbol_it.second.module == module)
      update_dest_var_map(symbol_it.second);

  return var_map;
}
