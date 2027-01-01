/*******************************************************************\

Module: Transition System represented by a Netlist

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "trans_to_netlist_simple.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/ebmc_util.h>
#include <util/expr_util.h>
#include <util/mathematical_expr.h>
#include <util/namespace.h>
#include <util/std_expr.h>

#include <ebmc/ebmc_error.h>
#include <solvers/flattening/boolbv_width.h>

#include "aig_prop.h"
#include "netlist.h"
#include "netlist_boolbv.h"
#include "netlist_properties.h"

#include <algorithm>

/*******************************************************************\

   Class: convert_trans_to_netlist_simplet

 Purpose:

\*******************************************************************/

class convert_trans_to_netlist_simplet : public messaget
{
public:
  convert_trans_to_netlist_simplet(
    symbol_table_baset &_symbol_table,
    netlistt &_dest,
    message_handlert &_message_handler)
    : messaget(_message_handler),
      symbol_table(_symbol_table),
      ns(_symbol_table),
      dest(_dest),
      aig_prop(dest, _message_handler),
      solver(ns, aig_prop, _message_handler, dest, dest.symbols)
  {
  }

  void operator()(
    const irep_idt &module,
    const transt &,
    const std::map<irep_idt, exprt> &properties);

protected:
  symbol_table_baset &symbol_table;
  const namespacet ns;
  netlistt &dest;
  aig_prop_constraintt aig_prop;
  netlist_boolbvt solver;

  static void allocate_nodes(netlistt &dest);
};

void convert_trans_to_netlist_simplet::operator()(
  const irep_idt &module,
  const transt &trans,
  const std::map<irep_idt, exprt> &properties)
{
  // identify the variables we want in the AIG
  dest.symbols = netlist_symbols(symbol_table, module, trans);

  // allocate AIG nodes
  allocate_nodes(dest);

  // convert the constraints
  dest.initial.push_back(solver.convert(trans.init()));
  dest.constraints.push_back(solver.convert(trans.invar()));
  dest.constraints.push_back(solver.convert(trans.trans()));

  // convert the properties
  convert_properties(properties, solver, dest);

  dest.label_nodes();
}

void convert_trans_to_netlist_simplet::allocate_nodes(netlistt &dest)
{
  for(auto &[identifier, symbol] : dest.symbols)
    for(std::size_t bit_nr = 0; bit_nr < symbol.bits.size(); bit_nr++)
    {
      const bv_varidt label{identifier, bit_nr};
      auto &bit = symbol.bits[bit_nr];

      if(symbol.is_register())
      {
        // use an input as AIG node for the next-state value
        bit = dest.new_register(label);
        dest.set_next(bit, dest.new_input());
      }
      else
        bit = dest.new_input(label);
    }
}

void convert_trans_to_netlist_simple(
  symbol_table_baset &symbol_table,
  const irep_idt &module,
  const transt &trans_expr,
  const std::map<irep_idt, exprt> &properties,
  netlistt &dest,
  message_handlert &message_handler)
{
  convert_trans_to_netlist_simplet c(symbol_table, dest, message_handler);

  c(module, trans_expr, properties);
}
