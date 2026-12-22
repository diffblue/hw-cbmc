/*******************************************************************\

Module: Extracting Counterexamples

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "trans_trace_netlist.h"

#include <util/c_types.h>
#include <util/ebmc_util.h>
#include <util/expr_util.h>
#include <util/pointer_offset_size.h>
#include <util/prefix.h>
#include <util/std_expr.h>
#include <util/xml.h>

#include <langapi/language_util.h>
#include <solvers/flattening/boolbv_width.h>

#include "instantiate_netlist.h"

#include <cassert>
#include <ctime>
#include <iostream>
#include <string>

/*******************************************************************\

Function: bitstring_to_expr

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt bitstring_to_expr(
  const std::string &src,
  const typet &type,
  const namespacet &ns)
{
  if(type.id() == ID_unsignedbv)
  {
    return from_integer(binary2integer(src, false), type);
  }
  else if(type.id() == ID_signedbv)
  {
    return from_integer(binary2integer(src, true), type);
  }
  else if(
    type.id() == ID_bv || type.id() == ID_floatbv || type.id() == ID_fixedbv)
  {
    // from_integer doesn't support these; build the bit representation
    auto width = to_bitvector_type(type).get_width();
    return constant_exprt{
      integer2bvrep(binary2integer(src, false), width), type};
  }
  else if(type.id() == ID_range)
  {
    // from_integer doesn't support range_typet
    mp_integer i = binary2integer(src, false);
    mp_integer from = string2integer(type.get_string(ID_from));
    return constant_exprt(integer2string(i + from), type);
  }
  else if(type.id() == ID_enumeration)
  {
    // the value is the index of the element, as in boolbvt
    const auto &elements = to_enumeration_type(type).elements();
    mp_integer index = binary2integer(src, false);
    if(index >= elements.size())
      return nil_exprt{}; // not an element
    else
      return constant_exprt{
        elements[numeric_cast_v<std::size_t>(index)].id(), type};
  }
  else if(type.id()==ID_bool)
  {
    if(src=="0")
      return false_exprt();
    else if(src=="1")
      return true_exprt();
    else
      PRECONDITION(false);
  }
  else if(type.id()==ID_array)
  {
    const array_typet &array_type=to_array_type(type);
    exprt::operandst elements;

    // we can only do constant sizes
    PRECONDITION(array_type.size().is_constant());
    auto size_opt =
      numeric_cast<mp_integer>(to_constant_expr(array_type.size()));
    PRECONDITION(size_opt.has_value());
    std::size_t size_int = size_opt.value().to_ulong();
    elements.resize(size_int);
    std::size_t op_width=src.size()/size_int;

    for(std::size_t i=0; i<size_int; i++)
      elements[size_int - i - 1] = bitstring_to_expr(
        std::string(src, i * op_width, op_width),
        array_type.element_type(),
        ns);

    return array_exprt(std::move(elements), array_type);
  }
  else if(type.id() == ID_struct)
  {
    // As in boolbvt, the first component has the least significant
    // bits, i.e., the last characters of src.
    const auto &components = to_struct_type(type).components();
    boolbv_widtht boolbv_width{ns};
    exprt::operandst operands;
    operands.reserve(components.size());
    std::size_t end = src.size();

    for(const auto &component : components)
    {
      const std::size_t width = boolbv_width(component.type());
      PRECONDITION(width <= end);
      operands.push_back(bitstring_to_expr(
        std::string(src, end - width, width), component.type(), ns));
      end -= width;
    }

    return struct_exprt{std::move(operands), type};
  }
  else if(type.id() == ID_union)
  {
    // All components start at the least significant bit. As boolbvt does,
    // give the value as the first component.
    const auto &components = to_union_type(type).components();
    PRECONDITION(!components.empty());
    const auto &component = components.front();
    const std::size_t width = boolbv_widtht{ns}(component.type());
    PRECONDITION(width <= src.size());
    return union_exprt{
      component.get_name(),
      bitstring_to_expr(
        std::string(src, src.size() - width, width), component.type(), ns),
      type};
  }
  else
    PRECONDITION(false);
}

/*******************************************************************\

Function: compute_trans_trace

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

trans_tracet compute_trans_trace(
  const bvt &prop_bv,
  const bmc_mapt &bmc_map,
  const propt &solver,
  const namespacet &ns)
{
  trans_tracet dest;

  dest.states.reserve(bmc_map.get_no_timeframes());

  // use a sorted var_map to get deterministic results
  const auto sorted_var_map = bmc_map.var_map.sorted();

  for(unsigned t=0; t<bmc_map.get_no_timeframes(); t++)
  {
    dest.states.push_back(trans_tracet::statet());
    trans_tracet::statet &state=dest.states.back();

    for(auto it : sorted_var_map)
    {
      const var_mapt::vart &var=it->second;

      // we show latches, inputs, wires, outputs
      if(
        !var.is_latch() && !var.is_input() && !var.is_wire() &&
        !var.is_output())
        continue;
        
      const symbolt &symbol=ns.lookup(it->first);

      std::string value;
      value.reserve(var.bits.size());

      for(unsigned i=0; i<var.bits.size(); i++)
      {
        literalt l=bmc_map.get(t, var.bits[i]);

        char ch;

        switch(solver.l_get(l).get_value())
        {
         case tvt::tv_enumt::TV_TRUE: ch='1'; break;
         case tvt::tv_enumt::TV_FALSE: ch='0'; break;
         case tvt::tv_enumt::TV_UNKNOWN:
         default: ch='?'; break;
        }

        value=ch+value;
      }

      state.assignments.emplace_back(
        symbol.symbol_expr(), bitstring_to_expr(value, var.type, ns));
    }

    // check the property
    assert(t<prop_bv.size());
    tvt result=solver.l_get(prop_bv[t]);
    state.property_failed=result.is_false();
  }

  return dest;
}         
          
