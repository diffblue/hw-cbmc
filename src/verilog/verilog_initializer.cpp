/*******************************************************************\

Module: Verilog Initializer

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "verilog_initializer.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/std_expr.h>

#include "verilog_types.h"

std::optional<exprt> verilog_default_initializer(const typet &type)
{
  if(
    type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
    type.id() == ID_verilog_signedbv || type.id() == ID_verilog_unsignedbv)
  {
    return verilog_from_integer(0, type);
  }
  else if(type.id() == ID_bool)
    return false_exprt{};
  else if(type.id() == ID_array)
  {
    auto &array_type = to_array_type(type);
    auto default_element_opt =
      verilog_default_initializer(array_type.element_type());
    if(!default_element_opt.has_value())
      return {};
    else
      return array_of_exprt{*default_element_opt, array_type};
  }
  else if(type.id() == ID_struct)
  {
    auto &struct_type = to_struct_type(type);
    exprt::operandst member_values;
    for(auto &component : struct_type.components())
    {
      auto member_value_opt = verilog_default_initializer(component.type());
      if(!member_value_opt.has_value())
        return {};
      member_values.push_back(*member_value_opt);
    }
    return struct_exprt{std::move(member_values), struct_type};
  }
  else if(type.id() == ID_union)
  {
    // the default of the first member
    auto &union_type = to_union_type(type);
    if(union_type.components().empty())
      return {};
    auto &component = union_type.components().front();
    auto member_value_opt = verilog_default_initializer(component.type());
    if(!member_value_opt.has_value())
      return {};
    return union_exprt{component.get_name(), *member_value_opt, union_type};
  }
  else if(
    type.id() == ID_verilog_real || type.id() == ID_verilog_shortreal ||
    type.id() == ID_verilog_realtime)
  {
    // 0.0, whose IEEE 754 encoding is all zeros
    std::size_t width = type.id() == ID_verilog_shortreal ? 32 : 64;
    return constant_exprt{integer2bvrep(0, width), type};
  }
  else if(type.id() == ID_verilog_enum)
  {
    // the default of the base type
    auto &enum_type = to_verilog_enum_type(type);
    if(!enum_type.is_elaborated())
      return {};
    return verilog_default_initializer(enum_type.annotated_base_type());
  }
  else if(type.id() == ID_verilog_chandle)
  {
    return constant_exprt{ID_NULL, type};
  }
  else
    return {};
}
