/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <util/ebmc_util.h>
#include <util/ieee_float.h>
#include <util/mathematical_types.h>
#include <util/prefix.h>

#include "verilog_expr.h"
#include "verilog_typecheck_expr.h"
#include "verilog_types.h"

/*******************************************************************\

Function: verilog_typecheck_exprt::is_packed_type

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static bool is_packed_type(const typet &type)
{
  if(type.id() == ID_verilog_enum)
    return is_packed_type(to_verilog_enum_type(type).base_type());
  else if(type.id() == ID_struct || type.id() == ID_union)
    return type.get_bool(ID_packed);
  else if(type.id() == ID_array)
    return type.get(ID_C_verilog_type) == ID_verilog_packed_array;
  else if(
    type.id() == ID_signedbv || type.id() == ID_unsignedbv ||
    type.id() == ID_bool)
  {
    // the 'bit' vector types
    return true;
  }
  else if(
    type.id() == ID_verilog_signedbv || type.id() == ID_verilog_unsignedbv)
  {
    // the 'logic' vector types
    return true;
  }
  else
    return false;
}

/*******************************************************************\

Function: verilog_typecheck_exprt::convert_unpacked_array_type

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

verilog_array_typet verilog_typecheck_exprt::convert_unpacked_array_type(
  const type_with_subtypet &src)
{
  // int whatnot[x:y];
  // 'src' is yet to be converted, but 'element_type' is already converted.
  PRECONDITION(src.id() == ID_verilog_unpacked_array);

  // Unpacked arrays may have a range [x:y],
  // or a size [s], equivalent to [0:s-1]
  const exprt &range_expr = static_cast<const exprt &>(src.find(ID_range));
  const exprt &size_expr = static_cast<const exprt &>(src.find(ID_size));

  mp_integer size, offset;
  bool increasing;

  if(range_expr.is_not_nil())
  {
    // these may be negative
    auto range = convert_range(range_expr);
    increasing = range.increasing();
    size = range.length();
    offset = range.smallest_index();
  }
  else if(size_expr.is_not_nil())
  {
    // [size] is syntactic sugar for [0:size-1]
    require_system_verilog(
      "unpacked array size", size_expr.find_source_location());

    increasing = true;
    size = convert_integer_constant_expression(size_expr);
    offset = 0;
    if(size < 0)
    {
      // The size must be positive. 1800-2017 7.4.2
      throw errort().with_location(size_expr.find_source_location())
        << "array size must be nonnegative";
    }
  }
  else
  {
    throw errort() << "unpacked array must have range or size";
  }

  // recursively convert element_type
  typet element_type = elaborate_type(src.subtype());

  auto result = verilog_array_typet{
    ID_verilog_unpacked_array, element_type, size, offset, increasing};

  return result;
}

/*******************************************************************\

Function: verilog_typecheck_exprt::convert_packed_array_type

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

typet verilog_typecheck_exprt::convert_packed_array_type(
  const type_with_subtypet &src)
{
  PRECONDITION(src.id() == ID_verilog_packed_array);

  const exprt &range_expr = static_cast<const exprt &>(src.find(ID_range));
  const auto &source_location = src.source_location();

  auto range = convert_range(range_expr);

  mp_integer width = range.length();
  mp_integer offset = range.smallest_index();

  // let's look at the subtype, which is not recursively converted
  const auto subtype =
    static_cast<const typet &>(src).has_subtype()
      ? static_cast<const type_with_subtypet &>(src).subtype()
      : typet(ID_nil);

  if(
    subtype.is_nil() || subtype.id() == ID_signed ||
    subtype.id() == ID_unsigned || subtype.id() == ID_verilog_bit ||
    subtype.id() == ID_verilog_logic || subtype.id() == ID_reg ||
    subtype.id() == ID_wire)
  {
    // we have a bit-vector type, not an array

    irep_idt element_type;

    if(subtype.id() == ID_signed || subtype.id() == ID_unsigned)
    {
      if(subtype.has_subtype())
        element_type =
          static_cast<const type_with_subtypet &>(subtype).subtype().id();
    }
    else
      element_type = subtype.id();

    // 1800-2017 6.11: bit is two-valued; logic, reg and the implicit
    // element type of a packed dimension are four-valued.
    const bool is_two_valued = element_type == ID_verilog_bit;
    const bool is_signed = subtype.id() == ID_signed;

    verilog_vector_typet dest(
      is_two_valued
        ? (is_signed ? ID_signedbv : ID_unsignedbv)
        : (is_signed ? ID_verilog_signedbv : ID_verilog_unsignedbv));

    dest.add_source_location() = source_location;
    dest.set_width(width.to_ulong());
    dest.increasing(range.increasing());
    dest.offset(offset);

    if(
      element_type == ID_verilog_logic || element_type == ID_reg ||
      element_type == ID_wire)
    {
      dest.set(ID_C_verilog_vector_type, element_type);
    }

    return std::move(dest).with_source_location(source_location);
  }
  else
  {
    // We have a multi-dimensional packed array,
    // and do a recursive call.
    require_system_verilog("multiple packed dimensions", source_location);

    typet element_type = elaborate_type(subtype);

    // the element type must be packed; reject otherwise
    if(element_type.id() == ID_verilog_real)
    {
      throw errort().with_location(source_location)
        << "packed array must use packed element type";
    }

    return verilog_array_typet{
      ID_verilog_packed_array, element_type, width, offset, range.increasing()}
      .with_source_location(source_location);
  }
}

/*******************************************************************\

Function: verilog_typecheck_exprt::elaborate_package_scope_typedef

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

typet verilog_typecheck_exprt::elaborate_package_scope_typedef(
  const verilog_package_scope_typet &src)
{
  auto location = src.source_location();

  if(src.subtypes()[1].id() != ID_typedef_type)
    throw errort().with_location(location)
      << "verilog_package_scope expects typedef_type on the rhs";

  auto package_base_name = src.subtypes()[0].get(ID_base_name);
  auto typedef_base_name =
    to_verilog_typedef_type(src.subtypes()[1]).base_name();

  // stitch together
  irep_idt full_identifier =
    verilog_package_identifier(package_base_name, typedef_base_name);

  // look it up
  const symbolt *symbol_ptr;

  if(!ns.lookup(full_identifier, symbol_ptr))
  {
    // must be type
    if(!symbol_ptr->is_type)
      throw errort().with_location(location) << "expected a type identifier";

    return symbol_ptr->type;
  }

  // Not found as a package symbol. Check if it's an interface.
  auto source_identifier =
    id2string(verilog_module_symbol(package_base_name)) + "$source";

  const symbolt *source_symbol_ptr;
  if(!ns.lookup(source_identifier, source_symbol_ptr))
  {
    auto &module_source = source_symbol_ptr->type.find(ID_module_source);

    if(module_source.id() == ID_verilog_interface)
    {
      // Search through the interface's module items for the typedef
      auto &interface_source = to_verilog_module_source(module_source);
      for(auto &item : interface_source.module_items())
      {
        if(item.id() == ID_decl)
        {
          auto &decl = to_verilog_decl(item);
          if(decl.get_class() == ID_typedef)
          {
            for(auto &declarator : decl.declarators())
            {
              if(declarator.base_name() == typedef_base_name)
              {
                // Found the typedef in the interface source.
                // Elaborate its type.
                return elaborate_type(declarator.merged_type(decl.type()));
              }
            }
          }
        }
      }
    }
  }

  throw errort().with_location(location)
    << "symbol " << typedef_base_name << " not found in package";
}

/*******************************************************************\

Function: verilog_typecheck_exprt::elaborate_type

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

typet verilog_typecheck_exprt::elaborate_type(const typet &src)
{
  const auto &source_location = src.source_location();

  if(src.is_nil() || src.id() == ID_reg)
  {
    // it's just a bit, unsigned, four-valued
    auto result =
      verilog_unsignedbv_typet{1}.with_source_location(source_location);
    result.set(ID_C_verilog_type, ID_verilog_logic);
    // Record the "reg" keyword so that $typename can reproduce it,
    // per IEEE 1800-2017 20.6.1.
    if(src.id() == ID_reg)
      result.set(ID_C_verilog_vector_type, ID_reg);
    return result;
  }
  else if(src.id() == ID_signed)
  {
    // Might have subtype
    auto &subtype = to_type_with_subtype(src).subtype();
    if(subtype.is_nil())
    {
      // one bit, signed, four-valued
      auto result =
        verilog_signedbv_typet{1}.with_source_location(source_location);
      result.set(ID_C_verilog_type, ID_verilog_logic);
      return result;
    }
    else
    {
      // recurse, and make that signed
      auto rec = elaborate_type(subtype);

      if(rec.id() == ID_unsignedbv)
      {
        typet dest = signedbv_typet{to_unsignedbv_type(rec).width()};

        auto verilog_type = rec.get(ID_C_verilog_type);
        if(verilog_type != irep_idt{})
          dest.set(ID_C_verilog_type, verilog_type);

        auto verilog_vector_type = rec.get(ID_C_verilog_vector_type);
        if(verilog_vector_type != irep_idt{})
          dest.set(ID_C_verilog_vector_type, verilog_vector_type);

        return dest;
      }
      else if(rec.id() == ID_verilog_unsignedbv)
      {
        typet dest =
          verilog_signedbv_typet{to_verilog_unsignedbv_type(rec).width()};

        auto verilog_type = rec.get(ID_C_verilog_type);
        if(verilog_type != irep_idt{})
          dest.set(ID_C_verilog_type, verilog_type);

        auto verilog_vector_type = rec.get(ID_C_verilog_vector_type);
        if(verilog_vector_type != irep_idt{})
          dest.set(ID_C_verilog_vector_type, verilog_vector_type);

        return dest;
      }
      else
        return rec;
    }
  }
  else if(src.id() == ID_unsigned)
  {
    // Might have subtype
    auto &subtype = to_type_with_subtype(src).subtype();
    if(subtype.is_nil())
    {
      // one bit, unsigned, four-valued
      auto result =
        verilog_unsignedbv_typet{1}.with_source_location(source_location);
      result.set(ID_C_verilog_type, ID_verilog_logic);
      return result;
    }
    else
    {
      // recurse, and make that unsigned
      auto rec = elaborate_type(subtype);

      if(rec.id() == ID_signedbv)
      {
        typet dest = unsignedbv_typet{to_signedbv_type(rec).width()};

        auto verilog_type = rec.get(ID_C_verilog_type);
        if(verilog_type != irep_idt{})
          dest.set(ID_C_verilog_type, verilog_type);

        auto verilog_vector_type = rec.get(ID_C_verilog_vector_type);
        if(verilog_vector_type != irep_idt{})
          dest.set(ID_C_verilog_vector_type, verilog_vector_type);

        return dest;
      }
      else if(rec.id() == ID_verilog_signedbv)
      {
        typet dest =
          verilog_unsignedbv_typet{to_verilog_signedbv_type(rec).width()};

        auto verilog_type = rec.get(ID_C_verilog_type);
        if(verilog_type != irep_idt{})
          dest.set(ID_C_verilog_type, verilog_type);

        auto verilog_vector_type = rec.get(ID_C_verilog_vector_type);
        if(verilog_vector_type != irep_idt{})
          dest.set(ID_C_verilog_vector_type, verilog_vector_type);

        return dest;
      }
      else
        return rec;
    }
  }
  else if(src.id() == ID_verilog_associative_array)
  {
    // The subtype is the element type.
    auto tmp = to_type_with_subtype(src);
    tmp.subtype() = elaborate_type(tmp.subtype());
    return std::move(tmp);
  }
  else if(src.id() == ID_verilog_byte)
  {
    return verilog_byte_typet{}.lower().with_source_location(source_location);
  }
  else if(src.id() == ID_verilog_shortint)
  {
    return verilog_shortint_typet{}.lower().with_source_location(
      source_location);
  }
  else if(src.id() == ID_verilog_int)
  {
    return verilog_int_typet{}.lower().with_source_location(source_location);
  }
  else if(src.id() == ID_verilog_longint)
  {
    return verilog_longint_typet{}.lower().with_source_location(
      source_location);
  }
  else if(src.id() == ID_verilog_integer)
  {
    // four-valued type, signed
    auto result =
      verilog_signedbv_typet{32}.with_source_location(source_location);
    result.set(ID_C_verilog_type, ID_integer);
    return result;
  }
  else if(src.id() == ID_verilog_time)
  {
    // four-valued type, unsigned
    auto result =
      verilog_unsignedbv_typet{64}.with_source_location(source_location);
    result.set(ID_C_verilog_type, ID_verilog_time);
    return result;
  }
  else if(src.id() == ID_verilog_bit)
  {
    // two-valued type
    auto result = unsignedbv_typet{1}.with_source_location(source_location);
    result.set(ID_C_verilog_type, ID_verilog_bit);
    return result;
  }
  else if(src.id() == ID_verilog_logic)
  {
    // four-valued type
    auto result =
      verilog_unsignedbv_typet{1}.with_source_location(source_location);
    result.set(ID_C_verilog_type, ID_verilog_logic);
    return result;
  }
  else if(src.id() == ID_wire)
  {
    // four-valued type
    auto result =
      verilog_unsignedbv_typet{1}.with_source_location(source_location);
    result.set(ID_C_verilog_type, ID_wire);
    return result;
  }
  else if(src.id() == ID_verilog_reg)
  {
    // four-valued type
    auto result =
      verilog_unsignedbv_typet{1}.with_source_location(source_location);
    result.set(ID_C_verilog_type, ID_verilog_reg);
    return result;
  }
  else if(src.id() == ID_verilog_shortreal)
  {
    // 32-bit float, leave as is
    return src;
  }
  else if(src.id() == ID_verilog_real)
  {
    // 64-bit float, leave as is
    return src;
  }
  else if(src.id() == ID_verilog_realtime)
  {
    // 64-bit float, leave as is
    return src;
  }
  else if(src.id() == ID_typedef_type)
  {
    // Look it up!
    auto &typedef_type = to_verilog_typedef_type(src);
    auto base_name = typedef_type.base_name();
    const symbolt *symbol_ptr;
    auto import = typedef_type.import();
    if(import != irep_idt{})
    {
      auto full_identifier = "Verilog::" + id2string(import);

      if(ns.lookup(full_identifier, symbol_ptr))
      {
        DATA_INVARIANT(false, "failed to find imported typedef identifier");
      }
    }
    else
    {
      symbol_ptr = resolve(base_name);
    }

    if(symbol_ptr == nullptr)
      throw errort().with_location(source_location)
        << "type symbol " << base_name << " not found";

    DATA_INVARIANT(symbol_ptr->is_type, "typedef symbols must be types");

    // elaborate that typedef symbol, recursively, if needed
    elaborate_symbol_rec(symbol_ptr->name);

    auto result = symbol_ptr->type; // copy
    return result.with_source_location(source_location);
  }
  else if(src.id() == ID_verilog_enum)
  {
    // Elaborate the base type, and refer to the type symbol that holds the
    // enum names. The default base type is 'int'. Enum types are replaced
    // by their base type when lowering.
    auto &enum_type = to_verilog_enum_type(src);

    if(enum_type.is_elaborated())
      return src;

    auto base_type = enum_type.has_base_type()
                       ? elaborate_type(enum_type.base_type())
                       : signedbv_typet(32);
    const auto identifier = hierarchical_identifier(enum_type.base_name());
    return verilog_enum_typet{std::move(base_type), identifier}
      .with_source_location(source_location);
  }
  else if(src.id() == ID_verilog_event)
  {
    return src;
  }
  else if(src.id() == ID_verilog_packed_array)
  {
    return convert_packed_array_type(to_type_with_subtype(src));
  }
  else if(src.id() == ID_verilog_unpacked_array)
  {
    return convert_unpacked_array_type(to_type_with_subtype(src));
  }
  else if(src.id() == ID_verilog_type_reference)
  {
    auto &type_reference = to_verilog_type_reference(src);
    if(type_reference.expression_op().is_not_nil())
    {
      // the expression is not evaluated
      auto expr = type_reference.expression_op();
      convert_expr(expr);
      return expr.type().with_source_location(source_location);
    }
    else
      return elaborate_type(type_reference.type_op());
  }
  else if(src.id() == ID_to_be_elaborated)
  {
    // recursive call
    return elaborate_type(to_to_be_elaborated_type(src).subtype());
  }
  else if(src.id() == ID_struct || src.id() == ID_union)
  {
    // the declarations of the components
    auto &declaration_list = src.find(ID_declaration_list).get_sub();
    struct_union_typet::componentst components;
    bool is_packed = src.get_bool(ID_packed);

    for(auto &declaration : declaration_list)
    {
      auto &declaration_expr = static_cast<const exprt &>(declaration);
      DATA_INVARIANT(
        declaration.id() == ID_decl, "struct type must have declarations");

      // Convert the type
      auto &type = declaration_expr.type();

      // Convert the declarators
      for(auto &declarator_expr : declaration_expr.operands())
      {
        auto &declarator =
          static_cast<const verilog_declaratort &>(declarator_expr);

        // 1800-2017 7.2.2
        if(is_packed && declarator.has_value())
        {
          throw errort{}.with_location(declarator.source_location())
            << "members of packed "
            << (src.id() == ID_struct ? "structures" : "unions")
            << " shall not be assigned individual default member values";
        }

        // merge the types, and elaborate
        auto merged_type = elaborate_type(declarator.merged_type(type));

        struct_union_typet::componentt component;
        component.type() = std::move(merged_type);
        component.add_source_location() = declarator.source_location();
        component.set_base_name(declarator.base_name());
        component.set_name(declarator.base_name());
        components.push_back(std::move(component));
      }
    }

    if(is_packed)
    {
      // all components must be packed themselves
      for(auto &component : components)
      {
        if(!is_packed_type(component.type()))
        {
          throw errort{}.with_location(component.source_location())
            << "packed compound must not contain unpacked member";
        }
      }
    }

    auto result =
      struct_union_typet{src.id(), std::move(components)}.with_source_location(
        src.source_location());

    if(is_packed)
      result.set(ID_packed, true);

    return result;
  }
  else if(src.id() == ID_verilog_string)
  {
    return src;
  }
  else if(src.id() == ID_type)
  {
    return src;
  }
  else if(src.id() == ID_verilog_void)
  {
    return src;
  }
  else if(src.id() == ID_verilog_chandle)
  {
    return src;
  }
  else if(src.id() == ID_verilog_class_type)
  {
    auto identifier = src.get(ID_identifier);

    if(identifier.empty())
    {
      const auto base_name = src.get(ID_base_name);

      std::vector<irep_idt> candidates;
      static const std::string package_prefix = "Verilog::package::";
      const auto package = src.get(ID_verilog_package);

      if(package == "$unit")
      {
        // $unit::class
        candidates.push_back(verilog_module_symbol(base_name));
      }
      else if(!package.empty())
      {
        // package::class
        candidates.push_back(verilog_package_identifier(package, base_name));
      }
      else
      {
        if(!current_class_identifier.empty())
          candidates.emplace_back(
            id2string(current_class_identifier) + "::" + id2string(base_name));

        if(has_prefix(id2string(module_identifier), package_prefix))
        {
          auto package_name =
            std::string{id2string(module_identifier), package_prefix.size()};
          candidates.push_back(
            verilog_package_identifier(package_name, base_name));
        }
        else if(!module_identifier.empty())
        {
          candidates.emplace_back(
            id2string(module_identifier) + "::" + id2string(base_name));
        }

        candidates.push_back(verilog_module_symbol(base_name));
      }

      for(const auto &candidate : candidates)
      {
        const symbolt *symbol;
        if(
          !ns.lookup(candidate, symbol) &&
          symbol->type.id() == ID_verilog_class_type)
        {
          auto result = symbol->type;
          result.add_source_location() = source_location;
          return result;
        }
      }

      throw errort{}.with_location(source_location)
        << "unknown class `" << base_name << '\'';
    }

    return src;
  }
  else if(src.id() == ID_verilog_interface)
  {
    // interface type used as a port or variable type
    auto result =
      verilog_module_instance_typet{}.with_source_location(source_location);
    result.set(ID_base_name, src.get(ID_base_name));

    // the parameters of the interface, given by the instantiation of the
    // design element, see set_interface_port_types
    auto &interface_type = src.find(ID_C_verilog_interface_type);
    if(interface_type.is_not_nil())
      result.add(ID_C_verilog_interface_type) = interface_type;

    return result;
  }
  else if(src.id() == ID_verilog_virtual_interface)
  {
    // virtual interface variable (IEEE 1800-2017 25.9)
    return src;
  }
  else if(src.id() == ID_verilog_package_scope)
  {
    // package::typedef
    return elaborate_package_scope_typedef(to_verilog_package_scope_type(src));
  }
  else if(src.id() == ID_verilog_queue || src.id() == ID_verilog_dynamic_array)
  {
    // The subtype is the element type.
    auto tmp = to_type_with_subtype(src);
    tmp.subtype() = elaborate_type(tmp.subtype());
    return std::move(tmp);
  }
  else if(src.id() == ID_const)
  {
    auto tmp = to_type_with_subtype(src).subtype();
    tmp = elaborate_type(tmp);
    tmp.set(ID_C_const, true);
    return tmp;
  }
  else
  {
    throw errort().with_location(source_location)
      << "unexpected type: `" << src.id() << "'";
  }
}
