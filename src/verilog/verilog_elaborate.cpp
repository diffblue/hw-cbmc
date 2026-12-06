/*******************************************************************\

Module: Verilog Elaboration

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/mathematical_types.h>
#include <util/prefix.h>

#include "aval_bval_encoding.h"
#include "convert_literals.h"
#include "verilog_bind.h"
#include "verilog_bits.h"
#include "verilog_typecheck.h"
#include "verilog_types.h"

/// The type and value of a parameter symbol, given the type of the
/// parameter (the declared type, or the type of the value when there is
/// no declared type) and its constant-folded value. Constant folding
/// yields a constant of the Verilog type of the value, which may lack
/// attributes of the declared type, e.g. its range. In line with the
/// typing of literals, constant folding gives a four-valued value that
/// does not actually contain x/z the two-valued type; the parameter then
/// gets the two-valued modelling of the declared type.
std::pair<typet, exprt>
verilog_typecheckt::parameter_type_and_value(const typet &type, exprt folded)
{
  if(!folded.is_constant())
    return {folded.type(), folded};

  // The types are equal up to attributes; use the declared one.
  if(folded.type() == type)
    folded.type() = type;
  else if(is_four_valued(type) && !is_four_valued(folded.type()))
  {
    // The value has no x/z, and hence has the two-valued type.
    auto two_valued_type = make_two_valued(type);
    auto value_opt = numeric_cast<mp_integer>(folded);
    if(
      value_opt.has_value() &&
      verilog_bits_opt(two_valued_type) == verilog_bits_opt(folded.type()))
    {
      auto value = from_integer(*value_opt, two_valued_type);
      value.add_source_location() = folded.source_location();
      return {two_valued_type, std::move(value)};
    }
  }

  return {folded.type(), folded};
}

/// Record the net/variable declaration kind (reg or wire) on the
/// elaborated type, so that $typename can reproduce it per
/// IEEE 1800-2017 20.6.1.  The kind is stored in C_verilog_vector_type,
/// which already carries this information for packed vectors; here we
/// also cover the scalar case.  Only bit-vector types that
/// do not already carry the attribute are annotated.
static void set_verilog_net_kind(typet &type, const irep_idt &kind)
{
  if(
    (type.id() == ID_unsignedbv || type.id() == ID_signedbv ||
     type.id() == ID_verilog_unsignedbv || type.id() == ID_verilog_signedbv ||
     type.id() == ID_bool) &&
    type.get(ID_C_verilog_vector_type).empty())
  {
    type.set(ID_C_verilog_vector_type, kind);
  }
}

void verilog_typecheckt::collect_port_symbols(const verilog_declt &decl)
{
  DATA_INVARIANT(decl.id() == ID_decl, "port declaration id");
  DATA_INVARIANT(
    decl.declarators().size() == 1,
    "port declarations must have one declarator");

  const auto &declarator = decl.declarators().front();

  const irep_idt &base_name = declarator.base_name();
  const irep_idt &port_class = decl.get_class();

  irep_idt identifier = hierarchical_identifier(base_name);

  if(port_class.empty())
  {
    // done when we see the proper declaration
  }
  else if(port_class == ID_verilog_port_expression)
  {
    // not supported yet
    throw errort{}.with_location(decl.source_location())
      << "no support for port expressions";
  }
  else
  {
    // add the symbol
    typet type = elaborate_type(declarator.merged_type(decl.type()));

    symbolt new_symbol{identifier, type, mode};

    if(port_class == ID_input)
    {
      new_symbol.is_input = true;
    }
    else if(port_class == ID_output)
    {
      new_symbol.is_output = true;
    }
    else if(port_class == ID_output_register)
    {
      new_symbol.is_output = true;
      new_symbol.is_lvalue = true;
    }
    else if(port_class == ID_inout)
    {
      new_symbol.is_input = true;
      new_symbol.is_output = true;
    }
    else if(port_class == ID_verilog_ref)
    {
      new_symbol.is_input = false;
      new_symbol.is_output = false;
      new_symbol.is_lvalue = true;
    }
    else
      DATA_INVARIANT(false, "unexpected port class");

    new_symbol.module = verilog_root_module_identifier();
    new_symbol.value.make_nil();
    new_symbol.base_name = base_name;
    new_symbol.pretty_name = strip_verilog_root_prefix(new_symbol.name);

    // When using ANSI style, input ports may have an
    // elaboration-time constant default value
    auto &default_value = declarator.value();
    if(default_value.is_not_nil())
    {
      if(new_symbol.is_output)
        throw errort{}.with_location(default_value.source_location())
          << "output ports must not have a default value";

      auto value = default_value;
      convert_expr(value);
      auto elaborated_value = elaborate_constant_expression_check(value);
      new_symbol.value = elaborated_value;
    }

    add_symbol(std::move(new_symbol));
  }
}

irep_idt verilog_typecheckt::class_identifier(const irep_idt &base_name) const
{
  static const std::string package_prefix = "Verilog::package::";

  if(!current_class_identifier.empty())
  {
    return id2string(current_class_identifier) + "::" + id2string(base_name);
  }
  else if(has_prefix(id2string(module_identifier), package_prefix))
  {
    auto package_name =
      std::string{id2string(module_identifier), package_prefix.size()};
    return verilog_package_identifier(package_name, base_name);
  }
  else if(!module_identifier.empty())
  {
    return id2string(module_identifier) + "::" + id2string(base_name);
  }
  else
  {
    return verilog_module_symbol(base_name);
  }
}

bool verilog_typecheckt::is_class_constructor(
  const verilog_function_or_task_declt &decl) const
{
  return decl.get_class() == ID_function && !current_class_identifier.empty() &&
         decl.base_name() == "new" && decl.type().is_nil();
}

void verilog_typecheckt::collect_symbols(
  const typet &type,
  const verilog_parameter_declt::declaratort &declarator)
{
  // A localparam or parameter declarator.
  auto base_name = declarator.base_name();

  auto full_identifier = hierarchical_identifier(base_name);

  // Is this a type or a value parameter?
  if(type.id() == ID_type)
  {
    // A type parameter requires a type as its value. The value may have
    // been overridden by an ordered/named parameter assignment at the
    // instantiation (e.g. "sub #(123)"), in which case it is not a type.
    if(declarator.value().id() != ID_type)
    {
      throw errort{}.with_location(declarator.source_location())
        << "parameter port " << base_name
        << " is a type parameter, but a value was given";
    }

    // much like a typedef
    auto symbol_type =
      to_be_elaborated_typet{to_type_expr(declarator.value()).type()};

    type_symbolt symbol{full_identifier, symbol_type, mode};

    symbol.module = verilog_root_module_identifier();
    symbol.base_name = base_name;
    symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
    symbol.is_macro = true;
    symbol.value = nil_exprt{};
    symbol.location = declarator.source_location();

    add_symbol(std::move(symbol));
  }
  else // It's a value parameter.
  {
    // The default value is optional, and then it's an error if it is not
    // supplied in the instantiation.  This is checked in set_parameter_values(...).
    // A parameter of a class or of the top-level module may still have
    // no value.

    // If there's no type, parameters take the type of the final
    // value. We signal this using the special type "derive_from_value".
    // The declarator may carry unpacked array dimensions
    // (e.g. "parameter logic [3:0] p [73] = ...") that are merged
    // with the declaration type here.
    auto merged = type.is_nil() ? typet{derive_from_value_typet()}
                                : declarator.merged_type(type);
    auto symbol_type = to_be_elaborated_typet(merged);

    symbolt symbol{full_identifier, symbol_type, mode};

    symbol.module = verilog_root_module_identifier();
    symbol.base_name = base_name;
    symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
    symbol.is_macro = true;
    symbol.value = declarator.value();
    symbol.location = declarator.source_location();

    add_symbol(std::move(symbol));
  }
}

void verilog_typecheckt::collect_symbols(
  const verilog_property_declarationt &declaration)
{
  auto base_name = declaration.base_name();
  auto identifier = hierarchical_identifier(base_name);

  symbolt symbol{identifier, verilog_sva_named_property_typet{}, mode};
  symbol.base_name = base_name;
  symbol.location = declaration.source_location();
  symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
  symbol.module = verilog_root_module_identifier();
  symbol.value = nil_exprt();

  add_symbol(symbol);

  function_or_task_name = symbol.name;

  for(auto &port : declaration.ports())
    for(auto &declarator : port.declarators())
    {
      auto port_identifier = hierarchical_identifier(declarator.base_name());
      symbolt port_symbol{port_identifier, typet{ID_verilog_untyped}, mode};
      port_symbol.base_name = declarator.base_name();
      port_symbol.location = declarator.source_location();
      port_symbol.pretty_name = strip_verilog_root_prefix(port_symbol.name);
      port_symbol.module = verilog_root_module_identifier();
      port_symbol.value.make_nil();
      symbol_table.add(port_symbol);
    }

  function_or_task_name = "";
}

void verilog_typecheckt::collect_symbols(
  const verilog_sequence_declarationt &declaration)
{
  auto base_name = declaration.base_name();
  auto identifier = hierarchical_identifier(base_name);

  symbolt symbol{identifier, verilog_sva_named_sequence_typet{}, mode};
  symbol.base_name = base_name;
  symbol.location = declaration.source_location();
  symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
  symbol.module = verilog_root_module_identifier();
  symbol.value = nil_exprt();

  add_symbol(symbol);

  function_or_task_name = symbol.name;

  for(auto &port : declaration.ports())
    for(auto &declarator : port.declarators())
    {
      auto port_identifier = hierarchical_identifier(declarator.base_name());
      symbolt port_symbol{port_identifier, typet{ID_verilog_untyped}, mode};
      port_symbol.base_name = declarator.base_name();
      port_symbol.location = declarator.source_location();
      port_symbol.pretty_name = strip_verilog_root_prefix(port_symbol.name);
      port_symbol.module = verilog_root_module_identifier();
      port_symbol.value.make_nil();
      symbol_table.add(port_symbol);
    }

  function_or_task_name = "";
}

void verilog_typecheckt::collect_symbols(const verilog_classt &class_decl)
{
  auto identifier = class_identifier(class_decl.base_name());

  symbolt symbol{identifier, typet{ID_verilog_class_type}, mode};
  symbol.module = verilog_root_module_identifier();
  symbol.base_name = class_decl.base_name();
  symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
  symbol.is_type = true;
  symbol.location = class_decl.source_location();
  symbol.type.set(ID_base_name, class_decl.base_name());
  symbol.type.set(ID_identifier, identifier);

  add_symbol(std::move(symbol));

  const auto old_class_identifier = current_class_identifier;
  current_class_identifier = identifier;

  for(auto &parameter_port_decl : class_decl.parameter_port_decls())
  {
    collect_symbols(parameter_port_decl.type());
    for(auto &declarator : parameter_port_decl.declarators())
      collect_symbols(parameter_port_decl.type(), declarator);
  }

  for(auto &item : class_decl.module_items())
    collect_symbols(item);

  current_class_identifier = old_class_identifier;
}

void verilog_typecheckt::collect_symbols(const typet &type)
{
  // These types are not yet converted.
  if(type.id() == ID_verilog_enum)
  {
    // These have a body, with enum constants, and an optional base type.
    const auto &enum_type = to_verilog_enum_type(type);

    if(enum_type.has_base_type())
      collect_symbols(enum_type.base_type());

    // The type needs to be converted later, as it may
    // depend on other elaboration-time constants.
    auto tbd_type = to_be_elaborated_typet(enum_type);

    // Add the enum names to the symbol table for subsequent elaboration.
    // Values are given, or the previous plus one, starting with value '0'.
    exprt initializer = from_integer(0, integer_typet());

    for(auto &enum_name : enum_type.enum_names())
    {
      // The initializer will also be converted later.
      if(enum_name.value().is_not_nil())
        initializer = enum_name.value();

      exprt value = verilog_implicit_typecast_exprt(initializer, tbd_type);
      value.add_source_location() = enum_name.source_location();

      const auto base_name = enum_name.base_name();
      const auto identifier = hierarchical_identifier(base_name);
      symbolt enum_name_symbol(identifier, tbd_type, mode);
      enum_name_symbol.pretty_name =
        strip_verilog_root_prefix(enum_name_symbol.name);
      enum_name_symbol.module = verilog_root_module_identifier();
      enum_name_symbol.base_name = base_name;
      enum_name_symbol.value = std::move(value);
      enum_name_symbol.is_macro = true;
      enum_name_symbol.is_file_local = true;
      enum_name_symbol.location = enum_name.source_location();
      add_symbol(std::move(enum_name_symbol));

      initializer = plus_exprt(
        verilog_implicit_typecast_exprt(initializer, tbd_type),
        verilog_implicit_typecast_exprt(
          from_integer(1, integer_typet()), tbd_type));
    }

    // copy the type
    auto enum_type_copy = enum_type;

    for(auto &enum_name : enum_type_copy.enum_names())
    {
      const auto base_name = enum_name.base_name();
      const auto identifier = hierarchical_identifier(base_name);
      enum_name.identifier(identifier);
    }

    // Add a symbol for the enum to the symbol table.
    // This allows looking up the enum name identifiers.
    {
      const auto identifier = hierarchical_identifier(enum_type.base_name());
      type_symbolt enum_type_symbol(identifier, enum_type_copy, mode);
      enum_type_symbol.module = verilog_root_module_identifier();
      enum_type_symbol.is_file_local = true;
      enum_type_symbol.location = enum_type.source_location();
      add_symbol(std::move(enum_type_symbol));
    }
  }
  else if(type.id() == ID_struct || type.id() == ID_union)
  {
    // 1800-2017 6.19.3: an anonymous enum declared as a struct or union
    // member does not create a scope; its enum constants go into the
    // enclosing scope. Recurse into the members to collect them.
    for(auto &member : type.find(ID_declaration_list).get_sub())
    {
      const auto &member_decl = static_cast<const exprt &>(member);
      if(member_decl.id() == ID_decl)
        collect_symbols(static_cast<const typet &>(member_decl.find(ID_type)));
    }
  }
  else if(type.id() == ID_verilog_packed_array)
  {
    // Recurse into the element type, which may be a struct/union/enum.
    collect_symbols(to_type_with_subtype(type).subtype());
  }
}

/// Returns true iff the given (pre-elaboration) type is a
/// two-valued data type, recursing into packed arrays.
static bool is_two_valued_type(const typet &type)
{
  if(
    type.id() == ID_verilog_bit || type.id() == ID_verilog_byte ||
    type.id() == ID_verilog_shortint || type.id() == ID_verilog_int ||
    type.id() == ID_verilog_longint)
  {
    return true;
  }
  else if(type.id() == ID_verilog_packed_array)
    return is_two_valued_type(to_type_with_subtype(type).subtype());
  else
    return false;
}

/// Returns true iff the given elaborated type is a two-valued data type.
/// Elaborated packed vectors are two-valued bit-vector types, with the
/// four-valued keyword (logic, reg, wire) recorded as an annotation.
static bool is_two_valued_elaborated_type(const typet &type)
{
  if(type.id() == ID_verilog_signedbv || type.id() == ID_verilog_unsignedbv)
    return false;
  else if(!type.get(ID_C_verilog_vector_type).empty())
    return false;
  else if(
    type.get(ID_C_verilog_type) == ID_verilog_logic ||
    type.get(ID_C_verilog_type) == ID_integer ||
    type.get(ID_C_verilog_type) == ID_verilog_time)
  {
    return false;
  }
  else if(type.id() == ID_verilog_packed_array)
    return is_two_valued_elaborated_type(to_type_with_subtype(type).subtype());
  else
    return true;
}

/// Returns true iff the given (unconverted) value of an enumeration
/// name evaluates to a constant that contains x or z.
bool verilog_typecheckt::enum_name_value_has_xz(exprt value)
{
  convert_expr(value);
  auto folded = elaborate_constant_expression_check(std::move(value));

  return folded.is_constant() && is_four_valued(folded.type()) &&
         aval_bval_has_xz(lower_to_aval_bval(to_constant_expr(folded)));
}

/// Checks the value of the enumeration name given by \p symbol,
/// a member of the given enumeration type, against the rules in
/// 1800-2017 6.19. The type of the enumeration names is given
/// by \p elaborated_type.
void verilog_typecheckt::check_enum_name_value(
  const verilog_enum_typet &enum_type,
  const symbolt &symbol,
  const typet &elaborated_type)
{
  const auto &enum_names = enum_type.enum_names();

  // find the enumeration name
  std::size_t index = 0;
  while(index < enum_names.size() &&
        enum_names[index].base_name() != symbol.base_name)
  {
    index++;
  }

  if(index == enum_names.size())
    return; // not an enumeration name, e.g., a parameter with an enum type

  const auto &value = enum_names[index].value();

  if(value.is_not_nil())
  {
    // 1800-2017 6.19: "If the integer value expression is a sized literal
    // constant, it shall be an error if the size is different from the
    // enum base type, even if the value is within the representable range."
    if(value.id() == ID_constant && value.type().is_nil())
    {
      auto size = integral_literal_size(to_constant_expr(value).get_value());
      if(size.has_value() && *size != get_width(elaborated_type))
      {
        throw errort().with_location(value.source_location())
          << "size of enumeration value literal (" << *size
          << ") differs from the size of the enumeration base type ("
          << get_width(elaborated_type) << ')';
      }
    }

    // 1800-2017 6.19: "An enumerated name with x or z assignments assigned
    // to an enum with no explicit data type or an explicit 2-state
    // declaration shall be a syntax error."
    // The base type is elaborated, as it may be a typedef.
    bool two_valued_base_type =
      !enum_type.has_base_type() ||
      is_two_valued_elaborated_type(elaborate_type(enum_type.base_type()));

    if(two_valued_base_type && enum_name_value_has_xz(value))
    {
      throw errort().with_location(value.source_location())
        << "enumeration value with x or z requires a four-valued base type";
    }
  }
  else if(index != 0)
  {
    // 1800-2017 6.19: "An unassigned enumerated name that follows an enum
    // name with x or z assignments shall be a syntax error."
    const auto &previous_value = enum_names[index - 1].value();
    if(previous_value.is_not_nil() && enum_name_value_has_xz(previous_value))
    {
      throw errort().with_location(symbol.location)
        << "enumeration name without value follows a name with x or z";
    }
  }
}

void verilog_typecheckt::collect_symbols(const verilog_declt &decl)
{
  // There may be symbols in the type (say an enum).
  collect_symbols(decl.type());

  const auto decl_class = decl.get_class();

  // Typedef?
  if(decl_class == ID_typedef)
  {
    for(auto &declarator : decl.declarators())
    {
      DATA_INVARIANT(declarator.id() == ID_declarator, "must have declarator");

      auto base_name = declarator.base_name();
      auto full_identifier = hierarchical_identifier(base_name);
      auto type = to_be_elaborated_typet{declarator.merged_type(decl.type())};

      symbolt symbol{full_identifier, std::move(type), mode};

      symbol.module = verilog_root_module_identifier();
      symbol.base_name = base_name;
      symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
      symbol.is_macro = true;
      symbol.is_type = true;
      symbol.location = declarator.source_location();
      symbol.value = nil_exprt();

      add_symbol(std::move(symbol));
    }
  }
  else if(
    decl_class == ID_input || decl_class == ID_output ||
    decl_class == ID_output_register || decl_class == ID_inout ||
    decl_class == ID_verilog_ref || decl_class == ID_verilog_no_direction)
  {
    // If these are inputs/outputs of a function/task, then
    // adjust the function/task signature.
    if(function_or_task_name.empty())
    {
      symbolt symbol;

      symbol.mode = mode;
      symbol.module = verilog_root_module_identifier();
      symbol.value.make_nil();

      if(decl_class == ID_input)
        symbol.is_input = true;
      else if(decl_class == ID_output)
        symbol.is_output = true;
      else if(decl_class == ID_output_register)
      {
        symbol.is_output = true;
        symbol.is_lvalue = true;
      }
      else if(decl_class == ID_inout)
      {
        symbol.is_input = true;
        symbol.is_output = true;
      }
      else if(decl_class == ID_verilog_no_direction)
      {
        // functions/tasks only
        DATA_INVARIANT(false, "unexpected verilog_no_direction");
      }

      for(auto &declarator : decl.declarators())
      {
        DATA_INVARIANT(
          declarator.id() == ID_declarator, "must have declarator");

        symbol.base_name = declarator.base_name();
        symbol.location = declarator.source_location();
        symbol.type = elaborate_type(declarator.merged_type(decl.type()));

        if(symbol.base_name.empty())
        {
          throw errort().with_location(decl.source_location())
            << "empty symbol name";
        }

        symbol.name = hierarchical_identifier(symbol.base_name);
        symbol.pretty_name = strip_verilog_root_prefix(symbol.name);

        auto result = symbol_table.get_writeable(symbol.name);

        if(result == nullptr)
        {
          symbol_table.add(symbol);
        }
        else
        {
          symbolt &osymbol = *result;

          // 1800-2017 23.2.2.1
          // "Once a name is used in a port declaration, it shall not be declared
          // again in another port declaration"
          if(osymbol.is_input || osymbol.is_output)
          {
            throw errort().with_location(declarator.source_location())
              << "port `" << symbol.base_name << "' is alrady declared";
          }

          if(symbol.type != osymbol.type)
          {
            if(get_width(symbol.type) > get_width(osymbol.type))
              osymbol.type = symbol.type;
          }

          osymbol.is_input = symbol.is_input;
          osymbol.is_output = symbol.is_output;
          osymbol.is_lvalue = symbol.is_lvalue || osymbol.is_lvalue;

          // a variable can't be an input as well
          if(osymbol.is_input && osymbol.is_lvalue)
          {
            throw errort().with_location(declarator.source_location())
              << "port `" << symbol.base_name
              << "' is declared both as input and as register";
          }
        }

        symbols_added.push_back(symbol.name);
      }

      // The interface ports of a design element with a non-ANSI header
      // are declared in the body. Their interfaces are instantiated
      // right away, as for the ports in an ANSI header.
      if(decl.type().id() == ID_verilog_interface)
        instantiate_interface_ports(decl);
    }
    else
    {
      symbolt &function_or_task_symbol =
        symbol_table.get_writeable_ref(function_or_task_name);

      // Terminology clash: these aren't called 'parameters'
      // in Verilog terminology, but inputs and outputs.
      // We'll use the C terminology, and call them parameters.
      // Not to be confused with module parameters.
      code_typet::parameterst &parameters =
        to_code_type(function_or_task_symbol.type).parameters();

      symbolt symbol;
      bool input = false, output = false;

      symbol.mode = mode;
      symbol.module = verilog_root_module_identifier();
      symbol.value.make_nil();
      symbol.is_lvalue = true; // even inputs can be assigned

      if(decl_class == ID_input)
      {
        input = true;
      }
      else if(decl_class == ID_output)
      {
        output = true;
      }
      else if(decl_class == ID_output_register)
      {
        output = true;
      }
      else if(decl_class == ID_inout)
      {
        input = true;
        output = true;
      }
      else if(decl_class == ID_verilog_ref)
      {
        // 1800-2017 13.5.2: a ref argument aliases the actual. We
        // approximate this by copying the actual in on entry and copying
        // the (possibly modified) value back out on return, i.e. we treat
        // ref like inout.
        input = true;
        output = true;
      }
      else if(decl_class == ID_verilog_no_direction)
      {
        // Otherwise, use the direction of the previous port.
        if(parameters.empty())
        {
          // For the first port, the default direction is 'input'.
          input = true;
        }
        else
        {
          // Otherwise, use the direction of the previous port.
          input = parameters.back().get_bool(ID_input);
          output = parameters.back().get_bool(ID_output);
        }
      }

      for(auto &declarator : decl.declarators())
      {
        DATA_INVARIANT(
          declarator.id() == ID_declarator, "must have declarator");

        symbol.base_name = declarator.base_name();

        if(symbol.base_name.empty())
        {
          throw errort().with_location(decl.source_location())
            << "empty symbol name";
        }

        symbol.type = elaborate_type(declarator.merged_type(decl.type()));
        symbol.name = hierarchical_identifier(symbol.base_name);
        symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
        symbol.location = declarator.source_location();

        // Record the direction on the symbol as well, so that a subsequent
        // data declaration of the same name is recognised as a type
        // redeclaration of the port (1800-2017 13.3).
        symbol.is_input = input;
        symbol.is_output = output;

        if(input || output)
        {
          parameters.push_back(code_typet::parametert(symbol.type));
          code_typet::parametert &parameter = parameters.back();
          parameter.set_base_name(symbol.base_name);
          parameter.set_identifier(symbol.name);
          parameter.set(ID_output, output);
          parameter.set(ID_input, input);

          // 1800-2017 13.5.3: default argument value. The standard
          // evaluates the default in the scope that contains the
          // subroutine declaration, each time a call uses it. We require
          // the default to be an elaboration-time constant, and evaluate
          // it here, in the declaring scope, once. This avoids resolving
          // identifiers in the scope of the caller. Since a constant is
          // not an lvalue, we only permit defaults for input arguments.
          if(declarator.has_value())
          {
            require_system_verilog(
              "default argument value", declarator.source_location());

            if(!input || output)
            {
              throw errort().with_location(declarator.source_location())
                << "default value for argument `" << symbol.base_name
                << "' is only supported for input arguments";
            }

            exprt default_value = declarator.value();

            // Identifiers in the default are resolved in the scope that
            // contains the subroutine, not in the subroutine itself.
            const irep_idt saved_function_or_task_name = function_or_task_name;
            function_or_task_name = irep_idt{};
            convert_expr(default_value);
            function_or_task_name = saved_function_or_task_name;

            assignment_conversion(default_value, symbol.type);

            parameter.default_value() =
              elaborate_constant_expression_check(std::move(default_value));
          }
        }

        auto result = symbol_table.symbols.find(symbol.name);

        if(result != symbol_table.symbols.end())
        {
          throw errort().with_location(decl.source_location())
            << "symbol `" << symbol.base_name << "' is already declared";
        }

        symbol_table.add(symbol);
      }
    }
  }
  else if(
    decl_class == ID_wire || decl_class == ID_supply0 ||
    decl_class == ID_supply1 || decl_class == ID_triand ||
    decl_class == ID_trior || decl_class == ID_trireg ||
    decl_class == ID_tri0 || decl_class == ID_tri1 || decl_class == ID_uwire ||
    decl_class == ID_wire || decl_class == ID_wand || decl_class == ID_wor)
  {
    // IEEE 1800-2017 6.7.1: nets require a four-valued data type
    if(is_two_valued_type(decl.type()))
    {
      throw errort().with_location(decl.source_location())
        << "nets must have a four-valued data type";
    }

    symbolt symbol;

    symbol.mode = mode;
    symbol.module = verilog_root_module_identifier();
    symbol.value = nil_exprt();

    for(auto &declarator : decl.declarators())
    {
      DATA_INVARIANT(declarator.id() == ID_declarator, "must have declarator");

      symbol.base_name = declarator.base_name();
      symbol.location = declarator.source_location();
      symbol.type = elaborate_type(declarator.merged_type(decl.type()));
      set_verilog_net_kind(symbol.type, ID_wire);

      if(symbol.base_name.empty())
      {
        throw errort().with_location(decl.source_location());
        error() << "empty symbol name" << eom;
      }

      symbol.name = hierarchical_identifier(symbol.base_name);
      symbol.pretty_name = strip_verilog_root_prefix(symbol.name);

      auto result = symbol_table.get_writeable(symbol.name);

      if(result == nullptr)
      {
        // new identifier
        symbol_table.add(symbol);
      }
      else
      {
        // We have an existing symbol with that name.
        // This is ok for certain symbols, e.g., input/wire, output/reg.
        symbolt &osymbol = *result;

        if(osymbol.is_input || osymbol.is_output)
        {
          // wire + input is ok
          // wire + output is ok
        }
        else
        {
          throw errort().with_location(decl.source_location())
            << "symbol `" << symbol.base_name << "' is already declared";
        }

        // change of type?
        if(symbol.type != osymbol.type)
        {
          if(get_width(symbol.type) > get_width(osymbol.type))
            osymbol.type = symbol.type;
        }
      }

      symbols_added.push_back(symbol.name);
    }
  }
  else if(
    decl_class == ID_reg || decl_class == ID_var ||
    decl_class == ID_verilog_interconnect)
  {
    if(decl_class == ID_verilog_interconnect)
      throw errort().with_location(decl.source_location())
        << "no support for interconnect nets";

    symbolt symbol;

    symbol.mode = mode;
    symbol.module = verilog_root_module_identifier();
    symbol.value = nil_exprt();
    symbol.is_lvalue = true;

    for(auto &declarator : decl.declarators())
    {
      DATA_INVARIANT(declarator.id() == ID_declarator, "must have declarator");

      symbol.base_name = declarator.base_name();
      symbol.location = declarator.source_location();
      symbol.type = elaborate_type(declarator.merged_type(decl.type()));

      if(symbol.base_name.empty())
      {
        throw errort().with_location(decl.source_location())
          << "empty symbol name";
      }

      symbol.name = hierarchical_identifier(symbol.base_name);
      symbol.pretty_name = strip_verilog_root_prefix(symbol.name);

      auto result = symbol_table.get_writeable(symbol.name);

      if(result == nullptr)
      {
        // fresh identifier
        symbol_table.add(symbol);
      }
      else
      {
        symbolt &osymbol = *result;

        // we allow re-declaration if the original symbol
        // is an output (not: an input/output).
        if(osymbol.is_output && !osymbol.is_input)
        {
          // The type isn't required to match.
          // We'll make it bigger, if need be.
          if(symbol.type != osymbol.type)
          {
            if(get_width(symbol.type) > get_width(osymbol.type))
              osymbol.type = symbol.type;
          }

          osymbol.is_lvalue = true;
        }
        else if(
          !function_or_task_name.empty() &&
          (osymbol.is_input || osymbol.is_output))
        {
          // 1800-2017 13.3 / A.2.6: an old-style task or function port may
          // be declared with a direction (e.g. "input value;") and then
          // given a type by a subsequent data declaration (e.g.
          // "integer value;"). The data declaration redeclares the type of
          // the port rather than introducing a new variable.
          osymbol.type = symbol.type;

          // Keep the enclosing subroutine's signature in sync.
          symbolt &function_or_task_symbol =
            symbol_table.get_writeable_ref(function_or_task_name);
          for(auto &parameter :
              to_code_type(function_or_task_symbol.type).parameters())
          {
            if(parameter.get_identifier() == osymbol.name)
            {
              parameter.type() = symbol.type;
              break;
            }
          }
        }
        else
        {
          throw errort().with_location(decl.source_location())
            << "variable `" << symbol.base_name << "' is already declared, at "
            << osymbol.location;
        }
      }

      symbols_added.push_back(symbol.name);
    }
  }
  else
  {
    DATA_INVARIANT(false, "unexpected decl class " + id2string(decl_class));
  }
}

void verilog_typecheckt::collect_symbols(
  const verilog_function_or_task_declt &decl)
{
  typet return_type;

  if(decl.get_class() == ID_function)
  {
    if(is_class_constructor(decl))
      return_type = typet{ID_verilog_void};
    else
      return_type = elaborate_type(decl.type());
  }
  else
    return_type = empty_typet();

  auto base_name = decl.base_name();
  auto identifier = hierarchical_identifier(base_name);
  symbolt symbol{identifier, code_typet{{}, std::move(return_type)}, mode};

  symbol.base_name = base_name;
  symbol.location = decl.source_location();
  symbol.pretty_name = strip_verilog_root_prefix(symbol.name);
  symbol.module = verilog_root_module_identifier();
  symbol.value = verilog_tf_sourcet{decl}; // copy the entire declaration

  add_symbol(symbol);

  function_or_task_name = symbol.name;

  // do the ANSI-style ports, if applicable
  for(auto &port_decl : decl.ports())
  {
    // These must have one declarator exactly.
    DATA_INVARIANT(
      port_decl.declarators().size() == 1, "must have one port declarator");
    collect_symbols(port_decl); // rec. call
  }

  // add a symbol for the return value of functions, if applicable

  if(
    decl.get_class() == ID_function &&
    to_code_type(symbol.type).return_type().id() != ID_verilog_void)
  {
    symbolt return_symbol;
    return_symbol.is_lvalue = true;
    return_symbol.mode = symbol.mode;
    return_symbol.module = verilog_root_module_identifier();
    return_symbol.base_name = symbol.base_name;
    return_symbol.value = nil_exprt();
    return_symbol.type = to_code_type(symbol.type).return_type();
    // The return value is implicitly declared by the function itself
    // (1800-2017 13.4.1); point there for diagnostics such as a conflicting
    // redeclaration inside the function body.
    return_symbol.location = symbol.location;

    return_symbol.name =
      id2string(symbol.name) + "." + id2string(symbol.base_name);

    return_symbol.pretty_name = strip_verilog_root_prefix(return_symbol.name);

    symbol_table.add(return_symbol);
  }

  // collect symbols in the declarations within the task/function
  for(auto &sub_decl : decl.declarations())
    collect_symbols(sub_decl);

  for(auto &statement : decl.body().statements())
    collect_symbols(statement);

  function_or_task_name = "";
}

void verilog_typecheckt::collect_symbols(const verilog_lett &let)
{
  // These have one declarator.
  auto &declarator = let.declarator();

  // We don't currently do let ports
  if(declarator.type().is_not_nil())
  {
    throw errort().with_location(let.source_location())
      << "let ports not supported yet";
  }

  const irep_idt &base_name = declarator.base_name();
  irep_idt identifier = hierarchical_identifier(base_name);

  // The range type is always derived from the type of the
  // value expression.
  auto type = to_be_elaborated_typet(derive_from_value_typet());

  // add the symbol
  symbolt new_symbol(identifier, type, mode);

  new_symbol.module = verilog_root_module_identifier();
  new_symbol.is_macro = true;
  new_symbol.value = declarator.value();
  new_symbol.base_name = base_name;
  new_symbol.pretty_name = strip_verilog_root_prefix(new_symbol.name);

  let_symbols.insert(new_symbol.name);

  add_symbol(std::move(new_symbol));
}

void verilog_typecheckt::collect_symbols(const verilog_statementt &statement)
{
  if(
    statement.id() == ID_verilog_immediate_assert ||
    statement.id() == ID_verilog_immediate_assume ||
    statement.id() == ID_verilog_immediate_cover)
  {
  }
  else if(
    statement.id() == ID_verilog_assert_property ||
    statement.id() == ID_verilog_assume_property ||
    statement.id() == ID_verilog_restrict_property ||
    statement.id() == ID_verilog_cover_property ||
    statement.id() == ID_verilog_cover_sequence ||
    statement.id() == ID_verilog_expect_property)
  {
  }
  else if(
    statement.id() == ID_verilog_smv_assert ||
    statement.id() == ID_verilog_smv_assume)
  {
  }
  else if(statement.id() == ID_block)
  {
    auto &block_statement = to_verilog_block(statement);

    enter_named_block(block_statement.block_id());

    for(auto &block_statement : to_verilog_block(statement).operands())
      collect_symbols(to_verilog_statement(block_statement));

    named_blocks.pop_back();
  }
  else if(
    statement.id() == ID_verilog_blocking_assign ||
    statement.id() == ID_verilog_blocking_assign_plus ||
    statement.id() == ID_verilog_blocking_assign_minus ||
    statement.id() == ID_verilog_blocking_assign_mult ||
    statement.id() == ID_verilog_blocking_assign_div ||
    statement.id() == ID_verilog_blocking_assign_mod ||
    statement.id() == ID_verilog_blocking_assign_bitand ||
    statement.id() == ID_verilog_blocking_assign_bitor ||
    statement.id() == ID_verilog_blocking_assign_bitxor ||
    statement.id() == ID_verilog_blocking_assign_lshr ||
    statement.id() == ID_verilog_blocking_assign_lshl ||
    statement.id() == ID_verilog_blocking_assign_ashr ||
    statement.id() == ID_verilog_blocking_assign_ashl)
  {
  }
  else if(
    statement.id() == ID_verilog_case || statement.id() == ID_verilog_casex ||
    statement.id() == ID_verilog_casez)
  {
    auto &case_statement = to_verilog_case_statement_base(statement);

    for(std::size_t i = 1; i < case_statement.operands().size(); i++)
    {
      const verilog_case_itemt &c =
        to_verilog_case_item(statement.operands()[i]);

      collect_symbols(c.case_statement());
    }
  }
  else if(statement.id() == ID_decl)
  {
    auto decl_class = to_verilog_decl(statement).get_class();
    if(decl_class == ID_function || decl_class == ID_task)
    {
    }
    else
      collect_symbols(to_verilog_decl(statement));
  }
  else if(statement.id() == ID_delay)
  {
    collect_symbols(to_verilog_delay(statement).body());
  }
  else if(statement.id() == ID_event_guard)
  {
    collect_symbols(to_verilog_event_guard(statement).body());
  }
  else if(statement.id() == ID_for)
  {
    auto &for_statement = to_verilog_for(statement);

    if(for_statement.has_scope())
      enter_named_block(for_statement.block_id());

    for(auto &init_statement : for_statement.initialization())
      collect_symbols(init_statement);

    collect_symbols(for_statement.body());

    if(for_statement.has_scope())
      named_blocks.pop_back();
  }
  else if(statement.id() == ID_forever)
  {
    collect_symbols(to_verilog_forever(statement).body());
  }
  else if(statement.id() == ID_function_call)
  {
  }
  else if(statement.id() == ID_if)
  {
    auto &if_statement = to_verilog_if(statement);
    collect_symbols(if_statement.then_case());
    if(if_statement.has_else_case())
      collect_symbols(if_statement.else_case());
  }
  else if(statement.id() == ID_verilog_non_blocking_assign)
  {
  }
  else if(
    statement.id() == ID_postincrement || statement.id() == ID_postdecrement ||
    statement.id() == ID_preincrement || statement.id() == ID_predecrement)
  {
  }
  else if(statement.id() == ID_skip)
  {
  }
  else if(statement.id() == ID_verilog_label_statement)
  {
    collect_symbols(to_verilog_label_statement(statement).statement());
  }
  else if(statement.id() == ID_procedural_continuous_assign)
  {
  }
  else if(statement.id() == ID_deassign)
  {
  }
  else if(statement.id() == ID_force)
  {
  }
  else if(statement.id() == ID_release)
  {
  }
  else if(statement.id() == ID_repeat)
  {
    collect_symbols(to_verilog_repeat(statement).body());
  }
  else if(statement.id() == ID_while)
  {
    collect_symbols(to_verilog_while(statement).body());
  }
  else if(statement.id() == ID_fork)
  {
    for(auto &operand : statement.operands())
      collect_symbols(to_verilog_statement(operand));
  }
  else if(statement.id() == ID_disable)
  {
  }
  else if(statement.id() == ID_parameter_decl)
  {
  }
  else if(statement.id() == ID_break)
  {
  }
  else if(statement.id() == ID_continue)
  {
  }
  else if(statement.id() == ID_return)
  {
  }
  else if(statement.id() == ID_wait)
  {
  }
  else if(statement.id() == ID_verilog_event_trigger)
  {
  }
  else
    DATA_INVARIANT(false, "unexpected statement: " + statement.id_string());
}

void verilog_typecheckt::collect_implicit_nets(
  const module_itemst &module_items)
{
  // IEEE 1800-2017 6.10 allows implicit declarations of nets when an
  // otherwise undeclared identifier is used in the port connection list
  // of a module instance. The type of such an implicit net is not the
  // type of the port, but an "implicit scalar net of default net type".
  // We declare these nets right after symbol collection, before the
  // elaboration-time constants are evaluated, so that a subsequent
  // "parameter Q = $bits(x)" can see the implicit net x.

  // First, gather the names of all module/interface/primitive instances
  // declared at this level. A port connection naming such an instance
  // (e.g. an interface instance passed to a module port) is not an
  // implicit net.
  std::set<irep_idt> instance_names;
  for(auto &module_item : module_items)
  {
    if(module_item.id() == ID_inst || module_item.id() == ID_inst_builtin)
    {
      for(auto &instance : to_verilog_inst_baset(module_item).instances())
        instance_names.insert(instance.base_name());
    }
  }

  auto collect = [this, &instance_names](const exprt &connection)
  {
    if(connection.id() != ID_verilog_identifier)
      return;

    auto base_name = to_verilog_identifier_expr(connection).base_name();

    // A reference to an instance is not an implicit net.
    if(instance_names.find(base_name) != instance_names.end())
      return;

    auto full_identifier = hierarchical_identifier(base_name);

    // Only create the net if the identifier is not declared already.
    if(symbol_table.symbols.find(full_identifier) != symbol_table.symbols.end())
      return;

    symbolt symbol{full_identifier, bool_typet{}, mode};
    symbol.module = verilog_root_module_identifier();
    symbol.value = nil_exprt();
    symbol.base_name = base_name;
    symbol.pretty_name = strip_verilog_root_prefix(full_identifier);
    symbol.location = connection.source_location();

    symbol_table.add(symbol);
    symbols_added.push_back(symbol.name);

    if(warn_implicit_nets)
    {
      warning().source_location = connection.source_location();
      warning() << "implicit wire " << symbol.display_name() << eom;
    }
  };

  for(auto &module_item : module_items)
  {
    if(module_item.id() != ID_inst && module_item.id() != ID_inst_builtin)
      continue;

    for(auto &instance : to_verilog_inst_baset(module_item).instances())
    {
      for(auto &connection : instance.connections())
      {
        if(connection.id() == ID_verilog_named_port_connection)
          collect(to_verilog_named_port_connection(connection).value());
        else
          collect(connection);
      }
    }
  }
}

void verilog_typecheckt::collect_symbols(
  const verilog_module_itemt &module_item)
{
  if(module_item.id() == ID_parameter_decl)
  {
    auto &parameter_decl = to_verilog_parameter_decl(module_item);
    collect_symbols(parameter_decl.type());
    for(auto &declarator : parameter_decl.declarators())
      collect_symbols(parameter_decl.type(), declarator);
  }
  else if(module_item.id() == ID_local_parameter_decl)
  {
    auto &localparam_decl = to_verilog_local_parameter_decl(module_item);
    collect_symbols(localparam_decl.type());
    for(auto &declarator : localparam_decl.declarators())
      collect_symbols(localparam_decl.type(), declarator);
  }
  else if(module_item.id() == ID_decl)
  {
    auto decl_class = to_verilog_decl(module_item).get_class();

    if(decl_class == ID_function || decl_class == ID_task)
    {
      collect_symbols(to_verilog_function_or_task_decl(module_item));
    }
    else
      collect_symbols(to_verilog_decl(module_item));
  }
  else if(module_item.id() == ID_verilog_genvar_decl)
  {
  }
  else if(
    module_item.id() == ID_verilog_always ||
    module_item.id() == ID_verilog_always_comb ||
    module_item.id() == ID_verilog_always_ff ||
    module_item.id() == ID_verilog_always_latch)
  {
    collect_symbols(to_verilog_always_base(module_item).statement());
  }
  else if(module_item.id() == ID_initial)
  {
    collect_symbols(to_verilog_initial(module_item).statement());
  }
  else if(
    module_item.id() == ID_generate_block ||
    module_item.id() == ID_generate_for || module_item.id() == ID_generate_if ||
    module_item.id() == ID_verilog_case_generate)
  {
    // postpone until constants are elaborated
  }
  else if(module_item.id() == ID_verilog_bind_directive)
  {
    // no symbols; these are handled in elaborate_level
  }
  else if(module_item.id() == ID_inst)
  {
    // Module instance symbols are created in verilog_interfaces. Any
    // implicit nets (IEEE 1800-2017 6.10) used in the port connection
    // list are created separately, after the symbol-collection pass
    // (see collect_implicit_nets), so that we can tell them apart from
    // references to other instances declared in the same module.
  }
  else if(module_item.id() == ID_inst_builtin)
  {
    // these symbols are currently created in verilog_interfaces
  }
  else if(module_item.id() == ID_continuous_assign)
  {
  }
  else if(
    module_item.id() == ID_verilog_assert_property ||
    module_item.id() == ID_verilog_assume_property ||
    module_item.id() == ID_verilog_restrict_property ||
    module_item.id() == ID_verilog_cover_property ||
    module_item.id() == ID_verilog_cover_sequence)
  {
  }
  else if(module_item.id() == ID_verilog_assertion_item)
  {
  }
  else if(module_item.id() == ID_parameter_override)
  {
  }
  else if(module_item.id() == ID_set_genvars)
  {
    collect_symbols(to_verilog_set_genvars(module_item).module_item());
  }
  else if(module_item.id() == ID_verilog_final)
  {
  }
  else if(module_item.id() == ID_verilog_let)
  {
    collect_symbols(to_verilog_let(module_item));
  }
  else if(module_item.id() == ID_verilog_empty_item)
  {
  }
  else if(module_item.id() == ID_verilog_class)
  {
    collect_symbols(to_verilog_class(module_item));
  }
  else if(module_item.id() == ID_verilog_constraint)
  {
  }
  else if(module_item.id() == ID_verilog_checker)
  {
    // A checker declared inside a module (1800-2017 17.3). We register
    // it as a module-source symbol, just like a top-level checker, so
    // that it can be instantiated by name.
    auto base_name = to_verilog_module_source(module_item).base_name();
    auto identifier = verilog_module_symbol(base_name);
    auto source_identifier = id2string(identifier) + "$source";
    if(
      symbol_table.symbols.find(source_identifier) ==
      symbol_table.symbols.end())
    {
      copy_module_source(module_item, identifier, symbol_table);
    }
  }
  else if(module_item.id() == ID_verilog_smv_using)
  {
  }
  else if(module_item.id() == ID_verilog_smv_assume)
  {
  }
  else if(module_item.id() == ID_verilog_package_import)
  {
  }
  else if(module_item.id() == ID_verilog_clocking)
  {
  }
  else if(module_item.id() == ID_verilog_covergroup)
  {
  }
  else if(module_item.id() == ID_verilog_default_clocking)
  {
  }
  else if(module_item.id() == ID_verilog_default_disable)
  {
  }
  else if(module_item.id() == ID_verilog_property_declaration)
  {
    collect_symbols(to_verilog_property_declaration(module_item));
  }
  else if(module_item.id() == ID_verilog_sequence_declaration)
  {
    collect_symbols(to_verilog_sequence_declaration(module_item));
  }
  else if(module_item.id() == ID_function_call)
  {
    // e.g., $error
  }
  else if(module_item.id() == ID_verilog_timeunit)
  {
  }
  else if(module_item.id() == ID_verilog_timeprecision)
  {
  }
  else if(module_item.id() == ID_verilog_module)
  {
    // a nested module, 1800 2017 23.4
    throw errort{}.with_location(module_item.source_location())
      << "no support for nested modules";
  }
  else if(module_item.id() == ID_verilog_specparam_decl)
  {
  }
  else if(module_item.id() == ID_specify)
  {
    // 1800-2017 A.7.1: a specify block. We only model the
    // specparam_declaration items it contains; collect them as if they
    // were module-level specparams.
    for(auto &item : module_item.operands())
      if(item.id() == ID_verilog_specparam_decl)
        collect_symbols(static_cast<const verilog_module_itemt &>(item));
  }
  else if(module_item.id() == ID_verilog_interface)
  {
    // a nested interface, 1800 2017 25.3
  }
  else if(module_item.id() == ID_verilog_modport_declaration)
  {
  }
  else
    DATA_INVARIANT(false, "unexpected module item: " + module_item.id_string());
}

verilog_typecheckt::module_itemst
verilog_typecheckt::elaborate_level(const module_itemst &module_items)
{
  // Gather the symbols in the given module items.
  for(auto &module_item : module_items)
    collect_symbols(module_item);

  // Declare any implicit nets (IEEE 1800-2017 6.10) used in module
  // instance port connections. This must happen after symbol collection
  // (so we do not shadow explicitly declared symbols) but before the
  // elaboration-time constants below are evaluated.
  collect_implicit_nets(module_items);

  // Now elaborate the symbols we found.
  // This refers to "elaboration-time constants" as defined
  // in System Verilog 1800-2017, and includes
  // * parameters (including parameter ports)
  // * localparam
  // * specparam
  // * enum constants
  //
  // These may depend on each other, in any order.
  // We traverse these dependencies recursively.
  for(auto identifier : symbols_added)
    elaborate_symbol_rec(identifier);

  // Now that we know parameters and other constants,
  // process the generate constructs at this level, if any.
  // This may yield new module items, which are elaborated
  // recursively.
  module_itemst result;

  for(auto &module_item : module_items)
  {
    if(
      module_item.id() == ID_generate_block ||
      module_item.id() == ID_verilog_genvar_decl ||
      module_item.id() == ID_generate_for ||
      module_item.id() == ID_generate_if ||
      module_item.id() == ID_verilog_case_generate)
    {
      // elaborate_generate_item calls elaborate_level
      // recursively.
      elaborate_generate_item(module_item, result);
    }
    else if(module_item.id() == ID_verilog_bind_directive)
    {
      elaborate_bind_directive(to_verilog_bind_directive(module_item), result);
    }
    else if(
      module_item.id() == ID_set_genvars &&
      to_verilog_set_genvars(module_item).module_item().id() ==
        ID_verilog_bind_directive)
    {
      // a bind directive inside a generate construct
      elaborate_bind_directive(
        to_verilog_bind_directive(
          to_verilog_set_genvars(module_item).module_item()),
        result);
    }
    else
      result.push_back(module_item);
  }

  return result;
}

void verilog_typecheckt::elaborate_bind_directive(
  const verilog_bind_directivet &bind_directive,
  module_itemst &dest)
{
  auto &target = bind_directive.target();

  // Does the directive target the design element instance that is
  // currently being elaborated?
  bool in_place;

  if(target.id() == ID_verilog_identifier)
    in_place = to_verilog_identifier_expr(target).base_name() ==
               module_symbol().base_name;
  else
    in_place = bind_target_instance_identifier(target) == module_instance;

  if(in_place)
  {
    // Reject directives that bind a module to itself, which
    // would result in an unbounded recursion.
    if(
      bind_directive.instantiation().module_base_name() ==
      module_symbol().base_name)
    {
      throw errort().with_location(bind_directive.source_location())
        << "cannot bind module `" << module_symbol().base_name << "' to itself";
    }

    // Add the instantiation in place, as if it was written here.
    dest.push_back(bind_directive.instantiation());
  }
  else
  {
    // Register the directive; it is applied when the target
    // is elaborated.
    register_bind_directive(bind_directive, symbol_table);
  }
}

void verilog_typecheckt::add_symbol(symbolt symbol)
{
  auto location = symbol.location;
  auto result = symbol_table.insert(std::move(symbol));

  if(!result.second)
  {
    throw errort().with_location(location)
      << "definition of symbol `" << symbol.base_name
      << "' conflicts with earlier definition at line "
      << result.first.location.get_line();
  }

  symbols_added.push_back(result.first.name);
}

verilog_module_exprt
verilog_typecheckt::elaborate(const verilog_module_sourcet &module_source)
{
  // IEEE 1800-2017 23.10.4.1 Order of elaboration
  // This section suggests alternating between parameter evaluation
  // and the expansion of generate blocks.

  // At the top level of the module, include the parameter ports.
  for(auto &declaration : module_source.parameter_port_decls())
    for(auto &declarator : declaration.declarators())
      collect_symbols(declaration.type(), declarator);

  // At the top level of the module, include the non-parameter module port
  // module items. The interfaces under the interface ports are
  // instantiated right away, since their members may be used in
  // elaboration-time constants, e.g., $bits(bus.i).
  for(auto &port_decl : module_source.ports())
  {
    collect_port_symbols(port_decl);
    instantiate_interface_ports(port_decl);
  }

  // Now elaborate the top level of the module.
  auto elaborated_module_items = elaborate_level(module_source.module_items());

  // Create verilog_module expression from the elaborated
  // module items.
  return verilog_module_exprt(std::move(elaborated_module_items));
}

void verilog_typecheckt::elaborate_symbol_rec(irep_idt identifier)
{
  auto &symbol = *symbol_table.get_writeable(identifier);

  // Does the still need to be elaborated?
  if(symbol.type.id() == ID_to_be_elaborated)
  {
    // mark as "elaborating" to detect cycles
    symbol.type.id(ID_elaborating);

    bool is_let = let_symbols.find(symbol.name) != let_symbols.end();

    // Is the type derived from the value (e.g., parameters)?
    if(
      to_type_with_subtype(symbol.type).subtype().id() ==
        ID_derive_from_value &&
      symbol.value.is_nil())
    {
      // A parameter without type and without value, e.g., of a class.
      // Its uses are errors.
      symbol.type = derive_from_value_typet{};
    }
    else if(
      to_type_with_subtype(symbol.type).subtype().id() == ID_derive_from_value)
    {
      // First elaborate the value, possibly recursively.
      convert_expr(symbol.value);

      // A parameter without an explicit type takes the type of its final
      // value (1800-2017 6.20.2).
      if(is_let)
        symbol.type = symbol.value.type();
      else
      {
        auto folded = elaborate_constant_expression_check(symbol.value);
        auto value_type = folded.type();
        std::tie(symbol.type, symbol.value) =
          parameter_type_and_value(value_type, std::move(folded));
      }
    }
    else
    {
      // No, elaborate the type.
      auto elaborated_type =
        elaborate_type(to_type_with_subtype(symbol.type).subtype());

      // Enumeration names have additional constraints on their value.
      const auto &declared_type = to_type_with_subtype(symbol.type).subtype();
      if(declared_type.id() == ID_verilog_enum)
      {
        check_enum_name_value(
          to_verilog_enum_type(declared_type), symbol, elaborated_type);
      }

      // Now elaborate the value, possibly recursively, if any.
      if(symbol.value.is_not_nil())
      {
        convert_expr(symbol.value);

        if(symbol.is_macro)
        {
          // A parameter may hold x/z values (1800-2017 6.20.2); the value
          // is converted to the declared type, which retains x/z if it is
          // four-valued. The parameter is then given the two-valued type
          // unless the value does contain x/z, see
          // parameter_type_and_value.
          // Convert to the given type. These are assignment contexts.
          assignment_conversion(symbol.value, elaborated_type);

          if(is_let)
            symbol.type = elaborated_type;
          else
          {
            auto folded = elaborate_constant_expression_check(symbol.value);
            std::tie(symbol.type, symbol.value) =
              parameter_type_and_value(elaborated_type, std::move(folded));
          }
        }
        else
        {
          symbol.type = elaborated_type;

          // Convert to the given type. These are assignment contexts.
          assignment_conversion(symbol.value, symbol.type);

          if(!is_let)
            symbol.value = elaborate_constant_expression_check(symbol.value);
        }
      }
      else
      {
        // No value.
        symbol.type = elaborated_type;
      }
    }
  }
  else if(symbol.type.id() == ID_elaborating)
  {
    throw errort().with_location(symbol.location)
      << "cyclic dependency when elaborating " << symbol.display_name();
  }
}
