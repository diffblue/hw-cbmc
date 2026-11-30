/*******************************************************************\

Module: VHDL Type Checking of Expressions

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// VHDL Type Checking of Expressions
///
/// The expressions produced here have VHDL types (vhdl_types.h). The
/// operators are the generic CBMC operators applied to operands of VHDL
/// types, with the result type as given by IEEE 1076-2008 and the
/// numeric packages; vhdl_lowering maps them to CBMC types and
/// operators after synthesis.

#include "vhdl_typecheck_class.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/mathematical_expr.h>

#include <algorithm>
#include <map>

exprt vhdl_typecheckt::typecheck_expr(exprt expr)
{
  auto source_location = expr.source_location();
  auto result = typecheck_expr_rec(std::move(expr));
  if(result.source_location().is_nil())
    result.add_source_location() = source_location;
  return result;
}

exprt vhdl_typecheckt::typecheck_expr_rec(exprt expr)
{
  if(expr.id() == ID_symbol)
  {
    return typecheck_symbol(to_symbol_expr(expr));
  }
  else if(expr.id() == ID_constant)
  {
    // The literals are universal, and get their type from the context;
    // this is done in convert_to.
    auto type_id = expr.type().id();

    if(
      type_id == ID_natural || type_id == ID_char || type_id == ID_string ||
      type_id == ID_vhdl_bit_string || type_id == ID_real)
    {
      return expr;
    }
    else if(type_id == ID_nullptr)
      throw errort{}.with_location(expr.source_location())
        << "null literals are not supported";
    else
      return expr; // already typed
  }
  else if(expr.id() == ID_vhdl_physical)
  {
    throw errort{}.with_location(expr.source_location())
      << "physical literals are for simulation only";
  }
  else if(expr.id() == ID_vhdl_aggregate)
  {
    // typed in convert_to
    expr.type() = typet{ID_vhdl_aggregate};
    return expr;
  }
  else if(expr.id() == ID_vhdl_indexed)
  {
    return typecheck_indexed(std::move(expr));
  }
  else if(expr.id() == ID_vhdl_slice)
  {
    return typecheck_slice(std::move(expr));
  }
  else if(expr.id() == ID_vhdl_attribute)
  {
    return typecheck_attribute(std::move(expr));
  }
  else if(expr.id() == ID_vhdl_qualified)
  {
    auto &qualified = to_vhdl_qualified_expr(expr);
    auto type = typecheck_type_mark(qualified.type_mark());
    return convert_to(typecheck_expr(qualified.op()), type);
  }
  else if(expr.id() == ID_member)
  {
    auto &member_expr = to_member_expr(expr);
    auto prefix = typecheck_expr(member_expr.compound());
    irep_idt component_name = to_lower(member_expr.get_component_name());

    if(prefix.type().id() != ID_vhdl_record)
      throw errort{}.with_location(expr.source_location())
        << "selected name requires a record, got "
        << vhdl_type_to_string(prefix.type());

    auto &record_type = to_vhdl_record_type(prefix.type());

    if(!record_type.has_component(component_name))
      throw errort{}.with_location(expr.source_location())
        << "the record has no element `" << component_name << "'";

    auto &component = record_type.get_component(component_name);
    return vhdl_member_exprt{
      std::move(prefix), component_name, component.type()};
  }
  else if(
    expr.id() == ID_and || expr.id() == ID_or || expr.id() == ID_nand ||
    expr.id() == ID_nor || expr.id() == ID_xor || expr.id() == ID_xnor ||
    expr.id() == ID_equal || expr.id() == ID_notequal || expr.id() == ID_lt ||
    expr.id() == ID_le || expr.id() == ID_gt || expr.id() == ID_ge ||
    expr.id() == ID_plus || expr.id() == ID_minus || expr.id() == ID_mult ||
    expr.id() == ID_div || expr.id() == ID_mod || expr.id() == ID_vhdl_rem ||
    expr.id() == ID_power || expr.id() == ID_concatenation ||
    expr.id() == ID_shl || expr.id() == ID_lshr || expr.id() == ID_ashr ||
    expr.id() == ID_vhdl_sla || expr.id() == ID_rol || expr.id() == ID_ror)
  {
    return typecheck_binary(std::move(expr));
  }
  else if(
    expr.id() == ID_not || expr.id() == ID_unary_minus ||
    expr.id() == ID_unary_plus || expr.id() == ID_abs ||
    expr.id() == ID_typecast)
  {
    return typecheck_unary(std::move(expr));
  }
  else if(expr.id() == ID_if)
  {
    throw errort{}.with_location(expr.source_location())
      << "conditional expressions are only allowed in assignments";
  }
  else if(expr.id() == ID_range)
  {
    throw errort{}.with_location(expr.source_location()) << "unexpected range";
  }
  else
    throw errort{}.with_location(expr.source_location())
      << "unexpected expression: " << expr.id();
}

exprt vhdl_typecheckt::typecheck_symbol(symbol_exprt symbol_expr)
{
  irep_idt identifier = symbol_expr.identifier();
  auto declaration = lookup(to_lower(identifier));

  if(!declaration.has_value())
    throw errort{}.with_location(symbol_expr.source_location())
      << "`" << identifier << "' is not declared";

  exprt result;

  switch(declaration->kind)
  {
  case declarationt::LITERALS:
    // An enumeration literal, possibly overloaded (IEEE 1076-2008
    // 5.2.2.1); the type is then determined by the context, in
    // convert_to.
    if(declaration->literals.size() == 1)
      result = declaration->literals.front();
    else
      result = vhdl_overloaded_literal_exprt{identifier, declaration->literals};
    break;

  case declarationt::CONSTANT:
    // constants are inlined
    result = declaration->value;
    break;

  case declarationt::ALIAS:
    // IEEE 1076-2008 6.6.2: an object alias denotes the object
    result = declaration->value;
    break;

  case declarationt::OBJECT:
  {
    // signals, ports, variables
    auto &symbol = symbol_table.lookup_ref(declaration->symbol);
    result = symbol_exprt{symbol.name, symbol.type};
    break;
  }

  case declarationt::TYPE:
    throw errort{}.with_location(symbol_expr.source_location())
      << "`" << identifier << "' is a type";

  case declarationt::LABEL:
    throw errort{}.with_location(symbol_expr.source_location())
      << "`" << identifier << "' is a label";
  }

  result.add_source_location() = symbol_expr.source_location();
  return result;
}

/// IEEE 1076-2008 8.4: a static index must be in the index range
void vhdl_typecheckt::check_index(
  const exprt &index,
  const vhdl_array_typet &array_type,
  const source_locationt &source_location)
{
  // the position number for an enumeration index
  auto value = position_number(index);
  if(!value.has_value())
    return;

  auto range = array_type.range();
  if(*value < range.low() || *value > range.high())
    throw errort{}.with_location(source_location)
      << "index " << vhdl_value_to_string(*value, array_type.index_type())
      << " is outside of the range "
      << vhdl_range_to_string(range, array_type.index_type()) << " of "
      << array_type.name();
}

/// An indexed name, a function call, or a type conversion; these
/// cannot be distinguished syntactically.
exprt vhdl_typecheckt::typecheck_indexed(exprt expr)
{
  auto &indexed = to_vhdl_indexed_expr(expr);
  auto &prefix = indexed.prefix();

  // the arguments are association elements
  exprt::operandst arguments;
  for(std::size_t i = 0; i < indexed.number_of_arguments(); i++)
  {
    auto &association = indexed.argument(i);
    if(association.is_named())
      throw errort{}.with_location(association.source_location())
        << "named association is not supported in calls";
    arguments.push_back(association.actual());
  }

  if(prefix.id() == ID_symbol)
  {
    irep_idt lower_case_name = to_lower(to_symbol_expr(prefix).identifier());
    auto declaration = lookup(lower_case_name);

    if(declaration.has_value() && declaration->kind == declarationt::TYPE)
    {
      // a type conversion
      if(arguments.size() != 1)
        throw errort{}.with_location(expr.source_location())
          << "type conversion takes one argument";

      return typecheck_type_conversion(
        typecheck_expr(arguments.front()), declaration->type);
    }

    // a function of the IEEE packages? Declarations shadow these.
    if(!declaration.has_value())
    {
      if(!is_known_function(lower_case_name))
        throw errort{}.with_location(prefix.source_location())
          << "`" << to_symbol_expr(prefix).identifier() << "' is not declared";

      return typecheck_function_call(
        lower_case_name, std::move(arguments), expr.source_location());
    }
  }

  // an attribute with an argument, e.g., color'pos(x)
  if(prefix.id() == ID_vhdl_attribute)
  {
    auto &attribute_expr = to_vhdl_attribute_expr(prefix);
    if(is_discrete_attribute(to_lower(attribute_expr.attribute())))
      return typecheck_discrete_attribute(attribute_expr, std::move(arguments));
  }

  // an indexed name
  auto prefix_typed = typecheck_expr(prefix);

  if(arguments.size() != 1)
    throw errort{}.with_location(expr.source_location())
      << "only one-dimensional arrays are supported";

  auto &argument = arguments.front();

  // the argument may be a range, e.g., v(x'range)
  if(argument.id() == ID_vhdl_attribute)
  {
    auto attribute = to_lower(to_vhdl_attribute_expr(argument).attribute());
    if(attribute == "range" || attribute == "reverse_range")
    {
      vhdl_slice_exprt slice{prefix, argument};
      slice.add_source_location() = expr.source_location();
      return typecheck_slice(std::move(slice));
    }
  }

  auto &prefix_type = prefix_typed.type();

  if(
    prefix_type.id() != ID_vhdl_array ||
    !to_vhdl_array_type(prefix_type).is_constrained())
    throw errort{}.with_location(expr.source_location())
      << "indexing requires an array, got " << vhdl_type_to_string(prefix_type);

  // IEEE 1076-2008 8.4: the index is of the index type, which is an
  // integer type or an enumeration type
  auto &array_type = to_vhdl_array_type(prefix_type);
  auto index = convert_to(
    typecheck_expr(argument), vhdl_base_type(array_type.index_type()));
  check_index(index, array_type, expr.source_location());

  // as index_exprt, but with the VHDL types
  return binary_exprt{
    std::move(prefix_typed),
    ID_index,
    std::move(index),
    array_type.element_type()};
}

/// IEEE 1076-2008 8.5: a slice, prefix(range). The result is a
/// vhdl_slice_exprt with a static range, typed with the array subtype
/// of the slice.
exprt vhdl_typecheckt::typecheck_slice(exprt expr)
{
  auto &slice = to_vhdl_slice_expr(expr);
  auto prefix = typecheck_expr(slice.prefix());

  auto &prefix_type = prefix.type();

  if(!is_vhdl_vector_type(prefix_type))
    throw errort{}.with_location(expr.source_location())
      << "slices are only supported on vectors, got "
      << vhdl_type_to_string(prefix_type);

  auto &array_type = to_vhdl_array_type(prefix_type);
  auto prefix_range = array_type.range();
  auto &index_type = array_type.index_type();

  // the discrete range is of the index type
  auto discrete_range =
    typecheck_discrete_range(slice.range(), vhdl_base_type(index_type));
  auto &range = discrete_range.range;

  if(!vhdl_types_compatible(discrete_range.type, index_type))
    throw errort{}.with_location(expr.source_location())
      << "the range of the slice is of type "
      << vhdl_type_to_string(discrete_range.type)
      << ", but the index subtype is " << vhdl_type_to_string(index_type);

  if(range.direction != prefix_range.direction)
    throw errort{}.with_location(expr.source_location())
      << "the direction of a slice must match the direction of the vector";

  // IEEE 1076-2008 8.5: a null slice is permitted
  if(
    range.length() != 0 &&
    (range.low() < prefix_range.low() || range.high() > prefix_range.high()))
    throw errort{}.with_location(expr.source_location())
      << "the slice " << vhdl_range_to_string(range, index_type)
      << " is outside of the range "
      << vhdl_range_to_string(prefix_range, index_type) << " of "
      << array_type.name();

  vhdl_range_exprt typed_range{
    discrete_value(range.left, vhdl_base_type(index_type)),
    to_irep_id(range.direction),
    discrete_value(range.right, vhdl_base_type(index_type))};

  vhdl_slice_exprt result{std::move(prefix), std::move(typed_range)};
  result.type() = vhdl_constrained_array_type(array_type, range);
  result.add_source_location() = expr.source_location();
  return std::move(result);
}

/// IEEE 1076-2008 16.2: predefined attributes
exprt vhdl_typecheckt::typecheck_attribute(exprt expr)
{
  auto &attribute_expr = to_vhdl_attribute_expr(expr);
  auto &prefix = attribute_expr.prefix();
  irep_idt attribute = to_lower(attribute_expr.attribute());

  // the prefix may be a type or an object
  std::optional<typet> type;
  std::optional<exprt> prefix_expr;

  if(prefix.id() == ID_symbol)
    type = lookup_type(to_lower(to_symbol_expr(prefix).identifier()));

  if(!type.has_value())
  {
    prefix_expr = typecheck_expr(prefix);
    type = prefix_expr->type();
  }

  auto &prefix_type = *type;

  if(attribute == "event")
  {
    // IEEE 1076-2008 16.2.4: the prefix is a signal
    if(
      !prefix_expr.has_value() || prefix_expr->id() != ID_symbol ||
      ns.lookup(to_symbol_expr(*prefix_expr)).is_auxiliary)
      throw errort{}.with_location(expr.source_location())
        << "'event requires a signal";

    return unary_exprt{ID_vhdl_event, *prefix_expr, vhdl_boolean_type()};
  }
  else if(attribute == "length")
  {
    if(
      prefix_type.id() != ID_vhdl_array ||
      !to_vhdl_array_type(prefix_type).is_constrained())
      throw errort{}.with_location(expr.source_location())
        << "'length requires a constrained array";

    return vhdl_integer_constant(
      to_vhdl_array_type(prefix_type).length(), vhdl_integer_type());
  }
  else if(
    attribute == "left" || attribute == "right" || attribute == "high" ||
    attribute == "low")
  {
    // IEEE 1076-2008 16.2.2 for scalar types, 16.2.3 for arrays
    if(prefix_type.id() == ID_vhdl_real)
    {
      // the bounds of a floating-point subtype; those of real itself
      // are the largest finite double precision numbers (5.2.5.2)
      auto &real_type = to_vhdl_real_type(prefix_type);
      ieee_floatt value{vhdl_real_spec(), ieee_floatt::ROUND_TO_EVEN};

      if(real_type.has_range())
      {
        auto range = real_type.range();
        value = attribute == "left"    ? range.left
                : attribute == "right" ? range.right
                : attribute == "high"  ? range.high()
                                       : range.low();
      }
      else
      {
        value = vhdl_real_high();
        if(attribute == "left" || attribute == "low")
          value.negate();
      }

      return vhdl_real_constant(value, prefix_type);
    }

    vhdl_ranget range;
    if(
      prefix_type.id() == ID_vhdl_integer ||
      prefix_type.id() == ID_vhdl_enumeration)
      range = vhdl_scalar_range(prefix_type);
    else if(
      prefix_type.id() == ID_vhdl_array &&
      to_vhdl_array_type(prefix_type).is_constrained())
      range = to_vhdl_array_type(prefix_type).range();
    else
      throw errort{}.with_location(expr.source_location())
        << "'" << attribute << " requires a scalar or constrained array type";

    mp_integer value;
    if(attribute == "left")
      value = range.left;
    else if(attribute == "right")
      value = range.right;
    else if(attribute == "high")
      value = range.high();
    else
      value = range.low();

    // the attributes of an array are of the index type, those of a
    // scalar of the scalar type
    if(
      prefix_type.id() == ID_vhdl_integer ||
      prefix_type.id() == ID_vhdl_enumeration)
      return discrete_value(value, prefix_type);
    else
      return discrete_value(
        value, vhdl_base_type(to_vhdl_array_type(prefix_type).index_type()));
  }
  else if(attribute == "range" || attribute == "reverse_range")
  {
    throw errort{}.with_location(expr.source_location())
      << "range attribute outside of a range context";
  }
  else if(is_discrete_attribute(attribute))
  {
    throw errort{}.with_location(expr.source_location())
      << "'" << attribute << " requires an argument";
  }
  else
    throw errort{}.with_location(expr.source_location())
      << "unsupported attribute `" << attribute << "'";
}

bool vhdl_typecheckt::is_discrete_attribute(irep_idt attribute)
{
  return attribute == "pos" || attribute == "val" || attribute == "succ" ||
         attribute == "pred" || attribute == "leftof" || attribute == "rightof";
}

/// IEEE 1076-2008 16.2.2: T'pos(X) is the position number of X,
/// a universal integer; folded when X is static
exprt vhdl_typecheckt::position_of(exprt argument)
{
  auto source_location = argument.source_location();
  exprt result =
    unary_exprt{ID_vhdl_pos, std::move(argument), vhdl_integer_type()};
  result.add_source_location() = source_location;

  auto value = constant_value(result);
  if(!value.has_value())
    return result;

  auto constant = vhdl_integer_constant(*value, vhdl_integer_type());
  constant.add_source_location() = source_location;
  return std::move(constant);
}

/// IEEE 1076-2008 16.2.2: T'val(N) is the value of the base type of T
/// whose position number is N; folded when N is static. The result
/// has the base type; a static position must be that of a value of
/// the base type.
exprt vhdl_typecheckt::value_at(
  exprt position,
  const typet &base_type,
  const source_locationt &source_location)
{
  PRECONDITION(is_vhdl_integer_type(position.type()));

  auto value = constant_value(position);

  if(base_type.id() == ID_vhdl_enumeration)
  {
    auto &enumeration_type = to_vhdl_enumeration_type(base_type);
    auto &elements = enumeration_type.elements();

    if(value.has_value())
    {
      if(*value < 0 || *value >= elements.size())
        throw errort{}.with_location(source_location)
          << "position " << *value << " is outside of the range 0 to "
          << elements.size() - 1 << " of " << enumeration_type.name();

      constant_exprt result{
        enumeration_type.literal(numeric_cast_v<std::size_t>(*value)),
        base_type};
      result.add_source_location() = source_location;
      return std::move(result);
    }
  }
  else
  {
    DATA_INVARIANT(
      base_type.id() == ID_vhdl_integer, "'val requires a discrete type");

    if(value.has_value())
    {
      check_range(position, to_vhdl_integer_type(base_type), source_location);
      auto result = vhdl_integer_constant(*value, base_type);
      result.add_source_location() = source_location;
      return std::move(result);
    }
  }

  exprt result = unary_exprt{ID_vhdl_val, std::move(position), base_type};
  result.add_source_location() = source_location;
  return result;
}

/// IEEE 1076-2008 16.2.2: the attributes 'pos, 'val, 'succ, 'pred,
/// 'leftof and 'rightof of a discrete type or subtype T. The argument
/// of 'val is of an integer type, the argument of the others of the
/// base type of T; the results of 'val, 'succ, 'pred, 'leftof and
/// 'rightof are of the base type of T, the result of 'pos is a
/// universal integer. 'succ and 'pred step by one position number;
/// 'leftof and 'rightof step in the direction of the range of T, i.e.,
/// they are 'pred and 'succ for an ascending range, and swapped for a
/// descending one. Beyond the first and last value of the base type
/// there is no value, which is an error when static.
exprt vhdl_typecheckt::typecheck_discrete_attribute(
  const vhdl_attribute_exprt &attribute_expr,
  exprt::operandst arguments)
{
  irep_idt attribute = to_lower(attribute_expr.attribute());
  auto &source_location = attribute_expr.source_location();
  auto &prefix = attribute_expr.prefix();

  // the prefix is a type mark
  std::optional<typet> type;

  if(prefix.id() == ID_symbol)
  {
    irep_idt lower_case_name =
      to_lower(to_symbol_expr(prefix).get_identifier());
    if(!lookup(lower_case_name).has_value())
      throw errort{}.with_location(prefix.source_location())
        << "`" << to_symbol_expr(prefix).get_identifier()
        << "' is not declared";
    type = lookup_type(lower_case_name);
  }

  if(!type.has_value())
    throw errort{}.with_location(source_location)
      << "the prefix of '" << attribute << " must be a type";

  if(type->id() != ID_vhdl_enumeration && type->id() != ID_vhdl_integer)
    throw errort{}.with_location(source_location)
      << "'" << attribute << " requires a discrete type, got "
      << vhdl_type_to_string(*type);

  if(arguments.size() != 1)
    throw errort{}.with_location(source_location)
      << "'" << attribute << " takes one argument";

  auto base_type = vhdl_base_type(*type);
  auto argument = typecheck_expr(arguments.front());

  if(attribute == "val")
  {
    // the argument is of any integer type
    if(is_vhdl_universal_type(argument.type()))
      argument = convert_to(std::move(argument), vhdl_integer_type());

    if(!is_vhdl_integer_type(argument.type()))
      throw errort{}.with_location(source_location)
        << "'val requires an integer argument, got "
        << vhdl_type_to_string(argument.type());

    return value_at(std::move(argument), base_type, source_location);
  }

  // the argument is of the base type of T
  argument = convert_to(std::move(argument), base_type);

  auto position = position_of(std::move(argument));

  if(attribute == "pos")
    return position;

  // 'succ, 'pred, 'leftof, 'rightof: one position up or down
  bool up;

  if(attribute == "succ")
    up = true;
  else if(attribute == "pred")
    up = false;
  else
  {
    // enumeration types are ascending; integer subtypes may be
    // descending, e.g., integer range 7 downto 0
    bool ascending =
      type->id() != ID_vhdl_integer ||
      to_vhdl_integer_type(*type).range().direction == vhdl_directiont::TO;
    up = (attribute == "rightof") == ascending;
  }

  // the first and last position of the base type
  mp_integer first, last;
  irep_idt base_name;

  if(base_type.id() == ID_vhdl_enumeration)
  {
    auto &enumeration_type = to_vhdl_enumeration_type(base_type);
    first = 0;
    last = enumeration_type.elements().size() - 1;
    base_name = enumeration_type.name();
  }
  else
  {
    auto &integer_type = to_vhdl_integer_type(base_type);
    auto range = integer_type.range();
    first = range.low();
    last = range.high();
    base_name = integer_type.name();
  }

  auto static_position = constant_value(position);

  if(
    static_position.has_value() &&
    (up ? *static_position >= last : *static_position <= first))
    throw errort{}.with_location(source_location)
      << "'" << attribute << " of the " << (up ? "last" : "first")
      << " value of " << base_name;

  auto one = vhdl_integer_constant(1, vhdl_integer_type());
  exprt stepped =
    up ? static_cast<exprt>(
           plus_exprt{std::move(position), one, vhdl_integer_type()})
       : static_cast<exprt>(minus_exprt{std::move(position), one});
  stepped.add_source_location() = source_location;

  return value_at(std::move(stepped), base_type, source_location);
}

/// The functions of std_logic_1164, numeric_std, std_logic_arith and
/// std_logic_unsigned that we support, and the package each comes from.
static const std::map<irep_idt, irep_idt> &known_functions()
{
  static const std::map<irep_idt, irep_idt> functions = {
    {"rising_edge", "std_logic_1164"},
    {"falling_edge", "std_logic_1164"},
    {"to_bit", "std_logic_1164"},
    {"to_bitvector", "std_logic_1164"},
    {"to_stdulogic", "std_logic_1164"},
    {"to_stdlogicvector", "std_logic_1164"},
    {"to_stdulogicvector", "std_logic_1164"},
    {"to_01", "std_logic_1164"},
    {"to_x01", "std_logic_1164"},
    {"to_x01z", "std_logic_1164"},
    {"to_ux01", "std_logic_1164"},
    {"to_integer", "numeric_std"},
    {"to_unsigned", "numeric_std"},
    {"to_signed", "numeric_std"},
    {"resize", "numeric_std"},
    {"shift_left", "numeric_std"},
    {"shift_right", "numeric_std"},
    {"conv_integer", "std_logic_arith"},
    {"conv_unsigned", "std_logic_arith"},
    {"conv_signed", "std_logic_arith"},
    {"conv_std_logic_vector", "std_logic_arith"}};
  return functions;
}

bool vhdl_typecheckt::is_known_function(irep_idt name) const
{
  return known_functions().find(name) != known_functions().end();
}

/// the base type name of an array or enumeration, or empty
static irep_idt base_name_of(const typet &type)
{
  if(
    type.id() == ID_vhdl_array || type.id() == ID_vhdl_enumeration ||
    type.id() == ID_vhdl_integer || type.id() == ID_vhdl_real ||
    type.id() == ID_vhdl_record)
    return static_cast<const vhdl_typet &>(type).base_name();
  else
    return irep_idt{};
}

exprt vhdl_typecheckt::typecheck_function_call(
  irep_idt name,
  exprt::operandst arguments,
  const source_locationt &source_location)
{
  auto f_it = known_functions().find(name);
  PRECONDITION(f_it != known_functions().end());

  // The function must be visible, through a use clause of its package.
  // conv_integer is in both std_logic_arith and std_logic_unsigned.
  auto package = f_it->second;
  if(
    !uses_package(package) &&
    !(package == "std_logic_arith" &&
      (uses_package("std_logic_unsigned") || uses_package("std_logic_signed"))))
    throw errort{}.with_location(source_location)
      << "`" << name << "' is not declared; it is in package " << package;

  auto expect_arguments = [&](std::size_t n)
  {
    if(arguments.size() != n)
      throw errort{}.with_location(source_location)
        << "function `" << name << "' expects " << n << " argument(s)";
  };

  auto base_name_of_arg = [](const exprt &e) { return base_name_of(e.type()); };

  if(name == "rising_edge" || name == "falling_edge")
  {
    expect_arguments(1);
    auto signal = typecheck_expr(arguments[0]);

    if(
      signal.id() != ID_symbol || !is_vhdl_scalar_bit_type(signal.type()) ||
      ns.lookup(to_symbol_expr(signal)).is_auxiliary)
      throw errort{}.with_location(source_location)
        << name << " requires a signal of type std_ulogic or bit";

    return unary_exprt{
      name == "rising_edge" ? ID_vhdl_rising_edge : ID_vhdl_falling_edge,
      std::move(signal),
      vhdl_boolean_type()};
  }
  else if(name == "to_bit" || name == "to_stdulogic")
  {
    // std_logic_1164: to_bit(std_ulogic), to_stdulogic(bit)
    expect_arguments(1);
    auto value = typecheck_expr(arguments[0]);
    irep_idt expected = name == "to_bit" ? "std_ulogic" : "bit";

    if(
      !is_vhdl_scalar_bit_type(value.type()) ||
      base_name_of_arg(value) != expected)
      throw errort{}.with_location(source_location)
        << name << " requires an argument of type " << expected;

    typet result_type =
      name == "to_bit" ? vhdl_bit_type() : vhdl_std_ulogic_type();
    return typecast_exprt{std::move(value), result_type};
  }
  else if(
    name == "to_bitvector" || name == "to_stdlogicvector" ||
    name == "to_stdulogicvector")
  {
    // std_logic_1164: between bit_vector and std_(u)logic_vector
    expect_arguments(1);
    auto value = typecheck_expr(arguments[0]);

    if(!is_vhdl_vector_type(value.type()))
      throw errort{}.with_location(source_location)
        << name << " requires a vector";

    bool from_bit = base_name_of_arg(value) == "bit_vector";
    bool to_bit = name == "to_bitvector";

    if(from_bit == to_bit)
      throw errort{}.with_location(source_location)
        << name << " requires an argument of type "
        << (to_bit ? "std_ulogic_vector" : "bit_vector");

    auto range = to_vhdl_array_type(value.type()).range();
    irep_idt result_name = to_bit                        ? "bit_vector"
                           : name == "to_stdlogicvector" ? "std_logic_vector"
                                                         : "std_ulogic_vector";
    return typecast_exprt{
      std::move(value), vhdl_vector_type(result_name, range)};
  }
  else if(
    name == "to_01" || name == "to_x01" || name == "to_x01z" ||
    name == "to_ux01")
  {
    // IEEE 1164: the conversions to the subtypes of std_ulogic:
    //   to_X01 (std_ulogic) return X01;  to_X01 (bit) return X01;
    //   to_X01 (std_ulogic_vector) return std_ulogic_vector;
    //   to_X01 (bit_vector) return std_ulogic_vector;
    // and the same for to_X01Z and to_UX01 with X01Z and UX01;
    //   to_01 (std_ulogic | bit [, xmap : std_ulogic := '0']) return
    //   std_ulogic; and on vectors return std_ulogic_vector.
    // The design is two-valued; on '0' and '1' these are the identity.
    if(name == "to_01")
    {
      if(arguments.size() != 1 && arguments.size() != 2)
        throw errort{}.with_location(source_location)
          << "function `" << name << "' expects 1 or 2 arguments";
    }
    else
      expect_arguments(1);

    auto value = typecheck_expr(arguments[0]);
    auto base = base_name_of_arg(value);

    if(arguments.size() == 2)
    {
      // xmap, the value for the metalogical values, has no effect
      auto xmap = typecheck_expr(arguments[1]);
      xmap = convert_to(std::move(xmap), vhdl_std_ulogic_type());
    }

    irep_idt subtype_name = name == "to_01"     ? "std_ulogic"
                            : name == "to_x01"  ? "x01"
                            : name == "to_x01z" ? "x01z"
                                                : "ux01";

    if(is_vhdl_scalar_bit_type(value.type()))
    {
      typet result_type = subtype_name == "std_ulogic"
                            ? vhdl_std_ulogic_type()
                            : vhdl_std_ulogic_subtype(subtype_name);
      return typecast_exprt{std::move(value), result_type};
    }
    else if(
      is_vhdl_vector_type(value.type()) &&
      (base == "bit_vector" || base == "std_ulogic_vector"))
    {
      // std_logic_vector is a subtype of std_ulogic_vector, and the
      // result keeps the subtype of the argument
      auto range = to_vhdl_array_type(value.type()).range();
      typet result_type = base == "bit_vector"
                            ? vhdl_vector_type("std_ulogic_vector", range)
                            : value.type();
      return typecast_exprt{std::move(value), result_type};
    }
    else
      throw errort{}.with_location(source_location)
        << name
        << " requires an argument of type std_ulogic, bit, "
           "std_ulogic_vector or bit_vector, got "
        << vhdl_type_to_string(value.type());
  }
  else if(name == "to_integer")
  {
    // numeric_std: to_integer(unsigned), to_integer(signed)
    expect_arguments(1);
    auto vector = typecheck_expr(arguments[0]);

    if(!is_vhdl_numeric_vector_type(vector.type()))
      throw errort{}.with_location(source_location)
        << "to_integer requires an unsigned or signed argument";

    return typecast_exprt{std::move(vector), vhdl_integer_type()};
  }
  else if(name == "conv_integer")
  {
    // std_logic_arith: conv_integer(integer | unsigned | signed | std_ulogic);
    // std_logic_unsigned/std_logic_signed: conv_integer(std_logic_vector)
    expect_arguments(1);
    auto value = typecheck_expr(arguments[0]);
    auto base = base_name_of_arg(value);

    if(is_vhdl_integer_type(value.type()))
      return value;

    if(is_vhdl_numeric_vector_type(value.type()))
      return typecast_exprt{std::move(value), vhdl_integer_type()};

    if(
      base == "std_ulogic_vector" &&
      (uses_package("std_logic_unsigned") || uses_package("std_logic_signed")))
    {
      // std_logic_signed interprets std_logic_vector as signed
      bool is_signed =
        uses_package("std_logic_signed") && !uses_package("std_logic_unsigned");
      auto range = to_vhdl_array_type(value.type()).range();
      exprt numeric = typecast_exprt{
        std::move(value),
        vhdl_vector_type(is_signed ? "signed" : "unsigned", range)};
      return typecast_exprt{std::move(numeric), vhdl_integer_type()};
    }

    throw errort{}.with_location(source_location)
      << "conv_integer is not defined for "
      << vhdl_type_to_string(value.type());
  }
  else if(name == "to_unsigned" || name == "to_signed")
  {
    // numeric_std: to_unsigned(natural, natural), to_signed(integer, natural)
    expect_arguments(2);
    auto value = typecheck_expr(arguments[0]);
    auto width = typecheck_static_integer(arguments[1]);

    if(width <= 0)
      throw errort{}.with_location(source_location) << "width must be positive";

    if(is_vhdl_universal_type(value.type()))
      value = convert_to(std::move(value), vhdl_integer_type());

    if(!is_vhdl_integer_type(value.type()))
      throw errort{}.with_location(source_location)
        << name << " requires an integer argument";

    vhdl_ranget range{width - 1, 0, vhdl_directiont::DOWNTO};
    return typecast_exprt{
      std::move(value),
      vhdl_vector_type(name == "to_signed" ? "signed" : "unsigned", range)};
  }
  else if(
    name == "conv_std_logic_vector" || name == "conv_unsigned" ||
    name == "conv_signed")
  {
    // std_logic_arith: from integer, unsigned, signed or std_ulogic
    expect_arguments(2);
    auto value = typecheck_expr(arguments[0]);
    auto width = typecheck_static_integer(arguments[1]);

    if(width <= 0)
      throw errort{}.with_location(source_location) << "width must be positive";

    if(is_vhdl_universal_type(value.type()))
      value = convert_to(std::move(value), vhdl_integer_type());

    if(
      !is_vhdl_integer_type(value.type()) &&
      !is_vhdl_numeric_vector_type(value.type()))
      throw errort{}.with_location(source_location)
        << name << " requires an integer, unsigned or signed argument";

    vhdl_ranget range{width - 1, 0, vhdl_directiont::DOWNTO};
    irep_idt result_name = name == "conv_signed" ? "signed"
                           : name == "conv_std_logic_vector"
                             ? "std_logic_vector"
                             : "unsigned";

    // the conversion goes through the numeric type
    if(
      is_vhdl_numeric_vector_type(value.type()) &&
      !is_vhdl_integer_type(value.type()))
      value = typecast_exprt{std::move(value), vhdl_integer_type()};

    if(result_name == "std_logic_vector")
    {
      exprt numeric =
        typecast_exprt{std::move(value), vhdl_vector_type("unsigned", range)};
      return typecast_exprt{
        std::move(numeric), vhdl_vector_type(result_name, range)};
    }

    return typecast_exprt{
      std::move(value), vhdl_vector_type(result_name, range)};
  }
  else if(name == "resize")
  {
    // numeric_std: resize(unsigned | signed, natural)
    expect_arguments(2);
    auto value = typecheck_expr(arguments[0]);
    auto width = typecheck_static_integer(arguments[1]);

    if(!is_vhdl_numeric_vector_type(value.type()))
      throw errort{}.with_location(source_location)
        << "resize requires an unsigned or signed argument";

    if(width <= 0)
      throw errort{}.with_location(source_location) << "width must be positive";

    auto &value_type = to_vhdl_array_type(value.type());
    bool is_signed = value_type.base_name() == "signed";
    vhdl_ranget range{width - 1, 0, vhdl_directiont::DOWNTO};
    auto result_type =
      vhdl_vector_type(is_signed ? "signed" : "unsigned", range);

    auto old_range = value_type.range();

    if(is_signed && width < old_range.length())
    {
      // numeric_std keeps the sign bit and the rightmost width-1 bits:
      // s(s'left) & s(low + width - 2 downto low)
      exprt sign_bit = binary_exprt{
        value,
        ID_index,
        vhdl_integer_constant(old_range.left, vhdl_integer_type()),
        value_type.element_type()};

      if(width == 1)
      {
        vhdl_array_typet one_bit_type{
          result_type.base_name(),
          value_type.element_type(),
          vhdl_ranget{0, 0, vhdl_directiont::DOWNTO}};
        return typecast_exprt{
          concatenation_exprt{{std::move(sign_bit)}, one_bit_type},
          result_type};
      }

      vhdl_ranget low_range{
        old_range.low() + width - 2, old_range.low(), vhdl_directiont::DOWNTO};
      vhdl_range_exprt low_range_expr{
        vhdl_integer_constant(low_range.left, vhdl_integer_type()),
        ID_vhdl_downto,
        vhdl_integer_constant(low_range.right, vhdl_integer_type())};
      vhdl_slice_exprt low_bits{value, std::move(low_range_expr)};
      low_bits.type() = vhdl_constrained_array_type(value_type, low_range);

      return concatenation_exprt{
        std::move(sign_bit), std::move(low_bits), result_type};
    }

    return typecast_exprt{std::move(value), result_type};
  }
  else if(name == "shift_left" || name == "shift_right")
  {
    // numeric_std: shift_left(unsigned | signed, natural)
    expect_arguments(2);
    auto value = typecheck_expr(arguments[0]);
    auto amount = convert_to(typecheck_expr(arguments[1]), vhdl_integer_type());

    if(!is_vhdl_numeric_vector_type(value.type()))
      throw errort{}.with_location(source_location)
        << name << " requires an unsigned or signed argument";

    auto type = value.type();
    bool is_signed = base_name_of(type) == "signed";

    irep_idt id = name == "shift_left" ? ID_shl : is_signed ? ID_ashr : ID_lshr;
    return binary_exprt{std::move(value), id, std::move(amount), type};
  }
  else
    UNREACHABLE;
}

/// IEEE 1076-2008 9.3.6: array types are closely related if they have
/// the same dimensionality, closely related index types, and closely
/// related element types; std_logic and std_ulogic are the same type,
/// and bit is a different type; any two integer types are closely
/// related
static bool closely_related_vectors(const typet &a, const typet &b)
{
  auto a_bit = base_name_of(a) == "bit_vector";
  auto b_bit = base_name_of(b) == "bit_vector";
  if(a_bit != b_bit)
    return false;

  auto &a_index = to_vhdl_array_type(a).index_type();
  auto &b_index = to_vhdl_array_type(b).index_type();
  if(a_index.id() == ID_vhdl_integer && b_index.id() == ID_vhdl_integer)
    return true;
  else
    return vhdl_types_compatible(a_index, b_index);
}

/// IEEE 1076-2008 9.3.6: type conversion
exprt vhdl_typecheckt::typecheck_type_conversion(exprt expr, const typet &type)
{
  if(is_vhdl_universal_type(expr.type()))
  {
    // IEEE 1076-2008 9.3.6: a universal literal is of the type it
    // converts to, except that real(1) and integer(2.5) convert
    // between the abstract numeric types
    if(expr.type().id() == ID_natural && is_vhdl_real_type(type))
      expr = convert_to(std::move(expr), vhdl_integer_type());
    else if(expr.type().id() == ID_real && is_vhdl_integer_type(type))
      expr = convert_to(std::move(expr), vhdl_real_type());
    else
      return convert_to(std::move(expr), type);
  }

  auto &source_type = expr.type();
  const auto source_location = expr.source_location();

  if(type.id() == ID_vhdl_array)
  {
    auto &target_type = to_vhdl_array_type(type);

    if(
      !is_vhdl_vector_type(source_type) ||
      !closely_related_vectors(source_type, type))
      throw errort{}.with_location(expr.source_location())
        << "conversion to " << vhdl_type_to_string(type)
        << " requires a closely related array type, got "
        << vhdl_type_to_string(source_type);

    auto source_range = to_vhdl_array_type(source_type).range();

    // e.g., std_logic_vector(u); the range is that of the operand
    if(!target_type.is_constrained())
      return typecast_exprt{
        std::move(expr),
        constrained_array_type(
          target_type, source_range, expr.source_location())};

    if(target_type.length() != source_range.length())
      throw errort{}.with_location(expr.source_location())
        << "conversion to " << vhdl_type_to_string(type)
        << " requires an array of the same length, got "
        << vhdl_type_to_string(source_type);

    return typecast_exprt{std::move(expr), type};
  }
  else if(is_vhdl_integer_type(type))
  {
    // IEEE 1076-2008 9.3.6: the abstract numeric types are closely
    // related; a real is rounded to the nearest integer
    if(is_vhdl_real_type(source_type))
    {
      auto value = constant_real_value(expr);
      if(value.has_value() && (value->is_NaN() || value->is_infinity()))
        throw errort{}.with_location(expr.source_location())
          << "the value of the expression is outside of the range of real";

      typecast_exprt result{std::move(expr), type};
      result.add_source_location() = source_location;
      check_range(result, to_vhdl_integer_type(type), source_location);
      return std::move(result);
    }

    if(!is_vhdl_integer_type(source_type))
      throw errort{}.with_location(expr.source_location())
        << "conversion to integer requires an integer or real";

    return typecast_exprt{std::move(expr), type};
  }
  else if(is_vhdl_real_type(type))
  {
    // IEEE 1076-2008 9.3.6: from an integer or a real type
    if(!is_vhdl_integer_type(source_type) && !is_vhdl_real_type(source_type))
      throw errort{}.with_location(expr.source_location())
        << "conversion to real requires an integer or real";

    typecast_exprt result{std::move(expr), type};
    result.add_source_location() = source_location;
    check_real_range(result, to_vhdl_real_type(type), source_location);
    return std::move(result);
  }
  else if(is_vhdl_scalar_bit_type(type))
  {
    // bit and std_ulogic are not closely related; use to_bit/to_stdulogic
    if(!vhdl_types_compatible(source_type, type))
      throw errort{}.with_location(expr.source_location())
        << "conversion to " << vhdl_type_to_string(type) << " from "
        << vhdl_type_to_string(source_type) << " is not a type conversion";

    expr.type() = type;
    return expr;
  }
  else
    throw errort{}.with_location(expr.source_location())
      << "unsupported type conversion";
}

/// The digits of a bit string literal (IEEE 1076-2008 15.8), as the
/// characters of the element literals, most significant first
static std::optional<std::string> bit_string_digits(const std::string &literal)
{
  std::string result;
  std::size_t i = 0;

  // optional length is not supported
  if(i < literal.size() && isdigit(literal[i]))
    return {};

  // optional signedness
  if(
    i < literal.size() && (literal[i] == 'u' || literal[i] == 'U' ||
                           literal[i] == 's' || literal[i] == 'S'))
    i++;

  if(i >= literal.size())
    return {};

  char base_char = tolower(literal[i]);
  i++;

  unsigned bits_per_digit;
  if(base_char == 'b')
    bits_per_digit = 1;
  else if(base_char == 'o')
    bits_per_digit = 3;
  else if(base_char == 'x')
    bits_per_digit = 4;
  else
    return {};

  // skip the opening quote
  if(i >= literal.size() || literal[i] != '"')
    return {};
  i++;

  for(; i < literal.size() && literal[i] != '"'; i++)
  {
    char ch = literal[i];
    if(ch == '_')
      continue;

    unsigned value;
    if(isdigit(ch))
      value = ch - '0';
    else if(isxdigit(ch))
      value = tolower(ch) - 'a' + 10;
    else
      return {}; // other element literals in bit strings are not supported

    if(value >= (1u << bits_per_digit))
      return {};

    for(unsigned b = bits_per_digit; b > 0; b--)
      result.push_back((value >> (b - 1)) & 1 ? '1' : '0');
  }

  return result;
}

/// an array value from element literals, e.g., a string literal
exprt vhdl_typecheckt::array_from_literals(
  const std::string &literals,
  const vhdl_array_typet &type,
  const source_locationt &source_location)
{
  auto &element_type = type.element_type();

  if(element_type.id() != ID_vhdl_enumeration)
    throw errort{}.with_location(source_location)
      << "string literal where " << vhdl_type_to_string(type) << " is expected";

  auto &enumeration_type = to_vhdl_enumeration_type(element_type);

  // an array value, as array_exprt but with the VHDL type
  multi_ary_exprt result{ID_array, {}, type};
  result.operands().reserve(literals.size());

  for(char ch : literals)
  {
    auto literal = vhdl_enumeration_typet::character_literal(ch);
    if(!enumeration_type.position(literal).has_value())
      throw errort{}.with_location(source_location)
        << "'" << ch << "' is not a value of " << enumeration_type.name();
    result.operands().push_back(constant_exprt{literal, element_type});
  }

  result.add_source_location() = source_location;
  return std::move(result);
}

/// IEEE 1076-2008 9.3.3.3: the elements of an array aggregate, from
/// the low index. The associations are either all positional or all
/// named; an others choice may follow either. Each element is given
/// exactly once.
std::vector<exprt> vhdl_typecheckt::aggregate_elements(
  const vhdl_aggregate_exprt &aggregate,
  const vhdl_array_typet &type)
{
  auto range = type.range();
  auto size = numeric_cast_v<std::size_t>(range.length());
  auto &associations = aggregate.operands();
  auto &element_type = type.element_type();
  // the choices are of the index type; the index is a position
  // number for an enumeration index type
  auto &index_type = type.index_type();
  auto index_base_type = vhdl_base_type(index_type);

  std::vector<std::optional<exprt>> elements(size);
  std::optional<exprt> others;
  std::size_t positional = 0;
  bool named = false;

  auto set_element = [&](
                       const mp_integer &index,
                       const exprt &value,
                       const source_locationt &source_location)
  {
    if(index < range.low() || index > range.high())
      throw errort{}.with_location(source_location)
        << "the index " << vhdl_value_to_string(index, index_type)
        << " is outside of the range of " << vhdl_type_to_string(type);

    auto &element = elements[numeric_cast_v<std::size_t>(index - range.low())];

    if(element.has_value())
      throw errort{}.with_location(source_location)
        << "element " << vhdl_value_to_string(index, index_type)
        << " is given more than once";

    element = value;
  };

  for(std::size_t i = 0; i < associations.size(); i++)
  {
    auto &association = aggregate.association(i);
    auto &source_location = association.source_location();
    auto value = convert_to(typecheck_expr(association.value()), element_type);

    if(association.is_positional())
    {
      if(named)
        throw errort{}.with_location(source_location)
          << "positional association after named association";

      if(positional >= size)
        throw errort{}.with_location(source_location)
          << "too many elements in aggregate; " << vhdl_type_to_string(type)
          << " has " << size;

      mp_integer index = range.direction == vhdl_directiont::TO
                           ? range.left + positional
                           : range.left - positional;
      set_element(index, value, source_location);
      positional++;
    }
    else
    {
      for(auto &choice_irep : association.choices())
      {
        auto &choice = static_cast<const exprt &>(choice_irep);

        if(choice.id() == ID_vhdl_others)
        {
          // the only choice of the last association
          if(i + 1 != associations.size() || association.choices().size() != 1)
            throw errort{}.with_location(choice.source_location())
              << "others must be the last choice";

          others = value;
        }
        else
        {
          if(positional != 0)
            throw errort{}.with_location(source_location)
              << "named association after positional association";

          named = true;

          if(choice.id() == ID_range)
          {
            auto choice_range =
              typecheck_discrete_range(choice, index_base_type).range;
            for(mp_integer index = choice_range.low();
                index <= choice_range.high();
                ++index)
              set_element(index, value, choice.source_location());
          }
          else
          {
            // IEEE 1076-2008 9.3.3.3: the choices are static
            auto index = position_number(
              convert_to(typecheck_expr(choice), index_base_type));
            if(!index.has_value())
              throw errort{}.with_location(choice.source_location())
                << "expected a static expression";
            set_element(*index, value, choice.source_location());
          }
        }
      }
    }
  }

  std::vector<exprt> result;
  result.reserve(size);

  for(std::size_t i = 0; i < size; i++)
  {
    if(elements[i].has_value())
      result.push_back(std::move(*elements[i]));
    else if(others.has_value())
      result.push_back(*others);
    else
      throw errort{}.with_location(aggregate.source_location())
        << "aggregate gives no value for element "
        << vhdl_value_to_string(range.low() + i, index_type) << " of "
        << vhdl_type_to_string(type);
  }

  return result;
}

/// IEEE 1076-2008 9.3.3: aggregates. Array aggregates become
/// array_exprt, with the elements from left to right, or array_of_exprt
/// when there is only an others choice; record aggregates become
/// struct_exprt.
exprt vhdl_typecheckt::typecheck_aggregate(exprt expr, const typet &type)
{
  auto &aggregate = to_vhdl_aggregate_expr(expr);

  if(type.id() == ID_vhdl_array)
  {
    auto &array_type = to_vhdl_array_type(type);

    if(!array_type.is_constrained())
      throw errort{}.with_location(aggregate.source_location())
        << "aggregate requires a constrained array type, got "
        << vhdl_type_to_string(type);

    // only others?
    if(
      aggregate.operands().size() == 1 &&
      !aggregate.association(0).is_positional() &&
      static_cast<const exprt &>(aggregate.association(0).choices().front())
          .id() == ID_vhdl_others)
    {
      auto value = convert_to(
        typecheck_expr(aggregate.association(0).value()),
        array_type.element_type());
      unary_exprt result{ID_array_of, std::move(value), array_type};
      result.add_source_location() = aggregate.source_location();
      return std::move(result);
    }

    auto elements = aggregate_elements(aggregate, array_type);
    auto range = array_type.range();

    // the elements, from left to right
    exprt::operandst operands;
    operands.reserve(elements.size());

    if(range.direction == vhdl_directiont::TO)
      for(auto &element : elements)
        operands.push_back(std::move(element));
    else
      for(auto it = elements.rbegin(); it != elements.rend(); it++)
        operands.push_back(std::move(*it));

    multi_ary_exprt result{ID_array, std::move(operands), array_type};
    result.add_source_location() = aggregate.source_location();
    return std::move(result);
  }
  else if(type.id() == ID_vhdl_record)
  {
    auto &record_type = to_vhdl_record_type(type);
    auto &components = record_type.components();
    auto &associations = aggregate.operands();

    std::vector<std::optional<exprt>> elements(components.size());
    std::size_t positional = 0;
    bool named = false;

    auto set_element = [&](
                         std::size_t index,
                         const exprt &value,
                         const source_locationt &source_location)
    {
      if(elements[index].has_value())
        throw errort{}.with_location(source_location)
          << "element `" << components[index].get_name()
          << "' is given more than once";

      elements[index] =
        convert_to(typecheck_expr(value), components[index].type());
    };

    for(std::size_t i = 0; i < associations.size(); i++)
    {
      auto &association = aggregate.association(i);
      auto &source_location = association.source_location();
      auto &value = association.value();

      if(association.is_positional())
      {
        if(named)
          throw errort{}.with_location(source_location)
            << "positional association after named association";

        if(positional >= components.size())
          throw errort{}.with_location(source_location)
            << "too many elements in aggregate; the record has "
            << components.size();

        set_element(positional, value, source_location);
        positional++;
      }
      else
      {
        for(auto &choice_irep : association.choices())
        {
          auto &choice = static_cast<const exprt &>(choice_irep);

          if(choice.id() == ID_vhdl_others)
          {
            if(
              i + 1 != associations.size() || association.choices().size() != 1)
              throw errort{}.with_location(choice.source_location())
                << "others must be the last choice";

            for(std::size_t c = 0; c < components.size(); c++)
              if(!elements[c].has_value())
                set_element(c, value, source_location);
          }
          else if(choice.id() == ID_symbol)
          {
            if(positional != 0)
              throw errort{}.with_location(source_location)
                << "named association after positional association";

            named = true;

            auto name = to_lower(to_symbol_expr(choice).identifier());
            bool found = false;

            for(std::size_t c = 0; c < components.size(); c++)
              if(components[c].get_name() == name)
              {
                set_element(c, value, choice.source_location());
                found = true;
              }

            if(!found)
              throw errort{}.with_location(choice.source_location())
                << "the record has no element `" << name << "'";
          }
          else
            throw errort{}.with_location(choice.source_location())
              << "unexpected choice in record aggregate";
        }
      }
    }

    exprt::operandst element_operands;
    for(std::size_t i = 0; i < components.size(); i++)
    {
      if(!elements[i].has_value())
        throw errort{}.with_location(aggregate.source_location())
          << "aggregate gives no value for element `"
          << components[i].get_name() << "'";
      element_operands.push_back(std::move(*elements[i]));
    }

    struct_exprt result{std::move(element_operands), type};
    result.add_source_location() = aggregate.source_location();
    return std::move(result);
  }
  else
    throw errort{}.with_location(aggregate.source_location())
      << "aggregate requires an array or record type, got "
      << vhdl_type_to_string(type);
}

/// IEEE 1076-2008 15.5.2, 15.5.3: the value of a decimal or based
/// integer literal. The exponent of a based literal is decimal and
/// scales by a power of the base (2#1#E3 = 8, 16#A#E1 = 160); for an
/// integer literal it must not be negative.
mp_integer vhdl_typecheckt::integer_literal_value(const constant_exprt &expr)
{
  PRECONDITION(expr.type().id() == ID_natural);
  std::string value_string = id2string(expr.get_value());

  // remove underscores
  value_string.erase(
    std::remove(value_string.begin(), value_string.end(), '_'),
    value_string.end());

  // the exponent, if any, scaled by the given base
  auto scale = [&](
                 const mp_integer &mantissa,
                 const std::string &exponent_string,
                 const mp_integer &base) -> mp_integer
  {
    PRECONDITION(!exponent_string.empty());

    // 15.5.2: the exponent of an integer literal has no minus sign
    if(exponent_string[0] == '-')
      throw errort{}.with_location(expr.source_location())
        << "a negative exponent requires a real literal";

    auto exponent = string2integer(
      exponent_string[0] == '+' ? exponent_string.substr(1) : exponent_string);

    // integer is 32 bits; anything beyond is out of range anyway
    if(exponent > 40)
      throw errort{}.with_location(expr.source_location())
        << "the value " << value_string
        << " is outside of the range of integer";

    return mantissa * power(base, exponent);
  };

  auto hash = value_string.find('#');
  if(hash != std::string::npos)
  {
    // based literal: base#digits#[E exponent]
    auto base = string2integer(value_string.substr(0, hash));
    auto last_hash = value_string.rfind('#');
    auto digits = value_string.substr(hash + 1, last_hash - hash - 1);
    if(digits.find('.') != std::string::npos)
      throw errort{}.with_location(expr.source_location())
        << "based real literals are not supported";
    auto mantissa = string2integer(digits, numeric_cast_v<unsigned>(base));
    if(last_hash + 1 < value_string.size())
    {
      // the character after the closing # is the E
      DATA_INVARIANT(
        last_hash + 2 <= value_string.size() &&
          tolower(value_string[last_hash + 1]) == 'e',
        "based literal exponent starts with E");
      return scale(mantissa, value_string.substr(last_hash + 2), base);
    }
    else
      return mantissa;
  }
  else
  {
    auto e = value_string.find_first_of("eE");
    if(e != std::string::npos)
    {
      auto mantissa = string2integer(value_string.substr(0, e));
      return scale(mantissa, value_string.substr(e + 1), 10);
    }
    else
      return string2integer(value_string);
  }
}

/// IEEE 1076-2008 9.3.2: the type of a literal that has no typed
/// context, e.g., when both operands of an operator are literals. This
/// is ambiguous in VHDL when both bit and std_logic are visible; we use
/// integer, std_logic and std_logic_vector.
exprt vhdl_typecheckt::literal_with_default_type(exprt literal)
{
  auto id = literal.type().id();

  if(id == ID_natural)
    return convert_to(std::move(literal), vhdl_integer_type());
  else if(id == ID_real)
    return convert_to(std::move(literal), vhdl_real_type());
  else if(id == ID_char)
    return convert_to(std::move(literal), vhdl_std_logic_type());
  else if(id == ID_string || id == ID_vhdl_bit_string)
    return convert_to(
      std::move(literal), vhdl_unconstrained_array_type("std_logic_vector"));
  else
    throw errort{}.with_location(literal.source_location())
      << "cannot determine the type of the literal";
}

/// IEEE 1076-2008 5.2.1: a static value must be in the range of the
/// subtype
void vhdl_typecheckt::check_range(
  const exprt &expr,
  const vhdl_integer_typet &type,
  const source_locationt &source_location)
{
  auto value = constant_value(expr);
  if(!value.has_value())
    return;

  auto range = type.range();
  if(*value < range.low() || *value > range.high())
    throw errort{}.with_location(source_location)
      << "the value " << *value << " is outside of the range "
      << range.to_string() << " of " << type.name();
}

/// IEEE 1076-2008 5.2.1: a static value must be in the range of the
/// subtype
void vhdl_typecheckt::check_range(
  const exprt &expr,
  const vhdl_enumeration_typet &type,
  const source_locationt &source_location)
{
  if(!type.has_range())
    return;

  auto position = position_number(expr);
  if(!position.has_value())
    return;

  if(!type.in_range(*position))
    throw errort{}.with_location(source_location)
      << "the value " << vhdl_value_to_string(*position, type)
      << " is outside of the range " << type.range_to_string() << " of "
      << type.name();
}

/// IEEE 1076-2008 5.2.1, 5.2.5: a static real value must be a finite
/// number, i.e., in the range of real, and in the range of the subtype
void vhdl_typecheckt::check_real_range(
  const exprt &expr,
  const vhdl_real_typet &type,
  const source_locationt &source_location)
{
  auto value = constant_real_value(expr);
  if(!value.has_value())
    return;

  if(value->is_NaN() || value->is_infinity())
    throw errort{}.with_location(source_location)
      << "the value of the expression is outside of the range of real";

  if(type.has_range() && !type.range().contains(*value))
    throw errort{}.with_location(source_location)
      << "the value " << vhdl_real_to_string(*value)
      << " is outside of the range " << type.range().to_string() << " of "
      << type.name();
}

/// Implicit conversion of a universal literal to the given type, and
/// type matching for typed expressions.
exprt vhdl_typecheckt::convert_to(exprt expr, const typet &type)
{
  auto &source_type = expr.type();
  auto &source_location = expr.source_location();

  if(vhdl_types_compatible(source_type, type))
  {
    // The subtypes may differ. An integer or real value takes the
    // target subtype, after a range check. An array value keeps its
    // own index range (IEEE 1076-2008 10.5.2.2: the elements correspond
    // by position, the ranges may differ), which the lowering of slices
    // and indexed names relies on; only the lengths must agree.
    if(type.id() == ID_vhdl_array)
    {
      auto &target_type = to_vhdl_array_type(type);
      auto &source_array_type = to_vhdl_array_type(source_type);

      if(!target_type.is_constrained() || source_array_type.is_constrained())
      {
        if(
          target_type.is_constrained() &&
          target_type.length() != source_array_type.length())
          throw errort{}.with_location(source_location)
            << "type mismatch: expected " << vhdl_type_to_string(type)
            << ", got " << vhdl_type_to_string(source_type);

        return expr;
      }
    }

    if(is_vhdl_integer_type(type))
      check_range(expr, to_vhdl_integer_type(type), source_location);
    else if(type.id() == ID_vhdl_enumeration)
      check_range(expr, to_vhdl_enumeration_type(type), source_location);
    else if(is_vhdl_real_type(type))
      check_real_range(expr, to_vhdl_real_type(type), source_location);

    expr.type() = type;
    return expr;
  }

  if(source_type.id() == ID_natural)
  {
    auto value = integer_literal_value(to_constant_expr(expr));

    if(is_vhdl_integer_type(type))
    {
      auto &integer_type = to_vhdl_integer_type(type);
      auto range = integer_type.range();

      if(value < range.low() || value > range.high())
        throw errort{}.with_location(source_location)
          << "the value " << value << " is outside of the range "
          << range.to_string() << " of " << integer_type.name();

      auto result = vhdl_integer_constant(value, type);
      result.add_source_location() = source_location;
      return std::move(result);
    }
    else if(is_vhdl_real_type(type))
    {
      // IEEE 1076-2008 9.3.2, 15.5.2: an integer literal is not a
      // real; there is no implicit conversion
      throw errort{}.with_location(source_location)
        << "integer literal where " << vhdl_type_to_string(type)
        << " is expected; an integer literal cannot be converted to real, "
           "write "
        << value << ".0";
    }
    else
      throw errort{}.with_location(source_location)
        << "integer literal where " << vhdl_type_to_string(type)
        << " is expected";
  }
  else if(source_type.id() == ID_char)
  {
    std::string value = id2string(to_constant_expr(expr).get_value());
    DATA_INVARIANT(value.size() == 1, "character literals have one character");

    if(type.id() == ID_vhdl_enumeration)
    {
      // IEEE 1076-2008 15.6: character literals are case sensitive
      auto &enumeration_type = to_vhdl_enumeration_type(type);
      auto literal = vhdl_enumeration_typet::character_literal(value[0]);
      if(!enumeration_type.position(literal).has_value())
        throw errort{}.with_location(source_location)
          << literal << " is not a value of " << enumeration_type.name();

      constant_exprt result{literal, type};
      result.add_source_location() = source_location;
      check_range(result, enumeration_type, source_location);
      return std::move(result);
    }
    else
      throw errort{}.with_location(source_location)
        << "character literal where " << vhdl_type_to_string(type)
        << " is expected";
  }
  else if(
    source_type.id() == ID_string || source_type.id() == ID_vhdl_bit_string)
  {
    if(type.id() != ID_vhdl_array)
      throw errort{}.with_location(source_location)
        << (source_type.id() == ID_string ? "string" : "bit string")
        << " literal where " << vhdl_type_to_string(type) << " is expected";

    auto &array_type = to_vhdl_array_type(type);

    // the element literals
    std::string literals;

    if(source_type.id() == ID_string)
      literals = id2string(to_constant_expr(expr).get_value());
    else
    {
      auto digits =
        bit_string_digits(id2string(to_constant_expr(expr).get_value()));
      if(!digits.has_value())
        throw errort{}.with_location(source_location)
          << "unsupported bit string literal";
      literals = std::move(*digits);
    }

    // IEEE 1076-2008 9.3.2, 9.3.5: for an unconstrained type, e.g.
    // unsigned'("0011") or a constant without a constraint, the literal
    // determines the length; the index range starts at the left bound
    // of the index subtype and has its direction, e.g., 0 to N-1 for
    // bit_vector, whose index subtype is natural
    if(!array_type.is_constrained())
    {
      auto range = array_type.range_for_length(literals.size());
      return array_from_literals(
        literals,
        constrained_array_type(array_type, range, source_location),
        source_location);
    }

    // IEEE 1076-2008 15.8: without an explicit length, a bit string
    // literal has exactly the number of bits of its digits; string
    // literals have the number of characters. Both must match the type.
    if(mp_integer(literals.size()) != array_type.length())
      throw errort{}.with_location(source_location)
        << (source_type.id() == ID_string ? "string" : "bit string")
        << " literal has " << literals.size() << " elements, but "
        << vhdl_type_to_string(type) << " has " << array_type.length();

    return array_from_literals(literals, array_type, source_location);
  }
  else if(source_type.id() == ID_vhdl_aggregate)
  {
    return typecheck_aggregate(std::move(expr), type);
  }
  else if(source_type.id() == ID_real)
  {
    // IEEE 1076-2008 9.3.2: a real literal is of a floating-point
    // type; it is not converted to any other type
    if(!is_vhdl_real_type(type))
      throw errort{}.with_location(source_location)
        << "real literal where " << vhdl_type_to_string(type) << " is expected";

    auto value =
      vhdl_real_literal_value(id2string(to_constant_expr(expr).get_value()));

    if(!value.has_value())
      throw errort{}.with_location(source_location) << "malformed real literal";

    if(value->is_infinity())
      throw errort{}.with_location(source_location)
        << "the value " << to_constant_expr(expr).get_value()
        << " is outside of the range of real";

    auto result = vhdl_real_constant(*value, type);
    result.add_source_location() = source_location;
    check_real_range(result, to_vhdl_real_type(type), source_location);
    return std::move(result);
  }
  else if(source_type.id() == ID_vhdl_overloaded_literal)
  {
    // IEEE 1076-2008 5.2.2.1: pick the literal of the expected type
    for(auto &candidate : to_vhdl_overloaded_literal_expr(expr).candidates())
      if(vhdl_types_compatible(candidate.type(), type))
      {
        exprt result = candidate;
        result.type() = type;
        result.add_source_location() = source_location;
        check_range(result, to_vhdl_enumeration_type(type), source_location);
        return result;
      }

    throw errort{}.with_location(source_location)
      << "`" << to_vhdl_overloaded_literal_expr(expr).identifier()
      << "' is not a literal of " << vhdl_type_to_string(type);
  }

  // Both typed; VHDL is strongly typed, so these must match.
  throw errort{}.with_location(source_location)
    << "type mismatch: expected " << vhdl_type_to_string(type) << ", got "
    << vhdl_type_to_string(source_type);
}

/// Convert a universal or overloaded literal to the type of the other
/// operand; when both are literals, pick a type.
void vhdl_typecheckt::match_literals(exprt &a, exprt &b)
{
  bool a_universal = is_vhdl_universal_type(a.type());
  bool b_universal = is_vhdl_universal_type(b.type());

  if(a_universal && b_universal)
  {
    a = literal_with_default_type(std::move(a));
    b = literal_with_default_type(std::move(b));
  }
  else if(a_universal)
    a = convert_to(std::move(a), vhdl_base_type(b.type()));
  else if(b_universal)
    b = convert_to(std::move(b), vhdl_base_type(a.type()));
}

/// IEEE 1076-2008 9.2: the operands of the predefined operators have
/// the same type, and arrays the same length. The operators of
/// numeric_std, std_logic_arith and std_logic_unsigned on a vector and
/// an integer are handled by the callers.
void vhdl_typecheckt::match_types(exprt &a, exprt &b)
{
  match_literals(a, b);

  if(vhdl_types_compatible(a.type(), b.type()))
  {
    if(
      a.type().id() == ID_vhdl_array && to_vhdl_array_type(a.type()).length() !=
                                          to_vhdl_array_type(b.type()).length())
      throw errort{}.with_location(a.source_location())
        << "the operands have different lengths: "
        << vhdl_type_to_string(a.type()) << " and "
        << vhdl_type_to_string(b.type());

    // the operands keep their subtypes; the result of an operator has
    // the base type (IEEE 1076-2008 9.2)
    return;
  }

  throw errort{}.with_location(a.source_location())
    << "the operands have different types: " << vhdl_type_to_string(a.type())
    << " and " << vhdl_type_to_string(b.type());
}

/// Whether the arithmetic and relational operators of numeric_std,
/// std_logic_arith, std_logic_unsigned or std_logic_signed apply to
/// the given vector type (IEEE 1076-2008 16.8), given the use clauses
bool vhdl_typecheckt::has_numeric_operators(const typet &type) const
{
  if(!is_vhdl_vector_type(type))
    return false;

  auto base = to_vhdl_array_type(type).base_name();

  if(base == "unsigned" || base == "signed")
    return uses_package("numeric_std") || uses_package("std_logic_arith");
  else if(base == "std_ulogic_vector")
    return uses_package("std_logic_unsigned") ||
           uses_package("std_logic_signed") ||
           uses_package("numeric_std_unsigned");
  else
    return false;
}

/// The numeric type that std_logic_unsigned, std_logic_signed and
/// numeric_std_unsigned give to a std_logic_vector: unsigned, or signed
/// with std_logic_signed.
typet vhdl_typecheckt::numeric_type_of(const typet &type) const
{
  PRECONDITION(has_numeric_operators(type));
  auto &array_type = to_vhdl_array_type(type);

  if(is_vhdl_numeric_vector_type(type))
    return type;

  bool is_signed =
    uses_package("std_logic_signed") && !uses_package("std_logic_unsigned");
  return vhdl_vector_type(
    is_signed ? "signed" : "unsigned", array_type.range());
}

/// IEEE 1076-2008 9.2.5: concatenation of arrays and elements.
/// The operands are two arrays of the same type, an array and an element
/// of its element type, or two elements of the same type. The
/// concatenation of two string, character or bit string literals is a
/// string literal, typed by the context (9.3.2).
exprt vhdl_typecheckt::typecheck_concatenation(
  exprt lhs,
  exprt rhs,
  const source_locationt &source_location)
{
  // the array type for two elements
  auto array_type_for_element =
    [](const typet &element_type) -> vhdl_array_typet
  {
    auto base = base_name_of(element_type);
    if(base == "bit")
      return vhdl_unconstrained_array_type("bit_vector");
    else if(base == "character")
      return vhdl_string_type();
    else if(base == "std_ulogic")
    {
      if(to_vhdl_enumeration_type(element_type).name() == "std_logic")
        return vhdl_unconstrained_array_type("std_logic_vector");
      else
        return vhdl_unconstrained_array_type("std_ulogic_vector");
    }
    else
      return vhdl_array_typet{irep_idt{}, element_type, vhdl_natural_type()};
  };

  // a literal operand takes its type from the other operand
  auto convert_literal = [&](exprt &literal, const exprt &other)
  {
    auto literal_id = literal.type().id();
    bool other_array = other.type().id() == ID_vhdl_array;

    if(literal_id == ID_char || literal_id == ID_vhdl_overloaded_literal)
    {
      // an element
      literal = convert_to(
        std::move(literal),
        other_array ? to_vhdl_array_type(other.type()).element_type()
                    : other.type());
    }
    else if(literal_id == ID_string || literal_id == ID_vhdl_bit_string)
    {
      // an array of the type of the other operand, with the length of
      // the literal
      auto unconstrained = other_array
                             ? to_vhdl_array_type(other.type()).unconstrained()
                             : array_type_for_element(other.type());
      literal = convert_to(std::move(literal), unconstrained);
    }
    else
      throw errort{}.with_location(literal.source_location())
        << "cannot concatenate this literal";
  };

  bool lhs_literal = is_vhdl_universal_type(lhs.type());
  bool rhs_literal = is_vhdl_universal_type(rhs.type());

  if(lhs_literal && rhs_literal)
  {
    // IEEE 1076-2008 9.3.2: the type of a string or character literal
    // comes from the context. When both operands are such literals, the
    // concatenation is a literal as well, and gets its type when the
    // context is known, in convert_to: "ab" & 'c' is "abc", and
    // `constant s : string := "a" & "b"` is a string. A bit string
    // literal contributes its digits (15.8).
    auto literal_characters =
      [](const exprt &literal) -> std::optional<std::string>
    {
      auto id = literal.type().id();
      if(id == ID_string || id == ID_char)
        return id2string(to_constant_expr(literal).get_value());
      else if(id == ID_vhdl_bit_string)
        return bit_string_digits(
          id2string(to_constant_expr(literal).get_value()));
      else
        return {};
    };

    auto lhs_characters = literal_characters(lhs);
    auto rhs_characters = literal_characters(rhs);

    if(lhs_characters.has_value() && rhs_characters.has_value())
    {
      constant_exprt result{
        *lhs_characters + *rhs_characters, typet{ID_string}};
      result.add_source_location() = source_location;
      return std::move(result);
    }

    // Otherwise, e.g., for an overloaded enumeration literal, there is
    // no context, and the left operand gets the default type.
    lhs = literal_with_default_type(std::move(lhs));
    lhs_literal = false;
  }

  if(lhs_literal)
    convert_literal(lhs, rhs);
  else if(rhs_literal)
    convert_literal(rhs, lhs);

  bool lhs_array = lhs.type().id() == ID_vhdl_array;
  bool rhs_array = rhs.type().id() == ID_vhdl_array;

  auto element_type_of = [](const exprt &op) -> const typet &
  {
    return op.type().id() == ID_vhdl_array
             ? to_vhdl_array_type(op.type()).element_type()
             : op.type();
  };

  // the element types must match, e.g., bit_vector & std_logic is an error
  if(
    !vhdl_types_compatible(element_type_of(lhs), element_type_of(rhs)) ||
    (lhs_array && rhs_array && !vhdl_types_compatible(lhs.type(), rhs.type())))
    throw errort{}.with_location(source_location)
      << "cannot concatenate " << vhdl_type_to_string(lhs.type()) << " and "
      << vhdl_type_to_string(rhs.type());

  // the array type of the result
  vhdl_array_typet result_type = lhs_array ? to_vhdl_array_type(lhs.type())
                                 : rhs_array
                                   ? to_vhdl_array_type(rhs.type())
                                   : array_type_for_element(lhs.type());

  mp_integer lhs_length =
    lhs_array ? to_vhdl_array_type(lhs.type()).length() : 1;
  mp_integer rhs_length =
    rhs_array ? to_vhdl_array_type(rhs.type()).length() : 1;
  mp_integer length = lhs_length + rhs_length;

  // IEEE 1076-2008 9.2.5: if both operands are null arrays, the result
  // is the right operand. Otherwise, the direction of the result is
  // that of the index subtype S of the base type, and the left bound
  // is S'left, e.g., 0 to N-1 for bit_vector. (VHDL-87 took the left
  // bound and direction from the left operand.)
  vhdl_ranget range;
  if(lhs_array && rhs_array && length == 0)
    range = to_vhdl_array_type(rhs.type()).range();
  else
    range = result_type.range_for_length(length);

  result_type =
    constrained_array_type(result_type.unconstrained(), range, source_location);

  return concatenation_exprt{std::move(lhs), std::move(rhs), result_type};
}

/// The arithmetic and relational operators of numeric_std,
/// std_logic_arith, std_logic_unsigned and std_logic_signed on two
/// vectors of the same type, or a vector and an integer
/// (IEEE 1076-2008 16.8.2). At least one operand is a numeric vector.
/// std_logic_vectors are converted to unsigned or signed; an integer
/// operand of an arithmetic operator is converted to the vector type,
/// as the packages do; comparisons with an integer are left to the
/// lowering, which compares at full precision.
exprt vhdl_typecheckt::typecheck_numeric_binary(
  irep_idt id,
  exprt lhs,
  exprt rhs,
  const source_locationt &source_location)
{
  // an integer literal is an integer; an array literal has the type of
  // the other operand
  auto convert_literal = [this](exprt &literal, const exprt &other)
  {
    if(literal.type().id() == ID_natural)
      literal = convert_to(std::move(literal), vhdl_integer_type());
    else if(is_vhdl_vector_type(other.type()))
      literal = convert_to(std::move(literal), other.type());
    else
      throw errort{}.with_location(literal.source_location())
        << "cannot determine the type of the literal";
  };

  if(is_vhdl_universal_type(lhs.type()))
    convert_literal(lhs, rhs);
  else if(is_vhdl_universal_type(rhs.type()))
    convert_literal(rhs, lhs);

  bool lhs_vector = is_vhdl_vector_type(lhs.type());
  bool rhs_vector = is_vhdl_vector_type(rhs.type());
  PRECONDITION(lhs_vector || rhs_vector);

  if(lhs_vector && rhs_vector)
  {
    if(!vhdl_types_compatible(lhs.type(), rhs.type()))
      throw errort{}.with_location(source_location)
        << "the operands have different types: "
        << vhdl_type_to_string(lhs.type()) << " and "
        << vhdl_type_to_string(rhs.type());
  }
  else
  {
    auto &other = lhs_vector ? rhs : lhs;
    if(!is_vhdl_integer_type(other.type()))
      throw errort{}.with_location(source_location)
        << "the operands have different types: "
        << vhdl_type_to_string(lhs.type()) << " and "
        << vhdl_type_to_string(rhs.type());
  }

  // the VHDL type of the vector operands; the std_logic_vector of
  // std_logic_unsigned is interpreted as unsigned
  const typet vector_type = lhs_vector ? lhs.type() : rhs.type();
  const typet numeric_type = numeric_type_of(vector_type);
  bool slv = numeric_type != vector_type;

  auto as_numeric = [&](exprt op) -> exprt
  {
    if(is_vhdl_vector_type(op.type()) && slv)
    {
      auto range = to_vhdl_array_type(op.type()).range();
      return typecast_exprt{
        std::move(op),
        vhdl_vector_type(to_vhdl_array_type(numeric_type).base_name(), range)};
    }
    else
      return op;
  };

  lhs = as_numeric(std::move(lhs));
  rhs = as_numeric(std::move(rhs));

  if(
    id == ID_equal || id == ID_notequal || id == ID_lt || id == ID_le ||
    id == ID_gt || id == ID_ge)
  {
    exprt result = binary_relation_exprt{std::move(lhs), id, std::move(rhs)};
    result.type() = vhdl_boolean_type();
    result.add_source_location() = source_location;
    return result;
  }

  // The integer operand is converted to the vector type. For + - and *
  // numeric_std converts it to L'length (16.8.4). For / rem and mod it
  // converts to MAX(L'length, the number of bits of the value), and
  // resizes the result to L'length; the integer operand is therefore
  // converted without loss, at the width of integer.
  auto integer_operand_type = [&](const typet &vector_type) -> typet
  {
    if(id == ID_div || id == ID_mod || id == ID_vhdl_rem)
    {
      auto &array_type = to_vhdl_array_type(vector_type);
      auto length = std::max(array_type.length(), mp_integer{32});
      return vhdl_vector_type(
        array_type.base_name(),
        vhdl_ranget{length - 1, 0, vhdl_directiont::DOWNTO});
    }
    else
      return vector_type;
  };

  if(!lhs_vector)
    lhs = typecast_exprt{std::move(lhs), integer_operand_type(rhs.type())};
  if(!rhs_vector)
    rhs = typecast_exprt{std::move(rhs), integer_operand_type(lhs.type())};

  auto lhs_length = to_vhdl_array_type(lhs.type()).length();
  auto rhs_length = to_vhdl_array_type(rhs.type()).length();

  // the length of the result of the arithmetic operators
  mp_integer result_length;

  if(id == ID_plus || id == ID_minus)
    result_length = std::max(lhs_length, rhs_length);
  else if(id == ID_mult)
    result_length = lhs_length + rhs_length;
  else if(id == ID_div)
    result_length = lhs_vector ? lhs_length : rhs_length;
  else if(id == ID_mod || id == ID_vhdl_rem)
  {
    // numeric_std 16.8.4, 16.8.5: R'length for two vectors
    result_length = lhs_vector && rhs_vector ? rhs_length
                    : lhs_vector             ? lhs_length
                                             : rhs_length;
  }
  else
    throw errort{}.with_location(source_location)
      << "operator " << id << " is not defined on "
      << vhdl_type_to_string(vector_type);

  vhdl_ranget range{result_length - 1, 0, vhdl_directiont::DOWNTO};
  auto result_type =
    vhdl_vector_type(to_vhdl_array_type(numeric_type).base_name(), range);

  exprt result = binary_exprt{std::move(lhs), id, std::move(rhs), result_type};
  result.add_source_location() = source_location;

  // back to std_logic_vector
  if(slv)
    return typecast_exprt{
      std::move(result),
      vhdl_constrained_array_type(to_vhdl_array_type(vector_type), range)};
  else
    return result;
}

exprt vhdl_typecheckt::typecheck_binary(exprt expr)
{
  auto &binary = to_binary_expr(expr);
  auto id = expr.id();
  auto &source_location = expr.source_location();

  auto lhs = typecheck_expr(binary.lhs());
  auto rhs = typecheck_expr(binary.rhs());

  if(id == ID_concatenation)
    return typecheck_concatenation(
      std::move(lhs), std::move(rhs), source_location);

  if(
    id == ID_shl || id == ID_lshr || id == ID_ashr || id == ID_vhdl_sla ||
    id == ID_rol || id == ID_ror)
  {
    // IEEE 1076-2008 9.2.4: the left operand is a one-dimensional array
    // of bit or boolean, the right operand an integer
    if(!is_vhdl_vector_type(lhs.type()))
      throw errort{}.with_location(source_location)
        << "shift requires a vector, got " << vhdl_type_to_string(lhs.type());

    // sla fills with the right-most element (9.2.8), which has no
    // CBMC counterpart
    if(id == ID_vhdl_sla)
      throw errort{}.with_location(source_location) << "sla is not supported";

    rhs = convert_to(std::move(rhs), vhdl_integer_type());
    auto type = lhs.type();
    return binary_exprt{std::move(lhs), id, std::move(rhs), type};
  }

  if(
    id == ID_and || id == ID_or || id == ID_nand || id == ID_nor ||
    id == ID_xor || id == ID_xnor)
  {
    // IEEE 1076-2008 9.2.2: both operands have the same type, which
    // is bit, boolean, or a one-dimensional array of these, and arrays
    // have the same length
    match_types(lhs, rhs);
    auto type = vhdl_base_type(lhs.type());

    if(
      !is_vhdl_scalar_bit_type(type) && base_name_of(type) != "boolean" &&
      !is_vhdl_vector_type(type))
      throw errort{}.with_location(source_location)
        << "logical operator requires boolean, bit or vector operands, got "
        << vhdl_type_to_string(type);

    exprt result = binary_exprt{std::move(lhs), id, std::move(rhs), type};
    result.add_source_location() = source_location;
    return result;
  }

  bool relational = id == ID_equal || id == ID_notequal || id == ID_lt ||
                    id == ID_le || id == ID_gt || id == ID_ge;
  bool arithmetic = id == ID_plus || id == ID_minus || id == ID_mult ||
                    id == ID_div || id == ID_mod || id == ID_vhdl_rem ||
                    id == ID_power;

  if(!relational && !arithmetic)
    throw errort{}.with_location(source_location)
      << "unexpected binary operator: " << id;

  // An array literal that is an operand of a relational or arithmetic
  // operator keeps its own length: the predefined relational operators
  // compare arrays of any lengths (IEEE 1076-2008 9.2.3), so v /= "10"
  // is legal for a longer v, and false; the arithmetic operators of
  // the numeric packages take vectors of different lengths, so
  // cnt + "1" is legal, with the length of cnt (numeric_std 16.8.4).
  {
    auto array_literal = [this](exprt &literal, const exprt &other)
    {
      auto id = literal.type().id();
      if(
        (id == ID_string || id == ID_vhdl_bit_string) &&
        other.type().id() == ID_vhdl_array)
        literal = convert_to(
          std::move(literal), to_vhdl_array_type(other.type()).unconstrained());
    };
    array_literal(lhs, rhs);
    array_literal(rhs, lhs);
  }

  // the operators of the numeric packages on vectors
  if(
    id != ID_power &&
    (has_numeric_operators(lhs.type()) || has_numeric_operators(rhs.type())))
    return typecheck_numeric_binary(
      id, std::move(lhs), std::move(rhs), source_location);

  if(
    arithmetic &&
    (is_vhdl_vector_type(lhs.type()) || is_vhdl_vector_type(rhs.type())))
  {
    auto &vector_type =
      is_vhdl_vector_type(lhs.type()) ? lhs.type() : rhs.type();
    throw errort{}.with_location(source_location)
      << "arithmetic on " << vhdl_type_to_string(vector_type)
      << " requires the package numeric_std, std_logic_arith or "
         "std_logic_unsigned";
  }

  // IEEE 1076-2008 9.2.8: real ** integer; the exponent may be negative
  if(
    id == ID_power &&
    (lhs.type().id() == ID_real || is_vhdl_real_type(lhs.type())))
  {
    if(lhs.type().id() == ID_real)
      lhs = convert_to(std::move(lhs), vhdl_real_type());
    rhs = convert_to(std::move(rhs), vhdl_integer_type());

    // we require static operands, as for integers
    auto base = constant_real_value(lhs);
    auto exponent = constant_value(rhs);

    if(!base.has_value() || !exponent.has_value())
      throw errort{}.with_location(source_location)
        << "** requires static operands";

    // by repeated squaring, each product rounded to nearest, ties to
    // even; a negative exponent gives the reciprocal of the power
    auto negative = *exponent < 0;
    auto remaining = negative ? -*exponent : *exponent;
    ieee_floatt result{vhdl_real_spec(), ieee_floatt::ROUND_TO_EVEN, 1};
    ieee_floatt factor = *base;

    while(remaining > 0)
    {
      if(remaining % 2 == 1)
        result *= factor;
      remaining /= 2;
      if(remaining > 0)
      {
        // the operands must not alias
        ieee_floatt square = factor;
        square *= factor;
        factor = square;
      }
    }

    if(negative)
    {
      if(result.is_zero())
        throw errort{}.with_location(source_location)
          << "division by zero in **";
      ieee_floatt one{vhdl_real_spec(), ieee_floatt::ROUND_TO_EVEN, 1};
      one /= result;
      result = one;
    }

    if(result.is_infinity() || result.is_NaN())
      throw errort{}.with_location(source_location)
        << "the value of the expression is outside of the range of real";

    auto type = vhdl_base_type(lhs.type());
    auto constant = vhdl_real_constant(result, type);
    constant.add_source_location() = source_location;
    return std::move(constant);
  }

  // two literals, e.g., "1" < "10"
  if(is_vhdl_universal_type(lhs.type()) && is_vhdl_universal_type(rhs.type()))
  {
    lhs = literal_with_default_type(std::move(lhs));
    rhs = literal_with_default_type(std::move(rhs));
  }

  if(
    relational && lhs.type().id() == ID_vhdl_array &&
    rhs.type().id() == ID_vhdl_array)
  {
    // IEEE 1076-2008 9.2.3: the predefined operators on arrays; the
    // arrays may have different lengths
    if(!vhdl_types_compatible(lhs.type(), rhs.type()))
      throw errort{}.with_location(source_location)
        << "the operands have different types: "
        << vhdl_type_to_string(lhs.type()) << " and "
        << vhdl_type_to_string(rhs.type());

    if(
      (id != ID_equal && id != ID_notequal) && !is_vhdl_vector_type(lhs.type()))
      throw errort{}.with_location(source_location)
        << "relational operators on arrays are only supported for vectors";

    exprt result = binary_relation_exprt{std::move(lhs), id, std::move(rhs)};
    result.type() = vhdl_boolean_type();
    result.add_source_location() = source_location;
    return result;
  }

  // both operands have the same type
  match_types(lhs, rhs);
  auto type = vhdl_base_type(lhs.type());

  if(id == ID_equal || id == ID_notequal)
  {
    exprt result = binary_relation_exprt{std::move(lhs), id, std::move(rhs)};
    result.type() = vhdl_boolean_type();
    result.add_source_location() = source_location;
    return result;
  }
  else if(relational)
  {
    // the ordering relations on the scalar types
    if(
      type.id() != ID_vhdl_enumeration && type.id() != ID_vhdl_integer &&
      type.id() != ID_vhdl_real)
      throw errort{}.with_location(source_location)
        << "relational operator requires scalar or vector operands, got "
        << vhdl_type_to_string(type);

    exprt result = binary_relation_exprt{std::move(lhs), id, std::move(rhs)};
    result.type() = vhdl_boolean_type();
    result.add_source_location() = source_location;
    return result;
  }
  else if(is_vhdl_real_type(type))
  {
    // IEEE 1076-2008 9.2.6, 9.2.7: + - * / on floating-point types;
    // mod, rem and ** (handled above) are not predefined on them
    if(id == ID_mod || id == ID_vhdl_rem)
      throw errort{}.with_location(source_location)
        << id << " requires integer operands, got "
        << vhdl_type_to_string(type);

    exprt result = binary_exprt{std::move(lhs), id, std::move(rhs), type};
    result.add_source_location() = source_location;

    // a static result must be in the range of real
    auto value = constant_real_value(result);
    if(value.has_value() && (value->is_infinity() || value->is_NaN()))
      throw errort{}.with_location(source_location)
        << "the value of the expression is outside of the range of real";

    return result;
  }
  else // arithmetic
  {
    if(!is_vhdl_integer_type(type))
      throw errort{}.with_location(source_location)
        << "arithmetic operator requires integer operands, got "
        << vhdl_type_to_string(type);

    if(id == ID_power)
    {
      // IEEE 1076-2008 9.2.8: the exponent is an integer; we require
      // a static expression
      auto base = constant_value(lhs);
      auto exponent = constant_value(rhs);

      if(!base.has_value() || !exponent.has_value())
        throw errort{}.with_location(source_location)
          << "** requires static operands";

      if(*exponent < 0)
        throw errort{}.with_location(source_location)
          << "the exponent of ** must not be negative";

      // the result must be an integer; avoid computing huge powers
      if(*exponent > 40 && *base != 0 && *base != 1 && *base != -1)
        throw errort{}.with_location(source_location)
          << "the value of " << *base << "**" << *exponent
          << " is outside of the range of integer";

      auto value = power(*base, *exponent);

      if(value < -power(2, 31) || value >= power(2, 31))
        throw errort{}.with_location(source_location)
          << "the value " << value << " is outside of the range of integer";

      auto result = vhdl_integer_constant(value, type);
      result.add_source_location() = source_location;
      return std::move(result);
    }

    exprt result = binary_exprt{std::move(lhs), id, std::move(rhs), type};
    result.add_source_location() = source_location;
    return result;
  }
}

exprt vhdl_typecheckt::typecheck_unary(exprt expr)
{
  auto id = expr.id();
  auto op = typecheck_expr(to_unary_expr(expr).op());

  if(id == ID_typecast)
  {
    // the VHDL-2008 condition operator ??
    if(is_vhdl_universal_type(op.type()))
      op = convert_to(std::move(op), vhdl_std_logic_type());
    if(
      !is_vhdl_scalar_bit_type(op.type()) &&
      base_name_of(op.type()) != "boolean")
      throw errort{}.with_location(expr.source_location())
        << "?? requires a bit or boolean";
    return typecast_exprt{std::move(op), vhdl_boolean_type()};
  }

  if(id == ID_unary_minus && op.type().id() == ID_natural)
  {
    // The negation of an integer literal, e.g., -2147483648, which is
    // in the range of integer even when the literal is not
    auto value = -integer_literal_value(to_constant_expr(op));

    if(value < -power(2, 31) || value >= power(2, 31))
      throw errort{}.with_location(expr.source_location())
        << "the value " << value << " is outside of the range of integer";

    auto result = vhdl_integer_constant(value, vhdl_integer_type());
    result.add_source_location() = expr.source_location();
    return std::move(result);
  }

  if(
    (id == ID_unary_minus || id == ID_unary_plus || id == ID_abs) &&
    op.type().id() == ID_real)
  {
    // The negation of a real literal stays a universal literal, so that
    // -5.0 converts to any floating-point type, e.g., voltage'left =
    // -5.0; the value is kept as text, with a sign.
    auto value = id2string(to_constant_expr(op).get_value());
    bool negative = !value.empty() && value[0] == '-';
    if(negative)
      value.erase(0, 1);
    bool result_negative = id == ID_unary_minus  ? !negative
                           : id == ID_unary_plus ? negative
                                                 : false;
    if(result_negative)
      value = "-" + value;
    auto result = constant_exprt{value, typet{ID_real}};
    result.add_source_location() = expr.source_location();
    return std::move(result);
  }

  if(is_vhdl_universal_type(op.type()))
    op = literal_with_default_type(std::move(op));

  auto type = op.type();

  if(id == ID_not)
  {
    if(
      !is_vhdl_scalar_bit_type(type) && base_name_of(type) != "boolean" &&
      !is_vhdl_vector_type(type))
      throw errort{}.with_location(expr.source_location())
        << "not requires a boolean, bit or vector operand, got "
        << vhdl_type_to_string(type);

    return unary_exprt{ID_not, std::move(op), type};
  }
  else if(id == ID_unary_minus || id == ID_unary_plus || id == ID_abs)
  {
    // IEEE 1076-2008 9.2.6, numeric_std: integers, reals, and signed
    bool numeric_signed = has_numeric_operators(type) &&
                          base_name_of(numeric_type_of(type)) == "signed";

    if(
      !is_vhdl_integer_type(type) && !is_vhdl_real_type(type) &&
      !numeric_signed)
      throw errort{}.with_location(expr.source_location())
        << "arithmetic operator requires an integer, real or signed "
           "operand, got "
        << vhdl_type_to_string(type);

    if(id == ID_unary_plus)
      return op;

    // the result has the base type (IEEE 1076-2008 9.2.6)
    if(is_vhdl_real_type(type))
      return unary_exprt{id, std::move(op), vhdl_base_type(type)};

    if(numeric_signed && !is_vhdl_numeric_vector_type(type))
    {
      // std_logic_signed: through signed
      auto numeric = numeric_type_of(type);
      exprt result =
        unary_exprt{id, typecast_exprt{std::move(op), numeric}, numeric};
      return typecast_exprt{std::move(result), type};
    }

    return unary_exprt{id, std::move(op), type};
  }
  else
    throw errort{}.with_location(expr.source_location())
      << "unexpected unary operator: " << id;
}
