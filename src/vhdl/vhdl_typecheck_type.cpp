/*******************************************************************\

Module: VHDL Type Checking of Types

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// VHDL Type Checking of Types

#include "vhdl_typecheck_class.h"

#include <util/arith_tools.h>

/// The value of a type checked integer expression, if it is static
/// (IEEE 1076-2008 9.4.2); constants have been inlined, so this
/// evaluates the arithmetic operators on constants.
std::optional<mp_integer>
vhdl_typecheckt::constant_value(const exprt &expr) const
{
  if(!is_vhdl_integer_type(expr.type()))
    return {};

  auto id = expr.id();

  if(id == ID_constant)
    return vhdl_integer_value(to_constant_expr(expr));
  else if(id == ID_typecast)
  {
    auto &op = to_typecast_expr(expr).op();

    if(is_vhdl_real_type(op.type()))
    {
      // IEEE 1076-2008 9.3.6: real to integer, rounded to the nearest
      auto value = constant_real_value(op);
      if(!value.has_value())
        return {};
      return real_to_integer(*value);
    }

    // between integer subtypes
    return constant_value(op);
  }
  else if(id == ID_vhdl_pos)
  {
    // IEEE 1076-2008 16.2.2: the position number of a static value
    return position_number(to_unary_expr(expr).op());
  }
  else if(id == ID_vhdl_val)
  {
    // of an integer type: the position number is the value
    return constant_value(to_unary_expr(expr).op());
  }
  else if(id == ID_unary_minus || id == ID_abs)
  {
    auto op = constant_value(to_unary_expr(expr).op());
    if(!op.has_value())
      return {};
    return id == ID_unary_minus ? -*op : (*op < 0 ? -*op : *op);
  }
  else if(
    id == ID_plus || id == ID_minus || id == ID_mult || id == ID_div ||
    id == ID_mod || id == ID_vhdl_rem)
  {
    auto &binary = to_binary_expr(expr);
    auto lhs = constant_value(binary.lhs());
    auto rhs = constant_value(binary.rhs());
    if(!lhs.has_value() || !rhs.has_value())
      return {};

    if(id == ID_plus)
      return *lhs + *rhs;
    else if(id == ID_minus)
      return *lhs - *rhs;
    else if(id == ID_mult)
      return *lhs * *rhs;

    if(*rhs == 0)
      return {}; // division by zero is a run-time error

    // IEEE 1076-2008 9.2.7: / and rem truncate towards zero; mod has
    // the sign of the right operand
    auto quotient = *lhs / *rhs; // mp_integer truncates towards zero
    auto remainder = *lhs - quotient * *rhs;

    if(id == ID_div)
      return quotient;
    else if(id == ID_vhdl_rem)
      return remainder;
    else // mod
    {
      if(remainder != 0 && ((remainder < 0) != (*rhs < 0)))
        remainder += *rhs;
      return remainder;
    }
  }
  else
    return {};
}

/// The value of a type checked real expression, if it is static
/// (IEEE 1076-2008 9.4.2). The arithmetic is IEEE 754 double precision,
/// rounded to nearest, ties to even, as in the lowering.
std::optional<ieee_floatt>
vhdl_typecheckt::constant_real_value(const exprt &expr) const
{
  if(!is_vhdl_real_type(expr.type()))
    return {};

  auto id = expr.id();

  if(id == ID_constant)
    return vhdl_real_value(to_constant_expr(expr));
  else if(id == ID_typecast)
  {
    auto &op = to_typecast_expr(expr).op();

    if(is_vhdl_integer_type(op.type()))
    {
      // IEEE 1076-2008 9.3.6: integer to real
      auto value = constant_value(op);
      if(!value.has_value())
        return {};
      return ieee_floatt{vhdl_real_spec(), ieee_floatt::ROUND_TO_EVEN, *value};
    }

    // between real subtypes
    return constant_real_value(op);
  }
  else if(id == ID_unary_minus || id == ID_abs)
  {
    auto op = constant_real_value(to_unary_expr(expr).op());
    if(!op.has_value())
      return {};
    if(id == ID_unary_minus)
      op->negate();
    else if(op->is_negative())
      op->negate();
    return op;
  }
  else if(id == ID_plus || id == ID_minus || id == ID_mult || id == ID_div)
  {
    auto &binary = to_binary_expr(expr);
    auto lhs = constant_real_value(binary.lhs());
    auto rhs = constant_real_value(binary.rhs());
    if(!lhs.has_value() || !rhs.has_value())
      return {};

    if(id == ID_plus)
      *lhs += *rhs;
    else if(id == ID_minus)
      *lhs -= *rhs;
    else if(id == ID_mult)
      *lhs *= *rhs;
    else
    {
      if(rhs->is_zero())
        return {}; // division by zero is a run-time error
      *lhs /= *rhs;
    }

    return lhs;
  }
  else
    return {};
}

/// IEEE 1076-2008 9.3.6: the conversion of a floating-point value to
/// an integer type rounds to the nearest integer; when the value is
/// exactly halfway between two integers, the LRM permits rounding up
/// or down. We round away from zero, so integer(2.5) is 3 and
/// integer(-2.5) is -3.
mp_integer vhdl_typecheckt::real_to_integer(const ieee_floatt &value)
{
  ieee_floatt rounded{value, ieee_floatt::ROUND_TO_AWAY};
  return rounded.round_to_integral().to_integer();
}

/// IEEE 1076-2008 9.4.2: a static real expression over literals and
/// constants, of the given floating-point type
ieee_floatt
vhdl_typecheckt::typecheck_static_real(const exprt &expr, const typet &type)
{
  PRECONDITION(is_vhdl_real_type(type));
  auto typed = convert_to(typecheck_expr(expr), type);

  auto value = constant_real_value(typed);

  if(!value.has_value())
    throw errort{}.with_location(expr.source_location())
      << "expected a static expression";

  if(value->is_NaN() || value->is_infinity())
    throw errort{}.with_location(expr.source_location())
      << "the value of the expression is outside of the range of real";

  return *value;
}

/// IEEE 1076-2008 9.4.2: a static expression over literals and constants
mp_integer vhdl_typecheckt::typecheck_static_integer(const exprt &expr)
{
  auto typed = typecheck_expr(expr);

  if(is_vhdl_universal_type(typed.type()))
    typed = convert_to(typed, vhdl_integer_type());

  if(!is_vhdl_integer_type(typed.type()))
    throw errort{}.with_location(expr.source_location())
      << "expected an integer expression, got "
      << vhdl_type_to_string(typed.type());

  auto value = constant_value(typed);

  if(!value.has_value())
    throw errort{}.with_location(expr.source_location())
      << "expected a static expression";

  return *value;
}

/// the constant of a discrete type with the given position number
constant_exprt
vhdl_typecheckt::discrete_value(const mp_integer &position, const typet &type)
{
  if(type.id() == ID_vhdl_enumeration)
  {
    auto &enumeration_type = to_vhdl_enumeration_type(type);
    return constant_exprt{
      enumeration_type.literal(numeric_cast_v<std::size_t>(position)), type};
  }
  else
    return vhdl_integer_constant(position, type);
}

/// IEEE 1076-2008 5.2.1: a discrete range, as position numbers for
/// enumeration types
vhdl_typecheckt::discrete_ranget vhdl_typecheckt::typecheck_discrete_range(
  const exprt &range,
  const std::optional<typet> &context)
{
  // a scalar type with its range
  auto range_of_type = [&range](const typet &type) -> discrete_ranget
  {
    if(type.id() != ID_vhdl_integer && type.id() != ID_vhdl_enumeration)
      throw errort{}.with_location(range.source_location())
        << "expected a discrete range, got " << vhdl_type_to_string(type);
    return {vhdl_scalar_range(type), type};
  };

  if(range.id() == ID_range)
  {
    auto &range_expr = to_vhdl_range_expr(range);
    auto left = typecheck_expr(range_expr.left());
    auto right = typecheck_expr(range_expr.right());

    if(context.has_value())
    {
      left = convert_to(std::move(left), *context);
      right = convert_to(std::move(right), *context);
    }
    else
      match_types(left, right);

    // the bounds are of the same discrete type
    auto type = context.has_value() ? *context : vhdl_base_type(left.type());

    if(type.id() != ID_vhdl_integer && type.id() != ID_vhdl_enumeration)
      throw errort{}.with_location(range.source_location())
        << "expected a discrete range, got " << vhdl_type_to_string(type);

    // IEEE 1076-2008 9.4.2: the bounds are static
    auto left_value = position_number(left);
    auto right_value = position_number(right);

    if(!left_value.has_value())
      throw errort{}.with_location(range_expr.left().source_location())
        << "expected a static expression";

    if(!right_value.has_value())
      throw errort{}.with_location(range_expr.right().source_location())
        << "expected a static expression";

    vhdl_ranget result;
    result.left = *left_value;
    result.right = *right_value;
    result.direction = to_vhdl_direction(range_expr.direction());
    return {result, type};
  }
  else if(
    range.id() == ID_vhdl_attribute &&
    (to_lower(to_vhdl_attribute_expr(range).attribute()) == "range" ||
     to_lower(to_vhdl_attribute_expr(range).attribute()) == "reverse_range"))
  {
    auto &attribute_expr = to_vhdl_attribute_expr(range);
    auto &prefix = attribute_expr.prefix();

    // the prefix may be a type or an object
    std::optional<typet> type;

    if(prefix.id() == ID_symbol)
      type = lookup_type(to_lower(to_symbol_expr(prefix).identifier()));

    if(!type.has_value())
      type = typecheck_expr(prefix).type();

    // IEEE 1076-2008 16.2.3: the prefix is an array
    if(
      type->id() != ID_vhdl_array ||
      !to_vhdl_array_type(*type).is_constrained())
      throw errort{}.with_location(range.source_location())
        << "range attribute requires a constrained array type";

    auto &array_type = to_vhdl_array_type(*type);
    auto result = array_type.range();

    if(to_lower(attribute_expr.attribute()) == "reverse_range")
    {
      std::swap(result.left, result.right);
      result.direction = result.direction == vhdl_directiont::TO
                           ? vhdl_directiont::DOWNTO
                           : vhdl_directiont::TO;
    }

    return {result, array_type.index_type()};
  }
  else if(range.id() == ID_vhdl_subtype_indication)
  {
    // e.g., integer range 0 to 7, or color range red to green
    auto type = typecheck_subtype_indication(
      static_cast<const typet &>(static_cast<const irept &>(range)));
    return range_of_type(type);
  }
  else if(range.id() == ID_symbol)
  {
    // IEEE 1076-2008 5.3.2.1: a discrete subtype indication, which
    // may be the name of a discrete type, e.g., for b in boolean loop
    irep_idt identifier = to_symbol_expr(range).get_identifier();
    auto type = lookup_type(to_lower(identifier));

    if(!type.has_value())
      throw errort{}.with_location(range.source_location())
        << "expected a range or the name of a discrete type";

    if(type->id() != ID_vhdl_integer && type->id() != ID_vhdl_enumeration)
      throw errort{}.with_location(range.source_location())
        << "`" << identifier << "' is not a discrete type";

    return range_of_type(*type);
  }
  else
    throw errort{}.with_location(range.source_location()) << "expected a range";
}

/// A range over integers, given as two bounds with a direction, or as
/// a range attribute, e.g., v'range.
vhdl_ranget vhdl_typecheckt::typecheck_range(const exprt &range)
{
  auto discrete_range = typecheck_discrete_range(range);

  if(!is_vhdl_integer_type(discrete_range.type))
    throw errort{}.with_location(range.source_location())
      << "expected an integer range, got "
      << vhdl_type_to_string(discrete_range.type);

  return discrete_range.range;
}

/// true if the left bound of a range is a real literal or expression,
/// which makes a range of a floating-point type (IEEE 1076-2008 5.2.5)
bool vhdl_typecheckt::range_is_real(const exprt &range)
{
  if(range.id() != ID_range)
    return false;

  auto left = typecheck_expr(to_vhdl_range_expr(range).left());
  return left.type().id() == ID_real || is_vhdl_real_type(left.type());
}

/// IEEE 1076-2008 5.2.5, 5.2.1: a range with real bounds, e.g., 0.0 to
/// 1.0; the bounds are of the given floating-point type
vhdl_real_ranget
vhdl_typecheckt::typecheck_real_range(const exprt &range, const typet &type)
{
  if(range.id() != ID_range)
    throw errort{}.with_location(range.source_location())
      << "expected a range with real bounds";

  auto &range_expr = to_vhdl_range_expr(range);
  vhdl_real_ranget result{
    typecheck_static_real(range_expr.left(), type),
    typecheck_static_real(range_expr.right(), type),
    to_vhdl_direction(range_expr.direction())};
  return result;
}

/// The name of a type, possibly a selected name such as
/// ieee.std_logic_1164.std_logic; only the last component is used.
typet vhdl_typecheckt::typecheck_type_mark(const exprt &name)
{
  irep_idt base_name;

  if(name.id() == ID_symbol)
    base_name = to_symbol_expr(name).identifier();
  else if(name.id() == ID_member)
    base_name = to_member_expr(name).get_component_name();
  else
    throw errort{}.with_location(name.source_location())
      << "expected a type name";

  auto type = lookup_type(to_lower(base_name));

  if(!type.has_value())
    throw errort{}.with_location(name.source_location())
      << "unknown type `" << base_name << "'";

  return *type;
}

vhdl_array_typet vhdl_typecheckt::constrained_array_type(
  const vhdl_array_typet &array_type,
  const vhdl_ranget &range,
  const source_locationt &source_location)
{
  // IEEE 1076-2008 5.3.2.2, 5.2.1: the index range must be compatible
  // with the index subtype: both bounds belong to it, or the range is
  // a null range
  auto &index_type = array_type.index_type();
  auto index_range = array_type.index_range();

  if(
    range.length() != 0 &&
    (range.low() < index_range.low() || range.high() > index_range.high()))
    throw errort{}.with_location(source_location)
      << "the index range " << vhdl_range_to_string(range, index_type)
      << " is outside of the index subtype " << vhdl_type_to_string(index_type);

  return vhdl_constrained_array_type(array_type, range);
}

/// IEEE 1076-2008 6.3: a type mark with an optional constraint
typet vhdl_typecheckt::typecheck_subtype_indication(const typet &type)
{
  if(type.id() != ID_vhdl_subtype_indication)
    return typecheck_type(type);

  auto &subtype_indication = to_vhdl_subtype_indication(type);
  auto base = typecheck_type_mark(subtype_indication.type_mark());

  auto &range_constraint = subtype_indication.range_constraint();
  auto &index_constraint = subtype_indication.index_constraint();

  if(range_constraint.is_not_nil())
  {
    if(is_vhdl_real_type(base))
    {
      // e.g., real range 0.0 to 1.0
      auto &base_type = to_vhdl_real_type(base);
      // IEEE 1076-2008 5.2.1: the bounds are of the base subtype, which
      // is checked for static bounds by the conversion
      auto range = typecheck_real_range(range_constraint, base);

      auto result = base_type;
      result.set_range(range);
      return std::move(result);
    }

    // IEEE 1076-2008 5.2.1: e.g., integer range 0 to 7, or
    // character range 'a' to 'z'; the bounds are of the base type
    if(!is_vhdl_integer_type(base) && base.id() != ID_vhdl_enumeration)
      throw errort{}.with_location(type.source_location())
        << "range constraint requires a scalar type, got "
        << vhdl_type_to_string(base);

    auto range =
      typecheck_discrete_range(range_constraint, vhdl_base_type(base)).range;

    // IEEE 1076-2008 5.2.1: the range must be within the base subtype,
    // or be a null range
    auto base_range = vhdl_scalar_range(base);
    if(
      range.length() != 0 &&
      (range.low() < base_range.low() || range.high() > base_range.high()))
      throw errort{}.with_location(type.source_location())
        << "the range " << vhdl_range_to_string(range, base)
        << " is outside of the range of " << vhdl_type_to_string(base);

    if(base.id() == ID_vhdl_enumeration)
    {
      auto result = to_vhdl_enumeration_type(base);
      result.set_range(range);
      return std::move(result);
    }
    else
    {
      auto result = to_vhdl_integer_type(base);
      result.set_range(range);
      return std::move(result);
    }
  }
  else if(!index_constraint.empty())
  {
    // e.g., std_logic_vector(7 downto 0)
    if(index_constraint.size() != 1)
      throw errort{}.with_location(type.source_location())
        << "only one-dimensional arrays are supported";

    auto range =
      typecheck_range(static_cast<const exprt &>(index_constraint.front()));

    if(base.id() == ID_vhdl_array && !to_vhdl_array_type(base).is_constrained())
      return constrained_array_type(
        to_vhdl_array_type(base), range, type.source_location());
    else
      throw errort{}.with_location(type.source_location())
        << "index constraint requires an unconstrained array type";
  }
  else
  {
    // An unconstrained type is permitted for constants, whose
    // constraint comes from the initial value (IEEE 1076-2008 6.4.2.2);
    // the callers check this.
    return base;
  }
}

/// IEEE 1076-2008 6.2: a type definition. The type gets its name from
/// the declaration.
typet vhdl_typecheckt::typecheck_type(const typet &type)
{
  if(type.id() == ID_vhdl_subtype_indication)
  {
    return typecheck_subtype_indication(type);
  }
  else if(type.id() == ID_enumeration)
  {
    // the literals are lower case
    auto &definition =
      static_cast<const vhdl_enumeration_type_definitiont &>(type);

    irept::subt elements;

    for(auto &element : definition.elements())
    {
      auto &element_expr = static_cast<const exprt &>(element);
      irep_idt literal;

      if(element_expr.id() == ID_symbol)
        literal = to_lower(to_symbol_expr(element_expr).identifier());
      else if(element_expr.id() == ID_constant)
      {
        // a character literal, keyed with its quotes
        auto value = id2string(to_constant_expr(element_expr).get_value());
        DATA_INVARIANT(
          value.size() == 1, "character literals have one character");
        literal = vhdl_enumeration_typet::character_literal(value[0]);
      }
      else
        throw errort{}.with_location(element_expr.source_location())
          << "unexpected enumeration literal";

      for(auto &other : elements)
        if(other.id() == literal)
          throw errort{}.with_location(element_expr.source_location())
            << "enumeration literal `" << literal << "' is given twice";

      elements.push_back(irept{literal});
    }

    vhdl_enumeration_typet result{irep_idt{}, std::move(elements)};
    result.add_source_location() = type.source_location();
    return std::move(result);
  }
  else if(type.id() == ID_range)
  {
    auto &definition = static_cast<const vhdl_integer_type_definitiont &>(type);

    if(range_is_real(definition.range()))
    {
      // IEEE 1076-2008 5.2.5: a floating-point type definition
      auto range = typecheck_real_range(definition.range(), vhdl_real_type());
      vhdl_real_typet result{irep_idt{}, range};
      result.add_source_location() = type.source_location();
      return std::move(result);
    }

    // an integer type
    auto range = typecheck_range(definition.range());
    vhdl_integer_typet result{irep_idt{}, range};
    result.add_source_location() = type.source_location();
    return std::move(result);
  }
  else if(type.id() == ID_array)
  {
    auto &definition = static_cast<const vhdl_array_type_definitiont &>(type);
    auto element_type = typecheck_subtype_indication(definition.element_type());

    auto &index_constraint = definition.index_constraint();

    if(index_constraint.size() != 1)
      throw errort{}.with_location(type.source_location())
        << "only one-dimensional arrays are supported";

    auto &index = static_cast<const exprt &>(index_constraint.front());

    if(index.id() == ID_vhdl_unconstrained)
    {
      // e.g., array (natural range <>) of ...; the index subtype gives
      // the left bound and direction of values whose range is not
      // given by the context (IEEE 1076-2008 9.3.2)
      auto index_type =
        typecheck_type_mark(static_cast<const exprt &>(index.find(ID_type)));

      // IEEE 1076-2008 5.3.2.1: the index subtype is a discrete type
      if(
        index_type.id() != ID_vhdl_integer &&
        index_type.id() != ID_vhdl_enumeration)
        throw errort{}.with_location(index.source_location())
          << "the index subtype must be a discrete type, got "
          << vhdl_type_to_string(index_type);

      vhdl_array_typet result{irep_idt{}, std::move(element_type), index_type};
      result.add_source_location() = type.source_location();
      return std::move(result);
    }
    else
    {
      // IEEE 1076-2008 5.3.2.2: a discrete range, e.g., 0 to 3,
      // color, or color range red to green; the index subtype is the
      // subtype of the discrete range
      auto discrete_range = typecheck_discrete_range(index);
      auto &range = discrete_range.range;
      auto index_type = discrete_range.type;

      if(vhdl_scalar_range(index_type) != range)
      {
        if(index_type.id() == ID_vhdl_integer)
          static_cast<vhdl_integer_typet &>(index_type).set_range(range);
        else
          static_cast<vhdl_enumeration_typet &>(index_type).set_range(range);
      }

      vhdl_array_typet result{
        irep_idt{}, std::move(element_type), index_type, range};
      result.add_source_location() = type.source_location();
      return std::move(result);
    }
  }
  else if(type.id() == ID_struct)
  {
    auto &definition = static_cast<const vhdl_record_type_definitiont &>(type);

    vhdl_record_typet::componentst components;

    for(auto &element_irep : definition.elements())
    {
      auto &element = to_vhdl_object_declaration(element_irep);
      auto element_type =
        typecheck_subtype_indication(element.subtype_indication());

      for(auto &declarator_irep : element.declarators())
      {
        auto &declarator =
          to_symbol_expr(static_cast<const exprt &>(declarator_irep));
        irep_idt name = to_lower(declarator.identifier());

        // IEEE 1076-2008 5.3.3 permits unconstrained elements, whose
        // constraint comes from the object; this is not supported
        if(is_unconstrained_array(element_type))
          throw errort{}.with_location(declarator.source_location())
            << "record element `" << name << "' requires a constraint";
        for(auto &c : components)
          if(c.get_name() == name)
            throw errort{}.with_location(declarator.source_location())
              << "record element `" << name << "' is already declared";
        components.emplace_back(name, element_type);
        components.back().set_pretty_name(name);
      }
    }

    vhdl_record_typet result{irep_idt{}, std::move(components)};
    result.add_source_location() = type.source_location();
    return std::move(result);
  }
  else
    throw errort{}.with_location(type.source_location())
      << "unexpected type: " << type.id();
}

/// IEEE 1076-2008 6.4.2.3: the default initial value of an object
/// is T'left. For std_ulogic, this is 'U', which we do not model; the
/// value is left undetermined, given as nil.
exprt vhdl_typecheckt::default_value(const typet &type)
{
  if(type.id() == ID_vhdl_enumeration)
  {
    auto &enumeration_type = to_vhdl_enumeration_type(type);
    if(enumeration_type.base_name() == "std_ulogic")
      return nil_exprt{}; // 'U'
    // the left bound of the subtype
    return discrete_value(enumeration_type.range().left, type);
  }
  else if(type.id() == ID_vhdl_integer)
  {
    return vhdl_integer_constant(to_vhdl_integer_type(type).range().left, type);
  }
  else if(type.id() == ID_vhdl_real)
  {
    // real'left is the most negative value
    auto &real_type = to_vhdl_real_type(type);
    if(real_type.has_range())
      return vhdl_real_constant(real_type.range().left, type);
    auto low = vhdl_real_high();
    low.negate();
    return vhdl_real_constant(low, type);
  }
  else if(type.id() == ID_vhdl_array)
  {
    auto &array_type = to_vhdl_array_type(type);
    auto element_default = default_value(array_type.element_type());
    if(element_default.is_nil())
      return nil_exprt{};
    return unary_exprt{ID_array_of, element_default, array_type};
  }
  else if(type.id() == ID_vhdl_record)
  {
    struct_exprt result{{}, type};
    for(auto &c : to_vhdl_record_type(type).components())
    {
      auto element_default = default_value(c.type());
      if(element_default.is_nil())
        return nil_exprt{};
      result.operands().push_back(std::move(element_default));
    }
    return std::move(result);
  }
  else
    return nil_exprt{};
}
