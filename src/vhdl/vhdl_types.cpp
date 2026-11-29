/*******************************************************************\

Module: VHDL Types

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// VHDL Types

#include "vhdl_types.h"

#include <util/arith_tools.h>
#include <util/invariant.h>

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>

irep_idt to_irep_id(vhdl_directiont direction)
{
  return direction == vhdl_directiont::TO ? ID_to : ID_vhdl_downto;
}

vhdl_directiont to_vhdl_direction(irep_idt id)
{
  PRECONDITION(id == ID_to || id == ID_vhdl_downto);
  return id == ID_to ? vhdl_directiont::TO : vhdl_directiont::DOWNTO;
}

std::string vhdl_ranget::to_string() const
{
  return integer2string(left) +
         (direction == vhdl_directiont::TO ? " to " : " downto ") +
         integer2string(right);
}

static void set_range(typet &type, const vhdl_ranget &range)
{
  type.set(ID_vhdl_left, integer2string(range.left));
  type.set(ID_vhdl_right, integer2string(range.right));
  type.set(ID_vhdl_direction, to_irep_id(range.direction));
}

static vhdl_ranget get_range(const typet &type)
{
  PRECONDITION(!type.get(ID_vhdl_direction).empty());
  vhdl_ranget result;
  result.left = string2integer(type.get_string(ID_vhdl_left));
  result.right = string2integer(type.get_string(ID_vhdl_right));
  result.direction = to_vhdl_direction(type.get(ID_vhdl_direction));
  return result;
}

std::optional<std::size_t>
vhdl_enumeration_typet::position(irep_idt literal) const
{
  auto &e = elements();
  for(std::size_t i = 0; i < e.size(); i++)
    if(e[i].id() == literal)
      return i;
  return {};
}

vhdl_ranget vhdl_enumeration_typet::range() const
{
  if(has_range())
    return get_range(*this);
  else
    return {0, mp_integer(elements().size()) - 1, vhdl_directiont::TO};
}

void vhdl_enumeration_typet::set_range(const vhdl_ranget &range)
{
  ::set_range(*this, range);
}

void vhdl_enumeration_typet::remove_range()
{
  remove(ID_vhdl_left);
  remove(ID_vhdl_right);
  remove(ID_vhdl_direction);
}

std::string vhdl_enumeration_typet::range_to_string() const
{
  return vhdl_range_to_string(range(), *this);
}

vhdl_integer_typet::vhdl_integer_typet(irep_idt _name, const vhdl_ranget &range)
  : vhdl_typet(ID_vhdl_integer, _name)
{
  set_range(range);
}

vhdl_ranget vhdl_integer_typet::range() const
{
  return get_range(*this);
}

void vhdl_integer_typet::set_range(const vhdl_ranget &range)
{
  ::set_range(*this, range);
}

bool vhdl_real_ranget::contains(const ieee_floatt &value) const
{
  return low() <= value && value <= high();
}

std::string vhdl_real_ranget::to_string() const
{
  return vhdl_real_to_string(left) +
         (direction == vhdl_directiont::TO ? " to " : " downto ") +
         vhdl_real_to_string(right);
}

vhdl_real_typet::vhdl_real_typet(irep_idt _name, const vhdl_real_ranget &range)
  : vhdl_typet(ID_vhdl_real, _name)
{
  set_range(range);
}

vhdl_real_ranget vhdl_real_typet::range() const
{
  PRECONDITION(has_range());
  // the bounds are stored as decimal strings, which read back exactly
  vhdl_real_ranget result{
    *vhdl_real_literal_value(get_string(ID_vhdl_left)),
    *vhdl_real_literal_value(get_string(ID_vhdl_right)),
    to_vhdl_direction(get(ID_vhdl_direction))};
  return result;
}

void vhdl_real_typet::set_range(const vhdl_real_ranget &range)
{
  set(ID_vhdl_left, vhdl_real_to_string(range.left));
  set(ID_vhdl_right, vhdl_real_to_string(range.right));
  set(ID_vhdl_direction, to_irep_id(range.direction));
}

vhdl_real_typet vhdl_real_typet::unconstrained() const
{
  auto result = *this;
  result.remove(ID_vhdl_left);
  result.remove(ID_vhdl_right);
  result.remove(ID_vhdl_direction);
  return result;
}

vhdl_array_typet::vhdl_array_typet(
  irep_idt _name,
  typet _element_type,
  const vhdl_ranget &range)
  : vhdl_typet(ID_vhdl_array, _name)
{
  add(ID_element_type) = std::move(_element_type);
  add(ID_vhdl_index_type) = vhdl_integer_type(range);
  set_range(range);
}

vhdl_array_typet::vhdl_array_typet(
  irep_idt _name,
  typet _element_type,
  const typet &_index_type,
  const vhdl_ranget &range)
  : vhdl_array_typet(_name, std::move(_element_type), _index_type)
{
  set_range(range);
}

vhdl_ranget vhdl_array_typet::index_range() const
{
  return vhdl_scalar_range(index_type());
}

vhdl_ranget vhdl_array_typet::range_for_length(const mp_integer &length) const
{
  auto index_range = this->index_range();
  vhdl_ranget result;
  result.left = index_range.left;
  result.direction = index_range.direction;
  if(result.direction == vhdl_directiont::TO)
    result.right = result.left + length - 1;
  else
    result.right = result.left - length + 1;
  return result;
}

vhdl_ranget vhdl_array_typet::range() const
{
  PRECONDITION(is_constrained());
  return get_range(*this);
}

void vhdl_array_typet::set_range(const vhdl_ranget &range)
{
  ::set_range(*this, range);
}

vhdl_array_typet vhdl_array_typet::unconstrained() const
{
  auto result = *this;
  result.remove(ID_vhdl_left);
  result.remove(ID_vhdl_right);
  result.remove(ID_vhdl_direction);
  return result;
}

bool vhdl_record_typet::has_component(irep_idt name) const
{
  for(auto &c : components())
    if(c.get_name() == name)
      return true;
  return false;
}

const vhdl_record_typet::componentt &
vhdl_record_typet::get_component(irep_idt name) const
{
  for(auto &c : components())
    if(c.get_name() == name)
      return c;
  UNREACHABLE;
}

static irept::subt literals(const std::vector<const char *> &list)
{
  irept::subt result;
  for(auto l : list)
    result.push_back(irept{l});
  return result;
}

vhdl_enumeration_typet vhdl_boolean_type()
{
  return vhdl_enumeration_typet{"boolean", literals({"false", "true"})};
}

vhdl_enumeration_typet vhdl_bit_type()
{
  return vhdl_enumeration_typet{"bit", literals({"'0'", "'1'"})};
}

vhdl_enumeration_typet vhdl_std_ulogic_type()
{
  return vhdl_enumeration_typet{
    "std_ulogic",
    literals({"'U'", "'X'", "'0'", "'1'", "'Z'", "'W'", "'L'", "'H'", "'-'"})};
}

vhdl_enumeration_typet vhdl_std_logic_type()
{
  // IEEE 1076-2008 std_logic_1164: a subtype of std_ulogic
  auto result = vhdl_std_ulogic_type();
  result.set_name("std_logic");
  return result;
}

vhdl_enumeration_typet vhdl_character_type()
{
  // IEEE 1076-2008 16.3: the 256 characters of ISO 8859-1, in the order
  // of their codes, so that the position number of a character is its
  // code. The non-graphic characters (codes 0 to 31, 127 to 159) are
  // identifiers; the graphic characters are character literals, kept as
  // the single byte of ISO 8859-1.
  static const char *const names[32] = {
    "nul", "soh", "stx", "etx", "eot", "enq", "ack", "bel", "bs",  "ht",  "lf",
    "vt",  "ff",  "cr",  "so",  "si",  "dle", "dc1", "dc2", "dc3", "dc4", "nak",
    "syn", "etb", "can", "em",  "sub", "esc", "fsp", "gsp", "rsp", "usp"};

  irept::subt elements;
  elements.reserve(256);

  for(unsigned code = 0; code < 256; code++)
  {
    if(code < 32)
      elements.push_back(irept{names[code]});
    else if(code == 127)
      elements.push_back(irept{"del"});
    else if(code >= 128 && code < 160)
      elements.push_back(irept{"c" + std::to_string(code)});
    else
      elements.push_back(irept{
        vhdl_enumeration_typet::character_literal(static_cast<char>(code))});
  }

  return vhdl_enumeration_typet{"character", std::move(elements)};
}

vhdl_array_typet vhdl_string_type()
{
  // IEEE 1076-2008 16.3: array (positive range <>) of character
  return vhdl_array_typet{
    "string", vhdl_character_type(), vhdl_positive_type()};
}

vhdl_enumeration_typet vhdl_std_ulogic_subtype(irep_idt name)
{
  // IEEE 1164 std_logic_1164:
  //   subtype X01   is resolved std_ulogic range 'X' to '1';
  //   subtype X01Z  is resolved std_ulogic range 'X' to 'Z';
  //   subtype UX01  is resolved std_ulogic range 'U' to '1';
  //   subtype UX01Z is resolved std_ulogic range 'U' to 'Z';
  auto result = vhdl_std_ulogic_type();
  result.set_name(name);

  auto position = [&result](char ch)
  {
    auto p = result.position(vhdl_enumeration_typet::character_literal(ch));
    CHECK_RETURN(p.has_value());
    return mp_integer(*p);
  };

  if(name == "x01")
    result.set_range({position('X'), position('1'), vhdl_directiont::TO});
  else if(name == "x01z")
    result.set_range({position('X'), position('Z'), vhdl_directiont::TO});
  else if(name == "ux01")
    result.set_range({position('U'), position('1'), vhdl_directiont::TO});
  else if(name == "ux01z")
    result.set_range({position('U'), position('Z'), vhdl_directiont::TO});
  else
    UNREACHABLE;

  return result;
}

vhdl_integer_typet vhdl_integer_type()
{
  return vhdl_integer_typet{
    "integer", {-power(2, 31), power(2, 31) - 1, vhdl_directiont::TO}};
}

vhdl_integer_typet vhdl_integer_type(const vhdl_ranget &range)
{
  auto result = vhdl_integer_type();
  result.set_range(range);
  return result;
}

vhdl_integer_typet vhdl_natural_type()
{
  auto result = vhdl_integer_type({0, power(2, 31) - 1, vhdl_directiont::TO});
  result.set_name("natural");
  return result;
}

vhdl_integer_typet vhdl_positive_type()
{
  auto result = vhdl_integer_type({1, power(2, 31) - 1, vhdl_directiont::TO});
  result.set_name("positive");
  return result;
}

vhdl_real_typet vhdl_real_type()
{
  return vhdl_real_typet{"real"};
}

ieee_float_spect vhdl_real_spec()
{
  return ieee_float_spect::double_precision();
}

ieee_floatt vhdl_real_high()
{
  return ieee_floatt{
    ieee_float_valuet::fltmax(vhdl_real_spec()), ieee_floatt::ROUND_TO_EVEN};
}

vhdl_array_typet vhdl_unconstrained_array_type(irep_idt name)
{
  // the index subtype of all of these is natural
  auto natural = vhdl_natural_type();

  if(name == "bit_vector")
    return vhdl_array_typet{name, vhdl_bit_type(), natural};
  else if(name == "std_ulogic_vector")
    return vhdl_array_typet{name, vhdl_std_ulogic_type(), natural};
  else if(name == "std_logic_vector")
  {
    // IEEE 1076-2008 std_logic_1164: a subtype of std_ulogic_vector
    vhdl_array_typet result{
      "std_ulogic_vector", vhdl_std_logic_type(), natural};
    result.set_name(name);
    return result;
  }
  else if(name == "unsigned" || name == "signed")
    return vhdl_array_typet{name, vhdl_std_logic_type(), natural};
  else
    UNREACHABLE;
}

vhdl_array_typet vhdl_vector_type(irep_idt name, const vhdl_ranget &range)
{
  return vhdl_constrained_array_type(
    vhdl_unconstrained_array_type(name), range);
}

vhdl_array_typet vhdl_constrained_array_type(
  const vhdl_array_typet &type,
  const vhdl_ranget &range)
{
  auto result = type;
  result.set_range(range);
  return result;
}

bool is_vhdl_scalar_bit_type(const typet &type)
{
  if(type.id() != ID_vhdl_enumeration)
    return false;
  auto base = to_vhdl_enumeration_type(type).base_name();
  return base == "bit" || base == "std_ulogic";
}

bool is_unconstrained_array(const typet &type)
{
  return type.id() == ID_vhdl_array &&
         !to_vhdl_array_type(type).is_constrained();
}

bool is_vhdl_vector_type(const typet &type)
{
  if(type.id() != ID_vhdl_array)
    return false;
  auto &array_type = to_vhdl_array_type(type);
  return array_type.is_constrained() &&
         is_vhdl_scalar_bit_type(array_type.element_type());
}

bool is_vhdl_numeric_vector_type(const typet &type)
{
  if(type.id() != ID_vhdl_array)
    return false;
  auto base = to_vhdl_array_type(type).base_name();
  return base == "unsigned" || base == "signed";
}

bool is_vhdl_integer_type(const typet &type)
{
  return type.id() == ID_vhdl_integer;
}

bool is_vhdl_real_type(const typet &type)
{
  return type.id() == ID_vhdl_real;
}

bool is_vhdl_universal_type(const typet &type)
{
  return type.id() == ID_natural || type.id() == ID_char ||
         type.id() == ID_string || type.id() == ID_vhdl_bit_string ||
         type.id() == ID_vhdl_aggregate || type.id() == ID_real ||
         type.id() == ID_vhdl_overloaded_literal;
}

bool vhdl_types_compatible(const typet &a, const typet &b)
{
  if(a.id() != b.id())
    return false;

  if(
    a.id() != ID_vhdl_enumeration && a.id() != ID_vhdl_integer &&
    a.id() != ID_vhdl_real && a.id() != ID_vhdl_array &&
    a.id() != ID_vhdl_record)
    return a == b;

  // the same base type; the subtypes may differ
  return static_cast<const vhdl_typet &>(a).base_name() ==
         static_cast<const vhdl_typet &>(b).base_name();
}

typet vhdl_base_type(const typet &type)
{
  if(type.id() == ID_vhdl_integer)
  {
    auto &integer_type = to_vhdl_integer_type(type);
    return vhdl_integer_typet{
      integer_type.base_name(),
      {-power(2, 31), power(2, 31) - 1, vhdl_directiont::TO}};
  }
  else if(type.id() == ID_vhdl_enumeration)
  {
    auto result = to_vhdl_enumeration_type(type);
    result.set_name(result.base_name());
    result.remove_range();
    return std::move(result);
  }
  else if(type.id() == ID_vhdl_real)
  {
    // the base type has no range constraint
    auto result = to_vhdl_real_type(type).unconstrained();
    result.set_name(result.base_name());
    return std::move(result);
  }
  else
    return type;
}

constant_exprt vhdl_integer_constant(const mp_integer &value, const typet &type)
{
  PRECONDITION(type.id() == ID_vhdl_integer);
  return constant_exprt{integer2string(value), type};
}

mp_integer vhdl_integer_value(const constant_exprt &expr)
{
  PRECONDITION(expr.type().id() == ID_vhdl_integer);
  return string2integer(id2string(expr.get_value()));
}

std::string vhdl_real_to_string(const ieee_floatt &value)
{
  PRECONDITION(value.spec == vhdl_real_spec());

  if(value.is_NaN() || value.is_infinity())
    return value.to_ansi_c_string();

  // the shortest decimal representation that reads back as the same
  // double (binary64) value; 17 significant digits always do
  double d = value.to_double();
  std::string result;

  if(d == 0)
    return std::signbit(d) ? "-0.0" : "0.0";

  int precision = 1;
  for(; precision < 17; precision++)
  {
    char buffer[64];
    std::snprintf(buffer, sizeof(buffer), "%.*e", precision - 1, d);
    if(std::strtod(buffer, nullptr) == d)
      break;
  }

  // %g uses the exponent notation for magnitudes below 1e-4 or at
  // least 10^precision; use fixed notation up to 1e17 by raising the
  // precision to the number of digits before the point, e.g. 1000.0
  // rather than 1e+03
  int exponent = static_cast<int>(std::floor(std::log10(std::fabs(d))));
  if(exponent >= 0 && exponent < 17)
    precision = std::max(precision, exponent + 1);

  char buffer[64];
  std::snprintf(buffer, sizeof(buffer), "%.*g", precision, d);
  result = buffer;

  // a real literal has a point (IEEE 1076-2008 15.5.2): 1000 -> 1000.0,
  // 1e+300 -> 1.0e+300
  if(result.find('.') == std::string::npos)
  {
    auto e = result.find('e');
    if(e == std::string::npos)
      result += ".0";
    else
      result.insert(e, ".0");
  }

  return result;
}

std::optional<ieee_floatt> vhdl_real_literal_value(const std::string &literal)
{
  // remove underscores
  std::string text = literal;
  text.erase(std::remove(text.begin(), text.end(), '_'), text.end());

  // [-]digits[.digits][(e|E)[+|-]digits]; based literals (15.5.3) are
  // not accepted here
  std::size_t i = 0;
  if(i < text.size() && text[i] == '-')
    i++;
  auto digits = [&text, &i]() -> bool
  {
    std::size_t start = i;
    while(i < text.size() && isdigit(text[i]))
      i++;
    return i > start;
  };
  if(!digits())
    return {};
  if(i < text.size() && text[i] == '.')
  {
    i++;
    if(!digits())
      return {};
  }
  if(i < text.size() && (text[i] == 'e' || text[i] == 'E'))
  {
    i++;
    if(i < text.size() && (text[i] == '+' || text[i] == '-'))
      i++;
    if(!digits())
      return {};
  }
  if(i != text.size())
    return {};

  // strtod rounds to the nearest double, ties to even (C11 7.22.1.3,
  // in the default rounding mode); values beyond the range give
  // infinity, which the caller rejects
  double d = std::strtod(text.c_str(), nullptr);

  ieee_floatt result{vhdl_real_spec(), ieee_floatt::ROUND_TO_EVEN};
  result.from_double(d);
  return result;
}

constant_exprt vhdl_real_constant(const ieee_floatt &value, const typet &type)
{
  PRECONDITION(type.id() == ID_vhdl_real);
  // the values of real are the finite numbers
  PRECONDITION(!value.is_NaN() && !value.is_infinity());
  return constant_exprt{vhdl_real_to_string(value), type};
}

ieee_floatt vhdl_real_value(const constant_exprt &expr)
{
  PRECONDITION(expr.type().id() == ID_vhdl_real);
  auto value = vhdl_real_literal_value(id2string(expr.get_value()));
  DATA_INVARIANT(value.has_value(), "real constants have a decimal value");
  return *value;
}

std::string vhdl_type_to_string(const typet &type)
{
  if(type.id() == ID_vhdl_array)
  {
    auto &array_type = to_vhdl_array_type(type);
    if(array_type.is_constrained())
      return id2string(array_type.name()) + "(" +
             vhdl_range_to_string(array_type.range(), array_type.index_type()) +
             ")";
    else
      return id2string(array_type.name());
  }
  else if(type.id() == ID_vhdl_integer)
  {
    auto &integer_type = to_vhdl_integer_type(type);
    auto name = integer_type.name();
    auto range = integer_type.range();

    // the ranges of the predefined subtypes are implied
    bool predefined = (name == "integer" && range.low() == -power(2, 31)) ||
                      (name == "natural" && range.low() == 0) ||
                      (name == "positive" && range.low() == 1);
    if(predefined && range.high() == power(2, 31) - 1)
      return id2string(name);
    else
      return id2string(name) + " range " + range.to_string();
  }
  else if(type.id() == ID_vhdl_enumeration)
  {
    auto &enumeration_type = to_vhdl_enumeration_type(type);
    if(enumeration_type.has_range())
      return id2string(enumeration_type.name()) + " range " +
             enumeration_type.range_to_string();
    else
      return id2string(enumeration_type.name());
  }
  else if(type.id() == ID_vhdl_real)
  {
    auto &real_type = to_vhdl_real_type(type);
    if(real_type.has_range())
      return id2string(real_type.name()) + " range " +
             real_type.range().to_string();
    else
      return id2string(real_type.name());
  }
  else if(type.id() == ID_vhdl_record)
    return id2string(static_cast<const vhdl_typet &>(type).name());
  else
    return id2string(type.id());
}

vhdl_ranget vhdl_scalar_range(const typet &type)
{
  if(type.id() == ID_vhdl_integer)
    return to_vhdl_integer_type(type).range();
  else if(type.id() == ID_vhdl_enumeration)
    return to_vhdl_enumeration_type(type).range();
  else
    UNREACHABLE;
}

std::string vhdl_value_to_string(const mp_integer &value, const typet &type)
{
  if(type.id() == ID_vhdl_enumeration)
  {
    auto &enumeration_type = to_vhdl_enumeration_type(type);
    if(value >= 0 && value < mp_integer(enumeration_type.elements().size()))
      return id2string(
        enumeration_type.literal(numeric_cast_v<std::size_t>(value)));
  }

  return integer2string(value);
}

std::string vhdl_range_to_string(const vhdl_ranget &range, const typet &type)
{
  return vhdl_value_to_string(range.left, type) +
         (range.direction == vhdl_directiont::TO ? " to " : " downto ") +
         vhdl_value_to_string(range.right, type);
}
