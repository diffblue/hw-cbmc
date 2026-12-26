/*******************************************************************\

Module: Verilog Types

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "verilog_types.h"

#include <util/arith_tools.h>
#include <util/mathematical_types.h>
#include <util/std_expr.h>

#include "aval_bval_encoding.h"

constant_exprt verilog_chandle_typet::null_expr() const
{
  return encoding().all_zeros_expr();
}

constant_exprt verilog_event_typet::null_expr() const
{
  return encoding().all_zeros_expr();
}

void verilog_package_scope_typet::check(
  const typet &type,
  const validation_modet vm)
{
  PRECONDITION(type.id() == ID_verilog_package_scope);
  type_with_subtypest::check(type);
  DATA_CHECK(
    vm,
    to_type_with_subtypes(type).subtypes().size() == 2,
    "verilog_package_scope type must have two subtypes");
}

verilog_array_typet::verilog_array_typet(
  irep_idt verilog_type,
  typet element_type,
  mp_integer size,
  mp_integer offset,
  bool increasing)
  : array_typet{std::move(element_type), from_integer(size, integer_typet{})}
{
  set(ID_C_verilog_type, verilog_type);
  set(ID_offset, integer2string(offset));
  set(ID_C_increasing, increasing);
}

mp_integer verilog_array_typet::size_int() const
{
  auto size_opt = numeric_cast<mp_integer>(size());
  PRECONDITION(size_opt.has_value());
  return size_opt.value();
}

mp_integer verilog_array_typet::offset() const
{
  auto &offset_irep = static_cast<const exprt &>(find(ID_offset));
  DATA_INVARIANT(offset_irep.is_not_nil(), "array must have offset");
  return string2integer(offset_irep.id_string());
}

typet verilog_array_typet::index_type() const
{
  // The internal indices are 0, ..., size-1, whatever the declared range.
  return unsignedbv_typet{address_bits(size_int())};
}

constant_exprt verilog_unsignedbv_typet::all_x_expr() const
{
  return constant_exprt{std::string(get_width(), 'x'), *this};
}

constant_exprt verilog_unsignedbv_typet::all_z_expr() const
{
  return constant_exprt{std::string(get_width(), 'z'), *this};
}

typet verilog_array_index_type(const array_typet &array_type)
{
  auto verilog_type = array_type.get(ID_C_verilog_type);
  if(
    verilog_type == ID_verilog_unpacked_array ||
    verilog_type == ID_verilog_packed_array)
  {
    return to_verilog_array_type(array_type).index_type();
  }

  auto size = numeric_cast_v<mp_integer>(to_constant_expr(array_type.size()));
  return unsignedbv_typet{numeric_cast_v<std::size_t>(address_bits(size))};
}

/// Whether two irepts that are equal have the same declared ranges
static bool same_ranges(const irept &a, const irept &b)
{
  // shared?
  if(&a.read() == &b.read())
    return true;

  if(a.get_bool(ID_C_increasing) != b.get_bool(ID_C_increasing))
    return false;

  // no offset is the same as offset zero
  auto offset = [](const irept &src) -> irep_idt
  {
    auto &value = src.get(ID_C_offset);
    return value.empty() ? irep_idt{ID_0} : value;
  };

  if(offset(a) != offset(b))
    return false;

  auto &a_sub = a.get_sub();
  auto &b_sub = b.get_sub();

  for(std::size_t i = 0; i < a_sub.size(); i++)
    if(!same_ranges(a_sub[i], b_sub[i])) // recursive call
      return false;

  for(auto &entry : a.get_named_sub())
  {
    if(
      !irept::is_comment(entry.first) &&
      !same_ranges(entry.second, b.find(entry.first))) // recursive call
    {
      return false;
    }
  }

  return true;
}

bool verilog_equal_with_ranges(const irept &a, const irept &b)
{
  return a == b && same_ranges(a, b);
}

void set_declared_range(typet &dest, const typet &declared)
{
  if(declared.id() == ID_verilog_enum)
  {
    set_declared_range(dest, to_verilog_enum_type(declared).base_type());
    return;
  }

  if(dest.id() == ID_verilog_enum)
  {
    set_declared_range(to_verilog_enum_type(dest).base_type(), declared);
    return;
  }

  auto is_vector = [](const typet &type)
  {
    return is_four_valued(type) || type.id() == ID_unsignedbv ||
           type.id() == ID_signedbv || type.id() == ID_bv;
  };

  if(!is_vector(dest))
    return;

  mp_integer offset = 0;
  bool increasing = false;

  if(is_vector(declared))
  {
    offset = to_verilog_vector_type(declared).offset();
    increasing = to_verilog_vector_type(declared).increasing();
  }

  // avoid touching the type if there is no change
  auto &dest_vector = to_verilog_vector_type(dest);
  if(dest_vector.offset() != offset || dest_vector.increasing() != increasing)
  {
    dest_vector.offset(offset);
    dest_vector.increasing(increasing);
  }
}

bool is_interface_array_type(const typet &type)
{
  if(type.id() != ID_array)
    return false;

  auto *element_type = &to_array_type(type).element_type();
  while(element_type->id() == ID_array)
    element_type = &to_array_type(*element_type).element_type();

  return element_type->id() == ID_verilog_module_instance;
}

bool is_unbounded_array_type(const typet &type)
{
  if(
    type.id() == ID_verilog_dynamic_array || type.id() == ID_verilog_queue ||
    type.id() == ID_verilog_associative_array)
  {
    return true;
  }

  // e.g., an unpacked array of dynamic arrays
  if(type.id() == ID_array)
    return is_unbounded_array_type(to_array_type(type).element_type());

  return false;
}

typet make_two_valued(typet src)
{
  if(src.id() == ID_verilog_enum)
  {
    return make_two_valued(to_verilog_enum_type(src).annotated_base_type());
  }
  else if(src.id() == ID_verilog_unsignedbv || src.id() == ID_unsignedbv)
  {
    // Is it [0:0]? If so, make it 'bool'
    if(
      to_bitvector_type(src).get_width() == 1 &&
      src.get(ID_C_offset) == irep_idt{})
    {
      auto result = bool_typet{}.with_source_location(src.source_location());
      irep_idt verilog_type = src.get(ID_C_verilog_type);
      if(verilog_type != irep_idt{})
        result.set(ID_C_verilog_type, verilog_type);
      irep_idt verilog_vector_type = src.get(ID_C_verilog_vector_type);
      if(verilog_vector_type != irep_idt{})
        result.set(ID_C_verilog_vector_type, verilog_vector_type);
      irep_idt identifier = src.get(ID_C_identifier);
      if(identifier != irep_idt{})
        result.set(ID_C_identifier, identifier);
      return result;
    }
    else
    {
      // replace id, preserve width and location, if any
      src.id(ID_unsignedbv);
      return src;
    }
  }
  else if(src.id() == ID_verilog_signedbv)
  {
    // replace id, preserve width and location, if any
    src.id(ID_signedbv);
    return src;
  }
  else if(src.id() == ID_array)
  {
    auto &array_type = to_array_type(src);
    array_type.element_type() = make_two_valued(array_type.element_type());
    return src;
  }
  else if(src.id() == ID_struct || src.id() == ID_union)
  {
    for(auto &component : to_struct_union_type(src).components())
      component.type() = make_two_valued(component.type());
    return src;
  }
  else
    return src;
}

std::optional<mp_integer> verilog_numeric_cast(const constant_exprt &src)
{
  auto &type = src.type();

  if(type.id() == ID_verilog_enum)
  {
    return verilog_numeric_cast(
      constant_exprt{src.get_value(), to_verilog_enum_type(type).base_type()});
  }
  else if(is_four_valued(type))
  {
    auto &value = id2string(src.get_value());
    if(value.find_first_not_of("01") != std::string::npos)
      return {};
    return binary2integer(value, type.id() == ID_verilog_signedbv);
  }
  else if(type.id() == ID_bool)
    return src == true ? 1 : 0;
  else
    return numeric_cast<mp_integer>(src);
}

typet two_valued_vector_type(typet src)
{
  if(src.id() == ID_verilog_unsignedbv)
    src.id(ID_unsignedbv);
  else if(src.id() == ID_verilog_signedbv)
    src.id(ID_signedbv);

  return src;
}

constant_exprt verilog_from_integer(const mp_integer &value, const typet &type)
{
  if(type.id() == ID_verilog_enum)
  {
    auto result =
      verilog_from_integer(value, to_verilog_enum_type(type).base_type());
    result.type() = type;
    return result;
  }
  else if(is_four_valued(type))
  {
    auto width = to_bitvector_type(type).get_width();
    return constant_exprt{integer2binary(value, width), type};
  }
  else
    return from_integer(value, type);
}
