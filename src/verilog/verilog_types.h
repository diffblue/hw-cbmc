/*******************************************************************\

Module: Verilog Types

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_TYPES_H
#define CPROVER_VERILOG_TYPES_H

#include <util/bitvector_types.h>
#include <util/ieee_float.h>
#include <util/mp_arith.h>
#include <util/std_types.h>

#include <algorithm>
#include <optional>

/// Used during elaboration only,
/// to signal that a symbol is yet to be elaborated.
class to_be_elaborated_typet : public type_with_subtypet
{
public:
  explicit to_be_elaborated_typet(typet type)
    : type_with_subtypet(ID_to_be_elaborated, std::move(type))
  {
  }
};

/*! \brief Cast a generic typet to a \ref to_be_elaborated_typet
 *
 * This is an unchecked conversion. \a type must be known to be \ref
 * to_be_elaborated_typet.
 *
 * \param type Source type
 * \return Object of type \ref to_be_elaborated_typet
 *
 * \ingroup gr_std_types
*/
inline const to_be_elaborated_typet &to_to_be_elaborated_type(const typet &type)
{
  PRECONDITION(type.id() == ID_to_be_elaborated);
  return static_cast<const to_be_elaborated_typet &>(type);
}

/*! \copydoc to_to_be_elaborated_type(const typet &)
 * \ingroup gr_std_types
*/
inline to_be_elaborated_typet &to_to_be_elaborated_type(typet &type)
{
  PRECONDITION(type.id() == ID_to_be_elaborated);
  return static_cast<to_be_elaborated_typet &>(type);
}

/// Used during elaboration only,
/// to signal that the type of the symbol is going to be the
/// type of the value (default for parameters).
class derive_from_value_typet : public typet
{
public:
  derive_from_value_typet() : typet(ID_derive_from_value)
  {
  }
};

/// base class for the various vector types (1800 2017 7.4.1)
/// that Verilog offers; this is the inner-most dimension
/// of a packed array
class verilog_vector_typet : public bitvector_typet
{
public:
  explicit verilog_vector_typet(irep_idt id) : bitvector_typet(id)
  {
  }

  explicit verilog_vector_typet(irep_idt id, std::size_t width)
    : bitvector_typet(id, width)
  {
  }

  // vector indices may start from an offset, e.g. [8:1];
  // the offset may be negative, e.g. [7:-8] (1800-2017 11.5.1)
  mp_integer offset() const
  {
    auto &offset_string = get_string(ID_C_offset);
    if(offset_string.empty())
      return 0;
    else
      return string2integer(offset_string);
  }

  void offset(const mp_integer &offset)
  {
    set(ID_C_offset, integer2string(offset));
  }

  // vector indices may be increasing [7:0] or decreasing [0:7]
  bool increasing() const
  {
    return get_bool(ID_C_increasing);
  }

  void increasing(bool increasing)
  {
    set(ID_C_increasing, increasing);
  }
};

/*! \brief Cast a generic typet to a \ref verilog_vector_typet
 *
 * This is an unchecked conversion. \a type must be known to be \ref
 * verilog_vector_typet.
 *
 * \param type Source type
 * \return Object of type \ref verilog_vector_typet
 *
 * \ingroup gr_std_types
*/
inline const verilog_vector_typet &to_verilog_vector_type(const typet &type)
{
  return static_cast<const verilog_vector_typet &>(type);
}

/*! \copydoc to_verilog_vector_type(const typet &)
 * \ingroup gr_std_types
*/
inline verilog_vector_typet &to_verilog_vector_type(typet &type)
{
  return static_cast<verilog_vector_typet &>(type);
}

class verilog_signedbv_typet : public verilog_vector_typet
{
public:
  inline verilog_signedbv_typet() : verilog_vector_typet(ID_verilog_signedbv)
  {
  }

  explicit inline verilog_signedbv_typet(std::size_t width)
    : verilog_vector_typet(ID_verilog_signedbv, width)
  {
  }
};

/*! \brief Cast a generic typet to a \ref verilog_signedbv_typet
 *
 * This is an unchecked conversion. \a type must be known to be \ref
 * verilog_signedbv_typet.
 *
 * \param type Source type
 * \return Object of type \ref verilog_signedbv_typet
 *
 * \ingroup gr_std_types
*/
inline const verilog_signedbv_typet &to_verilog_signedbv_type(const typet &type)
{
  PRECONDITION(type.id() == ID_verilog_signedbv);
  return static_cast<const verilog_signedbv_typet &>(type);
}

/*! \copydoc to_verilog_signedbv_type(const typet &)
 * \ingroup gr_std_types
*/
inline verilog_signedbv_typet &to_verilog_signedbv_type(typet &type)
{
  PRECONDITION(type.id() == ID_verilog_signedbv);
  return static_cast<verilog_signedbv_typet &>(type);
}

class verilog_unsignedbv_typet : public verilog_vector_typet
{
public:
  inline verilog_unsignedbv_typet()
    : verilog_vector_typet(ID_verilog_unsignedbv)
  {
  }

  explicit inline verilog_unsignedbv_typet(std::size_t width)
    : verilog_vector_typet(ID_verilog_unsignedbv, width)
  {
  }

  constant_exprt all_x_expr() const;
  constant_exprt all_z_expr() const;
};

/*! \brief Cast a generic typet to a \ref verilog_unsignedbv_typet
 *
 * This is an unchecked conversion. \a type must be known to be \ref
 * verilog_unsignedbv_typet.
 *
 * \param type Source type
 * \return Object of type \ref verilog_unsignedbv_typet
 *
 * \ingroup gr_std_types
*/
inline const verilog_unsignedbv_typet &to_verilog_unsignedbv_type(const typet &type)
{
  PRECONDITION(type.id() == ID_verilog_unsignedbv);
  return static_cast<const verilog_unsignedbv_typet &>(type);
}

/*! \copydoc to_verilog_unsignedbv_type(const typet &)
 * \ingroup gr_std_types
*/
inline verilog_unsignedbv_typet &to_verilog_unsignedbv_type(typet &type)
{
  PRECONDITION(type.id() == ID_verilog_unsignedbv);
  return static_cast<verilog_unsignedbv_typet &>(type);
}

class verilog_array_typet : public array_typet
{
public:
  verilog_array_typet(
    irep_idt verilog_type,
    typet element_type,
    mp_integer size,
    mp_integer offset,
    bool increasing);

  bool is_unpacked() const
  {
    return get(ID_C_verilog_type) == ID_verilog_unpacked_array;
  }

  bool is_packed() const
  {
    return !is_unpacked();
  }

  /// The type of the internal, zero-based indices of the elements
  typet index_type() const;
  mp_integer size_int() const;
  mp_integer offset() const;
  bool increasing() const
  {
    return get_bool(ID_C_increasing);
  }
};

/*! \brief Cast a generic typet to a \ref verilog_array_typet
 *
 * This is an unchecked conversion. \a type must be known to be \ref
 * verilog_array_typet.
 *
 * \param type Source type
 * \return Object of type \ref verilog_array_typet
 *
 * \ingroup gr_std_types
*/
inline const verilog_array_typet &to_verilog_array_type(const typet &type)
{
  PRECONDITION(type.id() == ID_array);
  auto verilog_type = type.get(ID_C_verilog_type);
  PRECONDITION(
    verilog_type == ID_verilog_unpacked_array ||
    verilog_type == ID_verilog_packed_array);
  return static_cast<const verilog_array_typet &>(type);
}

/*! \copydoc to_verilog_array_type(const typet &)
 * \ingroup gr_std_types
*/
inline verilog_array_typet &to_verilog_array_type(typet &type)
{
  PRECONDITION(type.id() == ID_array);
  auto verilog_type = type.get(ID_C_verilog_type);
  PRECONDITION(
    verilog_type == ID_verilog_unpacked_array ||
    verilog_type == ID_verilog_packed_array);
  return static_cast<verilog_array_typet &>(type);
}

/// The elements of a packed array with a descending range, e.g. [3:0], are
/// stored starting with the rightmost one. Those of all other arrays are
/// stored starting with the leftmost one.
inline bool is_stored_right_to_left(const typet &type)
{
  return type.id() == ID_array &&
         type.get(ID_C_verilog_type) == ID_verilog_packed_array &&
         !type.get_bool(ID_C_increasing);
}

class module_typet:public typet
{
public:
  inline module_typet():typet(ID_module)
  {
  }

  class portt : public irept
  {
  public:
    portt(
      irep_idt _identifier,
      irep_idt _base_name,
      typet _type,
      irep_idt _direction)
      : irept(ID_symbol)
    {
      identifier(_identifier);
      base_name(_base_name);
      type() = std::move(_type);
      direction(_direction);
    }

    typet &type()
    {
      return static_cast<typet &>(add(ID_type));
    }

    const typet &type() const
    {
      return static_cast<const typet &>(find(ID_type));
    }

    irep_idt base_name() const
    {
      return get("#name");
    }

    void base_name(irep_idt _base_name)
    {
      return set("#name", _base_name);
    }

    irep_idt identifier() const
    {
      return get(ID_identifier);
    }

    void identifier(irep_idt _identifier)
    {
      set(ID_identifier, _identifier);
    }

    irep_idt direction() const
    {
      return get(ID_direction);
    }

    void direction(irep_idt _direction)
    {
      set(ID_direction, _direction);
    }

    bool output() const
    {
      return direction() == ID_output || direction() == ID_inout;
    }

    bool input() const
    {
      return direction() == ID_input || direction() == ID_inout;
    }

    bool ref() const
    {
      return direction() == ID_verilog_ref;
    }

    /// The interface port of a port for a variable or net of the interface
    /// of an interface port, empty for other ports. These ports are added
    /// to the declared ports of the design element by the type checker.
    irep_idt interface_port() const
    {
      return get(ID_C_verilog_interface_port);
    }

    void interface_port(irep_idt _interface_port)
    {
      set(ID_C_verilog_interface_port, _interface_port);
    }

    bool is_interface_member() const
    {
      return !interface_port().empty();
    }

    const source_locationt &source_location() const
    {
      return (const source_locationt &)find(ID_C_source_location);
    }
  };

  using portst = std::vector<portt>;

  portst &ports()
  {
    return (portst &)(add(ID_ports).get_sub());
  }

  const portst &ports() const
  {
    return (const portst &)(find(ID_ports).get_sub());
  }

  /// The declared ports, i.e., without the ports for the members of the
  /// interfaces of interface ports, which follow these.
  portst declared_ports() const
  {
    auto &ports = this->ports();
    return portst{
      ports.begin(),
      std::find_if(
        ports.begin(),
        ports.end(),
        [](const portt &port) { return port.is_interface_member(); })};
  }

  using port_mapt = std::unordered_map<irep_idt, portt, irep_id_hash>;

  port_mapt port_map() const
  {
    port_mapt result;
    auto &ports = this->ports();
    for(auto &port : ports)
      result.emplace(port.identifier(), port);
    return result;
  }
};

/*! \brief Cast a generic typet to a \ref module_typet
 *
 * This is an unchecked conversion. \a type must be known to be \ref
 * module_typet.
 *
 * \param type Source type
 * \return Object of type \ref module_typet
 *
 * \ingroup gr_std_types
*/
inline const module_typet &to_module_type(const typet &type)
{
  PRECONDITION(type.id() == ID_module);
  return static_cast<const module_typet &>(type);
}

/*! \copydoc to_module_type(const typet &)
 * \ingroup gr_std_types
*/
inline module_typet &to_module_type(typet &type)
{
  PRECONDITION(type.id() == ID_module);
  return static_cast<module_typet &>(type);
}

class verilog_genvar_typet : public typet
{
public:
  verilog_genvar_typet() : typet(ID_verilog_genvar)
  {
  }
};

/// 64-bit floating point
class verilog_real_typet:public typet
{
public:
  inline verilog_real_typet():typet(ID_verilog_real)
  {
  }

  std::size_t width() const
  {
    return 64;
  }

  typet lower() const
  {
    typet type = ieee_float_spect::double_precision().to_type();
    type.set(ID_C_verilog_type, ID_verilog_real);
    return type;
  }
};

/// 32-bit floating point
class verilog_shortreal_typet:public typet
{
public:
  inline verilog_shortreal_typet():typet(ID_verilog_shortreal)
  {
  }

  std::size_t width() const
  {
    return 32;
  }

  typet lower() const
  {
    typet type = ieee_float_spect::single_precision().to_type();
    type.set(ID_C_verilog_type, ID_verilog_shortreal);
    return type;
  }
};

/// 64-bit floating point
class verilog_realtime_typet:public typet
{
public:
  inline verilog_realtime_typet():typet(ID_verilog_realtime)
  {
  }

  std::size_t width() const
  {
    return 64;
  }

  typet lower() const
  {
    typet type = ieee_float_spect::double_precision().to_type();
    type.set(ID_C_verilog_type, ID_verilog_realtime);
    return type;
  }
};

/// 2-state data type, 16-bit signed integer
class verilog_shortint_typet : public typet
{
public:
  inline verilog_shortint_typet() : typet(ID_verilog_shortint)
  {
  }

  std::size_t width() const
  {
    return 16;
  }

  typet lower() const
  {
    typet type = signedbv_typet{width()};
    type.set(ID_C_verilog_type, ID_verilog_shortint);
    return type;
  }
};

/// 2-state data type, 32-bit signed integer
class verilog_int_typet : public typet
{
public:
  inline verilog_int_typet() : typet(ID_verilog_int)
  {
  }

  std::size_t width() const
  {
    return 32;
  }

  typet lower() const
  {
    typet type = signedbv_typet{width()};
    type.set(ID_C_verilog_type, ID_verilog_int);
    return type;
  }
};

/// 2-state data type, 64-bit signed integer
class verilog_longint_typet : public typet
{
public:
  inline verilog_longint_typet() : typet(ID_verilog_longint)
  {
  }

  std::size_t width() const
  {
    return 64;
  }

  typet lower() const
  {
    typet type = signedbv_typet{width()};
    type.set(ID_C_verilog_type, ID_verilog_longint);
    return type;
  }
};

/// 2-state data type, 8-bit signed integer
class verilog_byte_typet : public typet
{
public:
  inline verilog_byte_typet() : typet(ID_verilog_byte)
  {
  }

  std::size_t width() const
  {
    return 8;
  }

  typet lower() const
  {
    typet type = signedbv_typet{width()};
    type.set(ID_C_verilog_type, ID_verilog_byte);
    return type;
  }
};

/// 2-state data type, for vectors, unsigned
class verilog_bit_typet : public typet
{
public:
  inline verilog_bit_typet() : typet(ID_verilog_bit)
  {
  }
};

/// 4-state data type, for vectors, unsigned
class verilog_logic_typet : public typet
{
public:
  inline verilog_logic_typet() : typet(ID_verilog_logic)
  {
  }
};

/// 4-state data type, for vectors, unsigned
class verilog_reg_typet : public typet
{
public:
  inline verilog_reg_typet() : typet(ID_verilog_reg)
  {
  }
};

/// 4-state data type, 32-bit signed integer
class verilog_integer_typet : public typet
{
public:
  inline verilog_integer_typet() : typet(ID_verilog_integer)
  {
  }

  std::size_t width() const
  {
    return 32;
  }
};

/*! \brief Cast a generic typet to a \ref verilog_integer_typet
 *
 * This is an unchecked conversion. \a type must be known to be \ref
 * verilog_integer_typet.
 *
 * \param type Source type
 * \return Object of type \ref verilog_integer_typet
 *
 * \ingroup gr_std_types
*/
inline const verilog_integer_typet &to_verilog_integer_type(const typet &type)
{
  PRECONDITION(type.id() == ID_verilog_integer);
  return static_cast<const verilog_integer_typet &>(type);
}

/*! \copydoc to_verilog_integer_type(const typet &)
 * \ingroup gr_std_types
*/
inline verilog_integer_typet &to_verilog_integer_type(typet &type)
{
  PRECONDITION(type.id() == ID_verilog_integer);
  return static_cast<verilog_integer_typet &>(type);
}

/// 4-state data type, 64-bit unsigned integer
class verilog_time_typet : public typet
{
public:
  verilog_time_typet() : typet(ID_verilog_time)
  {
  }

  std::size_t width() const
  {
    return 64;
  }
};

class verilog_enum_typet : public type_with_subtypet
{
public:
  class enum_namet : public irept
  {
  public:
    const exprt &value() const
    {
      return static_cast<const exprt &>(find(ID_value));
    }

    exprt &value()
    {
      return static_cast<exprt &>(add(ID_value));
    }

    irep_idt identifier() const
    {
      return get(ID_identifier);
    }

    void identifier(irep_idt _identifier)
    {
      set(ID_identifier, _identifier);
    }

    irep_idt base_name() const
    {
      return get(ID_base_name);
    }

    void base_name(irep_idt _base_name)
    {
      set(ID_base_name, _base_name);
    }

    const source_locationt &source_location() const
    {
      return static_cast<const source_locationt &>(find(ID_C_source_location));
    }
  };

  using enum_namest = std::vector<enum_namet>;

  verilog_enum_typet(typet _base_type, enum_namest _enum_names)
    : type_with_subtypet(ID_verilog_enum, std::move(_base_type))
  {
    enum_names() = std::move(_enum_names);
  }

  /// The elaborated enum type, with elaborated base type and the
  /// identifier of the type symbol that holds the enum names.
  verilog_enum_typet(typet _base_type, irep_idt _identifier)
    : type_with_subtypet(ID_verilog_enum, std::move(_base_type))
  {
    identifier(_identifier);
  }

  const typet &base_type() const
  {
    return subtype();
  }

  typet &base_type()
  {
    return subtype();
  }

  bool has_base_type() const
  {
    return base_type().is_not_nil();
  }

  /// The base type of this (elaborated) enum type, annotated with
  /// C_verilog_type set to verilog_enum and C_identifier set to the
  /// identifier of the type symbol of the enum. This is the
  /// representation of enum types after lowering; expr2verilog uses the
  /// annotations to find the enum names.
  typet annotated_base_type() const
  {
    PRECONDITION(is_elaborated());
    typet result = base_type();
    result.set(ID_C_verilog_type, ID_verilog_enum);
    result.set(ID_C_identifier, identifier());
    return result;
  }

  const enum_namest &enum_names() const
  {
    return (const enum_namest &)(find(ID_enum_names).get_sub());
  }

  enum_namest &enum_names()
  {
    return (enum_namest &)(add(ID_enum_names).get_sub());
  }

  // The base name is generated by the parser, using a counter.
  irep_idt base_name() const
  {
    return get(ID_base_name);
  }

  // The identifier of the type symbol of the enum, which holds the
  // enum names. Set by the type checker; the elaborated type has an
  // elaborated base type and an identifier, but no enum names.
  irep_idt identifier() const
  {
    return get(ID_identifier);
  }

  void identifier(irep_idt _identifier)
  {
    set(ID_identifier, _identifier);
  }

  bool is_elaborated() const
  {
    return !identifier().empty();
  }

  irep_idt scope_prefix() const
  {
    return get(ID_verilog_scope_prefix);
  }

protected:
  // use base_type instead
  using type_with_subtypet::subtype;
};

/*! \brief Cast a generic typet to a \ref verilog_enum_typet
 *
 * This is an unchecked conversion. \a type must be known to be \ref
 * verilog_enum_typet.
 *
 * \param type Source type
 * \return Object of type \ref verilog_enum_typet
 *
 * \ingroup gr_std_types
*/
inline const verilog_enum_typet &to_verilog_enum_type(const typet &type)
{
  PRECONDITION(type.id() == ID_verilog_enum);
  return static_cast<const verilog_enum_typet &>(type);
}

/*! \copydoc to_verilog_enum_type(const typet &)
 * \ingroup gr_std_types
*/
inline verilog_enum_typet &to_verilog_enum_type(typet &type)
{
  PRECONDITION(type.id() == ID_verilog_enum);
  return static_cast<verilog_enum_typet &>(type);
}

class verilog_type_referencet : public typet
{
public:
  // This comes in two flavors: a reference to the type
  // of a given type, or of a given expression.
  const exprt &expression_op() const
  {
    if(get_sub().size() == 1)
      return static_cast<const exprt &>(get_sub().front());
    else
      return static_cast<const exprt &>(get_nil_irep());
  }

  const typet &type_op() const
  {
    return static_cast<const typet &>(find(ID_type_arg));
  }
};

/*! \brief Cast a generic typet to a \ref verilog_type_referencet
 *
 * This is an unchecked conversion. \a type must be known to be \ref
 * verilog_type_referencet.
 *
 * \param type Source type
 * \return Object of type \ref verilog_type_referencet
 *
 * \ingroup gr_std_types
*/
inline const verilog_type_referencet &
to_verilog_type_reference(const typet &type)
{
  PRECONDITION(type.id() == ID_verilog_type_reference);
  return static_cast<const verilog_type_referencet &>(type);
}

/*! \copydoc to_verilog_type_reference(const typet &)
 * \ingroup gr_std_types
*/
inline verilog_type_referencet &to_verilog_type_reference(typet &type)
{
  PRECONDITION(type.id() == ID_verilog_type_reference);
  return static_cast<verilog_type_referencet &>(type);
}

/// The SystemVerilog struct/union type
class verilog_struct_union_typet : public struct_union_typet
{
public:
  verilog_struct_union_typet(
    irep_idt __id,
    bool __is_packed,
    componentst _components)
    : struct_union_typet(__id, std::move(_components))
  {
    is_packed(__is_packed);
  }

  bool is_packed() const
  {
    return get_bool(ID_verilog_packed);
  }

  void is_packed(bool __is_packed)
  {
    return set(ID_verilog_packed, __is_packed);
  }
};

/// The SystemVerilog union type
class verilog_union_typet : public verilog_struct_union_typet
{
public:
  verilog_union_typet(bool __is_packed, componentst _components)
    : verilog_struct_union_typet(ID_union, __is_packed, std::move(_components))
  {
  }
};

/// \brief Cast a typet to a \ref verilog_union_typet
///
/// This is an unchecked conversion. \a type must be known to be \ref
/// verilog_union_typet. Will fail with a precondition violation if type
/// doesn't match.
///
/// \param type: Source type.
/// \return Object of type \ref verilog_union_typet
inline const verilog_union_typet &to_verilog_union_type(const typet &type)
{
  PRECONDITION(type.id() == ID_union);
  return static_cast<const verilog_union_typet &>(type);
}

/// \copydoc to_union_type(const typet &)
inline verilog_union_typet &to_verilog_union_type(typet &type)
{
  PRECONDITION(type.id() == ID_union);
  return static_cast<verilog_union_typet &>(type);
}

/// a pointer type
class verilog_chandle_typet : public typet
{
public:
  inline verilog_chandle_typet() : typet(ID_verilog_chandle)
  {
  }

  bv_typet encoding() const
  {
    return bv_typet{32};
  }

  constant_exprt null_expr() const;
};

/// \brief Cast a typet to a \ref verilog_chandle_typet
///
/// This is an unchecked conversion. \a type must be known to be \ref
/// verilog_chandle_typet. Will fail with a precondition violation if type
/// doesn't match.
///
/// \param type: Source type.
/// \return Object of type \ref verilog_chandle_typet
inline const verilog_chandle_typet &to_verilog_chandle_type(const typet &type)
{
  PRECONDITION(type.id() == ID_verilog_chandle);
  return static_cast<const verilog_chandle_typet &>(type);
}

/// \copydoc to_chandle_type(const typet &)
inline verilog_chandle_typet &to_verilog_chandle_type(typet &type)
{
  PRECONDITION(type.id() == ID_verilog_chandle);
  return static_cast<verilog_chandle_typet &>(type);
}

/// The SystemVerilog event type
class verilog_event_typet : public typet
{
public:
  verilog_event_typet() : typet(ID_verilog_event)
  {
  }

  constant_exprt null_expr() const;

  bv_typet encoding() const
  {
    return bv_typet{32};
  }
};

/// \brief Cast a typet to a \ref verilog_event_typet
///
/// This is an unchecked conversion. \a type must be known to be \ref
/// verilog_event_typet. Will fail with a precondition violation if type
/// doesn't match.
///
/// \param type: Source type.
/// \return Object of type \ref verilog_event_typet
inline const verilog_event_typet &to_verilog_event_type(const typet &type)
{
  PRECONDITION(type.id() == ID_verilog_event);
  return static_cast<const verilog_event_typet &>(type);
}

/// \copydoc to_event_type(const typet &)
inline verilog_event_typet &to_verilog_event_type(typet &type)
{
  PRECONDITION(type.id() == ID_verilog_event);
  return static_cast<verilog_event_typet &>(type);
}

/// A typedef
class verilog_typedef_typet : public typet
{
public:
  explicit verilog_typedef_typet(const irep_idt &_base_name)
    : typet(ID_typedef_type)
  {
    base_name(_base_name);
  }

  void base_name(const irep_idt &base_name)
  {
    set(ID_base_name, base_name);
  }

  const irep_idt &base_name() const
  {
    return get(ID_base_name);
  }

  // This gives the original package plus base name
  // if the identifier was imported
  const irep_idt &import() const
  {
    return get(ID_verilog_import);
  }

  void import_package(irep_idt _import)
  {
    set(ID_verilog_import, _import);
  }
};

/// Cast a generic typet to a \ref verilog_typedef_typet. This is an unchecked
/// conversion. \a type must be known to be \ref verilog_typedef_typet.
/// \param type: Source type
/// \return Object of type \ref verilog_typedef_typet
inline const verilog_typedef_typet &to_verilog_typedef_type(const typet &type)
{
  PRECONDITION(type.id() == ID_typedef_type);
  return static_cast<const verilog_typedef_typet &>(type);
}

/// \copydoc to_verilog_typedef_type(const typet &)
inline verilog_typedef_typet &to_verilog_typedef_type(typet &type)
{
  PRECONDITION(type.id() == ID_typedef_type);
  return static_cast<verilog_typedef_typet &>(type);
}

/// package::type
class verilog_package_scope_typet : public type_with_subtypest
{
public:
  irep_idt package_base_name() const
  {
    return subtypes()[0].id();
  }

  const typet &typedef_type() const
  {
    return subtypes()[1];
  }

  static void
  check(const typet &, const validation_modet = validation_modet::INVARIANT);
};

/// Cast a generic typet to a \ref verilog_package_scope_typet. This is an unchecked
/// conversion. \a type must be known to be \ref verilog_package_scope_typet.
/// \param type: Source type
/// \return Object of type \ref verilog_package_scope_typet
inline const verilog_package_scope_typet &
to_verilog_package_scope_type(const typet &type)
{
  PRECONDITION(type.id() == ID_verilog_package_scope);
  verilog_package_scope_typet::check(type);
  return static_cast<const verilog_package_scope_typet &>(type);
}

/// \copydoc to_verilog_typedef_type(const typet &)
inline verilog_package_scope_typet &to_verilog_package_scope_type(typet &type)
{
  PRECONDITION(type.id() == ID_verilog_package_scope);
  verilog_package_scope_typet::check(type);
  return static_cast<verilog_package_scope_typet &>(type);
}

/// SVA properties
class verilog_sva_property_typet : public typet
{
public:
  verilog_sva_property_typet() : typet(ID_verilog_sva_property)
  {
  }
};

/// SVA sequences
class verilog_sva_sequence_typet : public typet
{
public:
  verilog_sva_sequence_typet() : typet(ID_verilog_sva_sequence)
  {
  }
};

/// SVA named properties
class verilog_sva_named_property_typet : public typet
{
public:
  explicit verilog_sva_named_property_typet()
    : typet{ID_verilog_sva_named_property}
  {
  }
};

/// SVA named sequences
class verilog_sva_named_sequence_typet : public typet
{
public:
  explicit verilog_sva_named_sequence_typet()
    : typet{ID_verilog_sva_named_sequence}
  {
  }
};

/// The type of a symbol for an instance of a Verilog module
class verilog_module_instance_typet : public typet
{
public:
  explicit verilog_module_instance_typet() : typet{ID_verilog_module_instance}
  {
  }

  explicit verilog_module_instance_typet(irep_idt id) : typet{id}
  {
  }
};

/// Is the given type an array of instances of a Verilog interface,
/// i.e., the type of an array of interface ports, 1800-2017 25.4?
/// The array may have any number of dimensions.
/// Whether the type is that of a dynamic array, a queue or an associative
/// array, i.e., has no fixed number of elements, or an array of these.
bool is_unbounded_array_type(const typet &);

bool is_interface_array_type(const typet &);

/// The type of the constant indices of the element selects that EBMC
/// generates for an array of type \p array_type, e.g., to split an array
/// value into its elements: the index type of the Verilog array, which
/// the writes into it use, or an unsigned type wide enough for every
/// element when \p array_type is not a Verilog array. Unlike the
/// mathematical integer type, the back-ends support it.
typet verilog_array_index_type(const array_typet &array_type);

/// Equality of types or expressions, including the declared ranges of all
/// vectors and arrays therein. The offset of a vector, and the direction
/// of the range of a vector or array, are stored in comments, which ==
/// ignores. Selects that only differ in the range of their source select
/// different bits.
bool verilog_equal_with_ranges(const irept &, const irept &);

/// Gives the vector type \p dest the declared range of the vector or enum
/// type \p declared, i.e., its offset and direction, or the range [n-1:0]
/// if \p declared does not have a range, e.g., integer. The value of a
/// variable needs the range of the variable when selecting from it, as the
/// indices refer to that range (1800-2017 11.5.1). \p dest is left as is
/// if it is not a vector.
void set_declared_range(typet &dest, const typet &declared);

/// The two-valued modelling of a variable or net of the given type: all
/// four-valued vector types are replaced by their corresponding two-valued
/// type, and unsigned vectors with a single bit and no declared range by
/// bool. Enums are replaced by their base type, see
/// verilog_enum_typet::annotated_base_type.
/// This recurses into arrays, structs and unions. Any attributes of
/// the type, e.g. the Verilog type, are retained.
typet make_two_valued(typet);

/// A constant of the given type with the given value. Like from_integer,
/// but also for the four-valued vector types, whose constants are strings
/// of 0/1/x/z digits, and for enum types, whose constants are encoded
/// as those of the base type.
class constant_exprt;
constant_exprt verilog_from_integer(const mp_integer &, const typet &);

/// The value of the given constant. Like numeric_cast, but also for the
/// four-valued vector types and for enum types. Empty if the value
/// contains x/z, or if the type is not supported.
std::optional<mp_integer> verilog_numeric_cast(const constant_exprt &);

/// The two-valued vector type with the same width, signedness and
/// attributes as the given four-valued vector type. Unlike
/// make_two_valued, a single bit stays a vector. Other types are returned
/// as given.
typet two_valued_vector_type(typet);

#endif
