/*******************************************************************\

Module: Verilog Expression Type Checker

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_VERILOG_TYPECHEK_EXPR_H
#define CPROVER_VERILOG_TYPECHEK_EXPR_H

#include <util/bitvector_expr.h>
#include <util/mp_arith.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/std_types.h>

#include "sva_expr.h"
#include "verilog_typecheck_base.h"

#include <set>
#include <stack>

class function_call_exprt;
class power_exprt;
class verilog_package_scope_typet;

class verilog_typecheck_exprt:public verilog_typecheck_baset
{
public:
  verilog_typecheck_exprt(
    verilog_standardt _standard,
    bool _warn_implicit_nets,
    const namespacet &_ns,
    message_handlert &_message_handler)
    : verilog_typecheck_baset(_standard, _ns, _message_handler),
      warn_implicit_nets(_warn_implicit_nets)
  { }

  verilog_typecheck_exprt(
    verilog_standardt _standard,
    bool _warn_implicit_nets,
    const namespacet &_ns,
    const irep_idt &_module_identifier,
    const irep_idt &_module_instance,
    message_handlert &_message_handler)
    : verilog_typecheck_baset(_standard, _ns, _message_handler),
      module_identifier(_module_identifier),
      module_instance(_module_instance),
      warn_implicit_nets(_warn_implicit_nets)
  { }

  virtual void convert_expr(exprt &expr)
  {
    expr = convert_expr_rec(std::move(expr));
  }

  mp_integer convert_integer_constant_expression(exprt);

  exprt elaborate_constant_system_function_call(function_call_exprt);

protected:
  // full identifier of module
  irep_idt module_identifier;

  // full identifier of instance
  irep_idt module_instance;

  // full identifier of the enclosing class, if any
  irep_idt current_class_identifier;

  // full identifier of function/task
  irep_idt function_or_task_name;

  // Named properties/sequences currently being flattened, used to
  // detect recursive instantiation (1800-2017 16.12.17).
  std::set<irep_idt> sva_flatten_stack;

  // module_identifier.function.block.base_name
  // including the Verilog:: prefix.
  irep_idt hierarchical_identifier(irep_idt base_name) const;

  void make_boolean(exprt &expr);

  void assignment_conversion(exprt &expr, const typet &type);
  [[nodiscard]] std::optional<exprt>
  assignment_pattern_default(const exprt &pattern, const typet &);

  // throws an error if the pattern has more than one default key
  void check_assignment_pattern_defaults(const exprt &pattern);
  [[nodiscard]] exprt
  keyed_struct_assignment_pattern(const exprt &pattern, const struct_typet &);
  [[nodiscard]] exprt
  keyed_array_assignment_pattern(const exprt &pattern, const array_typet &);
  static bool unpacked_array_assignment_compatible(
    const typet &lhs_type,
    const typet &rhs_type);
  static bool unpacked_array_equality_operands(
    const typet &lhs_type,
    const typet &rhs_type);
  [[nodiscard]] exprt
  unpacked_array_assignment_conversion(exprt rhs, const typet &lhs_type);
  void downwards_type_propagation(exprt &, const typet &);

  [[nodiscard]] typet elaborate_type(const typet &);
  typet elaborate_package_scope_typedef(const verilog_package_scope_typet &);
  typet convert_enum(const class verilog_enum_typet &);
  verilog_array_typet convert_unpacked_array_type(const type_with_subtypet &);
  typet convert_packed_array_type(const type_with_subtypet &);

  struct ranget
  {
    // This is Verilog's [msb:lsb].
    ranget(mp_integer _msb, mp_integer _lsb)
      : msb(std::move(_msb)), lsb(std::move(_lsb))
    {
    }

    ranget() : msb(0), lsb(0)
    {
    }

    mp_integer msb, lsb;

    /// Return true iff the bit with the higest index
    /// is the most significant bit, i.e., the vector
    /// is indexed left-to-right with decreasing indices.
    bool decreasing() const
    {
      return msb >= lsb;
    }

    bool increasing() const
    {
      return !decreasing();
    }

    mp_integer length() const
    {
      if(msb >= lsb)
        return msb - lsb + 1;
      else // lsb > msb
        return lsb - msb + 1;
    }

    mp_integer smallest_index() const
    {
      return msb >= lsb ? lsb : msb;
    }
  };

  ranget convert_range(const exprt &range);

  // to be overridden
  virtual mp_integer genvar_value(const irep_idt &identifier)
  {
    PRECONDITION(false);
  }

  virtual void elaborate_symbol_rec(irep_idt)
  {
    PRECONDITION(false);
  }

  // To be overridden. The value of the given variable during
  // constant evaluation, or nil when it is not known.
  virtual exprt var_value(const irep_idt &)
  {
    return nil_exprt{};
  }

  bool warn_implicit_nets = false;

  virtual bool
  implicit_wire(const irep_idt &identifier, const symbolt *&, const typet &)
  {
    return true;
  }

  void typecheck() override
  {
  }

  static typet enum_decay(const typet &);
  void decay_to_vector(exprt &) const;
  void array_decay(exprt &) const;
  void enum_decay(exprt &) const;
  void union_decay(exprt &) const;
  void struct_decay(exprt &) const;
  typet max_type(const typet &t1, const typet &t2);
  static bool is_four_valued(const typet &type)
  {
    return type.id() == ID_verilog_signedbv ||
           type.id() == ID_verilog_unsignedbv;
  }

  // named blocks
  typedef std::vector<std::string> named_blockst;
  named_blockst named_blocks;
  void enter_named_block(const irep_idt &);

  // elaboration (expansion and folding) of constant expressions and functions
  bool is_constant_expression(const exprt &, mp_integer &value);
  std::optional<mp_integer> is_constant_integer_post_convert(const exprt &);
  exprt elaborate_constant_expression_rec(exprt);
  exprt elaborate_constant_expression(exprt);
  exprt elaborate_constant_expression_check(exprt);

  // To be overridden, requires a Verilog interpreter.
  virtual exprt elaborate_constant_function_call(const function_call_exprt &)
  {
    UNREACHABLE;
  }

protected:
  [[nodiscard]] exprt convert_expr_rec(exprt expr);
  void expand_assignment_pattern_replication(exprt &);
  [[nodiscard]] exprt convert_constant(constant_exprt);
  [[nodiscard]] const symbolt *resolve(irep_idt base_name);
  // The top-level instance with the given name, or nullptr
  [[nodiscard]] const symbolt *top_level_instance(irep_idt base_name) const;
  // The scope that the first name of a hierarchical reference denotes
  // when it is not an identifier in the current scope (1800-2017 23.8),
  // or nullptr
  [[nodiscard]] const symbolt *upward_scope(irep_idt base_name) const;
  // Whether the symbols of the module instances and generate blocks of
  // the current design element exist, which upward name referencing
  // (1800-2017 23.8) requires; they do not during the elaboration of the
  // constants of the design element.
  bool scope_symbols_exist = false;
  [[nodiscard]] exprt convert_verilog_identifier(
    verilog_identifier_exprt,
    const std::optional<typet> &implicit_net_type);
  [[nodiscard]] exprt
    convert_hierarchical_identifier(class hierarchical_identifier_exprt);
  [[nodiscard]] exprt convert_nullary_expr(nullary_exprt);
  [[nodiscard]] exprt convert_unary_expr(unary_exprt);
  [[nodiscard]] exprt convert_binary_expr(binary_exprt);
  [[nodiscard]] exprt convert_trinary_expr(ternary_exprt);
  [[nodiscard]] exprt convert_expr_concatenation(concatenation_exprt);
  [[nodiscard]] exprt convert_expr_function_call(function_call_exprt);
  // Reorder a list of ordered and named arguments (1800-2017 13.5.4) into
  // positional order, matching the names to the given formal parameters,
  // fill in default values (1800-2017 13.5.3), and convert the arguments
  // to the types of the formal parameters.
  void convert_arguments(
    exprt::operandst &arguments,
    const code_typet::parameterst &parameters,
    const source_locationt &);
  [[nodiscard]] exprt convert_system_function(function_call_exprt);
  [[nodiscard]] exprt convert_bit_select_expr(verilog_bit_select_exprt);
  [[nodiscard]] exprt convert_interface_array_element(verilog_bit_select_exprt);
  /// The elements of an array of interface instances (1800-2017 25.4) and
  /// the blocks of a generate loop (1800-2017 27.6) are separate symbols,
  /// named src[0], src[1], and so on.  Resolve the select to that symbol.
  [[nodiscard]] exprt convert_array_element_symbol(
    verilog_bit_select_exprt,
    const mp_integer &index,
    const std::string &what);
  /// Convert a replication expression. Per 1800-2017 11.4.12.1, a
  /// replication with a zero replication constant is only allowed when it
  /// appears directly within a concatenation; zero_allowed states whether
  /// that is the case.
  [[nodiscard]] exprt
  convert_replication_expr(replication_exprt, bool zero_allowed);
  [[nodiscard]] exprt convert_power_expr(power_exprt);
  [[nodiscard]] exprt convert_shift_expr(verilog_shift_exprt);
  void implicit_typecast(exprt &, const typet &type);
  void tc_binary_expr(binary_exprt &);
  void tc_binary_expr(const exprt &expr, exprt &op0, exprt &op1);
  void convert_relation(binary_exprt &);
  void no_bool_ops(exprt &);
  void must_be_bit_vector(exprt &);

  // SVA
  void convert_sva(exprt &expr)
  {
    expr = convert_sva_rec(std::move(expr));
  }

  void require_sva_sequence(exprt &);
  void require_sva_property(exprt &);
  void require_vector(exprt &);

  [[nodiscard]] exprt convert_sva_rec(exprt);
  [[nodiscard]] exprt convert_unary_sva(unary_exprt);
  [[nodiscard]] exprt convert_binary_sva(binary_exprt);
  [[nodiscard]] exprt convert_ternary_sva(ternary_exprt);
  [[nodiscard]] exprt convert_other_sva(exprt);
  mp_integer convert_sva_count(exprt &, const std::string &what);
  std::optional<mp_integer>
  convert_sva_upper_bound(exprt &, const std::string &what);
  void convert_sva_repetition_bounds(ternary_exprt &);
  [[nodiscard]] exprt
    flatten_named_sequence_property(sva_sequence_property_instance_exprt);
  [[nodiscard]] exprt
  instantiate_named_sequence_property(const symbolt &, source_locationt);

  // system functions
  exprt bits(const exprt &);
  std::optional<mp_integer> bits_rec(const typet &) const;
  constant_exprt countones(const constant_exprt &);
  constant_exprt countbits(const constant_exprt &, const exprt::operandst &);
  constant_exprt isunknown(const constant_exprt &);
  constant_exprt left(const exprt &);
  constant_exprt right(const exprt &);
  constant_exprt low(const exprt &);
  constant_exprt high(const exprt &);
  constant_exprt increment(const exprt &);
  constant_exprt size(const exprt &);
  exprt typename_string(const exprt &);
};

bool verilog_typecheck(
  exprt &,
  const irep_idt &module_identifier,
  const irep_idt &module_instance,
  verilog_standardt,
  message_handlert &,
  const namespacet &);

#endif
