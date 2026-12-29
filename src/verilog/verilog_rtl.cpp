/*******************************************************************\

Module: Verilog Register-Transfer Level Representation

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "verilog_rtl.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/find_symbols.h>
#include <util/mathematical_types.h>
#include <util/namespace.h>
#include <util/replace_symbol.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table_base.h>

#include <ebmc/ebmc_error.h>

#include "aval_bval_encoding.h"
#include "expr2verilog.h"
#include "sva_expr.h"
#include "verilog_bits.h"
#include "verilog_constant_folding.h"
#include "verilog_expr.h"
#include "verilog_layout.h"
#include "verilog_lowering.h"
#include "verilog_typecheck_base.h"
#include "verilog_typecheck_expr.h"
#include "verilog_types.h"

#include <algorithm>
#include <functional>
#include <optional>
#include <ostream>
#include <set>
#include <string_view>

/*******************************************************************\

   Class: verilog_rtl_buildert

 Purpose: Constructs the RTL representation of a module from the
          type-checked module items, before synthesis.

\*******************************************************************/

class verilog_rtl_buildert : public verilog_typecheck_baset
{
public:
  verilog_rtl_buildert(
    verilog_standardt _standard,
    const symbol_table_baset &_symbol_table,
    symbol_table_baset &_auxiliary_symbols,
    const namespacet &_ns,
    const irep_idt &_module,
    message_handlert &_message_handler)
    : verilog_typecheck_baset(_standard, _ns, _message_handler),
      module(_module),
      symbol_table(_symbol_table),
      auxiliary_symbols(_auxiliary_symbols),
      message_handler(_message_handler)
  {
  }

  void typecheck() override
  {
  }

  // throws errort on error
  verilog_rtlt build();

protected:
  const irep_idt module;
  const symbol_table_baset &symbol_table;

  /// The symbols of the auxiliary wires created so far. These are
  /// not in \ref symbol_table, but are visible via the namespace.
  symbol_table_baset &auxiliary_symbols;

  message_handlert &message_handler;
  verilog_rtlt rtl;

  /// the context in which properties are recorded
  verilog_rtl_propertyt::contextt property_context =
    verilog_rtl_propertyt::contextt::MODULE_LEVEL;

  /// the default disable iff condition, per module or generate block
  std::optional<exprt> default_disable_iff;

  /// Adds the default disable iff condition, if any, to the given
  /// condition of a concurrent assertion, unless it has its own disable iff
  exprt apply_default_disable_iff(exprt condition, bool is_sequence) const;

  using kindt = verilog_rtl_definitiont::kindt;

  /// the state while processing the statements of one always construct
  class statet
  {
  public:
    /// values assigned so far, per identifier and slice
    using slice_valuest = std::map<verilog_rtl_slicet, exprt>;
    using value_mapt = std::map<irep_idt, slice_valuest>;

    /// values assigned so far, by blocking and non-blocking assignments
    value_mapt values;

    /// values assigned by blocking assignments;
    /// these are substituted into subsequent right-hand sides
    value_mapt blocking_values;

    /// the slices that have been written by a nonblocking assignment.
    /// A nonblocking assignment is scheduled in the NBA region, which
    /// follows the active region in which blocking assignments execute
    /// (1800-2017 4.9.3). Hence a nonblocking write is never overwritten
    /// by a blocking write to the same bits that occurs later in program
    /// order; the nonblocking value wins in the committed next state.
    value_mapt nonblocking_values;

    /// the path condition; 'false' is pushed by break, continue
    /// and return statements to mark the rest of the path dead
    exprt::operandst guard;
  };

  /// An lvalue, decomposed into its base symbol and the slice selected.
  ///
  /// The slice gives the bits of \ref symbol that the lvalue denotes,
  /// as zero-based indices into the bit-level representation of the
  /// symbol's type (see \ref verilog_rtl_slicet for the layout). The
  /// symbol's type is expected to have a bit width, i.e.,
  /// verilog_bits_opt() returns a value; for types without one (e.g.,
  /// real or string) the only slice that is produced is {0, 0},
  /// which denotes the entire value.
  ///
  /// The slice is not required to lie within the width of the symbol:
  /// bit and part selects with constant but out-of-range indices yield
  /// slices that extend below bit 0 or beyond the most significant bit.
  /// The caller (assign_to) clips such slices to the symbol's
  /// width before recording them, following 1800-2017 11.5.1.
  /// Slices that are stored in \ref statet or in the resulting
  /// \ref verilog_rtlt are always within the width of the symbol.
  class lhst
  {
  public:
    symbol_exprt symbol;
    verilog_rtl_slicet slice;

    lhst(symbol_exprt _symbol, verilog_rtl_slicet _slice)
      : symbol(std::move(_symbol)), slice(std::move(_slice))
    {
    }
  };

  // module items
  void build_module(const symbolt &module_symbol);
  void build_module_item(const verilog_module_itemt &);
  void build_always(const verilog_always_baset &);
  void build_initial(const verilog_initialt &);
  void build_continuous_assign(const verilog_continuous_assignt &);
  void build_module_item_decl(const verilog_declt &);
  void build_property(const verilog_assert_assume_cover_module_itemt &);
  void build_instances(const verilog_instt &);
  void build_gate_instances(const verilog_inst_builtint &);

  // module instantiation
  void build_port_connections(
    const verilog_instt::instancet &,
    const symbolt &module_symbol);
  void build_port_connection(
    const module_typet::portt &,
    const exprt &value,
    const irep_idt &instance_identifier,
    const source_locationt &);
  static exprt port_connection_conversion(exprt src, const typet &dest_type);
  /// The pairs of identifiers that a connection equates, and that denote
  /// the same variable: a member of the interface instantiated under a
  /// port and the corresponding member of the bound interface instance,
  /// or a ref port and its actual (1800-2017 23.2.2.3). A write on either
  /// side is visible on the other, so the side without a driver of its
  /// own must follow the driven side rather than hold its value.
  std::vector<std::pair<irep_idt, irep_idt>> interface_port_connections;

  /// Marks the members equated by a connection that have no driver of
  /// their own, but are equated to a driven member, as forced. This is
  /// done once the entire module hierarchy has been built, since the
  /// driver may be in any module.
  void force_interface_port_connections();

  /// the tri0 and tri1 nets, with the value that they are pulled to
  std::map<irep_idt, bool> pull_nets;

  /// the port connections, as the port and the expression connected to it
  std::vector<std::pair<module_typet::portt, exprt>> port_connections;

  /// the terminals of the primitive gates that may drive a net
  std::vector<exprt> gate_terminals;

  /// Collects the slices that the given lvalue denotes, most significant
  /// first. Returns false if the expression is not an lvalue. \p exact
  /// is cleared if the slices given are more than what the lvalue
  /// denotes, e.g., for a select with an index that is not a constant.
  bool lvalue_slices(const exprt &lvalue, std::vector<lhst> &, bool &exact);

  /// false if a bit select in \p lvalue has a constant index outside
  /// of the range of what it selects from
  bool selects_in_range(const exprt &lvalue) const;

  /// Defines the bits of the tri0 and tri1 nets that have no driver to
  /// be their pull value (1800-2017 6.6.5). This is done once the entire
  /// module hierarchy has been built, since the driver may be in any
  /// module.
  void pull_undriven_nets();

  /// per-loop state for break and continue statements
  class loop_framet
  {
  public:
    std::vector<statet> break_states, continue_states;
  };

  /// per-task/function state for return statements
  class tf_framet
  {
  public:
    std::vector<statet> return_states;
    std::optional<symbol_exprt> return_value;
  };

  /// The frames of the enclosing loop and of the enclosing task or
  /// function, if any. Passed down the statement recursion; break,
  /// continue and return statements record their state in the
  /// respective frame.
  class framest
  {
  public:
    loop_framet *loop = nullptr;
    tf_framet *tf = nullptr;
  };

  // statements
  void build_statement(const verilog_statementt &, statet &, const framest &);
  void build_assign(const verilog_assignt &, statet &, bool blocking);
  void build_compound_assign(const verilog_assignt &, statet &, irep_idt op_id);
  void
  build_case(const verilog_case_statement_baset &, statet &, const framest &);
  void build_for(const verilog_fort &, statet &, const framest &);
  void build_function_call(
    const verilog_function_callt &,
    statet &,
    const framest &);
  void build_if(const verilog_ift &, statet &, const framest &);
  void build_incdec(const verilog_statementt &, statet &);

  /// record an assert, assume or cover statement as a property;
  /// the optional label stems from an enclosing labeled statement
  void build_check(
    const verilog_assert_assume_cover_statementt &,
    const irep_idt &label,
    statet &);

  /// assign the given (already substituted) rhs to the given lvalue
  void assign_to(const exprt &lhs, exprt rhs, statet &, bool blocking);

  /// record the assignment of the given value to the given slice
  /// of the given symbol, maintaining the invariants of the state.
  /// \p direct_slice indicates that \p slice is the genuine target of
  /// the assignment (as opposed to a whole-symbol rewrite synthesized
  /// for a non-constant index); the NBA scheduling of nonblocking
  /// assignments is only honoured for such direct assignments.
  void record_assignment(
    const symbol_exprt &,
    const verilog_rtl_slicet &,
    exprt value,
    statet &,
    bool blocking,
    bool direct_slice);

  /// prefixes of identifiers that are local to a function or task;
  /// these are not part of the RTL representation
  std::set<std::string, std::less<>> cycle_local_prefixes;

  bool is_cycle_local(const irep_idt &identifier) const
  {
    if(cycle_local_prefixes.empty())
      return false;

    // Every prefix in cycle_local_prefixes ends with a '.'.
    const std::string_view name = id2string(identifier);
    for(auto dot = name.find('.'); dot != name.npos;
        dot = name.find('.', dot + 1))
    {
      if(cycle_local_prefixes.count(name.substr(0, dot + 1)))
        return true;
    }

    return false;
  }

  /// the property kind of the given assert, assume or cover
  /// statement or module item, or {} for other ids
  static std::optional<verilog_rtl_propertyt::kindt>
  property_kind(const irep_idt &id)
  {
    using kindt = verilog_rtl_propertyt::kindt;

    if(
      id == ID_verilog_immediate_assert || id == ID_verilog_assert_property ||
      id == ID_verilog_smv_assert)
    {
      return kindt::ASSERT;
    }
    else if(
      id == ID_verilog_immediate_assume || id == ID_verilog_assume_property ||
      id == ID_verilog_restrict_property || id == ID_verilog_smv_assume)
    {
      return kindt::ASSUME;
    }
    else if(
      id == ID_verilog_immediate_cover || id == ID_verilog_cover_property ||
      id == ID_verilog_cover_sequence)
    {
      return kindt::COVER;
    }
    else
      return {};
  }

  /// Record that the given lvalue is forced to a value,
  /// e.g. by a port connection; forced variables become wires.
  /// Identifiers inside the given instance are not affected, since
  /// the instance has already been processed.
  void record_forced(const exprt &lhs, const irep_idt &instance_identifier)
  {
    if(lhs.id() == ID_symbol)
    {
      auto &identifier = to_symbol_expr(lhs).identifier();
      if(!identifier.starts_with(id2string(instance_identifier) + '.'))
        rtl.forced.insert(identifier);
    }
    else if(lhs.id() == ID_concatenation)
    {
      for(auto &op : lhs.operands())
        record_forced(op, instance_identifier);
    }
    else if(lhs.id() == ID_typecast)
      record_forced(to_typecast_expr(lhs).op(), instance_identifier);
    else if(
      lhs.id() == ID_verilog_bit_select ||
      lhs.id() == ID_verilog_non_indexed_part_select ||
      lhs.id() == ID_verilog_indexed_part_select_plus ||
      lhs.id() == ID_verilog_indexed_part_select_minus || lhs.id() == ID_member)
    {
      record_forced(to_multi_ary_expr(lhs).op0(), instance_identifier);
    }
  }

  /// record a declared variable; unassigned variables hold
  /// their value
  void record_variable(const irep_idt &identifier)
  {
    if(is_cycle_local(identifier))
      return;

    const symbolt *symbol;
    if(ns.lookup(identifier, symbol))
      return;

    if(symbol->is_lvalue && !symbol->is_macro)
    {
      rtl.variables.insert(identifier);
    }
  }

  /// is the given statement an assertion or a similar check?
  static bool is_check(const irep_idt &id)
  {
    return property_kind(id).has_value();
  }

  /// does the given statement consist of checks only,
  /// i.e., is free of side effects on the state?
  static bool is_check_only(const verilog_statementt &);

  /// the bits of a constant pattern as a string of
  /// '0', '1', 'x', 'z', '?' characters, most significant first,
  /// or {} if the pattern is not constant
  static std::optional<std::string> pattern_bits(const exprt &);

  /// the constant value of a supply0 or supply1 net
  exprt supply_value(const irep_idt &decl_class, const typet &);

  /// is the given pattern bit a wildcard, given the kind of
  /// case statement?
  static bool is_wildcard_bit(const irep_idt &case_type, char bit);

  /// the condition under which the case operand matches the
  /// given pattern
  exprt case_comparison(
    const irep_idt &case_type,
    const exprt &case_operand,
    const exprt &pattern);

  /// the condition under which the case operand matches one of the
  /// patterns of a case item
  exprt case_values(
    const irep_idt &case_type,
    const exprt &values,
    const exprt &case_operand,
    statet &);

  void merge(
    const exprt &cond,
    const statet &then_state,
    const statet &else_state,
    statet &dest);

  /// is the path condition of the given state unsatisfiable, i.e.,
  /// has the path been terminated by break, continue or return?
  static bool is_dead(const statet &);

  /// The part of the path condition of the given state beyond the
  /// first \p base_size conjuncts, as a single expression.
  /// Yields 'false' if the path is dead.
  static exprt relative_guard(const statet &, std::size_t base_size);

  /// Sets the path condition of \p dest to the disjunction of the path
  /// conditions of the given states. All given states must have path
  /// conditions that extend \p base_guard.
  void merge_guards(
    const exprt::operandst &base_guard,
    const std::vector<const statet *> &states,
    statet &dest);

  /// the slice values recorded for the given identifier,
  /// or an empty map if none are recorded
  static const statet::slice_valuest &
  slice_values_of(const statet::value_mapt &, const irep_idt &);

  /// is any part of the given fragment assigned in the given map?
  static bool covers(const statet::slice_valuest &, const verilog_rtl_slicet &);

  /// merge the values assigned in the two branches
  void merge_maps(
    const exprt &cond,
    const statet::value_mapt &then_map,
    const statet::value_mapt &else_map,
    statet::value_mapt &dest_map);

  /// merge the slice values assigned to one identifier
  /// in the two branches
  void merge_slices(
    const exprt &cond,
    const statet::slice_valuest &then_map,
    const statet::slice_valuest &else_map,
    const symbol_exprt &,
    statet::slice_valuest &dest_map);

  /// Decompose an lvalue into its base symbol and the slice selected.
  /// Returns {} if the lvalue does not correspond to a constant slice.
  std::optional<lhst> decompose_lhs(const exprt &lhs, statet &);

  /// evaluates an index expression to a constant, if possible
  using index_functiont =
    std::function<std::optional<mp_integer>(const exprt &)>;

  /// decompose a select expression into the symbol and the slice
  /// selected, using the given function to evaluate indices
  std::optional<lhst> decompose(const exprt &, const index_functiont &);

  /// the bits of one identifier that each auxiliary wire reads, directly
  /// or via further auxiliary wires
  using auxiliary_readst = std::map<irep_idt, std::vector<verilog_rtl_slicet>>;

  /// The slices of the given identifier that the given expression reads.
  /// Selects with constant indices yield the bits they read; any other
  /// read of the identifier, including one that cannot be resolved,
  /// yields the whole slice given. A read of an auxiliary wire yields
  /// the bits that are given for it.
  void collect_reads(
    const exprt &,
    const irep_idt &,
    const verilog_rtl_slicet &whole,
    std::vector<verilog_rtl_slicet> &dest,
    const auxiliary_readst &);

  /// mark the wire slices that depend on themselves
  void mark_self_dependent_wires();

  /// an lvalue lowered to an assignment of a whole symbol
  class loweredt
  {
  public:
    symbol_exprt symbol;
    exprt value;

    loweredt(symbol_exprt _symbol, exprt _value)
      : symbol(std::move(_symbol)), value(std::move(_value))
    {
    }
  };

  /// Rewrite the assignment lhs = rhs into an equivalent assignment
  /// to a whole symbol, using with-expressions. Used for lvalues that
  /// do not correspond to a constant slice, e.g., array elements with
  /// a non-constant index. The \p blocking flag selects which
  /// values are visible as the old value in the with-expressions
  /// (see read_lhs).
  loweredt lower_lhs(const exprt &lhs, exprt rhs, statet &, bool blocking);

  /// the current value of the given lvalue-shaped expression,
  /// composing the values recorded in the given state. For a blocking
  /// assignment only the blocking-assignment values are visible
  /// (1800-2017 4.9.3, 10.4.2); for a non-blocking assignment the
  /// values recorded so far (including earlier non-blocking updates in
  /// the same block) are used, since the result becomes the committed
  /// next-state value.
  exprt read_lhs(exprt, statet &, bool blocking);

  /// the LSB offset and the width of the given member
  /// of a struct or union type
  std::pair<mp_integer, mp_integer> member_slice(
    const typet &compound,
    const irep_idt &component_name,
    const source_locationt &);

  /// evaluate the given expression to a constant, using the
  /// blocking-assignment values in the given state
  std::optional<mp_integer> constant_index(const exprt &, statet &);

  /// constant-fold the given index expression, without substitution
  std::optional<mp_integer> constant_index(const exprt &) const;

  /// constant-fold system function calls such as $bits
  exprt fold_system_functions(exprt) const;

  /// Folds the system functions in the given expression, and then
  /// simplifies it, when the simplifier supports its types. The result is
  /// a constant of the Verilog type of the expression if the expression
  /// folds to a constant, and the given expression otherwise. Unless
  /// \p thorough is set, an expression that refers to a variable or net
  /// is not simplified; this saves the lowering of the right-hand sides of
  /// assignments, which are rarely constants.
  exprt fold_and_simplify(const exprt &, bool thorough = false) const;

  /// Equality of expressions, including the declared ranges, which
  /// determine the bits that a select yields
  struct equal_with_rangest
  {
    bool operator()(const exprt &a, const exprt &b) const
    {
      return verilog_equal_with_ranges(a, b);
    }
  };

  /// the results of fold_and_simplify, for both values of 'thorough'
  mutable std::unordered_map<exprt, exprt, irep_hash, equal_with_rangest>
    fold_cache[2];

  /// the current value of the given slice of the given symbol
  exprt slice_of(const symbol_exprt &, const verilog_rtl_slicet &);

  /// given the value of slice \p from, extract the value of the
  /// sub-slice \p sub
  static exprt extract_range(
    const exprt &value,
    const verilog_rtl_slicet &from,
    const verilog_rtl_slicet &sub);

  /// record the value of a slice, splitting any previously recorded
  /// overlapping slices
  static void
  write_slice(statet::slice_valuest &, const verilog_rtl_slicet &, exprt value);

  /// the value of the given fragment as recorded in the given map,
  /// or the current value of the fragment if not recorded
  exprt fragment_value(
    const statet::slice_valuest &,
    const verilog_rtl_slicet &fragment,
    const symbol_exprt &);

  /// apply the blocking-assignment values to the given rvalue,
  /// and expand function calls
  exprt substitute(exprt, statet &);

  /// The number of nodes beyond which the value of a variable
  /// that is read back is replaced by an auxiliary wire. Reading a
  /// value back duplicates it in the subsequent values, e.g. in the
  /// condition and in the else-branch of a conditional assignment,
  /// which otherwise grows the defining expressions exponentially
  /// in the number of loop iterations.
  static const std::size_t auxiliary_wire_threshold = 64;

  /// An auxiliary wire holds its value in the current state. A read of
  /// a variable in an initial construct or in an initializer yields the
  /// value before the initial state instead, and hence the values in
  /// these are not named.
  bool auxiliary_wires_enabled = true;

  /// the auxiliary wires, in the order in which they are created
  std::vector<irep_idt> auxiliary_wires;

  /// the number of names tried so far for the auxiliary wires of a symbol
  std::map<irep_idt, std::size_t> auxiliary_wire_counts;

  /// does the given expression have more than the given number of nodes?
  static bool exceeds_size(const exprt &, std::size_t limit);

  /// Can an auxiliary wire hold the given value? This requires a value
  /// with a known number of bits that is not a constant and that is
  /// neither x nor z.
  static bool can_be_named(const exprt &);

  /// Replace the given value by an auxiliary wire if it exceeds
  /// \ref auxiliary_wire_threshold. Returns true iff the value
  /// has been changed.
  bool name_large_value(const symbolt &base, exprt &value);

  /// Replace the blocking-assignment values of the slices of the given
  /// symbol that overlap the given slice, and that exceed
  /// \ref auxiliary_wire_threshold, by auxiliary wires.
  void
  name_large_values(const symbol_exprt &, const verilog_rtl_slicet &, statet &);

  /// Create an auxiliary wire with the given value, and record
  /// its definition.
  symbol_exprt auxiliary_wire(const symbolt &base, exprt value);

  /// the value of the given auxiliary wire
  const exprt &auxiliary_wire_value(const irep_idt &) const;

  /// A read of a variable in its own definition is non-determinism, also
  /// when it is in an auxiliary wire that the definition refers to. Such
  /// wires are copied for the definition, and the copies are marked to
  /// have the same reads replaced as the definition itself.
  void copy_cyclic_auxiliary_wires(
    const symbolt &,
    verilog_rtlt::slice_mapt &,
    const auxiliary_readst &,
    const std::map<irep_idt, std::size_t> &creation_order);

  /// remove the auxiliary wires that nothing refers to
  void remove_unused_auxiliary_wires();

  /// inline a function call in an rvalue
  exprt expand_function_call(const function_call_exprt &, statet &);

  /// Assigns the actuals of a function or task call to its input
  /// parameters. All actuals are evaluated in the caller's bindings
  /// before any parameter is assigned.
  void assign_input_parameters(
    const code_typet::parameterst &,
    const exprt::operandst &actuals,
    statet &);

  /// The bindings of the parameters and locals of a function or task,
  /// saved while a nested call of the same function or task is
  /// expanded, and restored afterwards.
  struct saved_bindingst
  {
    statet::value_mapt values, blocking_values, nonblocking_values;
  };

  /// save the bindings of the symbols with the given prefix
  static saved_bindingst
  save_bindings(const statet &, const std::string &prefix);

  /// restore the bindings of the symbols with the given prefix
  static void
  restore_bindings(statet &, const std::string &prefix, saved_bindingst);

  /// the value of the given symbol composed from the given
  /// slice values
  exprt composed_value(const statet::slice_valuest &, const symbol_exprt &);

  /// the value of the given slice of the given symbol, composed from
  /// the given slice values; fragments that are not recorded hold the
  /// current value of the symbol
  exprt sub_slice_value(
    const statet::slice_valuest &,
    const verilog_rtl_slicet &,
    const symbol_exprt &);

  void commit(const statet &, kindt, const source_locationt &);

  /// The width of the entire identifier as a slice. Types without
  /// a fixed number of bits, e.g. chandles, are treated as a single
  /// slice; they are always assigned as a whole.
  verilog_rtl_slicet whole_slice(const symbol_exprt &symbol)
  {
    auto bits_opt = verilog_bits_opt(symbol.type());
    if(bits_opt.has_value())
      return verilog_rtl_slicet{0, *bits_opt - 1};
    else
      return verilog_rtl_slicet{0, 0};
  }
};

/*******************************************************************\

Function: verilog_rtl_buildert::fold_system_functions

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::fold_system_functions(exprt expr) const
{
  for(auto &op : expr.operands())
    op = fold_system_functions(std::move(op));

  if(expr.id() == ID_function_call)
  {
    auto &call = to_function_call_expr(expr);

    if(call.is_system_function_call())
    {
      verilog_typecheck_exprt verilog_typecheck_expr(
        standard, false, ns, message_handler);

      try
      {
        auto result =
          verilog_typecheck_expr.elaborate_constant_system_function_call(call);
        if(result.is_constant())
          return result;
      }
      catch(verilog_typecheck_exprt::errort &)
      {
        // not constant; leave as is
      }
    }
  }

  return expr;
}

/*******************************************************************\

Function: verilog_rtl_buildert::fold_and_simplify

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::fold_and_simplify(const exprt &expr, bool thorough)
  const
{
  // Constants and symbols cannot be folded any further.
  if(expr.is_constant() || expr.id() == ID_symbol)
    return expr;

  // The same expression, e.g. an index, is folded many times.
  auto &cache = fold_cache[thorough ? 1 : 0];
  auto cache_it = cache.find(expr);
  if(cache_it != cache.end())
    return cache_it->second;

  auto folded = fold_system_functions(expr);

  // Elaboration-time constants have been substituted; an expression that
  // still refers to a variable or net is a constant only in degenerate
  // cases, e.g. x & 0.
  auto has_symbol = [](const exprt &expr) -> bool
  {
    for(auto it = expr.depth_begin(); it != expr.depth_end(); ++it)
      if(it->id() == ID_symbol || it->id() == ID_nondet_symbol)
        return true;
    return false;
  };

  exprt result;

  if(!thorough && has_symbol(folded))
    result = std::move(folded);
  else
  {
    // The expression is not lowered yet. verilog_constant_folding lowers
    // it, simplifies it, and lifts a constant result back to the Verilog
    // type. A result that is not constant is lowered, and is not used,
    // since the RTL construction works on Verilog expressions.
    auto simplified = verilog_constant_folding(folded, ns);

    if(simplified.is_constant())
      result = std::move(simplified);
    else
      result = std::move(folded);
  }

  cache.emplace(expr, result);

  return result;
}

/*******************************************************************\

Function: verilog_rtl_buildert::constant_index

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<mp_integer>
verilog_rtl_buildert::constant_index(const exprt &expr, statet &state)
{
  return constant_index(substitute(expr, state));
}

std::optional<mp_integer>
verilog_rtl_buildert::constant_index(const exprt &expr) const
{
  return numeric_cast<mp_integer>(fold_and_simplify(expr, true));
}

/*******************************************************************\

Function: verilog_rtl_buildert::member_slice

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::pair<mp_integer, mp_integer> verilog_rtl_buildert::member_slice(
  const typet &compound,
  const irep_idt &component_name,
  const source_locationt &source_location)
{
  if(compound.id() != ID_struct && compound.id() != ID_union)
  {
    throw errort().with_location(source_location)
      << "member select on unexpected type `" << compound.id() << "'";
  }

  auto range_opt = verilog_member_bit_range(compound, component_name);

  if(!range_opt.has_value())
  {
    throw errort().with_location(source_location)
      << "member `" << component_name << "' not found";
  }

  return {range_opt->lower, range_opt->width()};
}

/*******************************************************************\

Function: verilog_rtl_buildert::decompose_lhs

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<verilog_rtl_buildert::lhst>
verilog_rtl_buildert::decompose_lhs(const exprt &lhs, statet &state)
{
  return decompose(
    lhs,
    [this, &state](const exprt &expr) { return constant_index(expr, state); });
}

/// The bit slice, relative to \p lower, of the elements from..to (declared
/// indices) of the packed array \p src. This follows the layout of the
/// read side (to_bitvector/from_bitvector in verilog_lowering.cpp).
static verilog_rtl_slicet packed_array_slice(
  const exprt &src,
  const mp_integer &lower,
  const mp_integer &from,
  const mp_integer &to,
  const source_locationt &source_location)
{
  auto &array_type = to_verilog_array_type(src.type());
  auto element_width = verilog_bits(array_type.element_type());
  auto size = array_type.size_int();
  auto offset = array_type.offset();

  if(from - offset < 0 || to - offset >= size)
  {
    throw verilog_typecheck_baset::errort().with_location(source_location)
      << "array index out of range";
  }

  auto slice_lower =
    lower + verilog_packed_array_lower_bit(array_type, from, to);

  auto slice_width = (to - from + 1) * element_width;

  return verilog_rtl_slicet{slice_lower, slice_lower + slice_width - 1};
}

/*******************************************************************\

Function: verilog_rtl_buildert::decompose

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<verilog_rtl_buildert::lhst>
verilog_rtl_buildert::decompose(const exprt &lhs, const index_functiont &index)
{
  if(lhs.id() == ID_symbol)
  {
    auto &symbol_expr = to_symbol_expr(lhs);
    return lhst{symbol_expr, whole_slice(symbol_expr)};
  }
  else if(lhs.id() == ID_verilog_bit_select)
  {
    auto &bit_select = to_verilog_bit_select_expr(lhs);
    auto &src = bit_select.src();

    auto index_opt = index(bit_select.index());

    if(!index_opt.has_value())
      return {};

    auto sub_opt = decompose(src, index);

    if(!sub_opt.has_value())
      return {};

    if(src.type().id() == ID_array)
    {
      // a bit select on an array selects an element
      auto &array_type = to_verilog_array_type(src.type());
      auto element_width = get_width(array_type.element_type());

      // The bit-level layout is defined in verilog_layout.h.
      //
      // Per 1800-2017 7.4.6, writing to an array with an invalid index
      // shall perform no operation. The out-of-range element maps to a
      // bit slice that lies entirely outside the symbol; assign_to
      // clips it to nothing (11.5.1), making the write a silent no-op.
      mp_integer lower;

      if(array_type.is_unpacked())
      {
        lower = sub_opt->slice.lower +
                verilog_unpacked_array_element_index(array_type, *index_opt) *
                  element_width;
      }
      else
      {
        lower = sub_opt->slice.lower + verilog_packed_array_lower_bit(
                                         array_type, *index_opt, *index_opt);
      }

      return lhst{
        sub_opt->symbol, verilog_rtl_slicet{lower, lower + element_width - 1}};
    }
    else
    {
      // The bit-level layout is defined in verilog_layout.h.
      auto range = verilog_vector_bit_range(
        verilog_bits(src.type()),
        to_verilog_vector_type(src.type()).offset(),
        src.type().get_bool(ID_C_increasing),
        *index_opt,
        *index_opt);

      auto bit = sub_opt->slice.lower + range.lower;

      return lhst{sub_opt->symbol, verilog_rtl_slicet{bit, bit}};
    }
  }
  else if(lhs.id() == ID_verilog_non_indexed_part_select)
  {
    auto &part_select = to_verilog_non_indexed_part_select_expr(lhs);
    auto &src = part_select.src();

    // A non-indexed part-select on an unpacked array selects a range of
    // ELEMENTS (1800-2017 7.4.3). An unpacked array is not stored as a
    // contiguous bit slice of its symbol, so it cannot be decomposed into
    // a bit slice; defer to lower_lhs, which rewrites the slice write into
    // element-wise with-expressions.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_unpacked_array)
    {
      return {};
    }

    auto from_opt = index(part_select.lsb());
    auto to_opt = index(part_select.msb());

    if(!from_opt.has_value() || !to_opt.has_value())
      return {};

    auto sub_opt = decompose(src, index);

    if(!sub_opt.has_value())
      return {};

    auto from = *from_opt, to = *to_opt;

    if(from > to)
      std::swap(from, to);

    auto offset = mp_integer{src.type().get_int(ID_C_offset)};
    auto lower = sub_opt->slice.lower;

    // A non-indexed part-select on a packed array selects a range of
    // ELEMENTS, not bits (1800-2017 7.4.5/7.4.6, 11.5.1). Map the selected
    // element range to a contiguous bit slice, following the same layout as
    // the read side (to_bitvector/from_bitvector in verilog_lowering.cpp)
    // and the single-element case above.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_packed_array)
    {
      return lhst{
        sub_opt->symbol,
        packed_array_slice(src, lower, from, to, lhs.source_location())};
    }

    auto range = verilog_vector_bit_range(
      get_width(src.type()),
      offset,
      src.type().get_bool(ID_C_increasing),
      from,
      to);

    return lhst{
      sub_opt->symbol,
      verilog_rtl_slicet{lower + range.lower, lower + range.upper}};
  }
  else if(
    lhs.id() == ID_verilog_indexed_part_select_plus ||
    lhs.id() == ID_verilog_indexed_part_select_minus)
  {
    auto &part_select = to_verilog_indexed_part_select_plus_or_minus_expr(lhs);
    auto &src = part_select.src();

    // An indexed part-select on an unpacked array selects a range of
    // ELEMENTS (1800-2017 7.4.6); defer to lower_lhs, as for the
    // non-indexed case above.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_unpacked_array)
    {
      return {};
    }

    auto index_opt = index(part_select.index());
    auto width_opt = index(part_select.width());

    if(!index_opt.has_value() || !width_opt.has_value())
      return {};

    auto sub_opt = decompose(src, index);

    if(!sub_opt.has_value())
      return {};

    mp_integer lo, hi;

    if(lhs.id() == ID_verilog_indexed_part_select_plus)
    {
      lo = *index_opt;
      hi = *index_opt + *width_opt - 1;
    }
    else // ID_verilog_indexed_part_select_minus
    {
      lo = *index_opt - *width_opt + 1;
      hi = *index_opt;
    }

    auto offset = mp_integer{src.type().get_int(ID_C_offset)};
    auto lower = sub_opt->slice.lower;

    // An indexed part-select on a packed array selects a range of
    // ELEMENTS (1800-2017 7.4.6, 11.5.1), as for the non-indexed case.
    if(
      src.type().id() == ID_array &&
      src.type().get(ID_C_verilog_type) == ID_verilog_packed_array)
    {
      return lhst{
        sub_opt->symbol,
        packed_array_slice(src, lower, lo, hi, lhs.source_location())};
    }

    auto range = verilog_vector_bit_range(
      get_width(src.type()),
      offset,
      src.type().get_bool(ID_C_increasing),
      lo,
      hi);

    return lhst{
      sub_opt->symbol,
      verilog_rtl_slicet{lower + range.lower, lower + range.upper}};
  }
  else if(lhs.id() == ID_member)
  {
    auto &member_expr = to_member_expr(lhs);
    auto &compound = member_expr.struct_op();

    // Aggregate-typed members are assigned via with-expressions,
    // since their values cannot be reinterpreted by a typecast.
    // Packed aggregates, however, have a well-defined contiguous bit
    // layout (1800-2017 7.2.1), so they can be decomposed into a bit
    // slice and need not fall back to with-expressions.
    auto is_packed_aggregate = [](const typet &type)
    {
      if(type.id() == ID_struct || type.id() == ID_union)
        return type.get_bool(ID_packed);
      else if(type.id() == ID_array)
        return type.get(ID_C_verilog_type) == ID_verilog_packed_array;
      else
        return false;
    };

    if(
      (lhs.type().id() == ID_array || lhs.type().id() == ID_struct ||
       lhs.type().id() == ID_union) &&
      !is_packed_aggregate(lhs.type()))
    {
      return {};
    }

    auto sub_opt = decompose(compound, index);

    if(!sub_opt.has_value())
      return {};

    auto offset_width = member_slice(
      compound.type(), member_expr.get_component_name(), lhs.source_location());

    auto lower = sub_opt->slice.lower + offset_width.first;

    return lhst{
      sub_opt->symbol,
      verilog_rtl_slicet{lower, lower + offset_width.second - 1}};
  }
  else if(lhs.id() == ID_typecast)
  {
    // assumed to be a reinterpret cast; the bit positions are unchanged
    return decompose(to_typecast_expr(lhs).op(), index);
  }
  else
    return {};
}

/*******************************************************************\

Function: verilog_rtl_buildert::read_lhs

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::read_lhs(exprt expr, statet &state, bool blocking)
{
  if(expr.id() == ID_symbol)
  {
    auto &symbol_expr = to_symbol_expr(expr);

    // Compose the value from all recorded slices, taking any
    // unrecorded fragments from the current state. Using
    // fragment_value on the whole symbol would drop all partial
    // slices whenever no single recorded slice covers the whole
    // symbol, losing earlier partial assignments.
    //
    // A blocking assignment only sees the values written by earlier
    // blocking assignments (non-blocking updates are not visible to
    // the block yet, 1800-2017 4.9.3, 10.4.2). A non-blocking
    // assignment's with-expression becomes the committed next-state
    // value, so it uses the values recorded so far, which include
    // earlier non-blocking updates in the same block.
    const auto &value_map = blocking ? state.blocking_values : state.values;

    // Large values that are read back are named, to avoid
    // exponential growth of the defining expressions.
    if(blocking)
      name_large_values(symbol_expr, whole_slice(symbol_expr), state);

    return composed_value(
      slice_values_of(value_map, symbol_expr.identifier()), symbol_expr);
  }

  // an lvalue-shaped expression: the first operand is the base
  auto &operands = expr.operands();

  PRECONDITION(!operands.empty());

  operands.front() = read_lhs(operands.front(), state, blocking);

  for(std::size_t i = 1; i < operands.size(); i++)
    operands[i] = substitute(operands[i], state);

  return expr;
}

/*******************************************************************\

Function: verilog_rtl_buildert::lower_lhs

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

/// Whether the given Verilog index of an element of the given unpacked
/// array lies in the declared range of the array, or an empty optional if
/// every value of the type of the index does. The comparison is done
/// in a signed type that is wide enough for the index and the bounds of
/// the range, as on the read side (verilog_lowering.cpp). A bound that
/// every value of the type of the index meets is not compared.
static std::optional<exprt> unpacked_array_index_in_range(
  const exprt &index,
  const verilog_array_typet &array_type)
{
  // the declared indices are offset, ..., offset + size - 1
  auto low = array_type.offset();
  auto high = low + array_type.size_int() - 1;

  // the values of the type of the index, if known
  auto &index_type = index.type();
  auto index_bits = verilog_bits_opt(index_type);
  std::optional<mp_integer> min_value, max_value;

  if(index_bits.has_value() && *index_bits >= 1)
  {
    bool is_unsigned = index_type.id() == ID_bool ||
                       index_type.id() == ID_unsignedbv ||
                       index_type.id() == ID_verilog_unsignedbv;
    bool is_signed =
      index_type.id() == ID_signedbv || index_type.id() == ID_verilog_signedbv;

    if(is_unsigned)
    {
      min_value = 0;
      max_value = power(2, *index_bits) - 1;
    }
    else if(is_signed)
    {
      min_value = -power(2, *index_bits - 1);
      max_value = power(2, *index_bits - 1) - 1;
    }
  }

  bool check_low = !min_value.has_value() || *min_value < low;
  bool check_high = !max_value.has_value() || *max_value > high;

  if(!check_low && !check_high)
    return {};

  std::size_t index_width =
    numeric_cast_v<std::size_t>(verilog_bits_opt(index.type()).value_or(1));
  auto bound = std::max(low < 0 ? -low : low, high < 0 ? -high : high) + 1;
  std::size_t compare_width = std::max<std::size_t>(
    index_width + 1, numeric_cast_v<std::size_t>(address_bits(bound)) + 1);
  signedbv_typet compare_type{compare_width};

  exprt wide_index = typecast_exprt{index, compare_type};

  exprt::operandst conjuncts;

  if(check_low)
  {
    conjuncts.push_back(binary_relation_exprt{
      wide_index, ID_ge, from_integer(low, compare_type)});
  }

  if(check_high)
  {
    conjuncts.push_back(binary_relation_exprt{
      wide_index, ID_le, from_integer(high, compare_type)});
  }

  return conjunction(std::move(conjuncts));
}

verilog_rtl_buildert::loweredt verilog_rtl_buildert::lower_lhs(
  const exprt &lhs,
  exprt rhs,
  statet &state,
  bool blocking)
{
  if(lhs.id() == ID_symbol)
  {
    return loweredt{to_symbol_expr(lhs), std::move(rhs)};
  }
  else if(lhs.id() == ID_verilog_bit_select)
  {
    // an array element or a bit of a vector; turn
    //   a[i]=e
    // into
    //   a = a WITH [i:=e]
    auto &bit_select = to_verilog_bit_select_expr(lhs);
    auto &src = bit_select.src();

    auto old_value = read_lhs(src, state, blocking);
    auto index = substitute(bit_select.index(), state);

    // The with-expression uses the internal index, whereas the Verilog
    // index follows the declared range. Map the Verilog index to the
    // internal index, mirroring the read side (verilog_lowering.cpp).
    if(src.type().id() == ID_array)
    {
      auto &array_type = to_verilog_array_type(src.type());
      auto index_type = array_type.index_type();

      // Per 1800-2017 7.4.6, a write to an unpacked array with an index
      // outside of the declared range performs no operation. The range
      // check uses the Verilog index, which the conversion to the index
      // type below may truncate.
      std::optional<exprt> in_range;

      if(array_type.is_unpacked())
        in_range = unpacked_array_index_in_range(index, array_type);

      index = typecast_exprt{std::move(index), index_type};

      if(array_type.is_unpacked())
      {
        // Elements are stored starting from the left index of the range.
        auto array_size = array_type.size_int();
        auto offset = array_type.offset();

        if(array_type.increasing())
        {
          // internal index = verilog_index - offset
          if(offset != 0)
            index = minus_exprt{index, from_integer(offset, index_type)};
        }
        else
        {
          // internal index = (offset + size - 1) - verilog_index
          index = minus_exprt{
            minus_exprt{
              plus_exprt{
                from_integer(offset, index_type),
                from_integer(array_size, index_type)},
              from_integer(1, index_type)},
            index};
        }

        // A write with an out-of-range index leaves every element
        // unchanged. If the index type has a value that is not the
        // internal index of an element, the write uses the smallest one,
        // array_size, which the with-expression below matches with no
        // element. Unlike larger values, array_size is also not mapped to
        // an element by encodings that compute the bit offset
        // index * element width modulo the width of the array.
        // Otherwise, the write stores the old value of element 0 into
        // element 0. Both avoid a conditional over the whole array, which
        // the netlist would turn into one multiplexer per bit of the
        // array.
        if(in_range.has_value())
        {
          auto index_width = to_bitvector_type(index_type).get_width();

          if(power(2, index_width) > array_size)
          {
            index = if_exprt{
              std::move(*in_range),
              std::move(index),
              from_integer(array_size, index_type)};
          }
          else
          {
            auto element_zero = from_integer(0, index_type);
            index_exprt old_element{
              old_value, element_zero, array_type.element_type()};
            rhs = if_exprt{*in_range, std::move(rhs), std::move(old_element)};
            index = if_exprt{
              std::move(*in_range), std::move(index), std::move(element_zero)};
          }
        }
      }
    }
    else
    {
      // A bit-select on a vector.
      index = verilog_vector_bit_position(
        std::move(index),
        0,
        verilog_bits(src.type()),
        to_verilog_vector_type(src.type()).offset(),
        src.type().get_bool(ID_C_increasing));
    }

    with_exprt new_value{
      std::move(old_value), std::move(index), std::move(rhs)};

    // recursive call
    return lower_lhs(src, std::move(new_value), state, blocking);
  }
  else if(
    lhs.id() == ID_verilog_non_indexed_part_select ||
    lhs.id() == ID_verilog_indexed_part_select_plus ||
    lhs.id() == ID_verilog_indexed_part_select_minus)
  {
    // A part-select on a vector whose base is not a constant slice,
    // e.g. the byte-enabled write mem[addr][7:0] <= e with a
    // non-constant array index, or t[i*2 +: 2] = e with a non-constant
    // index (1800-2017 7.4.5, 7.4.6, 11.5.1). The constant-index case is
    // handled by decompose_lhs; here the position within the base is
    // reduced to a read-modify-write of the whole base:
    //   base[sel] = e  becomes
    //   base = (base & ~(mask << lsb)) | ((e & mask) << lsb)
    // where lsb is the lowest internal bit of the selection, mask is a
    // width-bit all-ones value, and the operations are performed on the
    // bit-level representation of the base. This mirrors the read side
    // (verilog_non_indexed_part_select_exprt::lower and
    // verilog_indexed_part_select_plus_or_minus_exprt::lower in
    // verilog_expr.cpp).
    auto &src = to_multi_ary_expr(lhs).op0();

    if(src.type().id() == ID_array)
    {
      auto &array_type = to_verilog_array_type(src.type());

      // Part-selects of packed-array element ranges are not handled here;
      // the base of a part-select on a packed array that reaches lower_lhs
      // is a vector.
      if(!array_type.is_unpacked())
      {
        throw errort().with_location(lhs.source_location())
          << "unsupported lvalue for RTL construction: `" << lhs.id() << "'";
      }

      // A part-select (slice) write on an unpacked array assigns a range of
      // ELEMENTS (1800-2017 7.4.3, 7.4.6). Turn
      //   a[lsb:msb] = e
      // into element-wise with-expressions
      //   a = a WITH [i0:=e[0]] WITH [i1:=e[1]] ...
      // The source array is not stored as a contiguous bit slice, so it
      // cannot be handled by decompose_lhs; this case is reached only for
      // slice writes of unpacked arrays.
      auto index_type = array_type.index_type();
      auto array_size = array_type.size_int();
      auto offset = array_type.offset();

      // Determine the declared index range lsb..msb (msb>=lsb) of the slice.
      mp_integer lsb, msb;

      if(lhs.id() == ID_verilog_non_indexed_part_select)
      {
        auto &part_select = to_verilog_non_indexed_part_select_expr(lhs);
        lsb = numeric_cast_v<mp_integer>(to_constant_expr(part_select.lsb()));
        msb = numeric_cast_v<mp_integer>(to_constant_expr(part_select.msb()));
        if(lsb > msb)
          std::swap(lsb, msb);
      }
      else
      {
        auto &part_select =
          to_verilog_indexed_part_select_plus_or_minus_expr(lhs);
        auto base =
          numeric_cast_v<mp_integer>(to_constant_expr(part_select.index()));
        auto width =
          numeric_cast_v<mp_integer>(to_constant_expr(part_select.width()));

        if(lhs.id() == ID_verilog_indexed_part_select_plus)
        {
          lsb = base;
          msb = base + width - 1;
        }
        else // ID_verilog_indexed_part_select_minus
        {
          lsb = base - width + 1;
          msb = base;
        }
      }

      auto slice_size = msb - lsb + 1;

      auto old_value = read_lhs(src, state, blocking);

      // Map a declared index v to the internal element index: elements are
      // stored starting from the left index of the declared range.
      auto internal_of = [&](const mp_integer &v)
      {
        return array_type.increasing() ? (v - offset)
                                       : (offset + array_size - 1 - v);
      };

      // Element j of the right-hand side (an unpacked array) corresponds to
      // the slice's j-th element in left-to-right order; both are stored
      // starting from the left index.
      auto &element_type = array_type.element_type();

      exprt new_value = std::move(old_value);

      for(mp_integer j = 0; j < slice_size; ++j)
      {
        auto v = array_type.increasing() ? (lsb + j) : (msb - j);
        auto internal = internal_of(v);

        exprt rhs_element =
          index_exprt{rhs, from_integer(j, index_type), element_type};

        new_value = with_exprt{
          std::move(new_value),
          from_integer(internal, index_type),
          std::move(rhs_element)};
      }

      // recursive call
      return lower_lhs(src, std::move(new_value), state, blocking);
    }

    auto src_width = verilog_bits(src.type());
    auto src_width_int = numeric_cast_v<std::size_t>(src_width);
    auto offset = mp_integer{src.type().get_int(ID_C_offset)};
    bool increasing = src.type().get_bool(ID_C_increasing);

    unsignedbv_typet bv_type{src_width_int};

    // The shift amount is kept in a bit-vector type (not an unbounded
    // integer) so that the shifts below are handled by the bit-vector
    // backend. The base width is wide enough to hold any in-range
    // internal position.
    auto index_type = bv_type;

    // The width of the selection (a constant) and the lowest internal
    // bit of the selection (an expression, since the index may be
    // non-constant).
    mp_integer sel_width;
    exprt lsb_internal;

    if(lhs.id() == ID_verilog_non_indexed_part_select)
    {
      auto &part_select = to_verilog_non_indexed_part_select_expr(lhs);

      auto msb = numeric_cast_v<mp_integer>(
        to_constant_expr(part_select.msb())); // declared
      auto lsb =
        numeric_cast_v<mp_integer>(to_constant_expr(part_select.lsb()));

      auto from = msb, to = lsb;
      if(from > to)
        std::swap(from, to);

      sel_width = to - from + 1;

      // decreasing: internal lsb is from-offset; increasing: it is
      // (width-1)-(to-offset).
      mp_integer lsb_const =
        increasing ? (src_width - 1) - (to - offset) : from - offset;

      lsb_internal = from_integer(lsb_const, index_type);
    }
    else // indexed part select, +: or -:
    {
      auto &part_select =
        to_verilog_indexed_part_select_plus_or_minus_expr(lhs);

      auto sel_width_opt = constant_index(part_select.width(), state);

      // The type checker ensures that the width is an elaboration-time
      // constant (1800-2017 11.5.1).
      if(!sel_width_opt.has_value())
      {
        throw errort().with_location(part_select.width().source_location())
          << "width of indexed part-select is not constant";
      }

      sel_width = *sel_width_opt;

      auto index = substitute(part_select.index(), state);

      // Mirror the read-side lowering (verilog_expr.cpp): compute the
      // lowest internal bit of the selection as an expression.
      mp_integer delta;

      if(lhs.id() == ID_verilog_indexed_part_select_plus)
        delta = increasing ? sel_width - 1 : 0;
      else // ID_verilog_indexed_part_select_minus
        delta = increasing ? 0 : -(sel_width - 1);

      lsb_internal = verilog_vector_bit_position(
        std::move(index), delta, src_width, offset, increasing);

      // The position is not truncated to the width of the base, which
      // would map a position outside of the base onto one of its bits.
      std::size_t position_width = src_width_int;
      if(can_cast_type<bitvector_typet>(lsb_internal.type()))
      {
        position_width = std::max(
          position_width, to_bitvector_type(lsb_internal.type()).get_width());
      }

      lsb_internal = typecast_exprt::conditional_cast(
        std::move(lsb_internal), unsignedbv_typet{position_width});
    }

    auto sel_width_int = numeric_cast_v<std::size_t>(sel_width);

    // The old value of the base, as an unsigned bit vector.
    auto old_value =
      typecast_exprt::conditional_cast(read_lhs(src, state, blocking), bv_type);

    // A width-bit all-ones mask, extended to the base width and shifted
    // to the internal position of the selection.
    auto mask = from_integer(power(2, sel_width_int) - 1, bv_type);
    auto shifted_mask = verilog_lshl_exprt{mask, lsb_internal};

    // The right-hand side, truncated/zero-extended to the width of the
    // base and shifted into position.
    auto rhs_bv = typecast_exprt::conditional_cast(std::move(rhs), bv_type);
    auto rhs_masked = bitand_exprt{std::move(rhs_bv), mask};
    auto rhs_shifted = verilog_lshl_exprt{std::move(rhs_masked), lsb_internal};

    // base = (base & ~(mask << lsb)) | (rhs << lsb)
    auto cleared =
      bitand_exprt{std::move(old_value), bitnot_exprt{shifted_mask}};
    auto combined = bitor_exprt{std::move(cleared), std::move(rhs_shifted)};

    auto new_value =
      typecast_exprt::conditional_cast(std::move(combined), src.type());

    // recursive call
    return lower_lhs(src, std::move(new_value), state, blocking);
  }
  else if(lhs.id() == ID_member)
  {
    // turn
    //   s.m=e
    // into
    //   s = s WITH [m:=e]
    auto &member_expr = to_member_expr(lhs);
    auto &compound = member_expr.struct_op();

    auto old_value = read_lhs(compound, state, blocking);

    with_exprt new_value{
      std::move(old_value),
      member_designatort{member_expr.get_component_name()},
      std::move(rhs)};

    // recursive call
    return lower_lhs(compound, std::move(new_value), state, blocking);
  }
  else if(lhs.id() == ID_typecast)
  {
    // assumed to be a reinterpret cast
    auto &typecast_expr = to_typecast_expr(lhs);

    auto new_value =
      typecast_exprt::conditional_cast(rhs, typecast_expr.op().type());

    // recursive call
    return lower_lhs(typecast_expr.op(), std::move(new_value), state, blocking);
  }
  else
  {
    throw errort().with_location(lhs.source_location())
      << "unsupported lvalue for RTL construction: `" << lhs.id() << "'";
  }
}

/// The bits [offset, offset + width) of the bit-level representation
/// (to_bitvector) of the given value. Struct members, array elements,
/// concatenation operands, constant extracts, reinterpretations of a
/// bit-vector as an aggregate, and conditionals are navigated, so that
/// the result only refers to the parts of the value that hold the bits,
/// rather than to the flattening of the entire value. The result has
/// type bool when width is 1, and unsignedbv[width] otherwise.
static exprt
extract_bits(const exprt &value, const mp_integer &offset, std::size_t width)
{
  PRECONDITION(width != 0);
  const typet &type = value.type();

  // A conditional: extract from the branches.
  if(value.id() == ID_if)
  {
    auto &if_expr = to_if_expr(value);
    auto true_bits = extract_bits(if_expr.true_case(), offset, width);
    auto false_bits = extract_bits(if_expr.false_case(), offset, width);
    auto result_type = true_bits.type();
    return if_exprt{
      if_expr.cond(), std::move(true_bits), std::move(false_bits), result_type};
  }

  // A bit-vector reinterpreted as an aggregate: extract from the
  // bit-vector, as to_bitvector does.
  if(
    value.id() == ID_typecast &&
    (type.id() == ID_struct || type.id() == ID_array))
  {
    auto &op = to_typecast_expr(value).op();
    if(
      (op.type().id() == ID_unsignedbv || op.type().id() == ID_signedbv ||
       op.type().id() == ID_bv) &&
      to_bitvector_type(op.type()).get_width() == verilog_bits(type))
    {
      return extract_bits(op, offset, width);
    }
  }

  // An extract with a constant index: extract from its source.
  if(value.id() == ID_extractbits)
  {
    auto index_opt =
      numeric_cast<mp_integer>(to_extractbits_expr(value).index());
    if(index_opt.has_value())
      return extract_bits(
        to_extractbits_expr(value).src(), offset + *index_opt, width);
  }
  else if(value.id() == ID_extractbit)
  {
    auto index_opt =
      numeric_cast<mp_integer>(to_extractbit_expr(value).index());
    if(index_opt.has_value())
      return extract_bits(
        to_extractbit_expr(value).src(), offset + *index_opt, width);
  }

  const auto value_width_opt = verilog_bits_opt(type);

  // All bits of a bit-vector or Boolean: the value itself, cast to the
  // result type if needed. The cast from a four-valued vector type is
  // resolved by the lowering.
  if(offset == 0 && value_width_opt.has_value() && *value_width_opt == width)
  {
    const bool is_vector = type.id() == ID_unsignedbv ||
                           type.id() == ID_signedbv || type.id() == ID_bv ||
                           is_four_valued(type);

    if(width == 1 && type.id() == ID_bool)
      return value;
    if(width == 1 && is_vector)
      return typecast_exprt{value, bool_typet{}};
    if(width != 1 && type == unsignedbv_typet{width})
      return value;
    if(width != 1 && is_vector)
      return typecast_exprt{value, unsignedbv_typet{width}};
  }

  // The parts of the value, with the position of their least
  // significant bit and their width, most significant part first.
  // Parts whose width is not known make the value opaque.
  struct partt
  {
    exprt expr;
    mp_integer lower, width;
  };
  std::vector<partt> parts;
  bool opaque = !value_width_opt.has_value();
  mp_integer position = value_width_opt.value_or(0);

  auto add_part = [&parts, &position, &opaque](exprt part, const typet &t)
  {
    auto part_width_opt = verilog_bits_opt(t);
    if(!part_width_opt.has_value())
    {
      opaque = true;
      return;
    }
    position -= *part_width_opt;
    parts.push_back({std::move(part), position, *part_width_opt});
  };

  if(opaque)
  {
  }
  else if(value.id() == ID_concatenation)
  {
    for(auto &op : value.operands())
      add_part(op, op.type());
  }
  else if(type.id() == ID_struct)
  {
    // the first struct member is the most significant
    auto &components = to_struct_type(type).components();
    for(std::size_t i = 0; i < components.size(); i++)
    {
      exprt part = value.id() == ID_struct
                     ? value.operands()[i]
                     : exprt{member_exprt{value, components[i]}};
      add_part(std::move(part), components[i].type());
    }
  }
  else if(type.id() == ID_array && to_array_type(type).size().is_constant())
  {
    auto &array_type = to_array_type(type);
    auto size =
      numeric_cast_v<std::size_t>(to_constant_expr(array_type.size()));

    // as in to_bitvector: for increasing packed arrays, element 0 is
    // the most significant; otherwise, the least significant
    bool element_zero_first = verilog_array_element_zero_is_msb(array_type);

    for(std::size_t i = 0; i < size; i++)
    {
      auto index = element_zero_first ? i : size - 1 - i;
      exprt part =
        value.id() == ID_array
          ? value.operands()[index]
          : exprt{index_exprt{
              value,
              from_integer(index, verilog_array_index_type(array_type))}};
      add_part(std::move(part), array_type.element_type());
    }
  }

  if(!opaque && !parts.empty() && position == 0)
  {
    exprt::operandst pieces;
    const mp_integer top = offset + width - 1;

    for(auto &[part, part_lower, part_width] : parts)
    {
      if(part_width == 0)
        continue;
      mp_integer part_higher = part_lower + part_width - 1;
      auto lower = std::max(offset, part_lower);
      auto higher = std::min(top, part_higher);
      if(lower <= higher)
      {
        pieces.push_back(extract_bits(
          part,
          lower - part_lower,
          numeric_cast_v<std::size_t>(higher - lower + 1)));
      }
    }

    if(pieces.size() == 1)
      return std::move(pieces.front());

    if(!pieces.empty())
      return concatenation_exprt{std::move(pieces), unsignedbv_typet{width}};
  }

  // otherwise, extract from the flattened value
  exprt bv_value = to_bitvector(value);

  if(width == 1)
    return extractbit_exprt{bv_value, from_integer(offset, integer_typet{})};

  return extractbits_exprt{
    bv_value, from_integer(offset, integer_typet{}), unsignedbv_typet{width}};
}

/*******************************************************************\

Function: verilog_rtl_buildert::slice_of

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::slice_of(
  const symbol_exprt &symbol,
  const verilog_rtl_slicet &slice)
{
  if(slice == whole_slice(symbol))
    return symbol;

  // A packed struct/union/array does not have a bit-vector type; its
  // bit-level layout (1800-2017 7.2.1) is only realized by to_bitvector.
  // Select the members or elements that hold the slice, rather than
  // extracting the slice from the flattening of the entire symbol.
  return extract_bits(
    symbol, slice.lower, numeric_cast_v<std::size_t>(slice.width()));
}

/// Like typecast_exprt::conditional_cast, but the result also has the
/// declared range of the given type, which == ignores
static exprt cast_with_range(exprt expr, const typet &type)
{
  if(verilog_equal_with_ranges(expr.type(), type))
    return expr;

  if(expr.is_constant() && expr.type() == type)
  {
    // same value, but different range
    expr.type() = type;
    return expr;
  }

  return typecast_exprt{std::move(expr), type};
}

/*******************************************************************\

Function: verilog_rtl_buildert::exceeds_size

  Inputs:

 Outputs:

 Purpose: Does the given expression have more than the given
          number of nodes? The traversal stops as soon as the
          limit is exceeded.

\*******************************************************************/

bool verilog_rtl_buildert::exceeds_size(const exprt &expr, std::size_t limit)
{
  std::size_t count = 0;

  for(auto it = expr.depth_cbegin(); it != expr.depth_cend(); ++it)
  {
    if(++count > limit)
      return true;
  }

  return false;
}

/*******************************************************************\

Function: verilog_rtl_buildert::can_be_named

  Inputs:

 Outputs:

 Purpose: An auxiliary wire is a net with a fixed number of bits.
          Nets are two-valued, and can hence not hold a value that
          may be x or z; such a value is lowered to the aval/bval
          encoding. A value without any symbol is a constant, and is
          kept as it is: loop bounds, indices and the conditions that
          end a recursion need to be evaluated.

\*******************************************************************/

bool verilog_rtl_buildert::can_be_named(const exprt &value)
{
  if(!verilog_bits_opt(value.type()).has_value())
    return false;

  auto is_symbol = [](const exprt &expr)
  { return expr.id() == ID_symbol || expr.id() == ID_nondet_symbol; };

  if(!has_subexpr(value, is_symbol))
    return false;

  const auto lowered_type = verilog_lowering(value).type();

  return !is_aval_bval(lowered_type) && !is_four_valued(lowered_type);
}

/*******************************************************************\

Function: verilog_rtl_buildert::auxiliary_wire

  Inputs:

 Outputs:

 Purpose: Creates an auxiliary wire that holds the given value,
          and records its definition in the RTL representation.
          The symbol is added to the symbol table when the
          transition relation is constructed.

\*******************************************************************/

symbol_exprt
verilog_rtl_buildert::auxiliary_wire(const symbolt &base, exprt value)
{
  // The wires are named x_aux, x_aux$0, x_aux$1, and so on. The name
  // must be in neither the symbol table nor among the auxiliary wires
  // created so far.
  auto &count = auxiliary_wire_counts[base.name];
  std::string suffix;
  irep_idt name;

  do
  {
    suffix = count == 0 ? "_aux" : "_aux$" + std::to_string(count - 1);
    name = id2string(base.name) + suffix;
    count++;
  } while(symbol_table.has_symbol(name) || auxiliary_symbols.has_symbol(name));

  auxiliary_symbolt aux_symbol{name, value.type(), base.mode};
  aux_symbol.base_name = id2string(base.base_name) + suffix;
  aux_symbol.pretty_name = strip_verilog_root_prefix(name);
  aux_symbol.module = base.module;
  aux_symbol.location = base.location;
  // a combinational wire, not a variable
  aux_symbol.is_lvalue = false;
  aux_symbol.is_state_var = false;

  symbol_exprt aux_expr = aux_symbol.symbol_expr();

  auto insert_result = auxiliary_symbols.insert(std::move(aux_symbol));
  CHECK_RETURN(insert_result.second);

  rtl.identifier_map[name].emplace(
    whole_slice(aux_expr),
    verilog_rtl_definitiont{kindt::WIRE, std::move(value)});

  auxiliary_wires.push_back(name);

  return aux_expr;
}

/*******************************************************************\

Function: verilog_rtl_buildert::name_large_value

  Inputs:

 Outputs:

 Purpose: Replaces the given value by an auxiliary wire if it exceeds
          the size threshold. The operands of a struct, an array or a
          concatenation are named instead of the entire value, so
          that the operands that are constants, or that may be x or
          z, remain visible to a select from the value.

\*******************************************************************/

bool verilog_rtl_buildert::name_large_value(const symbolt &base, exprt &value)
{
  if(!exceeds_size(value, auxiliary_wire_threshold))
    return false;

  auto has_named_operands = [](const exprt &expr)
  {
    return expr.id() == ID_struct || expr.id() == ID_array ||
           expr.id() == ID_concatenation;
  };

  // a value that is composed from slices is cast to the type of the symbol
  if(
    value.id() == ID_typecast &&
    has_named_operands(to_typecast_expr(std::as_const(value)).op()))
  {
    return name_large_value(base, to_typecast_expr(value).op());
  }

  if(has_named_operands(value))
  {
    bool changed = false;

    for(auto &op : value.operands())
      if(name_large_value(base, op))
        changed = true;

    return changed;
  }

  if(!can_be_named(value))
    return false;

  value = auxiliary_wire(base, std::move(value));

  return true;
}

/*******************************************************************\

Function: verilog_rtl_buildert::name_large_values

  Inputs:

 Outputs:

 Purpose: Replaces the blocking-assignment values of the given
          symbol that exceed the size threshold by auxiliary wires.
          The values that are read back are duplicated in the
          subsequent values, e.g., in the condition and the
          else-branch of a conditional assignment, and would
          otherwise grow exponentially in the number of loop
          iterations. Only the slices that overlap the given slice,
          i.e., the ones that are read, are considered. The
          committed values are updated alongside when they are the
          same.

\*******************************************************************/

void verilog_rtl_buildert::name_large_values(
  const symbol_exprt &symbol_expr,
  const verilog_rtl_slicet &slice,
  statet &state)
{
  if(!auxiliary_wires_enabled)
    return;

  auto &identifier = symbol_expr.identifier();
  auto blocking_it = state.blocking_values.find(identifier);

  if(blocking_it == state.blocking_values.end())
    return;

  const symbolt *symbol;
  if(ns.lookup(identifier, symbol))
    return;

  auto values_it = state.values.find(identifier);

  for(auto &slice_entry : blocking_it->second)
  {
    if(!slice_entry.first.overlaps(slice))
      continue;

    exprt &value = slice_entry.second;
    exprt named_value = value;

    if(!name_large_value(*symbol, named_value))
      continue;

    // Update the committed value, too, if it is the same.
    if(values_it != state.values.end())
    {
      auto committed_it = values_it->second.find(slice_entry.first);
      if(
        committed_it != values_it->second.end() &&
        committed_it->second == value)
      {
        committed_it->second = named_value;
      }
    }

    value = std::move(named_value);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::substitute

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::substitute(exprt expr, statet &state)
{
  if(expr.id() == ID_symbol)
  {
    auto &symbol_expr = to_symbol_expr(expr);

    // Elaboration-time constants, e.g. parameters, are substituted.
    const symbolt *symbol;
    if(!ns.lookup(symbol_expr.identifier(), symbol))
    {
      if(symbol->is_macro && symbol->value.is_not_nil())
      {
        return typecast_exprt::conditional_cast(
          substitute(symbol->value, state), expr.type());
      }
    }

    // Large values that are read back are named, to avoid
    // exponential growth of the defining expressions.
    name_large_values(symbol_expr, whole_slice(symbol_expr), state);

    auto value_it = state.blocking_values.find(symbol_expr.identifier());

    if(value_it != state.blocking_values.end())
    {
      auto composed = composed_value(value_it->second, symbol_expr);

      // Preserve the declared type of the symbol, including its
      // attributes (e.g. the range direction), which are stored
      // in comments and hence invisible to type comparison.
      if(!composed.type().full_eq(symbol_expr.type()))
        composed = typecast_exprt{std::move(composed), symbol_expr.type()};

      return composed;
    }

    return expr;
  }
  else if(
    expr.id() == ID_verilog_bit_select ||
    expr.id() == ID_verilog_non_indexed_part_select ||
    expr.id() == ID_verilog_indexed_part_select_plus ||
    expr.id() == ID_verilog_indexed_part_select_minus || expr.id() == ID_member)
  {
    // A select on a symbol that has been assigned by blocking assignments
    // in this block. When the indices are constants, only the selected
    // slice is read, rather than substituting the composed value of the
    // entire symbol and selecting from that: the latter copies the
    // values of all slices into every read, which grows exponentially
    // with the number of assignments and reads, e.g., in a loop that
    // reads and writes the members of an array of structs.
    // Out-of-range constant indices are errors for lvalues, but yield
    // 'x' when reading (1800-2017 11.5.1); such reads are left to the
    // generic path.
    std::optional<lhst> read_opt;

    try
    {
      read_opt = decompose(
        expr,
        [this, &state](const exprt &index)
        { return constant_index(index, state); });
    }
    catch(const errort &)
    {
    }

    if(read_opt.has_value())
    {
      auto &symbol = read_opt->symbol;
      auto value_it = state.blocking_values.find(symbol.identifier());

      if(value_it != state.blocking_values.end())
      {
        auto whole = whole_slice(symbol);
        auto &slice = read_opt->slice;

        // within the symbol only; out-of-range selects take the
        // generic path below
        if(whole.lower <= slice.lower && slice.higher <= whole.higher)
        {
          // The values that are read are named, as for a read of
          // the entire symbol.
          name_large_values(symbol, slice, state);

          auto slice_value = sub_slice_value(value_it->second, slice, symbol);

          // The range of a member is needed when selecting from it.
          return cast_with_range(std::move(slice_value), expr.type());
        }
      }
    }
  }
  else if(expr.id() == ID_sva_sequence_property_instance)
  {
    // an instance of a named property or sequence
    auto &instance = to_sva_sequence_property_instance_expr(expr);
    return substitute(instance.declaration().cond(), state);
  }
  else if(expr.id() == ID_function_call)
  {
    auto &call = to_function_call_expr(expr);

    // User-defined functions are inlined; system functions
    // remain in the representation.
    if(!call.is_system_function_call())
      return expand_function_call(call, state);

    // Attempt to fold constant system functions before substitution,
    // since functions such as $left depend on the argument type.
    // Only functions that depend on the argument type alone
    // may be folded here.
    auto base_name = to_verilog_identifier_expr(call.function()).base_name();

    if(
      base_name == "$bits" || base_name == "$left" || base_name == "$right" ||
      base_name == "$low" || base_name == "$high" || base_name == "$size" ||
      base_name == "$increment" || base_name == "$typename")
    {
      verilog_typecheck_exprt verilog_typecheck_expr(
        standard, false, ns, message_handler);

      try
      {
        auto result =
          verilog_typecheck_expr.elaborate_constant_system_function_call(call);
        if(result.is_constant())
          return result;
      }
      catch(verilog_typecheck_exprt::errort &)
      {
        // not constant; leave as is
      }
    }
  }

  for(auto &op : expr.operands())
    op = substitute(op, state);

  return expr;
}

/*******************************************************************\

Function: verilog_rtl_buildert::assign_input_parameters

  Inputs:

 Outputs:

 Purpose: Assigns the actuals of a function or task call to the input
          parameters. All actuals are evaluated before any parameter
          is assigned: an actual may read a parameter of an enclosing
          call of the same function, which must not yet be overwritten
          by the arguments of this call.

\*******************************************************************/

void verilog_rtl_buildert::assign_input_parameters(
  const code_typet::parameterst &parameters,
  const exprt::operandst &actuals,
  statet &state)
{
  PRECONDITION(parameters.size() == actuals.size());

  // the input parameters, with the values of their actuals
  std::vector<std::pair<symbol_exprt, exprt>> assignments;

  for(std::size_t i = 0; i < parameters.size(); i++)
  {
    if(parameters[i].get_bool(ID_input))
    {
      const symbolt &parameter_symbol =
        ns.lookup(parameters[i].get_identifier());
      assignments.emplace_back(
        parameter_symbol.symbol_expr(), substitute(actuals[i], state));
    }
  }

  for(auto &assignment : assignments)
    assign_to(assignment.first, std::move(assignment.second), state, true);
}

/*******************************************************************\

Function: verilog_rtl_buildert::save_bindings

  Inputs:

 Outputs:

 Purpose: Saves the bindings of the symbols with the given prefix,
          i.e., the parameters and locals of a function or task.

\*******************************************************************/

verilog_rtl_buildert::saved_bindingst verilog_rtl_buildert::save_bindings(
  const statet &state,
  const std::string &prefix)
{
  saved_bindingst saved;

  auto save = [&prefix](const statet::value_mapt &src, statet::value_mapt &dest)
  {
    for(auto &entry : src)
      if(entry.first.starts_with(prefix))
        dest.insert(entry);
  };

  save(state.values, saved.values);
  save(state.blocking_values, saved.blocking_values);
  save(state.nonblocking_values, saved.nonblocking_values);

  return saved;
}

/*******************************************************************\

Function: verilog_rtl_buildert::restore_bindings

  Inputs:

 Outputs:

 Purpose: Restores the bindings of the symbols with the given prefix
          to the saved ones; bindings that have no saved counterpart
          are removed.

\*******************************************************************/

void verilog_rtl_buildert::restore_bindings(
  statet &state,
  const std::string &prefix,
  saved_bindingst saved)
{
  auto restore = [&prefix](statet::value_mapt &dest, statet::value_mapt &src)
  {
    for(auto it = dest.begin(); it != dest.end();)
    {
      if(it->first.starts_with(prefix))
        it = dest.erase(it);
      else
        ++it;
    }

    for(auto &entry : src)
      dest.insert(std::move(entry));
  };

  restore(state.values, saved.values);
  restore(state.blocking_values, saved.blocking_values);
  restore(state.nonblocking_values, saved.nonblocking_values);
}

/*******************************************************************\

Function: verilog_rtl_buildert::expand_function_call

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::expand_function_call(
  const function_call_exprt &call,
  statet &state)
{
  auto &function = to_symbol_expr(call.function());
  const symbolt &symbol = ns.lookup(function.identifier());

  if(symbol.type.id() != ID_code)
  {
    throw errort().with_location(call.source_location())
      << "function call expects function argument";
  }

  auto &code_type = to_code_type(symbol.type);

  if(code_type.return_type() == empty_typet{})
  {
    throw errort().with_location(call.source_location())
      << "function call cannot call task";
  }

  // the local symbols of the function are not part
  // of the RTL representation
  cycle_local_prefixes.insert(id2string(symbol.name) + '.');

  auto &parameters = code_type.parameters();
  auto &actuals = call.arguments();

  if(parameters.size() != actuals.size())
  {
    throw errort().with_location(call.source_location())
      << "wrong number of arguments";
  }

  // The return value is assigned to the symbol
  // with the function's name.
  const symbolt &return_symbol =
    ns.lookup(id2string(symbol.name) + "." + id2string(symbol.base_name));

  tf_framet tf_frame;
  tf_frame.return_value = return_symbol.symbol_expr();
  framest body_frames{nullptr, &tf_frame};

  // remember the guard
  auto entry_guard = state.guard;

  // The call may be nested in another call of the same function, e.g.,
  // as an argument or in a recursive call. The bindings of the
  // parameters and locals of that call are saved, and restored once
  // this call has been expanded.
  const auto prefix = id2string(symbol.name) + '.';
  auto saved = save_bindings(state, prefix);

  // do assignments to input parameters
  assign_input_parameters(parameters, actuals, state);

  // the body
  for(auto &body_statement : symbol.value.operands())
    build_statement(to_verilog_statement(body_statement), state, body_frames);

  // merge in edges from 'return' statements, if any
  for(auto &return_state : tf_frame.return_states)
  {
    statet current(state);
    merge(conjunction(return_state.guard), return_state, current, state);
  }

  // restore the guard
  state.guard = std::move(entry_guard);

  // the result is the value of the return symbol
  auto result = typecast_exprt::conditional_cast(
    substitute(return_symbol.symbol_expr(), state), call.type());

  // the values of the output parameters
  exprt::operandst output_values;
  output_values.reserve(parameters.size());

  for(std::size_t i = 0; i < parameters.size(); i++)
  {
    if(parameters[i].get_bool(ID_output))
    {
      const symbolt &parameter_symbol =
        ns.lookup(parameters[i].get_identifier());
      output_values.push_back(
        substitute(parameter_symbol.symbol_expr(), state));
    }
    else
      output_values.push_back(nil_exprt{});
  }

  restore_bindings(state, prefix, std::move(saved));

  // do assignments to output parameters
  for(std::size_t i = 0; i < parameters.size(); i++)
    if(parameters[i].get_bool(ID_output))
      assign_to(actuals[i], std::move(output_values[i]), state, true);

  return result;
}

/*******************************************************************\

Function: verilog_rtl_buildert::composed_value

  Inputs:

 Outputs:

 Purpose: Composes the value of the given symbol from the given
          slice values. Slices that are not recorded hold the
          current value of the symbol.

\*******************************************************************/

exprt verilog_rtl_buildert::composed_value(
  const statet::slice_valuest &slice_values,
  const symbol_exprt &symbol)
{
  auto whole = whole_slice(symbol);

  // the fragment boundaries
  std::set<mp_integer> cut_points;

  cut_points.insert(whole.lower);
  cut_points.insert(whole.higher + 1);

  for(auto &entry : slice_values)
  {
    cut_points.insert(entry.first.lower);
    cut_points.insert(entry.first.higher + 1);
  }

  // the fragment values, from least to most significant
  exprt::operandst fragments;

  for(auto it = cut_points.begin(); it != cut_points.end();)
  {
    auto next = std::next(it);
    if(next == cut_points.end())
      break;

    verilog_rtl_slicet fragment{*it, *next - 1};
    it = next;

    fragments.push_back(fragment_value(slice_values, fragment, symbol));
  }

  DATA_INVARIANT(!fragments.empty(), "symbol must have at least one fragment");

  if(fragments.size() == 1)
    return typecast_exprt::conditional_cast(fragments.front(), symbol.type());

  // concatenations take the most significant operand first
  std::reverse(fragments.begin(), fragments.end());

  auto width = numeric_cast_v<std::size_t>(whole.width());

  return typecast_exprt::conditional_cast(
    concatenation_exprt{std::move(fragments), unsignedbv_typet{width}},
    symbol.type());
}

/*******************************************************************\

Function: verilog_rtl_buildert::sub_slice_value

  Inputs:

 Outputs:

 Purpose: Composes the value of the given slice of the given symbol
          from the given slice values. Like composed_value, but
          restricted to the fragments within the slice.

\*******************************************************************/

exprt verilog_rtl_buildert::sub_slice_value(
  const statet::slice_valuest &slice_values,
  const verilog_rtl_slicet &slice,
  const symbol_exprt &symbol)
{
  // the fragment boundaries within the slice
  std::set<mp_integer> cut_points;

  cut_points.insert(slice.lower);
  cut_points.insert(slice.higher + 1);

  for(auto &entry : slice_values)
  {
    if(entry.first.lower > slice.lower && entry.first.lower <= slice.higher)
      cut_points.insert(entry.first.lower);
    if(entry.first.higher >= slice.lower && entry.first.higher < slice.higher)
      cut_points.insert(entry.first.higher + 1);
  }

  // the fragment values, from least to most significant
  exprt::operandst fragments;

  for(auto it = cut_points.begin(); it != cut_points.end();)
  {
    auto next = std::next(it);
    if(next == cut_points.end())
      break;

    verilog_rtl_slicet fragment{*it, *next - 1};
    it = next;

    fragments.push_back(fragment_value(slice_values, fragment, symbol));
  }

  DATA_INVARIANT(!fragments.empty(), "slice must have at least one fragment");

  auto width = numeric_cast_v<std::size_t>(slice.width());
  typet result_type =
    width == 1 ? typet{bool_typet{}} : typet{unsignedbv_typet{width}};

  if(fragments.size() == 1)
    return typecast_exprt::conditional_cast(fragments.front(), result_type);

  // The fragments may have aggregate types; the concatenation requires
  // their bit-level representation.
  for(auto &fragment : fragments)
    fragment = to_bitvector(fragment);

  // concatenations take the most significant operand first
  std::reverse(fragments.begin(), fragments.end());

  return concatenation_exprt{std::move(fragments), unsignedbv_typet{width}};
}

/*******************************************************************\

Function: verilog_rtl_buildert::extract_range

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::extract_range(
  const exprt &value,
  const verilog_rtl_slicet &from,
  const verilog_rtl_slicet &sub)
{
  PRECONDITION(from.lower <= sub.lower && sub.higher <= from.higher);

  if(sub == from)
    return value;

  // A packed struct/union/array does not have a bit-vector type; its
  // bit-level layout (1800-2017 7.2.1) is only realized by to_bitvector.
  // Select the parts of the value that hold the range, rather than
  // extracting the range from the flattening of the entire value.
  return extract_bits(
    value, sub.lower - from.lower, numeric_cast_v<std::size_t>(sub.width()));
}

/*******************************************************************\

Function: verilog_rtl_buildert::write_slice

  Inputs:

 Outputs:

 Purpose: Records the value of a slice. Any previously recorded
          overlapping slice is split so that the slices in the
          map remain pairwise disjoint.

\*******************************************************************/

void verilog_rtl_buildert::write_slice(
  statet::slice_valuest &slice_values,
  const verilog_rtl_slicet &slice,
  exprt value)
{
  for(auto it = slice_values.begin(); it != slice_values.end();)
  {
    if(it->first.overlaps(slice))
    {
      auto old_slice = it->first;
      auto old_value = it->second;
      it = slice_values.erase(it);

      // keep the part below the new slice, if any
      if(old_slice.lower < slice.lower)
      {
        verilog_rtl_slicet below{old_slice.lower, slice.lower - 1};
        slice_values.emplace(below, extract_range(old_value, old_slice, below));
      }

      // keep the part above the new slice, if any
      if(old_slice.higher > slice.higher)
      {
        verilog_rtl_slicet above{slice.higher + 1, old_slice.higher};
        slice_values.emplace(above, extract_range(old_value, old_slice, above));
      }
    }
    else
      ++it;
  }

  slice_values.emplace(slice, std::move(value));
}

/*******************************************************************\

Function: verilog_rtl_buildert::fragment_value

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::fragment_value(
  const statet::slice_valuest &slice_values,
  const verilog_rtl_slicet &fragment,
  const symbol_exprt &symbol)
{
  for(auto &entry : slice_values)
  {
    if(
      entry.first.lower <= fragment.lower &&
      fragment.higher <= entry.first.higher)
    {
      return extract_range(entry.second, entry.first, fragment);
    }
  }

  // not recorded: the fragment holds its current value
  return slice_of(symbol, fragment);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_assign(
  const verilog_assignt &assign,
  statet &state,
  bool blocking)
{
  auto rhs = substitute(assign.rhs(), state);

  // Can the rhs be simplified to a constant, for propagation?
  auto rhs_simplified = fold_and_simplify(rhs);

  if(rhs_simplified.is_constant())
    rhs = rhs_simplified;

  assign_to(assign.lhs(), std::move(rhs), state, blocking);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_compound_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_compound_assign(
  const verilog_assignt &assign,
  statet &state,
  irep_idt op_id)
{
  // turn lhs op= rhs into lhs = lhs op rhs
  auto rhs = substitute(
    binary_exprt{assign.lhs(), op_id, assign.rhs(), assign.rhs().type()},
    state);

  // Can the rhs be simplified to a constant, for propagation?
  auto rhs_simplified = fold_and_simplify(rhs);

  if(rhs_simplified.is_constant())
    rhs = rhs_simplified;

  assign_to(assign.lhs(), std::move(rhs), state, true);
}

/*******************************************************************\

Function: verilog_rtl_buildert::assign_to

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::assign_to(
  const exprt &lhs,
  exprt rhs,
  statet &state,
  bool blocking)
{
  // Assignments to reals are silently ignored.
  if(lhs.type().id() == ID_verilog_realtime)
    return;

  if(lhs.id() == ID_concatenation)
  {
    // split it up, from right to left
    mp_integer offset = 0;

    for(auto it = lhs.operands().rbegin(); it != lhs.operands().rend(); it++)
    {
      auto offset_constant = from_integer(offset, integer_typet{});
      auto width = get_width(it->type());

      exprt part;

      if(width == 1 && it->type().id() == ID_bool)
        part = extractbit_exprt{rhs, std::move(offset_constant)};
      else
      {
        part = extractbits_exprt{
          rhs,
          std::move(offset_constant),
          unsignedbv_typet{numeric_cast_v<std::size_t>(width)}};
      }

      assign_to(*it, std::move(part), state, blocking); // recursive call

      offset += width;
    }

    return;
  }

  if(auto lhs_opt = decompose_lhs(lhs, state))
  {
    auto whole = whole_slice(lhs_opt->symbol);
    auto slice = lhs_opt->slice;

    // Bits outside of the symbol are ignored (1800-2017 11.5.1).
    if(slice.lower < whole.lower || slice.higher > whole.higher)
    {
      auto clipped_lower = std::max(slice.lower, whole.lower);
      auto clipped_higher = std::min(slice.higher, whole.higher);

      if(clipped_lower > clipped_higher)
        return; // nothing to assign

      verilog_rtl_slicet clipped{clipped_lower, clipped_higher};
      rhs = extract_range(rhs, slice, clipped);
      slice = clipped;
    }

    record_assignment(
      lhs_opt->symbol, slice, std::move(rhs), state, blocking, true);
  }
  else
  {
    // Not a constant slice, e.g., an array element with a
    // non-constant index. Rewrite into an assignment to the
    // whole symbol.
    auto lowered = lower_lhs(lhs, std::move(rhs), state, blocking);
    record_assignment(
      lowered.symbol,
      whole_slice(lowered.symbol),
      std::move(lowered.value),
      state,
      blocking,
      false);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::record_assignment

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::record_assignment(
  const symbol_exprt &symbol,
  const verilog_rtl_slicet &slice,
  exprt value,
  statet &state,
  bool blocking,
  bool direct_slice)
{
  auto &identifier = symbol.identifier();

  if(blocking)
  {
    // A blocking assignment that directly targets a slice contributes
    // to the committed next state only on the bits that are not (later)
    // overwritten by a nonblocking assignment: nonblocking assignments
    // are scheduled in the NBA region, which follows the active region
    // in which blocking assignments execute (1800-2017 4.9.3). The
    // value is still visible to subsequent right-hand sides via
    // blocking_values.
    //
    // This NBA scheduling is only honoured for direct assignments. A
    // whole-symbol rewrite synthesized for a non-constant index carries
    // the old value on the bits it does not genuinely assign, so it
    // must not mask the nonblocking-scheduled bits.
    auto nb_it = state.nonblocking_values.find(identifier);

    if(!direct_slice || nb_it == state.nonblocking_values.end())
    {
      write_slice(state.values[identifier], slice, value);
    }
    else
    {
      // Write only the fragments of slice that are not covered by any
      // nonblocking assignment.
      mp_integer pos = slice.lower;

      while(pos <= slice.higher)
      {
        // find the next bit, at or above pos, covered by a nonblocking
        // assignment within slice
        mp_integer next_covered = slice.higher + 1;

        for(auto &nb_entry : nb_it->second)
        {
          auto &nb_slice = nb_entry.first;
          if(nb_slice.higher >= pos && nb_slice.lower <= slice.higher)
          {
            if(nb_slice.lower <= pos)
            {
              // pos itself is covered; skip past this slice
              pos = nb_slice.higher + 1;
              break;
            }
            else if(nb_slice.lower < next_covered)
            {
              next_covered = nb_slice.lower;
            }
          }
        }

        if(pos > slice.higher)
          break;

        if(next_covered > pos)
        {
          // [pos, next_covered - 1] is a free fragment
          verilog_rtl_slicet fragment{pos, next_covered - 1};
          write_slice(
            state.values[identifier],
            fragment,
            extract_range(value, slice, fragment));
          pos = next_covered;
        }
      }
    }

    write_slice(state.blocking_values[identifier], slice, std::move(value));
  }
  else
  {
    // A nonblocking assignment wins in the committed next state. Only
    // direct nonblocking assignments are tracked as NBA-scheduled, so
    // that they take precedence over a later direct blocking write to
    // the same bits.
    write_slice(state.values[identifier], slice, value);

    if(direct_slice)
    {
      write_slice(
        state.nonblocking_values[identifier], slice, std::move(value));
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::slice_values_of

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

const verilog_rtl_buildert::statet::slice_valuest &
verilog_rtl_buildert::slice_values_of(
  const statet::value_mapt &value_map,
  const irep_idt &identifier)
{
  static const statet::slice_valuest empty_slice_values;

  auto it = value_map.find(identifier);
  return it == value_map.end() ? empty_slice_values : it->second;
}

/*******************************************************************\

Function: verilog_rtl_buildert::covers

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_rtl_buildert::covers(
  const statet::slice_valuest &slice_values,
  const verilog_rtl_slicet &fragment)
{
  for(auto &entry : slice_values)
    if(entry.first.overlaps(fragment))
      return true;

  return false;
}

/*******************************************************************\

Function: verilog_rtl_buildert::merge_slices

  Inputs:

 Outputs:

 Purpose: Merges the slice values assigned to one identifier in the
          two branches. The slices assigned in the two branches may
          differ, and may overlap. They are split into fragments at
          the slice boundaries of both branches.

\*******************************************************************/

void verilog_rtl_buildert::merge_slices(
  const exprt &cond,
  const statet::slice_valuest &then_map,
  const statet::slice_valuest &else_map,
  const symbol_exprt &symbol_expr,
  statet::slice_valuest &dest_map)
{
  std::set<mp_integer> cut_points;

  for(auto &entry : then_map)
  {
    cut_points.insert(entry.first.lower);
    cut_points.insert(entry.first.higher + 1);
  }

  for(auto &entry : else_map)
  {
    cut_points.insert(entry.first.lower);
    cut_points.insert(entry.first.higher + 1);
  }

  for(auto it = cut_points.begin(); it != cut_points.end();)
  {
    auto next = std::next(it);
    if(next == cut_points.end())
      break;

    verilog_rtl_slicet fragment{*it, *next - 1};
    it = next;

    // only fragments that are assigned in at least one branch
    if(!covers(then_map, fragment) && !covers(else_map, fragment))
      continue;

    auto then_value = fragment_value(then_map, fragment, symbol_expr);
    auto else_value = fragment_value(else_map, fragment, symbol_expr);

    exprt merged;

    if(verilog_equal_with_ranges(then_value, else_value))
      merged = then_value;
    else
    {
      merged = if_exprt{
        cond,
        then_value,
        typecast_exprt::conditional_cast(else_value, then_value.type())};
    }

    write_slice(dest_map, fragment, std::move(merged));
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::merge_maps

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::merge_maps(
  const exprt &cond,
  const statet::value_mapt &then_map,
  const statet::value_mapt &else_map,
  statet::value_mapt &dest_map)
{
  std::set<irep_idt> identifiers;

  for(auto &entry : then_map)
    identifiers.insert(entry.first);

  for(auto &entry : else_map)
    identifiers.insert(entry.first);

  dest_map.clear();

  for(auto &identifier : identifiers)
  {
    const symbolt &symbol = ns.lookup(identifier);
    const symbol_exprt symbol_expr{identifier, symbol.type};

    merge_slices(
      cond,
      slice_values_of(then_map, identifier),
      slice_values_of(else_map, identifier),
      symbol_expr,
      dest_map[identifier]);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::merge

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::merge(
  const exprt &cond,
  const statet &then_state,
  const statet &else_state,
  statet &dest)
{
  merge_maps(cond, then_state.values, else_state.values, dest.values);

  merge_maps(
    cond,
    then_state.blocking_values,
    else_state.blocking_values,
    dest.blocking_values);

  // The nonblocking_values map is only used to detect which bits have
  // been written by a nonblocking assignment, so that a subsequent
  // blocking write does not overwrite them in the committed next state.
  // A bit written in either branch is conservatively considered written.
  merge_maps(
    cond,
    then_state.nonblocking_values,
    else_state.nonblocking_values,
    dest.nonblocking_values);
}

/*******************************************************************\

Function: verilog_rtl_buildert::is_dead

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_rtl_buildert::is_dead(const statet &state)
{
  for(auto &conjunct : state.guard)
    if(conjunct == false)
      return true;

  return false;
}

/*******************************************************************\

Function: verilog_rtl_buildert::relative_guard

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::relative_guard(
  const statet &state,
  std::size_t base_size)
{
  PRECONDITION(state.guard.size() >= base_size);

  if(is_dead(state))
    return false_exprt{};

  return conjunction(
    exprt::operandst{state.guard.begin() + base_size, state.guard.end()});
}

/*******************************************************************\

Function: verilog_rtl_buildert::merge_guards

  Inputs:

 Outputs:

 Purpose: Computes the path condition at a point where the
          given paths join, e.g., after an if statement or after
          a loop. The paths share the path condition \p base_guard
          at the point where they fork. The joined path condition is
          \p base_guard conjoined with the disjunction of the
          conditions the given paths have added since the fork.

\*******************************************************************/

void verilog_rtl_buildert::merge_guards(
  const exprt::operandst &base_guard,
  const std::vector<const statet *> &states,
  statet &dest)
{
  // base_guard may alias dest.guard
  exprt::operandst result = base_guard;
  exprt::operandst disjuncts;
  bool have_unconditional = false;

  for(auto state : states)
  {
    auto relative = relative_guard(*state, base_guard.size());

    if(relative == true)
    {
      // The paths that join are mutually exclusive, hence
      // at most one of them can be unconditional.
      DATA_INVARIANT(
        !have_unconditional, "at most one joining path is unconditional");
      have_unconditional = true;
    }
    else if(relative != false) // dead paths do not contribute
      disjuncts.push_back(std::move(relative));
  }

  if(have_unconditional)
  {
    // one of the paths is unconditional
  }
  else if(disjuncts.empty())
  {
    // all paths are dead
    result.push_back(false_exprt{});
  }
  else
  {
    // The constant folding recognises complementary disjuncts, e.g.
    // c || !c, which arise when neither branch of an if statement
    // alters the path condition.
    auto disjunction_simplified =
      fold_and_simplify(disjunction(std::move(disjuncts)), true);

    if(disjunction_simplified != true)
      result.push_back(std::move(disjunction_simplified));
  }

  dest.guard = std::move(result);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_if

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_if(
  const verilog_ift &if_statement,
  statet &state,
  const framest &frames)
{
  auto cond = typecast_exprt::conditional_cast(
    substitute(if_statement.cond(), state), bool_typet{});

  // Constant conditions do not branch; the path condition
  // of break, continue and return statements in the branch
  // that is taken becomes the path condition of the if statement.
  auto cond_simplified = fold_and_simplify(cond, true);

  if(cond_simplified == true)
  {
    build_statement(if_statement.then_case(), state, frames);
    return;
  }
  else if(cond_simplified == false)
  {
    if(if_statement.has_else_case())
      build_statement(if_statement.else_case(), state, frames);
    return;
  }

  statet then_state(state), else_state(state);

  then_state.guard.push_back(cond);
  else_state.guard.push_back(not_exprt{cond});

  build_statement(if_statement.then_case(), then_state, frames);

  if(if_statement.has_else_case())
    build_statement(if_statement.else_case(), else_state, frames);

  merge(cond, then_state, else_state, state);

  // The path condition after the if statement is the disjunction of
  // the path conditions of the two branches. These differ from the
  // path condition before the if statement when a branch is
  // terminated by break, continue or return (1800-2017 12.8), or
  // contains a nested statement that is.
  auto base_size = state.guard.size();

  if(
    then_state.guard.size() != base_size + 1 ||
    else_state.guard.size() != base_size + 1)
  {
    merge_guards(state.guard, {&then_state, &else_state}, state);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::is_check_only

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_rtl_buildert::is_check_only(const verilog_statementt &statement)
{
  if(statement.id() == ID_skip || is_check(statement.id()))
    return true;
  else if(statement.id() == ID_block)
  {
    for(auto &block_statement : to_verilog_block(statement).statements())
      if(!is_check_only(block_statement))
        return false;
    return true;
  }
  else if(statement.id() == ID_verilog_label_statement)
  {
    return is_check_only(to_verilog_label_statement(statement).statement());
  }
  else
    return false;
}

/*******************************************************************\

Function: verilog_rtl_buildert::case_comparison

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

/*******************************************************************\

Function: verilog_rtl_buildert::pattern_bits

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<std::string>
verilog_rtl_buildert::pattern_bits(const exprt &pattern)
{
  auto width_opt = verilog_bits_opt(pattern.type());

  if(!width_opt.has_value())
    return {};

  auto width = numeric_cast_v<std::size_t>(*width_opt);

  if(pattern.is_constant())
  {
    if(is_four_valued(pattern.type()))
    {
      auto &value = id2string(to_constant_expr(pattern).get_value());

      // pad from the left with '0'
      std::string result(width, '0');

      for(std::size_t bit = 0; bit < width && bit < value.size(); bit++)
        result[width - 1 - bit] = value[value.size() - 1 - bit];

      return result;
    }
    else
    {
      auto value_opt = numeric_cast<mp_integer>(pattern);
      if(!value_opt.has_value())
        return {};

      std::string result(width, '0');

      for(std::size_t bit = 0; bit < width; bit++)
        if(((*value_opt >> bit) % 2) != 0)
          result[width - 1 - bit] = '1';

      return result;
    }
  }
  else if(pattern.id() == ID_concatenation)
  {
    // most significant operand first
    std::string result;

    for(auto &op : pattern.operands())
    {
      auto op_bits = pattern_bits(op);
      if(!op_bits.has_value())
        return {};
      result += *op_bits;
    }

    // Concatenations are unsigned (1800-2017 11.8.1); the type of the
    // pattern may be wider, e.g. owing to the type of the case
    // expression, in which case the value is zero-extended.
    if(result.size() < width)
      result.insert(0, width - result.size(), '0');
    else if(result.size() > width)
      result.erase(0, result.size() - width);

    return result;
  }
  else if(pattern.id() == ID_typecast)
  {
    // The type checker gives all case expressions the max type
    // (1800-2017 12.5), which may widen the pattern.
    auto &op = to_typecast_expr(pattern).op();
    auto op_bits = pattern_bits(op);

    if(!op_bits.has_value())
      return {};

    auto bits = *op_bits;

    if(bits.size() < width)
    {
      const bool is_signed =
        op.type().id() == ID_signedbv || op.type().id() == ID_verilog_signedbv;

      char pad = '0';

      if(is_signed && !bits.empty())
      {
        // sign extension; give up on x/z sign bits
        if(bits.front() != '0' && bits.front() != '1')
          return {};
        pad = bits.front();
      }

      bits.insert(0, width - bits.size(), pad);
    }
    else if(bits.size() > width)
      bits.erase(0, bits.size() - width);

    return bits;
  }
  else
    return {};
}

/*******************************************************************\

Function: verilog_rtl_buildert::is_wildcard_bit

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_rtl_buildert::is_wildcard_bit(const irep_idt &case_type, char bit)
{
  // 1800-2017 12.5.1: the case items of a plain 'case' statement are
  // compared using 4-state equality, i.e., x and z in a case item are
  // not wildcards. Only casex and casez have wildcards: casez treats
  // z (and ?) bits in a case item as wildcards, whereas casex treats
  // x, z (and ?) bits as wildcards.
  if(case_type == ID_verilog_casex)
    return bit == 'x' || bit == 'z' || bit == '?';
  else if(case_type == ID_verilog_casez)
    return bit == 'z' || bit == '?';
  else
    return false;
}

/*******************************************************************\

Function: verilog_rtl_buildert::case_comparison

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::case_comparison(
  const irep_idt &case_type,
  const exprt &case_operand,
  const exprt &pattern)
{
  PRECONDITION(
    case_type == ID_verilog_case || case_type == ID_verilog_casex ||
    case_type == ID_verilog_casez);

  // The type checker gives the pattern the max type,
  // per 1800-2017 12.5.
  const typet &pattern_type = pattern.type();

  // We need to take care of the wildcards in the pattern, which
  // depend on the kind of the case statement.
  auto bits_opt = pattern_bits(pattern);

  if(bits_opt.has_value())
  {
    // We are using masking based on the pattern: the wildcard bits
    // are masked out, and the remaining bits are compared.
    auto &bits = *bits_opt;
    auto width = bits.size();

    mp_integer mask = 0, comparison_value = 0;
    bool wildcards = false, four_state = false;

    for(std::size_t bit = 0; bit < width; bit++)
    {
      char bit_char = bits[width - 1 - bit];

      if(is_wildcard_bit(case_type, bit_char))
        wildcards = true;
      else if(bit_char == '0' || bit_char == '1')
      {
        mask += mp_integer{1} << bit;

        if(bit_char == '1')
          comparison_value += mp_integer{1} << bit;
      }
      else
      {
        // An x or z bit that is not a wildcard: such a bit is
        // compared using 4-state equality.
        four_state = true;
      }
    }

    if(wildcards && four_state)
    {
      // The case item has both wildcard bits and x or z bits that are
      // not wildcards. The values of the transition system are
      // two-valued, and hence the x or z bits never match.
      return false_exprt{};
    }

    if(wildcards)
    {
      auto mask_type = unsignedbv_typet{width};

      auto case_operand_casted =
        typecast_exprt::conditional_cast(case_operand, mask_type);

      return equal_exprt{
        bitand_exprt{case_operand_casted, from_integer(mask, mask_type)},
        from_integer(comparison_value, mask_type)};
    }

    // No wildcards: fall through to the comparison below, which is
    // a 4-state comparison when the pattern is four-valued.
  }
  else if(is_aval_bval(pattern_type))
  {
    // We are using masking based on the pattern.
    // The aval is the comparison value, and the
    // negation of bval is the mask.
    auto pattern_aval = ::aval(pattern);
    auto pattern_bval = ::bval(pattern);

    // The wildcard bits depend on the kind of the case statement:
    // in the aval/bval encoding, a bit is x when bval=1 and aval=0,
    // and z when bval=1 and aval=1.
    exprt keep_mask;

    if(case_type == ID_verilog_casex)
    {
      // Any bit with bval=1, i.e., x or z, is a wildcard.
      keep_mask = bitnot_exprt{pattern_bval};
    }
    else if(case_type == ID_verilog_casez)
    {
      // Only z bits, i.e., bval=1 and aval=1, are wildcards.
      keep_mask = bitnot_exprt{bitand_exprt{pattern_bval, pattern_aval}};
    }
    else
    {
      // Plain case: no wildcards, compare all bits.
      keep_mask = to_bv_type(pattern_aval.type()).all_ones_expr();
    }

    auto case_operand_lowered = typecast_exprt::conditional_cast(
      case_operand, aval_bval_underlying(pattern_type));
    auto operand_aval =
      typecast_exprt{::aval(case_operand_lowered), pattern_aval.type()};
    auto operand_bval =
      typecast_exprt{::bval(case_operand_lowered), pattern_bval.type()};

    // On the compared bits, require 4-state equality, i.e., both the
    // aval and the bval have to match.
    return and_exprt{
      equal_exprt{
        bitand_exprt{operand_aval, keep_mask},
        bitand_exprt{pattern_aval, keep_mask}},
      equal_exprt{
        bitand_exprt{operand_bval, keep_mask},
        bitand_exprt{pattern_bval, keep_mask}}};
  }

  // 2-valued comparison
  exprt case_operand_casted =
    typecast_exprt::conditional_cast(case_operand, pattern_type);

  return equal_exprt{case_operand_casted, pattern};
}

/*******************************************************************\

Function: verilog_rtl_buildert::case_values

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::case_values(
  const irep_idt &case_type,
  const exprt &values,
  const exprt &case_operand,
  statet &state)
{
  if(values.id() == ID_default)
    return true_exprt{};

  exprt::operandst disjuncts;

  disjuncts.reserve(values.operands().size());

  // The patterns may refer to elaboration-time constants, e.g.
  // parameters, which are substituted so that the wildcard bits
  // of the pattern are known.
  for(auto &pattern : values.operands())
    disjuncts.push_back(
      case_comparison(case_type, case_operand, substitute(pattern, state)));

  return disjunction(disjuncts);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_case

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_case(
  const verilog_case_statement_baset &statement,
  statet &state,
  const framest &frames)
{
  if(statement.operands().size() < 1)
  {
    throw errort().with_location(statement.source_location())
      << "case statement expected to have at least one operand";
  }

  auto case_operand = substitute(statement.case_operand(), state);

  // We convert the case statement into an if-then-else chain,
  // and any 'default' becomes the final 'else'.
  std::optional<verilog_statementt> default_case;

  for(std::size_t i = 1; i < statement.operands().size(); i++)
  {
    auto &case_item = to_verilog_case_item(statement.operands()[i]);

    if(case_item.is_default())
      default_case = case_item.case_statement();
  }

  std::optional<verilog_statementt> chain = std::move(default_case);

  // Iterate over the case items in reverse to build the chain
  // inside out.
  for(std::size_t i = statement.operands().size(); i >= 2; i--)
  {
    auto &case_item = to_verilog_case_item(statement.operands()[i - 1]);

    if(case_item.is_default())
      continue;

    auto cond =
      case_values(statement.id(), case_item.case_value(), case_operand, state);

    if(chain.has_value())
    {
      chain = verilog_ift{
        std::move(cond), case_item.case_statement(), std::move(*chain)};
    }
    else
      chain = verilog_ift{std::move(cond), case_item.case_statement()};
  }

  if(chain.has_value())
    build_statement(*chain, state, frames);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_incdec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_incdec(
  const verilog_statementt &statement,
  statet &state)
{
  if(statement.operands().size() != 1)
  {
    throw errort().with_location(statement.source_location())
      << statement.id() << " expected to have one operand";
  }

  auto &op = to_unary_expr(statement).op();

  const bool increment =
    statement.id() == ID_preincrement || statement.id() == ID_postincrement;

  // Per 1800-2017 11.4.2, the increment and decrement operators
  // behave as blocking assignments.
  auto one = verilog_from_integer(1, op.type());

  exprt rhs;

  if(increment)
    rhs = plus_exprt{op, one};
  else
    rhs = minus_exprt{op, one};

  verilog_blocking_assignt assignment{op, std::move(rhs)};
  assignment.add_source_location() = statement.source_location();

  build_assign(assignment, state, true);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_for

  Inputs:

 Outputs:

 Purpose: Unrolls the loop. The loop guard must evaluate to a
          constant in every iteration.

\*******************************************************************/

void verilog_rtl_buildert::build_for(
  const verilog_fort &statement,
  statet &state,
  const framest &frames)
{
  // the initialization: assignments or declarations with values
  for(auto &init : statement.initialization())
  {
    if(
      init.id() == ID_verilog_blocking_assign ||
      init.id() == ID_verilog_non_blocking_assign)
    {
      build_statement(init, state, frames);
    }
    else if(init.id() == ID_decl)
    {
      // turn into blocking assignments
      for(auto &declarator : to_verilog_decl(init).declarators())
      {
        DATA_INVARIANT(
          declarator.value().is_not_nil(),
          "for-init declarator must have value");
        assign_to(
          declarator.symbol_expr(),
          substitute(declarator.value(), state),
          state,
          true);
      }
    }
    else
    {
      throw errort().with_location(init.source_location())
        << "unexpected initialization in for loop";
    }
  }

  // the frame for the break and continue statements of this loop
  loop_framet loop_frame;
  framest body_frames{&loop_frame, frames.tf};

  // The path condition on entry to the loop. The iterations of the
  // loop may narrow the path condition, by means of break, continue
  // and return statements (1800-2017 12.8).
  const auto entry_guard = state.guard;

  // the number of return statements seen before the loop
  const std::size_t returns_before =
    frames.tf == nullptr ? 0 : frames.tf->return_states.size();

  while(true)
  {
    loop_frame.continue_states.clear();

    // The path is dead once the loop has been left by means of
    // a break or return statement.
    if(is_dead(state))
      break;

    auto guard = fold_and_simplify(
      typecast_exprt::conditional_cast(
        substitute(statement.condition(), state), bool_typet{}),
      true);

    if(guard == false)
      break;

    if(guard != true)
    {
      throw errort().with_location(statement.condition().source_location())
        << "RTL construction failed to evaluate loop guard: `"
        << to_string(statement.condition()) << '\'';
    }

    // execute the body
    build_statement(statement.body(), state, body_frames);

    // merge in edges from 'continue' statements, if any
    if(!loop_frame.continue_states.empty())
    {
      std::vector<const statet *> joined_states{&state};

      for(auto &continue_state : loop_frame.continue_states)
      {
        statet current(state);
        merge(
          conjunction(continue_state.guard), continue_state, current, state);
        joined_states.push_back(&continue_state);
      }

      // The path condition after the body is the disjunction of the
      // path conditions of the paths that reach the end of the body.
      merge_guards(entry_guard, joined_states, state);
    }

    // execute the step statement
    build_statement(statement.inc_statement(), state, body_frames);
  }

  // Merge in edges from 'break' statements, if any. These come
  // in program order, hence process in reverse order.
  auto &break_states = loop_frame.break_states;

  for(auto state_it = break_states.rbegin(); state_it != break_states.rend();
      ++state_it)
  {
    statet current(state);
    merge(conjunction(state_it->guard), *state_it, current, state);
  }

  // The path condition after the loop is the disjunction of the path
  // conditions of the paths that leave the loop, i.e., the path on
  // which the loop guard is false and the paths through the break
  // statements. Unless the body contains a return statement, this is
  // the path condition on entry to the loop.
  if(frames.tf == nullptr || frames.tf->return_states.size() == returns_before)
  {
    state.guard = entry_guard;
  }
  else
  {
    std::vector<const statet *> exit_states{&state};

    for(auto &break_state : break_states)
      exit_states.push_back(&break_state);

    merge_guards(entry_guard, exit_states, state);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_function_call

  Inputs:

 Outputs:

 Purpose: Tasks and functions called as a statement are inlined.

\*******************************************************************/

void verilog_rtl_buildert::build_function_call(
  const verilog_function_callt &call,
  statet &state,
  const framest &frames)
{
  if(call.is_system_function_call())
  {
    // system tasks such as $display do not contribute
    // to the RTL representation
    return;
  }

  auto &function = to_symbol_expr(call.function());
  const symbolt &symbol = ns.lookup(function.identifier());

  if(symbol.type.id() != ID_code)
  {
    throw errort().with_location(call.source_location())
      << "expected function or task as first operand";
  }

  // the local symbols of the function or task are not part
  // of the RTL representation
  cycle_local_prefixes.insert(id2string(symbol.name) + '.');

  auto &code_type = to_code_type(symbol.type);
  auto &parameters = code_type.parameters();
  auto &actuals = call.arguments();

  if(parameters.size() != actuals.size())
  {
    throw errort().with_location(call.source_location())
      << "wrong number of arguments";
  }

  // the frame for the return statements of this call
  tf_framet tf_frame;
  framest body_frames{frames.loop, &tf_frame};

  // A function with a return value may be called as a statement,
  // e.g., in a cast to void (1800-2017 13.4.1). The return value is
  // assigned to the symbol with the function's name, and is discarded.
  const symbolt *return_symbol;
  if(!ns.lookup(
       id2string(symbol.name) + "." + id2string(symbol.base_name),
       return_symbol))
  {
    tf_frame.return_value = return_symbol->symbol_expr();
  }

  // remember the guard
  auto entry_guard = state.guard;

  // The call may be nested in another call of the same function or
  // task, e.g., in an argument. The bindings of the parameters and
  // locals of that call are saved, and restored once this call has
  // been expanded.
  const auto prefix = id2string(symbol.name) + '.';
  auto saved = save_bindings(state, prefix);

  // do assignments to input parameters
  assign_input_parameters(parameters, actuals, state);

  // the body
  for(auto &body_statement : symbol.value.operands())
    build_statement(to_verilog_statement(body_statement), state, body_frames);

  // merge in edges from 'return' statements, if any
  for(auto &return_state : tf_frame.return_states)
  {
    statet current(state);
    merge(conjunction(return_state.guard), return_state, current, state);
  }

  // restore the guard
  state.guard = std::move(entry_guard);

  // the values of the output parameters
  exprt::operandst output_values;
  output_values.reserve(parameters.size());

  for(std::size_t i = 0; i < parameters.size(); i++)
  {
    if(parameters[i].get_bool(ID_output))
    {
      const symbolt &parameter_symbol =
        ns.lookup(parameters[i].get_identifier());
      output_values.push_back(
        substitute(parameter_symbol.symbol_expr(), state));
    }
    else
      output_values.push_back(nil_exprt{});
  }

  restore_bindings(state, prefix, std::move(saved));

  // do assignments to output parameters
  for(std::size_t i = 0; i < parameters.size(); i++)
    if(parameters[i].get_bool(ID_output))
      assign_to(actuals[i], std::move(output_values[i]), state, true);
}

/*******************************************************************\

Function: verilog_rtl_buildert::apply_default_disable_iff

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::apply_default_disable_iff(
  exprt condition,
  bool is_sequence) const
{
  // 1800-2017 16.15: a disable iff in the assertion overrides the default
  if(
    !default_disable_iff.has_value() || condition.id() == ID_sva_disable_iff ||
    condition.id() == ID_sva_sequence_disable_iff)
  {
    return condition;
  }

  // The operand of cover sequence is a sequence, not a property.
  if(is_sequence)
  {
    return sva_sequence_disable_iff_exprt{
      *default_disable_iff, std::move(condition)};
  }
  else
    return sva_disable_iff_exprt{*default_disable_iff, std::move(condition)};
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_check

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_check(
  const verilog_assert_assume_cover_statementt &statement,
  const irep_idt &label,
  statet &state)
{
  auto kind_opt = property_kind(statement.id());
  CHECK_RETURN(kind_opt.has_value());

  auto condition = substitute(statement.condition(), state);

  // A 'default disable iff (expr)' (1800-2017 16.15) applies to all
  // concurrent assertions in the module, including procedural concurrent
  // assertions written inside an always/initial block (16.14.6). It does
  // not apply to immediate assertions.
  const bool is_concurrent_assertion =
    statement.id() == ID_verilog_assert_property ||
    statement.id() == ID_verilog_assume_property ||
    statement.id() == ID_verilog_restrict_property ||
    statement.id() == ID_verilog_cover_property ||
    statement.id() == ID_verilog_cover_sequence;

  const bool is_sequence = statement.id() == ID_verilog_cover_sequence;

  if(is_concurrent_assertion)
    condition = apply_default_disable_iff(std::move(condition), is_sequence);

  // apply the path condition, if any
  if(!state.guard.empty() && is_sequence)
  {
    // The attempt begins only when the statement is reached
    // (1800-2017 16.14.6), and the result must remain a sequence.
    condition = sva_and_exprt{
      sva_boolean_exprt{conjunction(state.guard), verilog_sva_sequence_typet{}},
      std::move(condition),
      verilog_sva_sequence_typet{}};
  }
  else if(
    !state.guard.empty() && *kind_opt == verilog_rtl_propertyt::kindt::COVER)
  {
    // A cover statement is covered only when it is reached, and hence needs
    // the conjunction instead of the implication (1800-2017 16.3, 16.14.6).
    auto guard = conjunction(state.guard);
    if(condition.type().id() == ID_verilog_sva_property)
    {
      condition = sva_and_exprt{
        std::move(guard), std::move(condition), verilog_sva_property_typet{}};
    }
    else
    {
      condition = and_exprt{
        std::move(guard),
        typecast_exprt::conditional_cast(std::move(condition), bool_typet{})};
    }
  }
  else if(!state.guard.empty())
  {
    condition = verilog_implies_exprt{
      conjunction(state.guard),
      typecast_exprt::conditional_cast(std::move(condition), bool_typet{})};
  }

  // The type checker sets the base name for labeled property
  // statements; immediate checks get the label of the enclosing
  // labeled statement, if any.
  auto property_label =
    statement.base_name().empty() ? label : statement.base_name();

  rtl.properties.emplace_back(
    *kind_opt,
    property_context,
    statement.identifier(),
    property_label,
    std::move(condition),
    statement.condition());

  rtl.properties.back().is_sequence = is_sequence;
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_statement

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_statement(
  const verilog_statementt &statement,
  statet &state,
  const framest &frames)
{
  if(statement.id() == ID_block)
  {
    for(auto &block_statement : to_verilog_block(statement).statements())
      build_statement(block_statement, state, frames);
  }
  else if(statement.id() == ID_verilog_blocking_assign)
  {
    build_assign(to_verilog_assign(statement), state, true);
  }
  else if(statement.id() == ID_verilog_blocking_assign_plus)
    build_compound_assign(to_verilog_assign(statement), state, ID_plus);
  else if(statement.id() == ID_verilog_blocking_assign_minus)
    build_compound_assign(to_verilog_assign(statement), state, ID_minus);
  else if(statement.id() == ID_verilog_blocking_assign_mult)
    build_compound_assign(to_verilog_assign(statement), state, ID_mult);
  else if(statement.id() == ID_verilog_blocking_assign_div)
    build_compound_assign(to_verilog_assign(statement), state, ID_div);
  else if(statement.id() == ID_verilog_blocking_assign_mod)
    build_compound_assign(to_verilog_assign(statement), state, ID_mod);
  else if(statement.id() == ID_verilog_blocking_assign_bitand)
    build_compound_assign(to_verilog_assign(statement), state, ID_bitand);
  else if(statement.id() == ID_verilog_blocking_assign_bitor)
    build_compound_assign(to_verilog_assign(statement), state, ID_bitor);
  else if(statement.id() == ID_verilog_blocking_assign_bitxor)
    build_compound_assign(to_verilog_assign(statement), state, ID_bitxor);
  else if(statement.id() == ID_verilog_blocking_assign_lshr)
    build_compound_assign(to_verilog_assign(statement), state, ID_verilog_lshr);
  else if(statement.id() == ID_verilog_blocking_assign_lshl)
    build_compound_assign(to_verilog_assign(statement), state, ID_verilog_lshl);
  else if(statement.id() == ID_verilog_blocking_assign_ashr)
    build_compound_assign(to_verilog_assign(statement), state, ID_verilog_ashr);
  else if(statement.id() == ID_verilog_blocking_assign_ashl)
    build_compound_assign(to_verilog_assign(statement), state, ID_verilog_ashl);
  else if(statement.id() == ID_verilog_non_blocking_assign)
  {
    build_assign(to_verilog_assign(statement), state, false);
  }
  else if(statement.id() == ID_if)
  {
    build_if(to_verilog_if(statement), state, frames);
  }
  else if(
    statement.id() == ID_verilog_case || statement.id() == ID_verilog_casex ||
    statement.id() == ID_verilog_casez)
  {
    build_case(to_verilog_case_statement_base(statement), state, frames);
  }
  else if(
    statement.id() == ID_preincrement || statement.id() == ID_predecrement ||
    statement.id() == ID_postincrement || statement.id() == ID_postdecrement)
  {
    build_incdec(statement, state);
  }
  else if(statement.id() == ID_for)
  {
    build_for(to_verilog_for(statement), state, frames);
  }
  else if(statement.id() == ID_break)
  {
    if(frames.loop == nullptr)
    {
      throw errort().with_location(statement.source_location())
        << "break outside of loop";
    }

    // record the state for the merge after the loop,
    // unless this statement is unreachable
    if(!is_dead(state))
      frames.loop->break_states.push_back(state);

    // the rest of the path is dead
    state.guard.push_back(false_exprt{});
  }
  else if(statement.id() == ID_continue)
  {
    if(frames.loop == nullptr)
    {
      throw errort().with_location(statement.source_location())
        << "continue outside of loop";
    }

    // record the state for the merge at the end of the loop body,
    // unless this statement is unreachable
    if(!is_dead(state))
      frames.loop->continue_states.push_back(state);

    // the rest of the path is dead
    state.guard.push_back(false_exprt{});
  }
  else if(statement.id() == ID_return)
  {
    if(frames.tf == nullptr)
    {
      throw errort().with_location(statement.source_location())
        << "return outside of function or task";
    }

    auto &return_statement = to_verilog_return(statement);

    if(return_statement.has_value())
    {
      if(!frames.tf->return_value.has_value())
      {
        throw errort().with_location(statement.source_location())
          << "return with value requires a function";
      }

      assign_to(
        *frames.tf->return_value,
        substitute(return_statement.value(), state),
        state,
        true);
    }

    // record the state for the merge at the end of the function or
    // task, unless this statement is unreachable
    if(!is_dead(state))
      frames.tf->return_states.push_back(state);

    // the rest of the path is dead
    state.guard.push_back(false_exprt{});
  }
  else if(statement.id() == ID_function_call)
  {
    build_function_call(to_verilog_function_call(statement), state, frames);
  }
  else if(statement.id() == ID_forever)
  {
    throw errort().with_location(statement.source_location())
      << "cannot synthesize `forever'";
  }
  else if(statement.id() == ID_dowhile)
  {
    throw errort().with_location(statement.source_location())
      << "statement `do while' is not supported by RTL construction";
  }
  else if(statement.id() == ID_procedural_continuous_assign)
  {
    // 1800-2017 10.6.1: the procedural continuous assignment "assign
    // lhs = rhs;" is deprecated. Inside a function or task body it is
    // evaluated once, so we may approximate it by a blocking assignment.
    // In a module-level procedural block its continuous semantics (and the
    // matching 'deassign') are not supported, so we keep the error there.
    if(frames.tf == nullptr)
    {
      throw errort().with_location(statement.source_location())
        << "synthesis of procedural continuous assignment not supported";
    }

    for(auto &assignment : statement.operands())
    {
      auto &equal = to_binary_expr(assignment);
      verilog_blocking_assignt blocking_assign{equal.lhs(), equal.rhs()};
      blocking_assign.add_source_location() = assignment.source_location();
      build_assign(blocking_assign, state, true);
    }
  }
  else if(statement.id() == ID_verilog_expect_property)
  {
    throw errort().with_location(statement.source_location())
      << "synthesis of expect property not supported";
  }
  else if(statement.id() == ID_delay)
  {
    // the delay is ignored
    build_statement(to_verilog_delay(statement).body(), state, frames);
  }
  else if(statement.id() == ID_decl)
  {
    // Block-level declarations do not contribute statements to the
    // RTL representation; the values of declarators yield the
    // initial state. The declared variables are recorded.
    auto &decl = to_verilog_decl(statement);
    auto decl_class = decl.get_class();

    if(
      decl_class != ID_function && decl_class != ID_task &&
      decl_class != ID_typedef)
    {
      for(auto &declarator : decl.declarators())
      {
        auto lhs = declarator.symbol_expr();
        record_variable(lhs.identifier());

        // The initializer of an automatic variable is evaluated each
        // time the block is entered, i.e., it is a blocking assignment
        // at the point of declaration (IEEE 1800-2017 6.21, 10.5).
        if(decl.is_automatic() && declarator.has_value())
        {
          verilog_blocking_assignt assign{lhs, declarator.value()};
          assign.add_source_location() = declarator.source_location();
          build_assign(assign, state, true);
          continue;
        }

        // A static variable declared inside a procedural block with an
        // initializer yields an initial value, exactly like a
        // module-level variable with an initializer. Per IEEE
        // 1800-2017 6.21 and 10.5 the declaration assignment is
        // performed once, before any procedure starts.
        if(declarator.has_value())
        {
          // Assignments to reals are silently ignored.
          if(lhs.type().id() == ID_verilog_realtime)
            continue;

          // A read of a variable yields the value before the initial
          // state.
          auto old_auxiliary_wires_enabled = auxiliary_wires_enabled;
          auxiliary_wires_enabled = false;

          statet init_state;
          write_slice(
            rtl.initial_values[lhs.identifier()],
            whole_slice(lhs),
            substitute(declarator.value(), init_state));

          auxiliary_wires_enabled = old_auxiliary_wires_enabled;
        }
      }
    }
  }
  else if(statement.id() == ID_verilog_label_statement)
  {
    auto &label_statement = to_verilog_label_statement(statement);
    auto &sub_statement = label_statement.statement();

    // the label is passed on to assert/assume/cover statements
    if(is_check(sub_statement.id()))
    {
      build_check(
        to_verilog_assert_assume_cover_statement(sub_statement),
        label_statement.label(),
        state);
    }
    else
      build_statement(sub_statement, state, frames);
  }
  else if(is_check(statement.id()))
  {
    build_check(
      to_verilog_assert_assume_cover_statement(statement), irep_idt{}, state);
  }
  else if(statement.id() == ID_skip)
  {
    // ignore
  }
  else
  {
    throw errort().with_location(statement.source_location())
      << "statement `" << statement.id()
      << "' is not supported by RTL construction";
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::commit

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::commit(
  const statet &state,
  kindt kind,
  const source_locationt &source_location)
{
  for(auto &value_entry : state.values)
  {
    auto &identifier = value_entry.first;

    // function and task locals are not part of the RTL representation
    if(is_cycle_local(identifier))
      continue;

    // Variables declared with the Verilog 'integer' type are idiomatically
    // used as loop counters and combinational scratch. They are effectively
    // a fresh temporary in each always/initial block, so the same counter
    // may legitimately be assigned by more than one block (e.g. a shared
    // 'for' loop index). Exempt them from the multiple-driver check, which
    // would otherwise flag the reuse as a spurious driver conflict. The
    // driver is still recorded, so a singly-driven 'integer' net (e.g.
    // 'wire integer') keeps its definition. This mirrors verilog_synthesist,
    // which excludes 'integer'-typed symbols from its driver-conflict
    // tracking.
    const symbolt *symbol_ptr;
    bool is_integer = !ns.lookup(identifier, symbol_ptr) &&
                      symbol_ptr->type.get(ID_C_verilog_type) == ID_integer;

    auto &slice_map = rtl.identifier_map[identifier];

    for(auto &slice_entry : value_entry.second)
    {
      auto &slice = slice_entry.first;

      if(!is_integer)
      {
        for(auto &existing : slice_map)
        {
          if(existing.first.overlaps(slice))
          {
            throw errort().with_location(source_location)
              << "`" << identifier << "' has multiple drivers";
          }
        }
      }

      slice_map.emplace(
        slice, verilog_rtl_definitiont{kind, slice_entry.second});
    }
  }
}

/// the union of the given slices, as sorted and disjoint slices
static std::vector<verilog_rtl_slicet>
union_of_slices(std::vector<verilog_rtl_slicet> slices)
{
  std::sort(slices.begin(), slices.end());

  std::vector<verilog_rtl_slicet> result;

  for(auto &slice : slices)
  {
    if(!result.empty() && slice.lower <= result.back().higher + 1)
      result.back().higher = std::max(result.back().higher, slice.higher);
    else
      result.push_back(std::move(slice));
  }

  return result;
}

/*******************************************************************\

Function: verilog_rtl_buildert::mark_self_dependent_wires

  Inputs:

 Outputs:

 Purpose: A wire slice depends on itself if its value reads a bit of
          the slice, or a bit of another slice of the same wire that
          in turn depends on it. For each such slice, the slices whose
          reads close the cycle are recorded; these are the slices in
          the same strongly connected component of the dependency
          graph. Reads of these are later treated as non-determinism.
          Reads of slices that do not lead back to the slice are
          kept as they are, since these are defined separately.

\*******************************************************************/

void verilog_rtl_buildert::mark_self_dependent_wires()
{
  // For each variable, the auxiliary wires that read it, directly or via
  // further auxiliary wires, in the order of creation. The value of an
  // auxiliary wire only refers to wires that have been created before it.
  std::map<irep_idt, std::set<irep_idt>> variables_read;
  std::map<irep_idt, std::vector<irep_idt>> readers;

  std::map<irep_idt, std::size_t> creation_order;

  for(auto &auxiliary_wire : auxiliary_wires)
  {
    creation_order.emplace(auxiliary_wire, creation_order.size());

    auto &dest = variables_read[auxiliary_wire];

    for(auto &identifier :
        find_symbol_identifiers(auxiliary_wire_value(auxiliary_wire)))
    {
      auto read_it = variables_read.find(identifier);
      if(read_it != variables_read.end())
        dest.insert(read_it->second.begin(), read_it->second.end());
      else if(rtl.identifier_map.find(identifier) != rtl.identifier_map.end())
        dest.insert(identifier);
    }

    for(auto &identifier : dest)
      readers[identifier].push_back(auxiliary_wire);
  }

  // copies of auxiliary wires are added to the map while iterating, which
  // does not invalidate the iterators
  for(auto &identifier_entry : rtl.identifier_map)
  {
    auto &identifier = identifier_entry.first;
    auto &slice_map = identifier_entry.second;

    // only wires are affected
    if(!slice_map.begin()->second.is_wire())
      continue;

    // auxiliary wires do not read themselves
    if(auxiliary_symbols.has_symbol(identifier))
      continue;

    const symbolt *symbol;
    if(ns.lookup(identifier, symbol))
      continue;

    auto whole = whole_slice(symbol_exprt{identifier, symbol->type});

    // the bits of the wire that are read by the auxiliary wires
    auxiliary_readst auxiliary_reads;
    auto readers_it = readers.find(identifier);

    if(readers_it != readers.end())
    {
      for(auto &auxiliary_wire : readers_it->second)
      {
        std::vector<verilog_rtl_slicet> reads;
        collect_reads(
          auxiliary_wire_value(auxiliary_wire),
          identifier,
          whole,
          reads,
          auxiliary_reads);
        auxiliary_reads.emplace(
          auxiliary_wire, union_of_slices(std::move(reads)));
      }
    }

    // The dependency graph: the slices that a slice reads. The reads
    // are collected once per definition, and then matched against the
    // defined slices.
    using slice_ptrt = const verilog_rtl_slicet *;
    std::map<slice_ptrt, std::vector<slice_ptrt>> successors;

    for(auto &entry : slice_map)
    {
      std::vector<verilog_rtl_slicet> reads;
      collect_reads(
        entry.second.value, identifier, whole, reads, auxiliary_reads);

      auto &dest = successors[&entry.first];

      for(auto &other : slice_map)
        for(auto &read : reads)
          if(read.overlaps(other.first))
          {
            dest.push_back(&other.first);
            break;
          }
    }

    // the slices reachable from a slice
    auto reachable = [&successors](slice_ptrt from)
    {
      std::set<slice_ptrt> result;
      std::vector<slice_ptrt> stack = {from};

      while(!stack.empty())
      {
        auto *slice = stack.back();
        stack.pop_back();

        for(auto *successor : successors[slice])
          if(result.insert(successor).second)
            stack.push_back(successor);
      }

      return result;
    };

    std::map<slice_ptrt, std::set<slice_ptrt>> reachable_map;

    for(auto &entry : slice_map)
      reachable_map[&entry.first] = reachable(&entry.first);

    // A slice depends on itself if it can reach itself. The slices in
    // the cycle are those that it reaches and that reach it.
    for(auto &entry : slice_map)
    {
      auto &from_slice = reachable_map[&entry.first];

      if(from_slice.find(&entry.first) == from_slice.end())
        continue; // not self-dependent

      for(auto *other : from_slice)
      {
        auto &from_other = reachable_map[other];
        if(from_other.find(&entry.first) != from_other.end())
          entry.second.cyclic_slices.push_back(*other);
      }
    }

    if(!auxiliary_reads.empty())
    {
      copy_cyclic_auxiliary_wires(
        *symbol, slice_map, auxiliary_reads, creation_order);
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::auxiliary_wire_value

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

const exprt &
verilog_rtl_buildert::auxiliary_wire_value(const irep_idt &auxiliary_wire) const
{
  return rtl.identifier_map.at(auxiliary_wire).begin()->second.value;
}

/*******************************************************************\

Function: verilog_rtl_buildert::copy_cyclic_auxiliary_wires

  Inputs:

 Outputs:

 Purpose: The value of a variable that is assigned by a combinational
          process may read that variable, e.g., q = q + 1. Such a
          read is non-determinism (see mark_self_dependent_wires),
          also when it is in the value of an auxiliary wire that the
          definition of the variable refers to. The auxiliary wire
          cannot be changed, as it yields the value of the variable
          for the other definitions that refer to it. Copies of the
          auxiliary wires that read a cyclic slice are made for the
          slices in the cycle. Replacing the auxiliary wires by their
          values instead would undo the sharing, which makes the
          definition grow exponentially.

\*******************************************************************/

void verilog_rtl_buildert::copy_cyclic_auxiliary_wires(
  const symbolt &symbol,
  verilog_rtlt::slice_mapt &slice_map,
  const auxiliary_readst &auxiliary_reads,
  const std::map<irep_idt, std::size_t> &creation_order)
{
  // the slices of the variable that are in the same cycle share the copies
  std::map<std::set<verilog_rtl_slicet>, std::vector<verilog_rtl_definitiont *>>
    cycles;

  for(auto &slice_entry : slice_map)
  {
    auto &cyclic_slices = slice_entry.second.cyclic_slices;

    if(!cyclic_slices.empty())
    {
      cycles[{cyclic_slices.begin(), cyclic_slices.end()}].push_back(
        &slice_entry.second);
    }
  }

  if(cycles.empty())
    return;

  for(auto &[cyclic_slices, definitions] : cycles)
  {
    // the auxiliary wires that read a slice in the cycle, and that the
    // definitions of these slices refer to
    std::map<std::size_t, irep_idt> to_copy;
    std::vector<const exprt *> worklist;

    for(auto definition : definitions)
      worklist.push_back(&definition->value);

    while(!worklist.empty())
    {
      auto &value = *worklist.back();
      worklist.pop_back();

      for(auto &identifier : find_symbol_identifiers(value))
      {
        auto reads_it = auxiliary_reads.find(identifier);

        if(reads_it == auxiliary_reads.end())
          continue;

        bool reads_cycle = std::any_of(
          reads_it->second.begin(),
          reads_it->second.end(),
          [&cyclic_slices = cyclic_slices](const verilog_rtl_slicet &read)
          {
            return std::any_of(
              cyclic_slices.begin(),
              cyclic_slices.end(),
              [&read](const verilog_rtl_slicet &slice)
              { return read.overlaps(slice); });
          });

        if(
          reads_cycle &&
          to_copy.emplace(creation_order.at(identifier), identifier).second)
        {
          worklist.push_back(&auxiliary_wire_value(identifier));
        }
      }
    }

    // in the order of creation, so that the wires that a copy refers to
    // have been copied already
    replace_symbolt copies;

    for(auto &[_, original] : to_copy)
    {
      exprt value = auxiliary_wire_value(original);
      const auto type = value.type();
      copies.replace(value);

      auto copy = auxiliary_wire(symbol, std::move(value));

      auto &definition =
        rtl.identifier_map.at(copy.identifier()).begin()->second;
      definition.cyclic_identifier = symbol.name;
      definition.cyclic_slices = {cyclic_slices.begin(), cyclic_slices.end()};

      copies.insert(symbol_exprt{original, type}, copy);
    }

    for(auto definition : definitions)
      copies.replace(definition->value);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::remove_unused_auxiliary_wires

  Inputs:

 Outputs:

 Purpose: An auxiliary wire is unused when the value that refers to it
          has been overwritten, or when the definitions refer to a
          copy instead. It would still be converted.

\*******************************************************************/

void verilog_rtl_buildert::remove_unused_auxiliary_wires()
{
  if(auxiliary_wires.empty())
    return;

  std::set<irep_idt> used;

  auto use = [&used](const exprt &expr)
  {
    for(auto &identifier : find_symbol_identifiers(expr))
      used.insert(identifier);
  };

  for(auto &identifier_entry : rtl.identifier_map)
  {
    if(!auxiliary_symbols.has_symbol(identifier_entry.first))
    {
      for(auto &slice_entry : identifier_entry.second)
        use(slice_entry.second.value);
    }
  }

  for(auto &initial_entry : rtl.initial_values)
    for(auto &slice_entry : initial_entry.second)
      use(slice_entry.second);

  for(auto &constraint : rtl.constraints)
    use(constraint);

  for(auto &property : rtl.properties)
    use(property.condition);

  // an auxiliary wire is referred to by later ones only
  for(auto it = auxiliary_wires.rbegin(); it != auxiliary_wires.rend(); ++it)
  {
    if(used.find(*it) != used.end())
      use(auxiliary_wire_value(*it));
    else
    {
      rtl.identifier_map.erase(*it);
      auxiliary_symbols.remove(*it);
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::collect_reads

  Inputs:

 Outputs:

 Purpose: Collects the slices of the given identifier that the given
          expression reads. Selects with constant indices are
          resolved to the bits they read; any other read of the
          identifier is assumed to read all of its bits.

\*******************************************************************/

void verilog_rtl_buildert::collect_reads(
  const exprt &expr,
  const irep_idt &identifier,
  const verilog_rtl_slicet &whole,
  std::vector<verilog_rtl_slicet> &dest,
  const auxiliary_readst &auxiliary_reads)
{
  // yields true iff the given symbol is an auxiliary wire with reads
  auto read_auxiliary = [&dest, &auxiliary_reads](const irep_idt &symbol)
  {
    auto reads_it = auxiliary_reads.find(symbol);

    if(reads_it == auxiliary_reads.end())
      return false;

    dest.insert(dest.end(), reads_it->second.begin(), reads_it->second.end());
    return true;
  };

  if(
    expr.id() == ID_symbol || expr.id() == ID_verilog_bit_select ||
    expr.id() == ID_verilog_non_indexed_part_select ||
    expr.id() == ID_verilog_indexed_part_select_plus ||
    expr.id() == ID_verilog_indexed_part_select_minus ||
    expr.id() == ID_member || expr.id() == ID_typecast)
  {
    std::optional<lhst> read_opt;

    // Out-of-range constant indices are errors for lvalues, but yield
    // 'x' when reading (1800-2017 11.5.1); such reads are unresolved.
    try
    {
      read_opt = decompose(
        expr, [this](const exprt &index) { return constant_index(index); });
    }
    catch(const errort &)
    {
    }

    // When the select is resolved, all indices are constants, and
    // hence the only symbol that is read is the base symbol.
    if(read_opt.has_value())
    {
      if(read_opt->symbol.identifier() == identifier)
      {
        // clip to the width of the identifier
        auto lower = std::max(read_opt->slice.lower, whole.lower);
        auto higher = std::min(read_opt->slice.higher, whole.higher);
        if(lower <= higher)
          dest.emplace_back(lower, higher);
      }
      else
        read_auxiliary(read_opt->symbol.identifier());

      return;
    }
  }

  // Unresolved: any read of the identifier reads all of its bits.
  if(expr.id() == ID_symbol)
  {
    if(to_symbol_expr(expr).identifier() == identifier)
      dest.push_back(whole);
    else
      read_auxiliary(to_symbol_expr(expr).identifier());
    return;
  }

  for(auto &op : expr.operands())
    collect_reads(op, identifier, whole, dest, auxiliary_reads);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_always

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_always(const verilog_always_baset &always)
{
  const verilog_statementt *body = &always.statement();
  bool clocked = false;

  if(always.id() == ID_verilog_always_latch)
  {
    throw errort().with_location(always.source_location())
      << "always_latch is not supported by RTL construction";
  }

  if(body->id() == ID_event_guard)
  {
    auto &event_guard = to_verilog_event_guard(*body);
    auto &guard = event_guard.guard();

    for(auto &op : guard.operands())
      if(op.id() == ID_verilog_event_iff)
        throw errort().with_location(op.source_location())
          << "conditional event controls are not supported by RTL "
             "construction";

    // Any edge in the guard makes this a clocked process. The clock is
    // abstracted: a clocked process takes one step per transition of
    // the model, whatever the clock signal and the kind of edge. An
    // edge event (1800-2017 9.4.2) is hence treated like a posedge or
    // a negedge event, and an edge process does not run at twice the
    // rate of a posedge process that uses the same signal.
    auto is_edge = [](const exprt &expr)
    {
      return expr.id() == ID_posedge || expr.id() == ID_negedge ||
             expr.id() == ID_verilog_edge;
    };

    if(is_edge(guard))
      clocked = true;
    else
    {
      for(auto &op : guard.operands())
        if(is_edge(op))
          clocked = true;
    }

    body = &event_guard.body();
  }
  else if(always.id() == ID_verilog_always)
  {
    // Guard-less always constructs are only supported when they
    // consist of checks only, e.g. always assert(...), which are
    // recorded as properties.
    if(!is_check_only(*body))
    {
      throw errort().with_location(always.source_location())
        << "assignment in 'always' context without event guard";
    }
  }

  statet state;

  auto old_context = property_context;
  property_context = verilog_rtl_propertyt::contextt::ALWAYS;

  build_statement(*body, state, framest{});

  property_context = old_context;

  commit(
    state,
    clocked ? kindt::STATE_HOLDING : kindt::WIRE,
    always.source_location());
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_continuous_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_continuous_assign(
  const verilog_continuous_assignt &module_item)
{
  for(auto &assignment : module_item.operands())
  {
    auto &equal_expr = to_equal_expr(assignment);

    statet state;

    assign_to(
      equal_expr.lhs(), substitute(equal_expr.rhs(), state), state, false);

    commit(state, kindt::WIRE, module_item.source_location());
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::supply_value

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_rtl_buildert::supply_value(
  const irep_idt &decl_class,
  const typet &type)
{
  if(type.id() == ID_array)
  {
    auto &array_type = to_array_type(type);
    auto element = supply_value(decl_class, array_type.element_type());
    return array_of_exprt{std::move(element), array_type};
  }
  else if(type.id() == ID_unsignedbv || type.id() == ID_verilog_unsignedbv)
  {
    if(decl_class == ID_supply0)
      return verilog_from_integer(0, type);
    else
      return verilog_from_integer(
        power(2, to_bitvector_type(type).get_width()) - 1, type);
  }
  else if(type.id() == ID_signedbv || type.id() == ID_verilog_signedbv)
  {
    if(decl_class == ID_supply0)
      return verilog_from_integer(0, type);
    else
      return verilog_from_integer(-1, type);
  }
  else if(type.id() == ID_bool)
  {
    if(decl_class == ID_supply0)
      return false_exprt{};
    else
      return true_exprt{};
  }
  else
  {
    throw errort() << decl_class << " for unexpected type";
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_module_item_decl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_module_item_decl(
  const verilog_declt &module_item)
{
  auto decl_class = module_item.get_class();

  // Function and task declarations are inlined at their call sites.
  // Type declarations do not contribute to the RTL representation.
  if(
    decl_class == ID_function || decl_class == ID_task ||
    decl_class == ID_typedef)
  {
    return;
  }

  // supply0 and supply1 nets are wired to a constant
  if(decl_class == ID_supply0 || decl_class == ID_supply1)
  {
    for(auto &declarator : module_item.declarators())
    {
      DATA_INVARIANT(declarator.id() == ID_declarator, "must have declarator");

      auto lhs = declarator.symbol_expr();
      const symbolt &symbol = ns.lookup(lhs.identifier());

      if(!symbol.is_lvalue)
      {
        auto value = supply_value(decl_class, lhs.type());
        statet state;
        assign_to(lhs, std::move(value), state, false);
        commit(state, kindt::WIRE, declarator.source_location());
      }
    }
  }

  // tri0 and tri1 nets are pulled to a constant when they are not driven
  if(decl_class == ID_tri0 || decl_class == ID_tri1)
  {
    for(auto &declarator : module_item.declarators())
    {
      auto identifier = declarator.symbol_expr().identifier();

      if(!ns.lookup(identifier).is_lvalue)
        pull_nets.emplace(identifier, decl_class == ID_tri1);
    }
  }

  for(auto &declarator : module_item.declarators())
  {
    DATA_INVARIANT(declarator.id() == ID_declarator, "must have declarator");

    record_variable(declarator.symbol_expr().identifier());

    if(declarator.has_value())
    {
      auto lhs = declarator.symbol_expr();

      // Assignments to reals are silently ignored.
      if(lhs.type().id() == ID_verilog_realtime)
        continue;

      const symbolt &symbol = ns.lookup(lhs.identifier());

      if(!symbol.is_lvalue)
      {
        // a net declaration with a value is a continuous assignment
        statet state;
        assign_to(lhs, substitute(declarator.value(), state), state, false);
        commit(state, kindt::WIRE, declarator.source_location());
      }
      else
      {
        // A variable declaration with a value yields an initial value.
        // A read of a variable yields the value before the initial
        // state.
        auto old_auxiliary_wires_enabled = auxiliary_wires_enabled;
        auxiliary_wires_enabled = false;

        statet state;
        write_slice(
          rtl.initial_values[lhs.identifier()],
          whole_slice(lhs),
          substitute(declarator.value(), state));

        auxiliary_wires_enabled = old_auxiliary_wires_enabled;
      }
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::force_interface_port_connections

  Inputs:

 Outputs:

 Purpose: The members equated by an interface port connection are
          the same variable. A member that is not assigned in the
          module hierarchy holds its value, unless it is equated
          to a member that is assigned, forced, or is a net; it is
          then driven by the connection, and is marked as forced,
          so that it becomes a wire. The connections may be
          chained, e.g., when a module passes on an interface port
          to a submodule, which requires a fixed point.

\*******************************************************************/

void verilog_rtl_buildert::force_interface_port_connections()
{
  // the members that are driven by way of a connection
  std::set<irep_idt> driven;

  auto is_driven = [this, &driven](const irep_idt &identifier)
  {
    if(driven.find(identifier) != driven.end())
      return true;

    if(rtl.identifier_map.find(identifier) != rtl.identifier_map.end())
      return true;

    if(rtl.forced.find(identifier) != rtl.forced.end())
      return true;

    const symbolt *symbol;
    if(ns.lookup(identifier, symbol))
      return false;

    // nets and inputs do not hold their value
    return !symbol->is_lvalue;
  };

  bool progress = true;

  while(progress)
  {
    progress = false;

    for(auto &connection : interface_port_connections)
    {
      bool first_driven = is_driven(connection.first);
      bool second_driven = is_driven(connection.second);

      if(first_driven && !second_driven)
      {
        driven.insert(connection.second);
        progress = true;
      }
      else if(second_driven && !first_driven)
      {
        driven.insert(connection.first);
        progress = true;
      }
    }
  }

  // Variables that are driven by way of a connection must not
  // hold their value.
  for(auto &identifier : driven)
    if(rtl.variables.find(identifier) != rtl.variables.end())
      rtl.forced.insert(identifier);
}

/// Is the given type a vector of bits?
static bool is_vector_type(const typet &type)
{
  auto &id = type.id();
  return id == ID_bool || id == ID_unsignedbv || id == ID_signedbv ||
         id == ID_verilog_unsignedbv || id == ID_verilog_signedbv;
}

/// Is the given expression a vector of bits, or a concatenation of
/// these? When two such expressions are equal, their bits are equal by
/// position. This is not the case for arrays, whose elements are equal
/// by index, irrespective of the index ranges.
static bool is_vector(const exprt &expr)
{
  if(expr.id() == ID_concatenation)
  {
    return std::all_of(
      expr.operands().begin(), expr.operands().end(), is_vector);
  }
  else
    return is_vector_type(expr.type());
}

/*******************************************************************\

Function: verilog_rtl_buildert::selects_in_range

  Inputs:

 Outputs:

 Purpose: false if a bit select in the given lvalue has a constant
          index that is outside of the range of what it selects from.
          Writing to such an element performs no operation
          (1800-2017 7.4.6).

\*******************************************************************/

bool verilog_rtl_buildert::selects_in_range(const exprt &lvalue) const
{
  if(lvalue.id() == ID_verilog_bit_select)
  {
    auto &bit_select = to_verilog_bit_select_expr(lvalue);
    auto &src_type = bit_select.src().type();
    auto index_opt = constant_index(bit_select.index());

    if(index_opt.has_value())
    {
      std::optional<mp_integer> offset, size;

      if(src_type.id() == ID_array)
      {
        auto &array_type = to_verilog_array_type(src_type);
        offset = array_type.offset();
        size = array_type.size_int();
      }
      else if(src_type.id() != ID_bool && is_vector_type(src_type))
      {
        offset = to_verilog_vector_type(src_type).offset();
        size = verilog_bits(src_type);
      }

      if(
        offset.has_value() &&
        (*index_opt < *offset || *index_opt >= *offset + *size))
      {
        return false;
      }
    }

    return selects_in_range(bit_select.src());
  }
  else if(
    lvalue.id() == ID_verilog_non_indexed_part_select ||
    lvalue.id() == ID_verilog_indexed_part_select_plus ||
    lvalue.id() == ID_verilog_indexed_part_select_minus ||
    lvalue.id() == ID_member || lvalue.id() == ID_typecast ||
    lvalue.id() == ID_extractbit)
  {
    return selects_in_range(to_multi_ary_expr(lvalue).op0());
  }
  else
    return true;
}

/*******************************************************************\

Function: verilog_rtl_buildert::lvalue_slices

  Inputs:

 Outputs:

 Purpose: Collects the slices that the given lvalue denotes, most
          significant first. A select with an index that is not a
          constant, or that is out of range, yields what it selects
          from, and clears the exact flag. A bit select with a constant
          index that is out of range of what it selects from denotes
          no bits.

\*******************************************************************/

bool verilog_rtl_buildert::lvalue_slices(
  const exprt &lvalue,
  std::vector<lhst> &dest,
  bool &exact)
{
  if(lvalue.id() == ID_concatenation)
  {
    for(auto &op : lvalue.operands())
      if(!lvalue_slices(op, dest, exact))
        return false;

    return true;
  }
  else if(lvalue.id() == ID_symbol)
  {
    auto &symbol_expr = to_symbol_expr(lvalue);
    dest.emplace_back(symbol_expr, whole_slice(symbol_expr));
    return true;
  }
  else if(
    lvalue.id() == ID_typecast &&
    verilog_bits_opt(lvalue.type()) ==
      verilog_bits_opt(to_typecast_expr(lvalue).op().type()) &&
    is_vector_type(lvalue.type()) &&
    is_vector_type(to_typecast_expr(lvalue).op().type()))
  {
    // reinterprets the bits, e.g., an implicit cast to a signed type
    return lvalue_slices(to_typecast_expr(lvalue).op(), dest, exact);
  }
  else if(lvalue.id() == ID_extractbit)
  {
    // e.g., a vector connected to a scalar terminal of a gate, which
    // the type checker narrows to its least significant bit
    auto &extractbit = to_extractbit_expr(lvalue);
    std::vector<lhst> src_slices;
    bool src_exact = true;

    if(!lvalue_slices(extractbit.src(), src_slices, src_exact))
      return false;

    auto index_opt = constant_index(extractbit.index());

    if(src_exact && index_opt.has_value() && *index_opt >= 0)
    {
      // the slices are most significant first
      mp_integer offset = *index_opt;

      for(auto it = src_slices.rbegin(); it != src_slices.rend(); it++)
      {
        if(offset < it->slice.width())
        {
          auto bit = it->slice.lower + offset;
          dest.emplace_back(it->symbol, verilog_rtl_slicet{bit, bit});
          return true;
        }

        offset -= it->slice.width();
      }

      return true; // no bit is selected
    }

    // any of the bits that are selected from
    exact = false;
    dest.insert(dest.end(), src_slices.begin(), src_slices.end());
    return true;
  }
  else if(
    lvalue.id() == ID_verilog_bit_select ||
    lvalue.id() == ID_verilog_non_indexed_part_select ||
    lvalue.id() == ID_verilog_indexed_part_select_plus ||
    lvalue.id() == ID_verilog_indexed_part_select_minus ||
    lvalue.id() == ID_member || lvalue.id() == ID_typecast)
  {
    // The flattened slice of a select of an element that does not exist
    // may lie within the symbol, e.g., t[0][2] for t[0:1][0:1].
    if(!selects_in_range(lvalue))
      return true;

    auto &op = to_multi_ary_expr(lvalue).op0();
    std::optional<lhst> lhs_opt;

    // a typecast that changes the number of bits does not denote a slice
    if(
      lvalue.id() != ID_typecast ||
      verilog_bits_opt(lvalue.type()) == verilog_bits_opt(op.type()))
    {
      // decompose throws for an index of a packed array that is out of
      // range. The type checker has accepted the lvalue already, and this
      // is an analysis of the drivers only: such a select is handled
      // below like one with an index that is not a constant, i.e., all
      // bits that it selects from count as driven.
      try
      {
        lhs_opt = decompose(
          lvalue, [this](const exprt &index) { return constant_index(index); });
      }
      catch(const errort &)
      {
      }
    }

    if(lhs_opt.has_value())
    {
      auto whole = whole_slice(lhs_opt->symbol);

      if(
        whole.lower <= lhs_opt->slice.lower &&
        lhs_opt->slice.higher <= whole.higher)
      {
        dest.push_back(std::move(*lhs_opt));
        return true;
      }
    }

    // any of the bits that are selected from
    exact = false;
    return lvalue_slices(op, dest, exact);
  }
  else
    return false; // not an lvalue
}

/*******************************************************************\

Function: verilog_rtl_buildert::pull_undriven_nets

  Inputs:

 Outputs:

 Purpose: The bits of a tri0 or tri1 net that have no driver are 0 or
          1, respectively (1800-2017 6.6.5). The net bits on the two
          sides of a port connection are one net (1800-2017 23.3.3.7):
          a driver of one of them drives the other, and the bit is
          pulled if one of them is a bit of a tri0 or tri1 net. The
          bits of the tri0 and tri1 nets that have no driver are
          defined to be the pull value. The bits that connect a tri0
          net and a tri1 net remain unconstrained (Table 23-1 gives
          the type of the external net), and so do the bits of a
          connection that we do not follow bit by bit, e.g., one of
          arrays or one that extends or truncates.

\*******************************************************************/

void verilog_rtl_buildert::pull_undriven_nets()
{
  if(pull_nets.empty())
    return;

  // Only the nets that port connections link to a tri0 or tri1 net can
  // affect which bits of these are driven; the bits of the other nets
  // are not tracked.
  std::set<irep_idt> relevant;
  {
    std::map<irep_idt, std::vector<irep_idt>> neighbours;

    for(auto &port_connection : port_connections)
    {
      const irep_idt port_identifier = port_connection.first.identifier();
      for(auto &identifier : find_symbol_identifiers(port_connection.second))
      {
        neighbours[port_identifier].push_back(identifier);
        neighbours[identifier].push_back(port_identifier);
      }
    }

    std::vector<irep_idt> stack;
    for(auto &pull_net : pull_nets)
      stack.push_back(pull_net.first);

    while(!stack.empty())
    {
      auto identifier = stack.back();
      stack.pop_back();
      if(!relevant.insert(identifier).second)
        continue;
      auto it = neighbours.find(identifier);
      if(it != neighbours.end())
        stack.insert(stack.end(), it->second.begin(), it->second.end());
    }
  }

  // what is known about a bit of a net: it has a driver,
  // it is connected to a tri0 net, it is connected to a tri1 net,
  // it is a bit of an input port that its actual drives
  enum : unsigned char
  {
    DRIVEN = 1,
    TRI0 = 2,
    TRI1 = 4,
    FED = 8
  };

  using flagst = std::vector<unsigned char>;
  std::map<irep_idt, flagst> flag_map;

  auto flags_of = [this, &flag_map](const symbol_exprt &symbol) -> flagst &
  {
    auto &flags = flag_map[symbol.identifier()];
    auto width = numeric_cast_v<std::size_t>(whole_slice(symbol).width());
    if(flags.size() < width)
      flags.resize(width);
    return flags;
  };

  auto is_net = [this](const symbol_exprt &symbol)
  {
    const symbolt *symbol_ptr;
    return !ns.lookup(symbol.identifier(), symbol_ptr) &&
           !symbol_ptr->is_lvalue && !symbol_ptr->is_macro &&
           !symbol_ptr->is_type;
  };

  auto is_tracked = [&relevant, &is_net](const symbol_exprt &symbol)
  { return relevant.count(symbol.identifier()) != 0 && is_net(symbol); };

  // returns true if a flag was added
  auto set_flag = [&flags_of,
                   &is_tracked](const lhst &lhs, unsigned char flag) -> bool
  {
    if(!is_tracked(lhs.symbol))
      return false;

    auto &flags = flags_of(lhs.symbol);
    auto lower = numeric_cast_v<std::size_t>(lhs.slice.lower);
    auto higher = numeric_cast_v<std::size_t>(lhs.slice.higher);
    bool changed = false;

    for(auto i = lower; i <= higher && i < flags.size(); i++)
    {
      if((flags[i] & flag) != flag)
      {
        flags[i] |= flag;
        changed = true;
      }
    }

    return changed;
  };

  auto whole = [this](const symbol_exprt &symbol) {
    return lhst{symbol, whole_slice(symbol)};
  };

  // An expression that may drive nets, but that we cannot decompose:
  // all nets in it count as driven.
  auto set_all_driven = [&set_flag, &whole](const exprt &expr)
  {
    for(auto &symbol : find_symbols(expr))
      set_flag(whole(symbol), DRIVEN);
  };

  // the bits of a net port and the net bits that they are connected to
  struct connectiont
  {
    flagst &port, &net;
    std::size_t port_lower, net_lower, width;
  };

  std::vector<connectiont> connections;

  // the input ports that are not connected bit by bit, and the slices
  // of their actuals
  struct input_connectiont
  {
    flagst &port;
    std::vector<lhst> actual;
  };

  std::vector<input_connectiont> input_connections;

  for(auto &port_connection : port_connections)
  {
    const symbol_exprt port{
      port_connection.first.identifier(), port_connection.first.type()};

    if(relevant.count(port.identifier()) == 0)
      continue;

    std::vector<lhst> slices;
    bool exact = true;
    bool is_lvalue = lvalue_slices(port_connection.second, slices, exact);

    // An expression that is not an lvalue drives the port. The nets that
    // it reads have no driver in the connection.
    if(!is_lvalue)
    {
      slices.clear();
      exact = false;
    }

    std::size_t nets = 0;
    mp_integer width = 0;

    for(auto &slice : slices)
    {
      if(is_net(slice.symbol))
        nets++;

      width += slice.slice.width();
    }

    if(
      exact && is_net(port) && nets == slices.size() &&
      width == whole_slice(port).width() && is_vector(port) &&
      is_vector(port_connection.second))
    {
      // from the least to the most significant bit of the port
      std::size_t port_lower = 0;

      for(auto it = slices.rbegin(); it != slices.rend(); it++)
      {
        auto slice_width = numeric_cast_v<std::size_t>(it->slice.width());
        connections.push_back(
          {flags_of(port),
           flags_of(it->symbol),
           port_lower,
           numeric_cast_v<std::size_t>(it->slice.lower),
           slice_width});
        port_lower += slice_width;
      }
    }
    else if(port_connection.first.direction() == ID_input)
    {
      // The actual drives the port, e.g., when the connection extends
      // or truncates. The port drives the actual only if it has a
      // driver of its own in the instance, such as the output of a
      // gate; this is decided below, once all drivers are known.
      set_flag(whole(port), FED);
      input_connections.push_back({flags_of(port), std::move(slices)});
    }
    else
    {
      // Variables that are connected to an output do not drive it.
      // Otherwise, either side may drive the other, e.g., when the
      // connection extends or truncates, or is not a vector. We do
      // not track which.
      if(
        port_connection.first.direction() != ID_output || slices.empty() ||
        nets != 0)
      {
        set_flag(whole(port), DRIVEN);
      }

      if(is_lvalue)
      {
        for(auto &slice : slices)
          set_flag(slice, DRIVEN);
      }
      else
        set_all_driven(port_connection.second);
    }
  }

  for(auto &terminal : gate_terminals)
  {
    std::vector<lhst> slices;
    bool exact = true;

    if(lvalue_slices(terminal, slices, exact))
    {
      for(auto &slice : slices)
        set_flag(slice, DRIVEN);
    }
    else
      set_all_driven(terminal);
  }

  for(auto &pull_net : pull_nets)
  {
    set_flag(
      whole(ns.lookup(pull_net.first).symbol_expr()),
      pull_net.second ? TRI1 : TRI0);
  }

  // the inputs of the top-level module are driven by the environment
  for(auto &port : to_module_type(ns.lookup(module).type).ports())
  {
    if(port.input())
      set_flag(whole(symbol_exprt{port.identifier(), port.type()}), DRIVEN);
  }

  // the wire definitions, e.g., from continuous assignments
  for(auto &flags_entry : flag_map)
  {
    auto slice_map_it = rtl.identifier_map.find(flags_entry.first);

    if(slice_map_it != rtl.identifier_map.end())
    {
      auto symbol = ns.lookup(flags_entry.first).symbol_expr();

      for(auto &slice_entry : slice_map_it->second)
        set_flag(lhst{symbol, slice_entry.first}, DRIVEN);
    }
  }

  // The bits that are connected are one net. This is a fixed point,
  // computed with a worklist of the connections whose flags may have
  // changed: items 0..connections.size()-1 are the connections, the
  // others are the input connections.
  std::map<const flagst *, std::vector<std::size_t>> readers;

  for(std::size_t i = 0; i < connections.size(); i++)
  {
    readers[&connections[i].port].push_back(i);
    readers[&connections[i].net].push_back(i);
  }

  for(std::size_t i = 0; i < input_connections.size(); i++)
    readers[&input_connections[i].port].push_back(connections.size() + i);

  const std::size_t number_of_items =
    connections.size() + input_connections.size();
  std::vector<bool> queued(number_of_items, true);
  std::vector<std::size_t> worklist(number_of_items);
  for(std::size_t i = 0; i < number_of_items; i++)
    worklist[i] = i;

  auto changed = [&readers, &queued, &worklist](const flagst &flags)
  {
    auto it = readers.find(&flags);
    if(it == readers.end())
      return;
    for(auto item : it->second)
    {
      if(!queued[item])
      {
        queued[item] = true;
        worklist.push_back(item);
      }
    }
  };

  while(!worklist.empty())
  {
    auto item = worklist.back();
    worklist.pop_back();
    queued[item] = false;

    if(item < connections.size())
    {
      auto &connection = connections[item];
      bool port_changed = false, net_changed = false;

      for(std::size_t i = 0; i < connection.width; i++)
      {
        auto &port_bit = connection.port[connection.port_lower + i];
        auto &net_bit = connection.net[connection.net_lower + i];
        auto both = static_cast<unsigned char>(port_bit | net_bit);

        if(port_bit != both)
        {
          port_bit = both;
          port_changed = true;
        }

        if(net_bit != both)
        {
          net_bit = both;
          net_changed = true;
        }
      }

      if(port_changed)
        changed(connection.port);

      if(net_changed)
        changed(connection.net);
    }
    else
    {
      // An input port that has a driver of its own may drive its actual
      // (port coercion, 1800-2017 23.3.3.1). As the connection is not
      // followed bit by bit, all bits of the actual count as driven.
      auto &input_connection = input_connections[item - connections.size()];

      if(!std::any_of(
           input_connection.port.begin(),
           input_connection.port.end(),
           [](unsigned char flags) { return (flags & DRIVEN) != 0; }))
      {
        continue;
      }

      for(auto &slice : input_connection.actual)
      {
        if(set_flag(slice, DRIVEN))
          changed(flags_of(slice.symbol));
      }
    }
  }

  for(auto &pull_net : pull_nets)
  {
    const symbolt &symbol = ns.lookup(pull_net.first);
    const auto &flags = flags_of(symbol.symbol_expr());
    const unsigned char other_pull = pull_net.second ? TRI0 : TRI1;
    bool other_pull_found = false;

    // the first of the bits that are pulled, if any
    std::optional<std::size_t> lower;

    for(std::size_t i = 0; i <= flags.size(); i++)
    {
      if(i < flags.size() && (flags[i] & (DRIVEN | FED | other_pull)) == 0)
      {
        if(!lower.has_value())
          lower = i;
      }
      else if(lower.has_value())
      {
        // the bits lower..i-1 have no driver
        auto width = i - *lower;
        auto value = from_integer(
          pull_net.second ? power(2, width) - 1 : mp_integer{0},
          unsignedbv_typet{width});

        rtl.identifier_map[pull_net.first].emplace(
          verilog_rtl_slicet{*lower, i - 1},
          verilog_rtl_definitiont{kindt::WIRE, std::move(value)});

        lower = {};
      }

      if(
        i < flags.size() &&
        (flags[i] & (DRIVEN | FED | other_pull)) == other_pull)
      {
        other_pull_found = true;
      }
    }

    if(other_pull_found)
    {
      warning().source_location = symbol.location;
      warning() << (pull_net.second ? "tri1" : "tri0") << " net `"
                << symbol.display_name() << "' is connected to a "
                << (pull_net.second ? "tri0" : "tri1")
                << " net; the bits without a driver are unconstrained" << eom;
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_port_connection

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_port_connection(
  const module_typet::portt &port,
  const exprt &value,
  const irep_idt &instance_identifier,
  const source_locationt &source_location)
{
  // Interface ports, and arrays of these, carry no value. The variables
  // and nets of their interfaces are ports of their own, which the type
  // checker connects to the members of the bound interface instances.
  if(
    port.type().id() == ID_verilog_module_instance ||
    is_interface_array_type(port.type()))
  {
    return;
  }

  symbol_exprt port_symbol{port.identifier(), port.type()};

  // a connection may drive a net, see pull_undriven_nets()
  port_connections.emplace_back(port, value);

  // A ref port and its actual denote the same variable (1800-2017
  // 23.2.2.3): a write on either side is visible on the other. The two
  // are tied by an equality constraint (below), and the side that has no
  // driver of its own must follow the driven side rather than hold its
  // value. We record the pair so that force_interface_port_connections()
  // can mark the undriven side as forced once all drivers are known.
  // Without this, an actual that is written through the ref port keeps
  // its hold-its-value transition, which contradicts the constraint and
  // makes the whole transition system unsatisfiable.
  if(port.ref() && value.id() == ID_symbol)
  {
    interface_port_connections.emplace_back(
      port.identifier(), to_symbol_expr(value).identifier());
  }

  // Much like
  //   assign port = value for an input, and
  //   assign value = port for an output.
  // These are constraints rather than wire definitions, since
  // a net may have multiple drivers.
  exprt lhs, rhs;

  if(port.output())
  {
    lhs = value;
    rhs = port_connection_conversion(port_symbol, value.type());
  }
  else
  {
    lhs = port_symbol;
    rhs = port_connection_conversion(value, port_symbol.type());
  }

  statet state;
  record_forced(lhs, instance_identifier);
  rtl.constraints.push_back(equal_exprt{
    substitute(std::move(lhs), state), substitute(std::move(rhs), state)});
}

/*******************************************************************\

Function: verilog_rtl_buildert::port_connection_conversion

  Inputs:

 Outputs:

 Purpose: Converts the given expression to the given type, as an
          assignment would. Note that the types need not match.

\*******************************************************************/

exprt verilog_rtl_buildert::port_connection_conversion(
  exprt src,
  const typet &dest_type)
{
  if(src.type() == dest_type)
    return src;

  if(
    dest_type.id() == ID_array &&
    dest_type.get(ID_C_verilog_type) == ID_verilog_unpacked_array)
  {
    // The type checker has established that the two unpacked arrays are
    // assignment compatible (1800-2017 7.6): they have the same number of
    // elements, and the element types can be converted. The elements are
    // assigned in left-to-right order, i.e., the i-th element from the
    // left of the source becomes the i-th element from the left of the
    // destination. Both are stored starting from the left index.
    auto &dest_array_type = to_verilog_array_type(dest_type);
    auto &src_array_type = to_verilog_array_type(src.type());
    auto size = src_array_type.size_int();
    auto src_offset = src_array_type.offset();
    DATA_INVARIANT(
      size == dest_array_type.size_int(),
      "unpacked arrays must have the same number of elements");

    exprt::operandst elements;
    elements.reserve(numeric_cast_v<std::size_t>(size));

    for(mp_integer i = 0; i < size; ++i)
    {
      auto src_index = src_array_type.increasing() ? src_offset + i
                                                   : src_offset + size - 1 - i;

      exprt element = verilog_bit_select_exprt{
        src,
        from_integer(src_index, integer_typet{}),
        src_array_type.element_type()};

      // rec. call
      elements.push_back(port_connection_conversion(
        std::move(element), dest_array_type.element_type()));
    }

    return array_exprt{std::move(elements), dest_array_type};
  }
  else if(dest_type.id() == ID_bool && src.type().id() != ID_bool)
  {
    // Narrowing to a one-bit net must take the least-significant bit,
    // as in assignment_conversion; a plain typecast to bool would
    // instead compute a (!= 0) reduction.
    return extractbit_exprt{std::move(src), from_integer(0, integer_typet{})};
  }
  else
    return typecast_exprt{std::move(src), dest_type};
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_port_connections

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_port_connections(
  const verilog_instt::instancet &instance,
  const symbolt &module_symbol)
{
  if(instance.connections().empty())
    return;

  auto &module_type = to_module_type(module_symbol.type);

  if(instance.named_port_connections())
  {
    const auto &ports = module_type.ports();
    auto port_map = module_type.port_map();

    // no requirement that all ports are connected
    for(const auto &connection : instance.connections())
    {
      DATA_INVARIANT(
        connection.id() != ID_verilog_wildcard_port_connection,
        "wildcard port connections are expanded by the type checker");

      auto &named_connection = to_verilog_named_port_connection(connection);
      auto port_it =
        port_map.find(to_symbol_expr(named_connection.port()).identifier());
      CHECK_RETURN(port_it != port_map.end());
      auto &port = port_it->second;
      const exprt &value = named_connection.value();

      if(value.is_not_nil())
      {
        build_port_connection(
          port, value, instance.identifier(), instance.source_location());
      }
    }

    std::set<irep_idt> connected_ports;

    for(const auto &connection : instance.connections())
    {
      auto &named_connection = to_verilog_named_port_connection(connection);
      connected_ports.insert(
        to_symbol_expr(named_connection.port()).identifier());
    }

    // unconnected inputs may be given a default value
    for(auto &port : ports)
      if(port.input())
      {
        auto identifier = port.identifier();
        if(connected_ports.find(identifier) == connected_ports.end())
        {
          auto &port_symbol = ns.lookup(identifier);
          if(port_symbol.value.is_not_nil())
          {
            build_port_connection(
              port,
              port_symbol.value,
              instance.identifier(),
              instance.source_location());
          }
        }
      }
  }
  else // just a list without names
  {
    const auto &ports = module_type.ports();

    if(instance.connections().size() != ports.size())
    {
      throw errort().with_location(instance.source_location())
        << "wrong number of ports: expected " << ports.size() << " but got "
        << instance.connections().size();
    }

    auto p_it = ports.begin();

    for(const auto &connection : instance.connections())
    {
      // Unconnected ports are left unconstrained.
      if(connection.is_not_nil())
      {
        build_port_connection(
          *p_it, connection, instance.identifier(), instance.source_location());
      }

      p_it++;
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_instances

  Inputs:

 Outputs:

 Purpose: Module instances are included recursively; the port
          connections become wire definitions or constraints.

\*******************************************************************/

void verilog_rtl_buildert::build_instances(const verilog_instt &module_item)
{
  for(auto &instance : module_item.instances())
  {
    const symbolt &module_symbol = ns.lookup(instance.module_identifier());

    // the instantiated module, recursively
    build_module(module_symbol);

    // the port connections
    build_port_connections(instance, module_symbol);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_gate_instances

  Inputs:

 Outputs:

 Purpose: Primitive gates. 1800-2017 chapter 28.

\*******************************************************************/

void verilog_rtl_buildert::build_gate_instances(
  const verilog_inst_builtint &module_item)
{
  const irep_idt &module = module_item.module_base_name();

  for(auto &instance : module_item.instances())
  {
    if(
      module == ID_bufif0 || module == ID_bufif1 || module == ID_notif0 ||
      module == ID_notif1 || module == ID_nmos || module == ID_pmos ||
      module == ID_rnmos || module == ID_rpmos || module == "tranif0" ||
      module == "tranif1" || module == "rtranif1" || module == "rtranif0" ||
      module == "tran" || module == "rtran")
    {
      // add to the general constraints
      exprt constraint = instance;
      constraint.id("verilog-primitive-module");
      constraint.type() = bool_typet{};
      constraint.set(ID_module, module);
      rtl.constraints.push_back(std::move(constraint));

      // The terminals that may be driven: the output of a conditional
      // buffer or inverter and of a MOS switch, and the two
      // bidirectional terminals of a pass switch (1800-2017 28.5, 28.7,
      // 28.8). The inputs and controls are not.
      auto &connections = instance.connections();
      const bool bidirectional = module == "tranif0" || module == "tranif1" ||
                                 module == "rtranif1" || module == "rtranif0" ||
                                 module == "tran" || module == "rtran";
      const std::size_t driven = bidirectional ? 2 : 1;

      for(std::size_t i = 0; i < driven && i < connections.size(); i++)
        gate_terminals.push_back(connections[i]);
    }
    else if(
      module == ID_and || module == ID_nand || module == ID_or ||
      module == ID_nor || module == ID_xor || module == ID_xnor)
    {
      // One output, one or more inputs.
      DATA_INVARIANT(
        instance.connections().size() >= 2,
        "binary primitive gates should have at least two connections");

      auto &connections = instance.connections();
      auto &output = connections[0];

      irep_idt id = instance.type().id() == ID_bool
                      ? module
                      : irep_idt{"bit" + id2string(module)};

      exprt::operandst operands;

      // iterate over the gate inputs
      for(std::size_t i = 1; i < connections.size(); i++)
        operands.push_back(connections[i]);

      auto op = exprt{id, instance.type(), std::move(operands)};

      // a constraint, since a net may have multiple drivers
      statet state;
      rtl.constraints.push_back(
        equal_exprt{output, substitute(std::move(op), state)});
      gate_terminals.push_back(output);
    }
    else if(module == ID_buf || module == ID_not)
    {
      DATA_INVARIANT(
        instance.connections().size() >= 2,
        "buf/not gates should have at least two connections");

      // May have multiple outputs. The input is the last connection.
      auto &input = instance.connections().back();

      exprt rhs;

      if(module == ID_not)
      {
        if(input.type().id() == ID_bool)
          rhs = not_exprt{input};
        else
          rhs = bitnot_exprt{input};
      }
      else
        rhs = input;

      for(std::size_t i = 0; i < instance.connections().size() - 1; i++)
      {
        statet state;
        rtl.constraints.push_back(
          equal_exprt{instance.connections()[i], substitute(rhs, state)});
        gate_terminals.push_back(instance.connections()[i]);
      }
    }
    else
    {
      throw errort().with_location(module_item.source_location())
        << "primitive gate `" << module
        << "' is not supported by RTL construction";
    }
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_module

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_module(const symbolt &module_symbol)
{
  // The module must be type checked, but not yet synthesized.
  if(module_symbol.value.id() != ID_verilog_module)
  {
    throw errort() << "module `" << module_symbol.name
                   << "' is not a type-checked Verilog module";
  }

  auto &module_items =
    to_verilog_module_expr(module_symbol.value).module_items();

  // Record the port-declared variables, since ANSI-style port
  // declarations do not appear as decl module items.
  // Not done for $root, which uses the identifiers of its submodules.
  if(module_symbol.name != verilog_root_module_identifier())
  {
    for(auto &port : to_module_type(module_symbol.type).declared_ports())
      record_variable(port.identifier());
  }

  // Modules have their own 'default disable iff'.
  auto old_default_disable_iff = std::move(default_disable_iff);
  default_disable_iff = {};

  for(auto &module_item : module_items)
    if(module_item.id() == ID_verilog_default_disable)
    {
      if(default_disable_iff.has_value())
      {
        throw errort().with_location(module_item.source_location())
          << "default disable iff already set";
      }
      default_disable_iff = to_verilog_default_disable(module_item).cond();
    }

  for(auto &module_item : module_items)
    build_module_item(module_item);

  default_disable_iff = std::move(old_default_disable_iff);
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_property(
  const verilog_assert_assume_cover_module_itemt &module_item)
{
  auto kind_opt = property_kind(module_item.id());
  CHECK_RETURN(kind_opt.has_value());

  // substitute elaboration-time constants,
  // and expand function calls
  statet state;
  auto condition = substitute(module_item.condition(), state);

  const bool is_sequence = module_item.id() == ID_verilog_cover_sequence;

  condition = apply_default_disable_iff(std::move(condition), is_sequence);

  rtl.properties.emplace_back(
    *kind_opt,
    verilog_rtl_propertyt::contextt::MODULE_LEVEL,
    module_item.identifier(),
    module_item.base_name(),
    std::move(condition),
    module_item.condition());

  rtl.properties.back().is_sequence = is_sequence;
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_initial

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_initial(const verilog_initialt &module_item)
{
  auto old_context = property_context;
  property_context = verilog_rtl_propertyt::contextt::INITIAL;

  // A read of a variable yields the value before the initial state.
  auto old_auxiliary_wires_enabled = auxiliary_wires_enabled;
  auxiliary_wires_enabled = false;

  statet state;
  build_statement(module_item.statement(), state, framest{});

  auxiliary_wires_enabled = old_auxiliary_wires_enabled;
  property_context = old_context;

  // record the assigned values as initial values
  for(auto &value_entry : state.values)
  {
    auto &identifier = value_entry.first;

    if(is_cycle_local(identifier))
      continue;

    auto &slice_map = rtl.initial_values[identifier];

    for(auto &slice_entry : value_entry.second)
      write_slice(slice_map, slice_entry.first, slice_entry.second);
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build_module_item

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtl_buildert::build_module_item(
  const verilog_module_itemt &module_item)
{
  if(
    module_item.id() == ID_verilog_always ||
    module_item.id() == ID_verilog_always_comb ||
    module_item.id() == ID_verilog_always_ff ||
    module_item.id() == ID_verilog_always_latch)
  {
    build_always(to_verilog_always_base(module_item));
  }
  else if(module_item.id() == ID_continuous_assign)
  {
    build_continuous_assign(to_verilog_continuous_assign(module_item));
  }
  else if(module_item.id() == ID_decl)
  {
    build_module_item_decl(to_verilog_decl(module_item));
  }
  else if(
    module_item.id() == ID_verilog_assert_property ||
    module_item.id() == ID_verilog_assume_property ||
    module_item.id() == ID_verilog_restrict_property ||
    module_item.id() == ID_verilog_cover_property ||
    module_item.id() == ID_verilog_cover_sequence)
  {
    build_property(to_verilog_assert_assume_cover_module_item(module_item));
  }
  else if(module_item.id() == ID_verilog_assertion_item)
  {
    // A deferred immediate assertion outside procedural code,
    // e.g. a1: assert final (a == b); these behave like checks
    // in an always_comb process (1800-2017 16.4.3).
    auto old_context = property_context;
    property_context = verilog_rtl_propertyt::contextt::ALWAYS;

    statet state;
    build_statement(
      to_verilog_assertion_item(module_item).statement(), state, framest{});

    property_context = old_context;
  }
  else if(module_item.id() == ID_initial)
  {
    build_initial(to_verilog_initial(module_item));
  }
  else if(module_item.id() == ID_inst)
  {
    build_instances(to_verilog_inst(module_item));
  }
  else if(module_item.id() == ID_inst_builtin)
  {
    build_gate_instances(to_verilog_inst_builtin(module_item));
  }
  else if(module_item.id() == ID_generate_block)
  {
    // 1800-2017 16.15: a 'default disable iff' applies to nested generate
    // blocks, unless these have their own.
    auto old_default_disable_iff = default_disable_iff;

    auto &block = to_verilog_generate_block(module_item);

    for(auto &block_item : block.module_items())
      if(block_item.id() == ID_verilog_default_disable)
        default_disable_iff = to_verilog_default_disable(block_item).cond();

    for(auto &block_item : block.module_items())
      build_module_item(block_item);

    default_disable_iff = std::move(old_default_disable_iff);
  }
  else
  {
    // Parameter declarations, default clocking/disable,
    // and other module items do not contribute to the RTL
    // representation.
  }
}

/*******************************************************************\

Function: verilog_rtl_buildert::build

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

verilog_rtlt verilog_rtl_buildert::build()
{
  const symbolt &module_symbol = ns.lookup(module);

  build_module(module_symbol);

  // now that all drivers are known
  force_interface_port_connections();
  pull_undriven_nets();
  mark_self_dependent_wires();
  remove_unused_auxiliary_wires();

  return std::move(rtl);
}

/*******************************************************************\

Function: verilog_rtlt::output

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_rtlt::output(const namespacet &ns, std::ostream &out) const
{
  for(auto &identifier_entry : identifier_map)
  {
    for(auto &slice_entry : identifier_entry.second)
    {
      auto &slice = slice_entry.first;
      auto &definition = slice_entry.second;

      out << strip_verilog_prefix(identifier_entry.first) << '[' << slice.higher
          << ':' << slice.lower << "] ";

      if(definition.is_state_holding())
        out << "register, next-state value: ";
      else
        out << "wire, value: ";

      out << expr2verilog(definition.value, ns) << '\n';
    }
  }

  for(auto &initial_entry : initial_values)
  {
    for(auto &slice_entry : initial_entry.second)
    {
      auto &slice = slice_entry.first;

      out << strip_verilog_prefix(initial_entry.first) << '[' << slice.higher
          << ':' << slice.lower
          << "] initial value: " << expr2verilog(slice_entry.second, ns)
          << '\n';
    }
  }

  for(auto &constraint : constraints)
    out << "constraint: " << expr2verilog(constraint, ns) << '\n';

  for(auto &property : properties)
  {
    switch(property.kind)
    {
    case verilog_rtl_propertyt::kindt::ASSERT:
      out << "assert";
      break;
    case verilog_rtl_propertyt::kindt::ASSUME:
      out << "assume";
      break;
    case verilog_rtl_propertyt::kindt::COVER:
      out << "cover";
      break;
    }

    if(!property.label.empty())
      out << ' ' << property.label;

    out << ": " << expr2verilog(property.condition, ns) << '\n';
  }
}

/*******************************************************************\

Function: verilog_rtlt::as_string

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string verilog_rtlt::as_string(const namespacet &ns) const
{
  std::ostringstream buffer;
  output(ns, buffer);
  return buffer.str();
}

/*******************************************************************\

Function: verilog_rtl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

verilog_rtlt verilog_rtl(
  const symbol_table_baset &symbol_table,
  const irep_idt &module_identifier,
  verilog_standardt standard,
  message_handlert &message_handler)
{
  // The auxiliary wires are created during RTL construction. They are
  // not added to the given symbol table, but need to be visible to the
  // builder, e.g., for constant folding.
  symbol_tablet auxiliary_symbols;
  const namespacet ns(symbol_table, auxiliary_symbols);

  verilog_rtl_buildert builder(
    standard,
    symbol_table,
    auxiliary_symbols,
    ns,
    module_identifier,
    message_handler);

  try
  {
    auto rtl = builder.build();
    rtl.auxiliary_symbols = std::move(auxiliary_symbols);
    return rtl;
  }
  catch(verilog_rtl_buildert::errort error)
  {
    messaget message{message_handler};

    if(error.what().empty())
      message.error();
    else
    {
      message.error().source_location = error.source_location();
      message.error() << error.what() << messaget::eom;
    }

    throw ebmc_errort{}.with_exit_code(2);
  }
}
