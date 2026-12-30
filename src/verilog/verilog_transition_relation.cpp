/*******************************************************************\

Module: Verilog Transition Relation

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "verilog_transition_relation.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/mathematical_expr.h>
#include <util/mathematical_types.h>
#include <util/namespace.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table_base.h>

#include <ebmc/ebmc_error.h>

#include "aval_bval_encoding.h"
#include "expr2verilog.h"
#include "sva_expr.h"
#include "verilog_bits.h"
#include "verilog_expr.h"
#include "verilog_initializer.h"
#include "verilog_lowering.h"
#include "verilog_rtl.h"
#include "verilog_typecheck_base.h"
#include "verilog_typecheck_expr.h"

#include <algorithm>

/*******************************************************************\

   Class: verilog_transition_relationt

 Purpose: Creates the transition relation for a module from its
          RTL representation.

\*******************************************************************/

class verilog_transition_relationt : public verilog_typecheck_baset
{
public:
  verilog_transition_relationt(
    verilog_standardt _standard,
    symbol_table_baset &_symbol_table,
    const namespacet &_ns,
    const irep_idt &_module,
    bool _ignore_initial,
    bool _initial_zero,
    message_handlert &_message_handler)
    : verilog_typecheck_baset(_standard, _ns, _message_handler),
      module(_module),
      symbol_table(_symbol_table),
      ignore_initial(_ignore_initial),
      initial_zero(_initial_zero),
      message_handler(_message_handler)
  {
  }

  void typecheck() override
  {
  }

  // throws errort on error
  transt convert();

protected:
  const irep_idt module;
  symbol_table_baset &symbol_table;
  bool ignore_initial, initial_zero;
  message_handlert &message_handler;

  std::size_t nondet_count = 0;

  /// For identifiers with latch slices, the auxiliary state variable
  /// that holds the value of the identifier in the previous state.
  std::map<irep_idt, irep_idt> latch_previous;

  /// Adds the auxiliary state variable for the previous value of the
  /// given latch, see latch_previous.
  const symbolt &add_latch_previous(const symbolt &);

  /// Replaces the selects of constant bits from a concatenation by
  /// selects from the operand that contains the bits.
  static void select_from_concatenations(exprt &);

  /// Replaces the reads of the given slices in the given expression
  /// by their previous values; reads of other slices are kept.
  void replace_previous(const previous_slicest &, exprt &);

  using kindt = verilog_rtl_definitiont::kindt;

  void convert_definitions(const verilog_rtlt &, transt &);
  void convert_initial_values(const verilog_rtlt &, transt &);

  /// Constrains the given slices of the given variable in the initial
  /// state, one by one. Returns false, without adding any constraint,
  /// when this is not possible, e.g., when the values read the
  /// variable's own pre-initial value.
  bool convert_initial_slices(
    const symbolt &,
    const verilog_rtlt::slice_value_mapt &,
    transt &);

  /// The given slice of the given value of the given Verilog type.
  /// Selects the element of an unpacked array that contains the slice,
  /// where possible. Returns nullopt when the slice cannot be selected.
  std::optional<exprt> select_slice(
    const exprt &,
    const typet &verilog_type,
    const verilog_rtl_slicet &);
  void convert_constraints(const verilog_rtlt &, transt &);
  void convert_properties(const verilog_rtlt &);

  /// compose the value of the given symbol from the given slices;
  /// slices that are not defined get the given default value
  exprt compose(
    const verilog_rtlt::slice_mapt &,
    const symbol_exprt &,
    const std::function<exprt(const verilog_rtl_slicet &)> &default_value);

  exprt compose_values(
    const std::map<verilog_rtl_slicet, exprt> &,
    const symbol_exprt &,
    const std::function<exprt(const verilog_rtl_slicet &)> &default_value);

  /// the value of the sub-slice of a slice value
  static exprt extract_range(
    const exprt &value,
    const verilog_rtl_slicet &from,
    const verilog_rtl_slicet &sub);

  /// rewrite system function calls, e.g. $past, and then
  /// lower Verilog-specific expressions
  exprt lower(exprt);

  /// lower the given expression, and convert it to the given lowered
  /// type; a four-valued value is converted to a two-valued type as an
  /// assignment would (1800-2017 10.7)
  exprt lower_to(exprt, const typet &lowered_type);

  exprt lower_system_functions(exprt);

  /// the symbol, with lowered type
  exprt symbol_expr(const symbolt &, bool next) const;

  /// The width of the entire identifier as a slice. Types without
  /// a fixed number of bits, e.g. chandles, are a single slice.
  static verilog_rtl_slicet whole_slice(const typet &type)
  {
    auto bits_opt = verilog_bits_opt(type);
    if(bits_opt.has_value())
      return verilog_rtl_slicet{0, *bits_opt - 1};
    else
      return verilog_rtl_slicet{0, 0};
  }

  /// replace reads of state-holding variables by their
  /// non-deterministic pre-initial value
  void initial_nondet(exprt &);

  /// remove initial-state constraints that are unused
  /// non-determinism
  static void post_process_initial(exprt &constraints);

  /// replace reads of the given wire in its own definition
  /// by non-determinism
  /// replace the reads of the given symbol in the given expression
  /// by the given replacement
  static void
  replace_symbol(const irep_idt &identifier, const exprt &replacement, exprt &);

  static void set_default_sequence_semantics(exprt &, bool strong);
};

/*******************************************************************\

Function: verilog_transition_relationt::extract_range

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::extract_range(
  const exprt &value,
  const verilog_rtl_slicet &from,
  const verilog_rtl_slicet &sub)
{
  PRECONDITION(from.lower <= sub.lower && sub.higher <= from.higher);

  if(sub == from)
    return value;

  // A packed struct/union/array does not have a bit-vector type; its
  // bit-level layout (1800-2017 7.2.1) is only realized by to_bitvector.
  // Convert to the bit-vector representation before extracting a range.
  exprt bv_value = to_bitvector(value);

  if(sub.width() == 1)
  {
    return extractbit_exprt{
      bv_value, from_integer(sub.lower - from.lower, integer_typet{})};
  }

  auto width = numeric_cast_v<std::size_t>(sub.width());

  return extractbits_exprt{
    bv_value,
    from_integer(sub.lower - from.lower, integer_typet{}),
    unsignedbv_typet{width}};
}

/*******************************************************************\

Function: verilog_transition_relationt::compose_values

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::compose_values(
  const std::map<verilog_rtl_slicet, exprt> &slice_values,
  const symbol_exprt &symbol,
  const std::function<exprt(const verilog_rtl_slicet &)> &default_value)
{
  auto whole = whole_slice(symbol.type());
  auto width = whole.width();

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

    // look for a defined slice that contains the fragment
    exprt fragment_value = nil_exprt{};

    for(auto &entry : slice_values)
    {
      if(
        entry.first.lower <= fragment.lower &&
        fragment.higher <= entry.first.higher)
      {
        fragment_value = extract_range(entry.second, entry.first, fragment);
        break;
      }
    }

    if(fragment_value.is_nil())
      fragment_value = default_value(fragment);

    fragments.push_back(std::move(fragment_value));
  }

  DATA_INVARIANT(!fragments.empty(), "must have at least one fragment");

  if(fragments.size() == 1)
    return typecast_exprt::conditional_cast(fragments.front(), symbol.type());

  // concatenations take the most significant operand first
  std::reverse(fragments.begin(), fragments.end());

  // The fragments may have aggregate types, e.g., the elements of an
  // unpacked array of packed structs. The concatenation requires their
  // bit-level representation. A four-valued fragment, e.g., an x
  // assigned to an array element, is modelled by its aval, as the
  // typecast above does for an entire symbol: its aval/bval encoding
  // has twice the width of the fragment, and would shift the fragments
  // above it out of the concatenation.
  for(auto &fragment : fragments)
  {
    if(is_four_valued(fragment.type()))
      fragment = typecast_exprt{fragment, verilog_lowering(fragment.type())};
    fragment = to_bitvector(fragment);
  }

  auto width_int = numeric_cast_v<std::size_t>(width);

  return typecast_exprt::conditional_cast(
    concatenation_exprt{std::move(fragments), unsignedbv_typet{width_int}},
    symbol.type());
}

/*******************************************************************\

Function: verilog_transition_relationt::compose

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::compose(
  const verilog_rtlt::slice_mapt &slice_map,
  const symbol_exprt &symbol,
  const std::function<exprt(const verilog_rtl_slicet &)> &default_value)
{
  std::map<verilog_rtl_slicet, exprt> slice_values;

  for(auto &entry : slice_map)
    slice_values.emplace(entry.first, entry.second.value);

  return compose_values(slice_values, symbol, default_value);
}

/*******************************************************************\

Function: verilog_transition_relationt::symbol_expr

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::symbol_expr(
  const symbolt &symbol,
  bool next) const
{
  exprt result = exprt{next ? ID_next_symbol : ID_symbol, symbol.type};
  result.set(ID_identifier, symbol.name);

  // The type may need to be lowered
  result.type() = verilog_lowering(result.type());

  return result;
}

/*******************************************************************\

Function: verilog_transition_relationt::lower_system_functions

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::lower_system_functions(exprt expr)
{
  for(auto &op : expr.operands())
    op = lower_system_functions(std::move(op));

  if(expr.id() == ID_function_call)
  {
    auto &call = to_function_call_expr(expr);

    if(!call.is_system_function_call())
    {
      throw errort().with_location(expr.source_location())
        << "unexpected function call";
    }

    auto base_name = to_verilog_identifier_expr(call.function()).base_name();

    if(base_name == "$ND")
    {
      std::string identifier =
        id2string(module) + "::nondet::" + std::to_string(nondet_count++);

      auto arguments = call.arguments();
      // the lowered type of the arguments
      exprt select_one(
        ID_constraint_select_one,
        arguments.front().type(),
        std::move(arguments));
      select_one.set(ID_identifier, identifier);
      return select_one.with_source_location(call);
    }
    else if(base_name == "$past")
    {
      auto &what = call.arguments()[0];
      auto ticks = call.arguments().size() < 2
                     ? from_integer(1, integer_typet{})
                     : call.arguments()[1];
      if(call.arguments().size() >= 3)
      {
        // gated, 1800-2017 16.9.3
        auto &gate = call.arguments()[2];
        return verilog_past_exprt{what, ticks, gate}.with_source_location(call);
      }
      else
        return verilog_past_exprt{what, ticks}.with_source_location(call);
    }
    else if(
      base_name == "$stable" || base_name == "$rose" || base_name == "$fell" ||
      base_name == "$changed")
    {
      DATA_INVARIANT(call.arguments().size() >= 1, "must have argument");
      auto &what = call.arguments()[0];
      auto past = verilog_past_exprt{what, from_integer(1, integer_typet{})}
                    .with_source_location(call);

      auto lsb = [](exprt expr) {
        return extractbit_exprt{
          std::move(expr), from_integer(0, integer_typet{})};
      };

      if(base_name == "$stable")
        return equal_exprt{what, past};
      else if(base_name == "$changed")
        return notequal_exprt{what, past};
      else if(base_name == "$rose")
        return and_exprt{not_exprt{lsb(past)}, lsb(what)};
      else // $fell
        return and_exprt{lsb(past), not_exprt{lsb(what)}};
    }
    else if(base_name == "$countones")
    {
      DATA_INVARIANT(
        call.arguments().size() == 1, "$countones must have one argument");
      auto result_type = verilog_lowering(call.type());
      auto &op = call.arguments()[0];

      // For four-valued operands, only known 1 bits count; x/z bits do
      // not (IEEE 1800-2017 20.9). The operand has already been lowered
      // to the aval/bval encoding at this point.
      if(is_aval_bval(op))
      {
        auto known_ones = bitand_exprt{aval(op), bitnot_exprt{bval(op)}};
        return popcount_exprt{known_ones, result_type};
      }
      else
        return popcount_exprt{op, result_type};
    }
    else if(base_name == "$isunknown")
    {
      // 1800-2017 20.9: returns 1 if any bit of the expression is x or z,
      // and 0 otherwise. The operand has already been lowered to the
      // aval/bval encoding at this point; has_xz tests the bval bits.
      DATA_INVARIANT(
        call.arguments().size() == 1, "$isunknown must have one argument");
      return has_xz(call.arguments()[0]);
    }
    else if(base_name == "$countbits")
    {
      // 1800-2017 20.9: count bits of the first argument that match any
      // of the control bits (the remaining arguments). The arguments
      // have already been lowered to the aval/bval encoding.
      DATA_INVARIANT(
        call.arguments().size() >= 2,
        "$countbits must have at least two arguments");
      auto result_type = verilog_lowering(call.type());
      auto &value = call.arguments()[0];
      exprt::operandst controls{
        call.arguments().begin() + 1, call.arguments().end()};
      return aval_bval_countbits(value, controls, result_type);
    }
    else if(base_name == "$value$plusargs" || base_name == "$test$plusargs")
    {
      // IEEE 1800-2017 section 21.6
      // Return 0, indicating plusarg not found.
      auto result_type = verilog_lowering(call.type());
      return from_integer(0, result_type).with_source_location(call);
    }
    else if(
      base_name == "$time" || base_name == "$stime" || base_name == "$realtime")
    {
      // IEEE 1800-2017 section 20.3, simulation time system functions.
      // EBMC has no notion of continuous simulation time, so we give a
      // nondeterministic result.
      std::string identifier =
        id2string(module) + "::nondet::" + std::to_string(nondet_count++);

      exprt result{ID_nondet_symbol, call.type()};
      result.set(ID_identifier, identifier);
      return result.with_source_location(call);
    }
    else
    {
      // Attempt to constant fold.
      verilog_typecheck_exprt verilog_typecheck_expr(
        standard, false, ns, message_handler);
      auto result =
        verilog_typecheck_expr.elaborate_constant_system_function_call(call);
      if(!result.is_constant())
      {
        throw errort().with_location(call.source_location())
          << "cannot convert system function " << to_string(call.function());
      }

      return result;
    }
  }

  return expr;
}

/*******************************************************************\

Function: verilog_transition_relationt::lower

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::lower(exprt expr)
{
  // First lower any Verilog-specific expressions, then rewrite
  // the remaining system function calls, e.g. $past.
  auto l = verilog_lowering(std::move(expr));
  auto r = lower_system_functions(std::move(l));
  return r;
}

/*******************************************************************\

Function: verilog_transition_relationt::lower_to

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_transition_relationt::lower_to(
  exprt expr,
  const typet &lowered_type)
{
  auto lowered = lower(std::move(expr));

  // The variables and nets are modelled two-valued; a value that may
  // hold x/z, e.g. 1'bx, is converted as a cast to the two-valued type.
  if(
    is_aval_bval(lowered) &&
    (lowered_type.id() == ID_bool || lowered_type.id() == ID_unsignedbv ||
     lowered_type.id() == ID_signedbv))
  {
    return aval_bval(typecast_exprt{std::move(lowered), lowered_type});
  }

  return typecast_exprt::conditional_cast(std::move(lowered), lowered_type);
}

/*******************************************************************\

Function: verilog_transition_relationt::replace_symbol

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::replace_symbol(
  const irep_idt &identifier,
  const exprt &replacement,
  exprt &expr)
{
  if(expr.id() == ID_symbol && expr.get(ID_identifier) == identifier)
  {
    // preserve the type, including its attributes
    auto type = expr.type();
    expr = replacement;
    expr.type() = std::move(type);
    return;
  }

  for(auto &op : expr.operands())
    replace_symbol(identifier, replacement, op);
}

/*******************************************************************\

Function: verilog_transition_relationt::initial_nondet

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::initial_nondet(exprt &expr)
{
  for(auto &op : expr.operands())
    initial_nondet(op);

  if(expr.id() == ID_symbol)
  {
    const symbolt *symbol;
    if(!ns.lookup(to_symbol_expr(expr).identifier(), symbol))
    {
      if(symbol->is_lvalue)
      {
        // This is a value _before_ the initial state --
        // make it non-deterministic.
        expr.id(ID_nondet_symbol);
        expr.set("initial_value", true);
      }
    }
  }
}

/*******************************************************************\

Function: subexpressions

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static void subexpressions(const exprt &expr, std::multiset<exprt> &counters)
{
  counters.insert(expr);

  for(auto &op : expr.operands())
    subexpressions(op, counters);
}

/*******************************************************************\

Function: verilog_transition_relationt::post_process_initial

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::post_process_initial(exprt &constraints)
{
  // look for unused non-determinism constraints

  std::multiset<exprt> counters;

  for(auto &op : constraints.operands())
    subexpressions(op, counters);

  for(auto &op : constraints.operands())
  {
    if(op.id() == ID_equal && op.operands().size() == 2)
    {
      exprt &lhs = to_equal_expr(op).lhs(), &rhs = to_equal_expr(op).rhs();

      if(lhs.id() == ID_symbol && rhs.id() == ID_nondet_symbol)
      {
        if(counters.count(rhs) == 1)
        {
          // not used elsewhere
          op.set(ID_value, ID_true);
        }
      }
    }
  }
}

/*******************************************************************\

Function: verilog_transition_relationt::add_latch_previous

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

const symbolt &
verilog_transition_relationt::add_latch_previous(const symbolt &symbol)
{
  // pick a name that is not taken, e.g. by an escaped identifier
  std::string suffix = "::previous";

  for(std::size_t count = 1;
      symbol_table.has_symbol(id2string(symbol.name) + suffix);
      count++)
  {
    suffix = "::previous$" + std::to_string(count);
  }

  auxiliary_symbolt previous{
    id2string(symbol.name) + suffix, symbol.type, symbol.mode};
  previous.base_name = id2string(symbol.base_name) + suffix;
  previous.module = symbol.module;
  previous.location = symbol.location;
  previous.is_state_var = true;
  previous.is_lvalue = true;

  auto result = symbol_table.insert(std::move(previous));
  CHECK_RETURN(result.second);

  latch_previous.emplace(symbol.name, result.first.name);

  return result.first;
}

/*******************************************************************\

Function: verilog_transition_relationt::select_from_concatenations

  Inputs:

 Outputs:

 Purpose: The selects of the bits of a concatenation then no longer
          mention the other operands.

\*******************************************************************/

void verilog_transition_relationt::select_from_concatenations(exprt &expr)
{
  for(auto &op : expr.operands())
    select_from_concatenations(op);

  if(expr.id() != ID_extractbit && expr.id() != ID_extractbits)
    return;

  auto &select_op = expr.operands()[0];
  auto &index_op = expr.operands()[1];

  if(select_op.id() != ID_concatenation || !index_op.is_constant())
    return;

  auto lower_opt = numeric_cast<mp_integer>(index_op);
  auto bits_opt = type_try_dynamic_cast<bitvector_typet>(expr.type());
  mp_integer width = 1;

  if(expr.id() == ID_extractbits)
  {
    if(bits_opt == nullptr)
      return;
    width = bits_opt->get_width();
  }

  if(!lower_opt.has_value())
    return;

  // the operands are given from the most significant one
  mp_integer operand_lower = 0;

  for(auto it = select_op.operands().rbegin();
      it != select_op.operands().rend();
      ++it)
  {
    mp_integer operand_width;

    if(it->type().id() == ID_bool)
      operand_width = 1;
    else if(
      auto operand_type = type_try_dynamic_cast<bitvector_typet>(it->type()))
      operand_width = operand_type->get_width();
    else
      return;

    if(
      *lower_opt >= operand_lower &&
      *lower_opt + width <= operand_lower + operand_width)
    {
      auto offset = from_integer(*lower_opt - operand_lower, index_op.type());

      if(expr.id() == ID_extractbit && it->type().id() == ID_bool)
        expr = *it;
      else if(expr.id() == ID_extractbit)
        expr = extractbit_exprt{*it, offset};
      else
        expr = extractbits_exprt{*it, offset, expr.type()};

      return;
    }

    operand_lower += operand_width;
  }
}

/*******************************************************************\

Function: verilog_transition_relationt::replace_previous

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::replace_previous(
  const previous_slicest &previous_slices,
  exprt &expr)
{
  for(auto &[read_identifier, read_slices] : previous_slices)
  {
    auto read_previous_it = latch_previous.find(read_identifier);
    if(read_previous_it == latch_previous.end())
      continue;

    auto &read_symbol = symbol_table.lookup_ref(read_identifier);
    const symbol_exprt read_raw{read_identifier, read_symbol.type};
    const symbol_exprt read_previous{
      read_previous_it->second, read_symbol.type};
    auto read_whole = whole_slice(read_symbol.type);

    std::map<verilog_rtl_slicet, exprt> previous_values;

    for(auto &read_slice : read_slices)
      previous_values.emplace(
        read_slice, extract_range(read_previous, read_whole, read_slice));

    auto replacement = compose_values(
      previous_values,
      read_raw,
      [&read_raw, &read_whole](const verilog_rtl_slicet &fragment)
      { return extract_range(read_raw, read_whole, fragment); });

    replace_symbol(read_identifier, replacement, expr);
  }
}

/*******************************************************************\

Function: verilog_transition_relationt::convert_definitions

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::convert_definitions(
  const verilog_rtlt &rtl,
  transt &trans)
{
  // The values of latches may read the previous values of other
  // latched variables; hence add these first.
  for(auto &[identifier, slice_map] : rtl.identifier_map)
  {
    for(auto &slice_entry : slice_map)
    {
      if(slice_entry.second.is_latch())
      {
        auto &symbol = symbol_table.lookup_ref(identifier);

        // a variable that is also driven, e.g. by an instance, is
        // forced, and no longer an lvalue
        if(!symbol.is_lvalue && rtl.forced.find(identifier) == rtl.forced.end())
        {
          throw errort().with_location(symbol.location)
            << "latch assignment to non-variable `" << symbol.display_name()
            << "'";
        }

        add_latch_previous(symbol);
        break;
      }
    }
  }

  for(auto &identifier_entry : rtl.identifier_map)
  {
    auto &identifier = identifier_entry.first;
    auto &slice_map = identifier_entry.second;

    symbolt &symbol = symbol_table.get_writeable_ref(identifier);
    const auto lowered_type = verilog_lowering(symbol.type);
    const symbol_exprt symbol_expr_raw{identifier, symbol.type};

    // all slices must have the same kind
    bool state_holding = slice_map.begin()->second.is_state_holding();

    for(auto &slice_entry : slice_map)
    {
      if(slice_entry.second.is_state_holding() != state_holding)
      {
        throw errort().with_location(symbol.location)
          << "conflicting assignment types for `" << symbol.display_name()
          << "'";
      }
    }

    // A latch is a wire whose value may read the value of the variable
    // in the previous state, which is held by an auxiliary state
    // variable.
    std::optional<symbol_exprt> previous_raw;

    auto previous_it = latch_previous.find(identifier);

    if(previous_it != latch_previous.end())
    {
      auto &previous = symbol_table.lookup_ref(previous_it->second);
      previous_raw = symbol_exprt{previous.name, symbol.type};

      // next(previous) = current
      trans.trans().add_to_operands(
        equal_exprt{symbol_expr(previous, true), symbol_expr(symbol, false)});

      symbol.is_lvalue = false;
    }
    else if(!state_holding && symbol.is_lvalue)
    {
      // only assigned combinationally -- make it a wire
      warning().source_location = symbol.location;
      warning() << "Making " << symbol.display_name() << " a wire" << eom;
      symbol.is_lvalue = false;
    }

    if(state_holding && !symbol.is_lvalue)
    {
      throw errort().with_location(symbol.location)
        << "clocked assignment to non-variable `" << symbol.display_name()
        << "'";
    }

    auto whole = whole_slice(symbol.type);

    if(state_holding)
    {
      // Slices that are not assigned hold their value.
      auto value = compose(
        slice_map,
        symbol_expr_raw,
        [&symbol_expr_raw, &whole](const verilog_rtl_slicet &fragment)
        { return extract_range(symbol_expr_raw, whole, fragment); });

      auto lowered_value = lower_to(std::move(value), lowered_type);

      exprt lhs = symbol_expr(symbol, true); // next state

      trans.trans().add_to_operands(
        equal_exprt{std::move(lhs), std::move(lowered_value)});

      // This is a proper state variable.
      symbol.is_state_var = true;
    }
    else
    {
      // Slices that are not assigned are unconstrained.
      exprt nondet = symbol_expr_raw;
      nondet.id(ID_nondet_symbol);

      // Reads of a slice in its own definition, directly or via a cycle
      // through other slices, are non-determinism. Reads of the other
      // slices of the wire are kept, since these are defined separately
      // and do not lead back to the slice.
      std::map<verilog_rtl_slicet, exprt> slice_values;

      for(auto &slice_entry : slice_map)
      {
        exprt slice_value = slice_entry.second.value;
        auto &cyclic_slices = slice_entry.second.cyclic_slices;

        // A latch reads the previous values of some slices, and the
        // current values of the others.
        if(slice_entry.second.is_latch())
          replace_previous(slice_entry.second.previous_slices, slice_value);

        if(!cyclic_slices.empty())
        {
          // the wire, with the bits of the cyclic slices replaced
          // by non-determinism
          std::map<verilog_rtl_slicet, exprt> cyclic_values;

          for(auto &cyclic_slice : cyclic_slices)
            cyclic_values.emplace(
              cyclic_slice, extract_range(nondet, whole, cyclic_slice));

          auto replacement = compose_values(
            cyclic_values,
            symbol_expr_raw,
            [&symbol_expr_raw, &whole](const verilog_rtl_slicet &fragment)
            { return extract_range(symbol_expr_raw, whole, fragment); });

          replace_symbol(identifier, replacement, slice_value);
        }

        slice_values.emplace(slice_entry.first, std::move(slice_value));
      }

      // The slices of a latched variable that are not assigned hold
      // their value.
      // The slices that are driven otherwise, e.g. by a gate or an
      // instance, are unconstrained.
      const bool forced =
        rtl.forced.find(identifier) != rtl.forced.end() ||
        rtl.constrained.find(identifier) != rtl.constrained.end();
      const exprt &unassigned = previous_raw.has_value() && !forced
                                  ? static_cast<const exprt &>(*previous_raw)
                                  : nondet;

      auto value = compose_values(
        slice_values,
        symbol_expr_raw,
        [&unassigned, &whole](const verilog_rtl_slicet &fragment)
        { return extract_range(unassigned, whole, fragment); });

      auto lowered_value = lower_to(std::move(value), lowered_type);

      // The previous values of a latch are composed with the current
      // values of the other slices, which the selects of the previous
      // values do not read. Remove them, since the value of a slice
      // should not mention slices that it does not read.
      if(previous_raw.has_value())
        select_from_concatenations(lowered_value);

      exprt lhs = symbol_expr(symbol, false);

      trans.invar().add_to_operands(
        equal_exprt{std::move(lhs), std::move(lowered_value)});
    }
  }
}

/*******************************************************************\

Function: verilog_transition_relationt::select_slice

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<exprt> verilog_transition_relationt::select_slice(
  const exprt &value,
  const typet &verilog_type,
  const verilog_rtl_slicet &slice)
{
  // The elements of an unpacked array are stored starting from the left
  // index of the declared range, i.e., the element with internal index i
  // occupies bits [i*w, i*w+w-1] (verilog_rtl.h). The element is selected
  // by its declared index, as the lowering expects.
  if(
    verilog_type.id() == ID_array &&
    verilog_type.get(ID_C_verilog_type) == ID_verilog_unpacked_array)
  {
    auto &array_type = to_verilog_array_type(verilog_type);
    auto element_width = verilog_bits(array_type.element_type());

    if(element_width > 0)
    {
      auto internal = slice.lower / element_width;
      auto element_lower = internal * element_width;

      if(slice.higher < element_lower + element_width)
      {
        auto declared =
          array_type.increasing()
            ? array_type.offset() + internal
            : array_type.offset() + array_type.size_int() - 1 - internal;

        exprt element = verilog_bit_select_exprt{
          value,
          from_integer(declared, integer_typet{}),
          array_type.element_type()};

        verilog_rtl_slicet sub{
          slice.lower - element_lower, slice.higher - element_lower};

        return select_slice(element, array_type.element_type(), sub);
      }
    }
  }

  auto whole = whole_slice(verilog_type);

  if(slice == whole)
    return value;

  // The bit-level representation of an unpacked union is that of its
  // first member, which may be narrower than the union.
  if(verilog_type.id() == ID_union && !verilog_type.get_bool(ID_packed))
    return {};

  return extract_range(value, whole, slice);
}

/*******************************************************************\

Function: verilog_transition_relationt::convert_initial_slices

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_transition_relationt::convert_initial_slices(
  const symbolt &symbol,
  const verilog_rtlt::slice_value_mapt &slice_values,
  transt &trans)
{
  // Only arrays benefit, since only their size can be large.
  if(
    symbol.type.id() != ID_array ||
    symbol.type.get(ID_C_verilog_type) != ID_verilog_unpacked_array)
  {
    return false;
  }

  // the whole variable: the general case is as good
  auto whole = whole_slice(symbol.type);
  if(slice_values.size() == 1 && slice_values.begin()->first == whole)
    return false;

  // a value that is not a bit-vector, e.g., real
  if(!verilog_bits_opt(symbol.type).has_value())
    return false;

  exprt::operandst constraints;
  constraints.reserve(slice_values.size());

  for(auto &[slice, value] : slice_values)
  {
    // the slice of the variable, before lowering
    const symbol_exprt symbol_expr_raw{symbol.name, symbol.type};
    auto lhs_opt = select_slice(symbol_expr_raw, symbol.type, slice);
    if(!lhs_opt.has_value())
      return false;
    auto lhs_raw = std::move(*lhs_opt);
    auto rhs_raw = typecast_exprt::conditional_cast(value, lhs_raw.type());

    auto lhs = lower(std::move(lhs_raw));
    auto rhs = lower_to(std::move(rhs_raw), lhs.type());

    // reads of state-holding variables yield their
    // non-deterministic pre-initial value
    initial_nondet(rhs);

    // A read of the variable's own pre-initial value refers to the same
    // non-deterministic value as the slices that are not assigned, which
    // separate constraints cannot express.
    for(auto it = rhs.depth_begin(); it != rhs.depth_end(); ++it)
    {
      if(it->id() == ID_nondet_symbol && it->get(ID_identifier) == symbol.name)
      {
        return false;
      }
    }

    constraints.push_back(equal_exprt{std::move(lhs), std::move(rhs)});
  }

  for(auto &constraint : constraints)
    trans.init().add_to_operands(std::move(constraint));

  return true;
}

/*******************************************************************\

Function: verilog_transition_relationt::convert_initial_values

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::convert_initial_values(
  const verilog_rtlt &rtl,
  transt &trans)
{
  // Declared variables without a next-state definition
  // hold their value.
  for(auto &identifier : rtl.variables)
  {
    if(rtl.identifier_map.find(identifier) != rtl.identifier_map.end())
      continue;

    symbolt &symbol = symbol_table.get_writeable_ref(identifier);

    if(!symbol.is_lvalue)
      continue; // demoted to a wire

    // Dynamic arrays, queues and associative arrays have no fixed number
    // of bits, and are not supported. Their operations are rejected by the
    // type checker; a variable that is merely declared is not part of the
    // state.
    if(is_unbounded_array_type(symbol.type))
      continue;

    symbol.is_state_var = true;

    trans.trans().add_to_operands(
      equal_exprt{symbol_expr(symbol, true), symbol_expr(symbol, false)});
  }

  if(ignore_initial)
    return;

  for(auto &initial_entry : rtl.initial_values)
  {
    // The initial value of a latch is that of the auxiliary
    // variable that holds its previous value.
    auto previous_it = latch_previous.find(initial_entry.first);
    auto &identifier = previous_it == latch_previous.end()
                         ? initial_entry.first
                         : previous_it->second;

    const symbolt &symbol = ns.lookup(identifier);

    // wires do not have an initial value; their invariant
    // definition applies in the initial state
    if(!symbol.is_lvalue)
      continue;

    const symbol_exprt symbol_expr_raw{identifier, symbol.type};
    const auto lowered_type = verilog_lowering(symbol.type);

    auto whole = whole_slice(symbol.type);

    // Slices that are not assigned are non-deterministic. When only some
    // slices are assigned, it suffices to constrain those, one by one;
    // this avoids composing the value of the entire variable, which, for
    // a large array, is repeated for every assigned slice.
    if(convert_initial_slices(symbol, initial_entry.second, trans))
      continue;

    exprt nondet = symbol_expr_raw;
    nondet.id(ID_nondet_symbol);
    nondet.set("initial_value", true);

    auto value = compose_values(
      initial_entry.second,
      symbol_expr_raw,
      [&nondet, &whole](const verilog_rtl_slicet &fragment)
      { return extract_range(nondet, whole, fragment); });

    auto lowered_value = lower_to(std::move(value), lowered_type);

    // reads of state-holding variables yield their
    // non-deterministic pre-initial value
    initial_nondet(lowered_value);

    exprt lhs = symbol_expr(symbol, false);

    trans.init().add_to_operands(
      equal_exprt{std::move(lhs), std::move(lowered_value)});
  }

  // --initial-zero: default-initialize all state variables
  // that do not have an initial value
  if(initial_zero)
  {
    for(auto &variable : rtl.variables)
    {
      if(rtl.initial_values.find(variable) != rtl.initial_values.end())
        continue;

      auto previous_it = latch_previous.find(variable);
      auto &identifier =
        previous_it == latch_previous.end() ? variable : previous_it->second;

      const symbolt &symbol = ns.lookup(identifier);

      if(!symbol.is_lvalue)
        continue;

      auto initializer_opt = verilog_default_initializer(symbol.type);

      if(!initializer_opt.has_value())
        continue;

      exprt lhs = symbol_expr(symbol, false);

      trans.init().add_to_operands(equal_exprt{
        std::move(lhs),
        lower_to(std::move(*initializer_opt), verilog_lowering(symbol.type))});
    }
  }

  post_process_initial(trans.init());
}

/*******************************************************************\

Function: verilog_transition_relationt::convert_constraints

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::convert_constraints(
  const verilog_rtlt &rtl,
  transt &trans)
{
  for(auto &constraint : rtl.constraints)
  {
    if(constraint.id() == "verilog-primitive-module")
    {
      // passed through as is
      trans.invar().add_to_operands(constraint);
    }
    else
    {
      auto lowered = lower(constraint);
      trans.invar().add_to_operands(
        typecast_exprt::conditional_cast(std::move(lowered), bool_typet{}));
    }
  }
}

/*******************************************************************\

Function: verilog_transition_relationt::set_default_sequence_semantics

  Inputs:

 Outputs:

 Purpose: 1800-2017 16.12.2 Sequence property

\*******************************************************************/

void verilog_transition_relationt::set_default_sequence_semantics(
  exprt &expr,
  bool strong)
{
  if(expr.id() == ID_sva_sequence_property)
  {
    // apply
    expr.id(strong ? ID_sva_implicit_strong : ID_sva_implicit_weak);
  }
  else if(expr.id() == ID_sva_not)
  {
    // flip
    set_default_sequence_semantics(to_sva_not_expr(expr).op(), !strong);
  }
  else
  {
    for(auto &op : expr.operands())
      set_default_sequence_semantics(op, strong);
  }
}

/*******************************************************************\

Function: verilog_transition_relationt::convert_properties

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_transition_relationt::convert_properties(const verilog_rtlt &rtl)
{
  for(auto &property : rtl.properties)
  {
    symbolt &symbol = symbol_table.get_writeable_ref(property.identifier);

    using contextt = verilog_rtl_propertyt::contextt;

    // The comment shows the property in source-level form.
    {
      exprt cond_for_comment = property.source_condition;

      if(property.context != contextt::INITIAL && !property.is_cover())
      {
        // assertions and assumptions have an implicit 'always'
        if(cond_for_comment.id() != ID_sva_always)
          cond_for_comment = sva_always_exprt{cond_for_comment};
      }

      // Module-level assumptions are not marked in the comment.
      if(property.is_assume() && property.context != contextt::MODULE_LEVEL)
        cond_for_comment = sva_assume_exprt{cond_for_comment};
      else if(property.is_cover())
        cond_for_comment = sva_cover_exprt{cond_for_comment};

      symbol.location.set_comment(to_string(cond_for_comment));
    }

    auto condition = property.condition;
    replace_previous(property.previous_slices, condition);
    auto cond = lower(condition);

    if(property.context != contextt::INITIAL && !property.is_cover())
    {
      // assertions and assumptions have an implicit 'always'
      if(cond.id() != ID_sva_always)
        cond = sva_always_exprt{cond};
    }

    if(property.is_assume())
    {
      cond = sva_assume_exprt{cond};
    }
    else if(property.is_cover())
    {
      if(property.is_sequence)
        cond = sva_cover_exprt{sva_sequence_property_exprt{cond}};
      else
        cond = sva_cover_exprt{cond};
    }

    // 1800-2017 16.12.2 Sequence property
    set_default_sequence_semantics(cond, property.is_cover());

    symbol.value = std::move(cond);
  }
}

/*******************************************************************\

Function: verilog_transition_relationt::convert

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

transt verilog_transition_relationt::convert()
{
  symbolt &module_symbol = symbol_table.get_writeable_ref(module);

  // done already?
  if(module_symbol.value.id() == ID_trans)
    return to_trans_expr(module_symbol.value);

  // construct the RTL representation, which includes
  // module instances recursively
  auto rtl = verilog_rtl(symbol_table, module, standard, message_handler);

  // Variables that are forced to a value, e.g. by a port
  // connection, become wires.
  for(auto &identifier : rtl.forced)
  {
    symbolt &symbol = symbol_table.get_writeable_ref(identifier);

    if(symbol.is_lvalue)
    {
      warning().source_location = symbol.location;
      warning() << "Making " << symbol.display_name() << " a wire" << eom;
      symbol.is_lvalue = false;
    }
  }

  transt trans{
    ID_trans,
    conjunction({}),
    conjunction({}),
    conjunction({}),
    module_symbol.type};

  convert_definitions(rtl, trans);
  convert_initial_values(rtl, trans);
  convert_constraints(rtl, trans);
  convert_properties(rtl);

  trans.invar() = conjunction(trans.invar().operands());
  trans.init() = conjunction(trans.init().operands());
  trans.trans() = conjunction(trans.trans().operands());

  module_symbol.value = trans;

  return trans;
}

/*******************************************************************\

Function: verilog_transition_relation

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

transt verilog_transition_relation(
  symbol_table_baset &symbol_table,
  const irep_idt &module_identifier,
  verilog_standardt standard,
  bool ignore_initial,
  bool initial_zero,
  message_handlert &message_handler)
{
  const namespacet ns(symbol_table);

  verilog_transition_relationt converter(
    standard,
    symbol_table,
    ns,
    module_identifier,
    ignore_initial,
    initial_zero,
    message_handler);

  try
  {
    return converter.convert();
  }
  catch(verilog_transition_relationt::errort error)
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
