/*******************************************************************\

Module: $past Instrumentation

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "instrument_past.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/expr_iterator.h>
#include <util/invariant.h>
#include <util/mathematical_expr.h>
#include <util/mathematical_types.h>
#include <util/prefix.h>
#include <util/replace_expr.h>
#include <util/symbol_table_base.h>

#include <ebmc/ebmc_error.h>

#include "verilog_expr.h"

#include <set>

/// the prefix of the identifiers of the auxiliary state variables
static const char past_prefix[] = "ebmc::$past";

bool is_sampled_value_function(const function_call_exprt &call)
{
  if(!call.is_system_function_call())
    return false;

  auto base_name = to_verilog_identifier_expr(call.function()).base_name();

  return base_name == "$past" || base_name == "$stable" ||
         base_name == "$rose" || base_name == "$fell" ||
         base_name == "$changed";
}

exprt lower_sampled_value_function(const function_call_exprt &call)
{
  PRECONDITION(is_sampled_value_function(call));

  auto base_name = to_verilog_identifier_expr(call.function()).base_name();

  if(base_name == "$past")
  {
    auto &what = call.arguments()[0];
    exprt ticks = call.arguments().size() < 2 ? from_integer(1, integer_typet{})
                                              : call.arguments()[1];

    if(auto ticks_int_opt = numeric_cast<mp_integer>(ticks))
    {
      if(*ticks_int_opt < 0)
      {
        throw ebmc_errort().with_location(call.source_location())
          << "$past with negative number of ticks";
      }

      // The value now. The argument may contain further $past.
      if(*ticks_int_opt == 0)
        return what;

      // $past(x) and $past(x, 1) are the same
      ticks = from_integer(*ticks_int_opt, integer_typet{});
    }

    if(call.arguments().size() >= 3)
    {
      // gated, 1800-2017 16.9.3
      auto &gate = call.arguments()[2];
      return verilog_past_exprt{what, ticks, gate}.with_source_location(call);
    }
    else
      return verilog_past_exprt{what, ticks}.with_source_location(call);
  }
  else
  {
    // $stable, $rose, $fell, $changed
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
}

/// Rewrites the calls to the sampled value functions in the given
/// expression, as the transition relation does for those in the design.
static exprt lower_sampled_value_functions(exprt expr)
{
  for(auto &op : expr.operands())
    op = lower_sampled_value_functions(std::move(op));

  if(expr.id() == ID_function_call && expr.operands().size() == 2)
  {
    auto &call = to_function_call_expr(expr);
    if(is_sampled_value_function(call))
      return lower_sampled_value_function(call);
  }

  return expr;
}

// The set is ordered to get a stable numbering
using past_sett = std::set<verilog_past_exprt>;

static void collect_past(const exprt &expr, past_sett &past_set)
{
  for(auto it = expr.depth_begin(); it != expr.depth_end(); ++it)
  {
    if(it->id() == ID_verilog_past)
      past_set.insert(to_verilog_past_expr(*it));
  }
}

/// Adds missing $past(x, y) when $past(x, z) with z>y exists.
static void complete_past_set(past_sett &past_set)
{
  past_sett new_entries;

  for(const auto &past_expr : past_set)
  {
    auto ticks_int_opt = numeric_cast<mp_integer>(past_expr.ticks());
    if(!ticks_int_opt.has_value())
      throw ebmc_errort() << "$past with non-constant number of ticks";

    for(mp_integer i = 1; i < *ticks_int_opt; ++i)
    {
      auto new_past_expr = past_expr;
      new_past_expr.ticks() = from_integer(i, new_past_expr.ticks().type());
      new_entries.insert(new_past_expr);
    }
  }

  // now merge in the new entries
  past_set.insert(new_entries.begin(), new_entries.end());
}

static replace_mapt model_past(
  const past_sett &past_set,
  transt &trans,
  const irep_idt &module_identifier,
  symbol_table_baset &symbol_table)
{
  const irep_idt mode = symbol_table.lookup_ref(module_identifier).mode;
  const irep_idt module = symbol_table.lookup_ref(module_identifier).module;

  // The auxiliary state variables that there are already, e.g., when
  // the expression is given on the command line and the design uses the
  // same $past. Their value is the $past expression they stand for.
  replace_mapt past_map;

  for(auto &[identifier, symbol] : symbol_table.symbols)
  {
    if(has_prefix(id2string(identifier), past_prefix))
      past_map[symbol.value] = symbol.symbol_expr();
  }

  // the numbering continues
  std::size_t number = past_map.size();

  // the $past expressions that have no state variable yet
  past_sett new_past_set;

  for(auto &past_expr : past_set)
  {
    if(past_map.find(past_expr) == past_map.end())
      new_past_set.insert(past_expr);
  }

  for(auto &past_expr : new_past_set)
  {
    auto ticks_int_opt = numeric_cast<mp_integer>(past_expr.ticks());
    if(!ticks_int_opt.has_value())
      throw ebmc_errort() << "$past with non-constant number of ticks";

    // lower_sampled_value_function replaces $past with zero ticks
    // by its argument, and rejects a negative number of ticks
    DATA_INVARIANT(*ticks_int_opt >= 1, "$past must have at least one tick");

    // construct a fresh symbol
    number++;
    const irep_idt identifier = past_prefix + std::to_string(number) + "@" +
                                integer2string(*ticks_int_opt);
    const symbol_exprt symbol_expr(identifier, past_expr.type());

    // add to symbol table
    {
      symbolt symbol{identifier, past_expr.type(), mode};
      symbol.is_state_var = true;
      symbol.module = module;
      symbol.value = past_expr;
      symbol_table.add(std::move(symbol));
    }

    past_map[past_expr] = symbol_expr;
  }

  // Now generate constraints
  exprt::operandst init_conjuncts;

  for(auto &past_expr : new_past_set)
  {
    auto symbol_expr = past_map[past_expr];

    // These start with zero
    init_conjuncts.push_back(
      equal_exprt{symbol_expr, past_expr.default_value()});
  }

  if(!init_conjuncts.empty())
    trans.init() = and_exprt{trans.init(), conjunction(init_conjuncts)};

  exprt::operandst trans_conjuncts;

  for(auto &past_expr : new_past_set)
  {
    auto ticks_int_opt = numeric_cast<mp_integer>(past_expr.ticks());
    if(!ticks_int_opt.has_value())
      throw ebmc_errort() << "$past with non-constant number of ticks";

    auto symbol_expr = past_map[past_expr];

    exprt next_symbol_expr = to_symbol_expr(symbol_expr);
    next_symbol_expr.id(ID_next_symbol);

    exprt rhs;

    if(*ticks_int_opt == 1)
      rhs = past_expr.what();
    else
    {
      auto new_past_expr = past_expr;
      new_past_expr.ticks() =
        from_integer(*ticks_int_opt - 1, new_past_expr.ticks().type());
      // Must be in map, guaranteed by complete_past_set
      auto map_entry = past_map.find(new_past_expr);
      CHECK_RETURN(map_entry != past_map.end());
      rhs = map_entry->second;
    }

    // With a gate, the value only advances at ticks at which the
    // gate holds, 1800-2017 16.9.3.
    if(past_expr.has_gate())
      rhs = if_exprt{past_expr.gate(), rhs, symbol_expr};

    trans_conjuncts.push_back(equal_exprt{next_symbol_expr, rhs});
  }

  if(!trans_conjuncts.empty())
    trans.trans() = and_exprt{trans.trans(), conjunction(trans_conjuncts)};

  return past_map;
}

void instrument_past(
  transt &trans,
  const std::vector<irep_idt> &property_identifiers,
  const irep_idt &module_identifier,
  symbol_table_baset &symbol_table)
{
  past_sett past_set;
  collect_past(trans, past_set);

  for(auto &identifier : property_identifiers)
    collect_past(symbol_table.lookup_ref(identifier).value, past_set);

  if(past_set.empty())
    return;

  complete_past_set(past_set);

  auto past_map = model_past(past_set, trans, module_identifier, symbol_table);

  replace_expr(past_map, trans);

  for(auto &identifier : property_identifiers)
    replace_expr(past_map, symbol_table.get_writeable_ref(identifier).value);
}

void instrument_past(
  transt &trans,
  exprt &expr,
  const irep_idt &module_identifier,
  symbol_table_baset &symbol_table)
{
  expr = lower_sampled_value_functions(std::move(expr));

  past_sett past_set;
  collect_past(expr, past_set);

  if(past_set.empty())
    return;

  complete_past_set(past_set);

  auto past_map = model_past(past_set, trans, module_identifier, symbol_table);

  // the constraints of the new state variables may contain $past
  replace_expr(past_map, trans);
  replace_expr(past_map, expr);
}
