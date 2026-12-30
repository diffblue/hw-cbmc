/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "instantiate_word_level.h"

#include <util/ebmc_util.h>
#include <util/expr_dag_cache.h>
#include <util/expr_util.h>

#include <ebmc/ebmc_error.h>
#include <temporal-logic/temporal_expr.h>
#include <temporal-logic/temporal_logic.h>
#include <verilog/sva_expr.h>
#include <verilog/verilog_expr.h>

#include "sequence.h"

/*******************************************************************\

Function: timeframe_identifier

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string
timeframe_identifier(const mp_integer &timeframe, const irep_idt &identifier)
{
  return id2string(identifier) + "@" + integer2string(timeframe);
}

/*******************************************************************\

Function: timeframe_symbol

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

symbol_exprt timeframe_symbol(const mp_integer &timeframe, symbol_exprt src)
{
  auto result = std::move(src);
  result.identifier(timeframe_identifier(timeframe, result.identifier()));
  return result;
}

/*******************************************************************\

   Class: wl_instantiatet

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

class wl_instantiatet
{
public:
  wl_instantiatet(const mp_integer &_no_timeframes, bool _next_symbol_allowed)
    : no_timeframes(_no_timeframes), next_symbol_allowed(_next_symbol_allowed)
  {
  }

  /// Instantiate the given expression for timeframe t
  [[nodiscard]] exprt operator()(const exprt &expr, const mp_integer &t) const
  {
    // The expression may be a DAG with shared subexpressions, which
    // are instantiated once, keeping them shared.
    expr_dag_cachet cache;
    if(auto result = instantiate_rec(expr, t, cache))
      return std::move(*result);
    else
      return expr;
  }

protected:
  const mp_integer &no_timeframes;
  bool next_symbol_allowed;

  /// The cache holds the instantiations for timeframe t.
  /// Returns {} if the expression is the same in all timeframes.
  [[nodiscard]] std::optional<exprt>
  instantiate_rec(const exprt &, const mp_integer &t, expr_dag_cachet &) const;

  /// Instantiates a node whose operands, if any, are not instantiated in
  /// the same timeframe. Returns {} if the node is the same in all
  /// timeframes. This function has a large stack frame. It is not inlined,
  /// so that its frame is not on the stack while the operands of the other
  /// nodes are instantiated.
  [[nodiscard, gnu::noinline]] std::optional<exprt>
  instantiate_node(const exprt &, const mp_integer &t) const;
};

/*******************************************************************\

Function: wl_instantiatet::instantiate_rec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<exprt> wl_instantiatet::instantiate_rec(
  const exprt &expr,
  const mp_integer &t,
  expr_dag_cachet &cache) const
{
  if(!expr.has_operands())
    return instantiate_node(expr, t);

  const bool shared = is_shared_node(expr);

  if(shared)
  {
    if(auto cached = cache.find(expr))
      return *cached;
  }

  std::optional<exprt> result;

  // These are not instantiated operand by operand. The typecast and the
  // temporal operators are rejected.
  if(
    expr.id() == ID_verilog_past || expr.id() == ID_sva_sequence_property ||
    expr.id() == ID_sva_weak || expr.id() == ID_sva_strong ||
    is_temporal_operator(expr) ||
    (expr.id() == ID_typecast && expr.type().id() == ID_bool &&
     to_typecast_expr(expr).op().type().id() == ID_verilog_sva_sequence))
  {
    result = instantiate_node(expr, t);
  }
  else
  {
    // The operands are all instantiated before the node is copied, which
    // would add references to them, see is_shared_node.
    std::vector<std::optional<exprt>> operands;
    operands.reserve(expr.operands().size());

    for(auto &op : expr.operands())
      operands.push_back(instantiate_rec(op, t, cache));

    // The node is copied only if one of its operands changes.
    for(std::size_t i = 0; i < operands.size(); i++)
    {
      if(operands[i].has_value())
      {
        if(!result.has_value())
          result = expr;

        result->operands()[i] = std::move(*operands[i]);
      }
    }
  }

  if(shared)
    cache.insert(expr, result);
  return result;
}

/*******************************************************************\

Function: wl_instantiatet::instantiate_node

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<exprt>
wl_instantiatet::instantiate_node(const exprt &expr, const mp_integer &t) const
{
  if(expr.id() == ID_next_symbol)
  {
    PRECONDITION(next_symbol_allowed);
    exprt symbol = expr;
    symbol.id(ID_symbol);
    auto u = t + 1;
    return timeframe_symbol(u, to_symbol_expr(std::move(symbol)));
  }
  else if(expr.id() == ID_symbol)
  {
    return timeframe_symbol(t, to_symbol_expr(expr));
  }
  else if(expr.id() == ID_nondet_symbol)
  {
    // A non-deterministic choice is made anew in every time frame. The
    // identifier of a nondet_symbol may be that of a symbol, e.g., of the
    // wire whose bits it gives; the prefix keeps it distinct from the
    // symbol in the same time frame.
    auto identifier = expr.get(ID_identifier);
    exprt nondet = expr;
    nondet.set(
      ID_identifier,
      timeframe_identifier(t, "nondet::" + id2string(identifier)));
    return nondet;
  }
  else if(
    expr.id() == ID_typecast && expr.type().id() == ID_bool &&
    to_typecast_expr(expr).op().type().id() == ID_verilog_sva_sequence)
  {
    // should have been done by property_obligations_rec
    PRECONDITION(false);
  }
  else if(
    expr.id() == ID_sva_sequence_property || expr.id() == ID_sva_weak ||
    expr.id() == ID_sva_strong)
  {
    // should have been done by property_obligations_rec
    PRECONDITION(false);
  }
  else if(expr.id() == ID_verilog_past)
  {
    auto &verilog_past = to_verilog_past_expr(expr);

    mp_integer ticks;
    if(to_integer_non_constant(verilog_past.ticks(), ticks))
      throw "failed to convert $past number of ticks";

    // A gated $past must have been instrumented, see instrument_past.
    if(verilog_past.has_gate())
      throw ebmc_errort() << "no support for $past with gating expression";

    if(ticks > t)
    {
      // return the 'default value' for the type
      return verilog_past.default_value();
    }
    else
    {
      // a different timeframe, hence a different cache
      return (*this)(verilog_past.what(), t - ticks);
    }
  }
  else if(is_temporal_operator(expr))
  {
    // should have been done by property_obligations_rec
    throw ebmc_errort() << "instantiate_word_level got temporal operator "
                        << expr.id();
  }

  // the node itself remains, see instantiate_rec for the operands
  return {};
}

/*******************************************************************\

Function: instantiate

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt instantiate(
  const exprt &expr,
  const mp_integer &t,
  const mp_integer &no_timeframes)
{
  wl_instantiatet wl_instantiate(no_timeframes, true);
  return wl_instantiate(expr, t);
}

/*******************************************************************\

Function: instantiate_state_predicate

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt instantiate_state_predicate(
  const exprt &expr,
  const mp_integer &current,
  const mp_integer &no_timeframes)
{
  PRECONDITION(expr.type().id() == ID_bool);
  wl_instantiatet wl_instantiate(no_timeframes, false);
  return wl_instantiate(expr, current);
}
