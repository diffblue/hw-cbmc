/*******************************************************************\

Module: Netlists for Properties

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "netlist_properties.h"

#include <util/std_expr.h>

#include <solvers/prop/literal_expr.h>
#include <temporal-logic/ctl.h>
#include <temporal-logic/ltl.h>
#include <temporal-logic/sva_to_ltl.h>
#include <temporal-logic/temporal_logic.h>
#include <verilog/sva_expr.h>

#include "netlist.h"
#include "netlist_boolbv.h"

/// Replaces the maximal subexpressions without temporal operator by their
/// literal. SVA is turned into LTL.
/// \return nothing if the property has no netlist equivalent
static std::optional<exprt>
convert_property(const exprt &expr, netlist_boolbvt &solver)
{
  if(is_temporal_operator(expr))
  {
    if(is_LTL_operator(expr) || is_CTL_operator(expr))
    {
      exprt copy = expr;
      for(auto &op : copy.operands())
      {
        auto op_opt = convert_property(op, solver);
        if(op_opt.has_value())
          op = op_opt.value();
        else
          return {};
      }
      return copy;
    }
    else if(is_SVA_operator(expr))
    {
      // Try to turn into LTL
      try
      {
        auto LTL = SVA_to_LTL(expr);
        return convert_property(LTL, solver);
      }
      catch(sva_to_ltl_unsupportedt)
      {
        return {};
      }
    }
    else
      return {};
  }
  else if(!has_temporal_operator(expr))
  {
    auto l = solver.convert(expr);
    return literal_exprt{l};
  }
  else if(
    expr.id() == ID_and || expr.id() == ID_or || expr.id() == ID_not ||
    expr.id() == ID_implies || expr.id() == ID_xor || expr.id() == ID_xnor ||
    (expr.id() == ID_equal && to_equal_expr(expr).lhs().type().id() == ID_bool))
  {
    exprt copy = expr;
    for(auto &op : copy.operands())
    {
      auto op_opt = convert_property(op, solver);
      if(op_opt.has_value())
        op = op_opt.value();
      else
        return {};
    }
    return copy;
  }
  else
  {
    // contains temporal operator, but not propositional skeleton
    return {};
  }
}

/// Converts the atomic (non-propositional, non-temporal) state predicates
/// of a property. Unlike convert_property, which stops at a subexpression
/// without temporal operator, this descends to the granularity at which
/// the BDD engine evaluates a property (see is_boolean_connective in
/// bdd_engine.cpp).
static void collect_atomic_propositions(
  const exprt &expr,
  netlist_boolbvt &solver,
  netlistt &dest)
{
  if(is_SVA_operator(expr))
  {
    // This includes the assumptions, which the BDD engine does not turn
    // into CTL.
    try
    {
      collect_atomic_propositions(SVA_to_LTL(expr), solver, dest);
    }
    catch(sva_to_ltl_unsupportedt)
    {
      // no engine that uses the atomic propositions supports this
    }
  }
  else if(
    expr.id() == ID_and || expr.id() == ID_or || expr.id() == ID_not ||
    expr.id() == ID_xor || expr.id() == ID_xnor || expr.id() == ID_nand ||
    expr.id() == ID_nor || expr.id() == ID_implies || expr.id() == ID_if ||
    expr.id() == ID_cond ||
    ((expr.id() == ID_equal || expr.id() == ID_notequal) &&
     to_binary_expr(expr).lhs().type().id() == ID_bool) ||
    is_temporal_operator(expr))
  {
    for(const auto &op : expr.operands())
      if(op.type().id() == ID_bool)
        collect_atomic_propositions(op, solver, dest);
  }
  else if(has_temporal_operator(expr))
  {
    // The BDD engine rejects a property with a temporal operator inside
    // an atomic proposition, e.g., toint(AX x) = 1, and the netlist
    // cannot represent the temporal operator.
  }
  else
  {
    PRECONDITION(expr.type().id() == ID_bool);

    if(dest.atomic_propositions.find(expr) != dest.atomic_propositions.end())
      return; // already converted

    dest.atomic_propositions.emplace(expr, solver.convert(expr));
  }
}

void convert_properties(
  const std::map<irep_idt, exprt> &properties,
  netlist_boolbvt &solver,
  netlistt &dest)
{
  for(const auto &[id, property_expr] : properties)
  {
    dest.properties.emplace(id, convert_property(property_expr, solver));
    collect_atomic_propositions(property_expr, solver, dest);
  }
}
