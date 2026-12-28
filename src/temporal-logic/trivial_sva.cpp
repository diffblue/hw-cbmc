/*******************************************************************\

Module: Trivial SVA

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "trivial_sva.h"

#include <util/mathematical_types.h>
#include <util/rewrite_dag.h>

#include <verilog/sva_expr.h>

#include "temporal_logic.h"

static std::optional<exprt> is_state_predicate(const exprt &expr)
{
  if(expr.id() == ID_sva_boolean)
    return to_sva_boolean_expr(expr).op();
  else
    return {};
}

// A property operand that completes within the first cycle, i.e., that
// does not contain any temporal operator.  Returns its Boolean form, if
// applicable.  This recognizes both sva_boolean wrappers and plain
// Boolean expressions.
static std::optional<exprt> is_first_cycle_property(const exprt &expr)
{
  if(expr.id() == ID_sva_boolean)
    return to_sva_boolean_expr(expr).op();
  else if(expr.type().id() == ID_bool && !has_temporal_operator(expr))
    return expr;
  else
    return {};
}

static exprt trivial_sva_pre(exprt expr)
{
  if(std::as_const(expr).type().id() == ID_verilog_sva_property)
  {
    expr.type() = bool_typet{};
  }

  return expr;
}

static exprt trivial_sva_post(exprt expr)
{
  if(expr.id() == ID_sva_overlapped_implication)
  {
    // Same as regular implication if lhs is not a proper sequence.
    auto &sva_implication = to_sva_overlapped_implication_expr(expr);

    auto lhs = is_state_predicate(sva_implication.lhs());
    auto rhs = is_state_predicate(sva_implication.rhs());

    if(lhs.has_value() && rhs.has_value())
      expr = implies_exprt{*lhs, *rhs};
    else if(lhs.has_value() && !rhs.has_value())
      expr = implies_exprt{*lhs, sva_implication.rhs()};
  }
  else if(expr.id() == ID_sva_non_overlapped_implication)
  {
    // a|=>b is the same as a->always[1:1] b if lhs is not a proper sequence.
    auto &sva_implication = to_sva_non_overlapped_implication_expr(expr);

    auto lhs = is_state_predicate(sva_implication.lhs());

    if(lhs.has_value())
    {
      auto one = natural_typet{}.one_expr();
      auto ranged_always =
        sva_ranged_always_exprt{one, one, sva_implication.rhs()};
      ranged_always.type() = bool_typet{};
      return or_exprt{not_exprt{*lhs}, ranged_always};
    }
  }
  else if(expr.id() == ID_sva_iff)
  {
    auto &sva_iff = to_sva_iff_expr(expr);
    expr = equal_exprt{sva_iff.lhs(), sva_iff.rhs()};
  }
  else if(expr.id() == ID_sva_implies)
  {
    auto &sva_implies = to_sva_implies_expr(expr);
    expr = implies_exprt{sva_implies.lhs(), sva_implies.rhs()};
  }
  else if(expr.id() == ID_sva_and)
  {
    auto &sva_and = to_sva_and_expr(expr);

    // can be sequence or property
    if(expr.type().id() == ID_verilog_sva_sequence)
    {
      // Same as a ∧ b if the expression is not a sequence.
      auto lhs = is_state_predicate(sva_and.lhs());
      auto rhs = is_state_predicate(sva_and.rhs());

      if(lhs.has_value() && rhs.has_value())
        expr = sva_boolean_exprt{and_exprt{*lhs, *rhs}, expr.type()};
    }
    else
    {
      expr = and_exprt{sva_and.lhs(), sva_and.rhs()};
    }
  }
  else if(expr.id() == ID_sva_or)
  {
    auto &sva_or = to_sva_or_expr(expr);

    // can be sequence or property
    if(expr.type().id() == ID_verilog_sva_sequence)
    {
      // Same as a ∨ b if the expression is not a sequence.
      auto lhs = is_state_predicate(sva_or.lhs());
      auto rhs = is_state_predicate(sva_or.rhs());

      if(lhs.has_value() && rhs.has_value())
        expr = sva_boolean_exprt{or_exprt{*lhs, *rhs}, expr.type()};
    }
    else
    {
      expr = or_exprt{sva_or.lhs(), sva_or.rhs()};
    }
  }
  else if(expr.id() == ID_sva_not)
  {
    // Same as regular 'not'. These do not apply to sequences.
    expr = not_exprt{to_sva_not_expr(expr).op()};
  }
  else if(expr.id() == ID_sva_if)
  {
    auto &sva_if_expr = to_sva_if_expr(expr);
    auto false_case = sva_if_expr.false_case().is_nil()
                        ? true_exprt{}
                        : sva_if_expr.false_case();
    expr = if_exprt{sva_if_expr.cond(), sva_if_expr.true_case(), false_case};
  }
  else if(expr.id() == ID_sva_accept_on || expr.id() == ID_sva_sync_accept_on)
  {
    // The abort condition is checked at every cycle until the evaluation
    // of the operand property completes (1800-2017 16.12.11).  This is
    // only equivalent to "c ∨ p" when p is a state predicate, i.e., it
    // completes within the first cycle.  Otherwise the abort is kept and
    // handled by the back-ends.
    auto &sva_abort_expr = to_sva_abort_expr(expr);
    auto property = is_first_cycle_property(sva_abort_expr.property());
    if(property.has_value())
      expr = or_exprt{sva_abort_expr.condition(), *property};
  }
  else if(expr.id() == ID_sva_reject_on || expr.id() == ID_sva_sync_reject_on)
  {
    // The abort condition is checked at every cycle until the evaluation
    // of the operand property completes (1800-2017 16.12.11).  This is
    // only equivalent to "¬c ∧ p" when p is a state predicate, i.e., it
    // completes within the first cycle.  Otherwise the abort is kept and
    // handled by the back-ends.
    auto &sva_abort_expr = to_sva_abort_expr(expr);
    auto property = is_first_cycle_property(sva_abort_expr.property());
    if(property.has_value())
      expr = and_exprt{not_exprt{sva_abort_expr.condition()}, *property};
  }
  else if(expr.id() == ID_sva_case)
  {
    expr = to_sva_case_expr(expr).lower();
  }
  else if(
    expr.id() == ID_sva_weak || expr.id() == ID_sva_strong ||
    expr.id() == ID_sva_implicit_weak || expr.id() == ID_sva_implicit_strong)
  {
    // We simplify sequences to boolean expressions, and hence can drop
    // the sva_sequence_property converter
    auto &sequence = to_sva_sequence_property_expr_base(expr).sequence();
    auto pred_opt = is_state_predicate(sequence);
    if(pred_opt.has_value())
      return *pred_opt;
  }

  return expr;
}

exprt trivial_sva(exprt expr)
{
  return rewrite_dag(expr, trivial_sva_pre, trivial_sva_post);
}
