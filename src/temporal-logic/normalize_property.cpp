/*******************************************************************\

Module: Property Normalization

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "normalize_property.h"

#include <util/arith_tools.h>
#include <util/mathematical_types.h>
#include <util/rewrite_dag.h>
#include <util/std_expr.h>

#include <verilog/sva_expr.h>

#include "ltl.h"
#include "temporal_expr.h"
#include "temporal_logic.h"
#include "trivial_sva.h"

exprt normalize_pre_sva_non_overlapped_implication(
  sva_non_overlapped_implication_exprt expr)
{
  // a|=>b is the same as a->always[1:1] b if lhs is not a proper sequence.
  if(expr.lhs().id() == ID_sva_boolean)
  {
    const auto &lhs_cond = to_sva_boolean_expr(expr.lhs()).op();
    auto one = natural_typet{}.one_expr();
    auto ranged_always = sva_ranged_always_exprt{one, one, expr.rhs()};
    ranged_always.type() = bool_typet{};
    return or_exprt{not_exprt{lhs_cond}, ranged_always};
  }
  else
    return std::move(expr);
}

exprt normalize_pre_sva_overlapped_implication(
  sva_overlapped_implication_exprt expr)
{
  // a|->b is the same as a->b if lhs is not a proper sequence.
  if(expr.lhs().id() == ID_sva_boolean)
  {
    const auto &lhs_cond = to_sva_boolean_expr(expr.lhs()).op();
    return implies_exprt{lhs_cond, expr.rhs()};
  }
  else
    return std::move(expr);
}

static exprt normalize_property_pre(exprt expr)
{
  if(expr.id() == ID_sva_ranged_s_eventually)
  {
    // s_eventually [m:$] φ --> s_nexttime[m] s_eventually φ
    // The s_nexttime is rewritten further below.
    auto &s_eventually = to_sva_ranged_s_eventually_expr(expr);
    if(s_eventually.is_unbounded())
      expr = s_eventually.lower();
  }

  if(expr.id() == ID_sva_non_overlapped_implication)
  {
    expr = normalize_pre_sva_non_overlapped_implication(
      to_sva_non_overlapped_implication_expr(expr));
  }
  else if(expr.id() == ID_sva_overlapped_implication)
  {
    expr = normalize_pre_sva_overlapped_implication(
      to_sva_overlapped_implication_expr(expr));
  }
  else if(expr.id() == ID_sva_nexttime)
  {
    auto one = natural_typet{}.one_expr();
    expr = sva_ranged_always_exprt{
      one, one, to_sva_nexttime_expr(expr).op(), bool_typet{}};
  }
  else if(expr.id() == ID_sva_s_nexttime)
  {
    auto one = natural_typet{}.one_expr();
    expr = sva_s_always_exprt{
      one, one, to_sva_s_nexttime_expr(expr).op(), bool_typet{}};
  }
  else if(expr.id() == ID_sva_indexed_nexttime)
  {
    auto &nexttime_expr = to_sva_indexed_nexttime_expr(expr);
    expr = sva_ranged_always_exprt{
      nexttime_expr.index(),
      nexttime_expr.index(),
      nexttime_expr.op(),
      bool_typet{}};
  }
  else if(expr.id() == ID_sva_indexed_s_nexttime)
  {
    auto &nexttime_expr = to_sva_indexed_s_nexttime_expr(expr);
    expr = sva_s_always_exprt{
      nexttime_expr.index(),
      nexttime_expr.index(),
      nexttime_expr.op(),
      bool_typet{}};
  }

  return expr;
}

static exprt normalize_property_post(exprt expr)
{
  if(expr.id() == ID_R)
  {
    auto &R = to_R_expr(std::as_const(expr));
    if(R.lhs() == false)
    {
      // false R ψ ≡ G ψ
      expr = G_exprt{R.rhs()};
    }
  }

  return expr;
}

// Turn "disable iff" into an OR for assertions,
// and into an AND for cover statements.
void rewrite_disable_iff(exprt &expr, bool cover)
{
  expr = rewrite_dag(
    expr,
    [](exprt node) { return node; },
    [cover](exprt node)
    {
      if(node.id() == ID_sva_disable_iff)
      {
        auto &disable_iff = to_sva_disable_iff_expr(node);
        if(cover)
        {
          // a sva_disable_iff b --> ¬a ∧ b
          node = and_exprt{not_exprt{disable_iff.lhs()}, disable_iff.rhs()};
        }
        else // assertion
        {
          // The disable condition disables the attempt if it becomes true
          // at any cycle during the evaluation of the operand property
          // (1800-2017 16.12).  A disabled attempt evaluates to true,
          // which is exactly the semantics of "accept_on".  We rewrite to
          // accept_on; trivial_sva then simplifies it to "a ∨ b" when b
          // completes within the first cycle, and the back-ends handle the
          // general case.
          node = sva_abort_exprt{
            ID_sva_accept_on, disable_iff.lhs(), disable_iff.rhs()};
        }
      }
      else if(node.id() == ID_sva_sequence_disable_iff)
      {
        // only used in cover sequence (disable iff ...)
        PRECONDITION(cover);
        auto &disable_iff = to_sva_sequence_disable_iff_expr(node);
        auto enabled = not_exprt{disable_iff.lhs()};

        if(disable_iff.rhs().id() == ID_sva_boolean)
        {
          // a sva_disable_iff b --> ¬a and b
          node = sva_and_exprt{
            sva_boolean_exprt{std::move(enabled), verilog_sva_sequence_typet{}},
            disable_iff.rhs(),
            verilog_sva_sequence_typet{}};
        }
        else
        {
          // The condition disables the attempt if it becomes true at any
          // cycle of the match (1800-2017 16.12).
          // a sva_disable_iff b --> ¬a throughout b
          node = sva_sequence_throughout_exprt{
            std::move(enabled), disable_iff.rhs()};
          node.type() = verilog_sva_sequence_typet{};
        }
      }

      return node;
    });
}

exprt normalize_property(exprt expr)
{
  // top-level only
  if(expr.id() == ID_sva_cover)
  {
    rewrite_disable_iff(to_sva_cover_expr(expr).op(), true);
    expr = sva_always_exprt{sva_not_exprt{to_sva_cover_expr(expr).op()}};
  }
  else
  {
    rewrite_disable_iff(expr, false);
  }

  expr = trivial_sva(expr);

  // now do recursion
  expr = rewrite_dag(expr, normalize_property_pre, normalize_property_post);

  return expr;
}
