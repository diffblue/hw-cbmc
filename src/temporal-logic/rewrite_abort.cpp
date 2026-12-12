/*******************************************************************\

Module: Elimination of the SVA Abort Operators

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "rewrite_abort.h"

#include <util/arith_tools.h>
#include <util/std_expr.h>

#include <verilog/sva_expr.h>

#include "ltl.h"
#include "nnf.h"
#include "temporal_logic.h"

/// The abort condition excuses the given obligation.
static exprt guard(const exprt &condition, exprt what)
{
  return or_exprt{condition, std::move(what)};
}

static exprt abort_rec(const exprt &property, const exprt &condition);

/// The rewrite of always [from:to] φ (when \p conjunctive) or of
/// s_eventually [from:to] φ, given the rewrite \p op of φ.  An empty \p to
/// denotes an unbounded range.
static exprt abort_ranged(
  const mp_integer &from,
  const std::optional<mp_integer> &to,
  const exprt &op,
  const exprt &condition,
  bool conjunctive)
{
  if(from > 0)
  {
    // always [m:n] φ is X always [m-1:n-1] φ, and likewise for s_eventually
    auto to_minus_one =
      to.has_value() ? std::optional<mp_integer>{*to - 1} : std::nullopt;

    return guard(
      condition,
      X_exprt{
        abort_ranged(from - 1, to_minus_one, op, condition, conjunctive)});
  }

  if(!to.has_value())
  {
    // always [0:$] φ is G φ, and s_eventually [0:$] φ is F φ
    if(conjunctive)
      return weak_U_exprt{op, condition};
    else
      return F_exprt{op};
  }

  if(*to <= 0)
    return op;

  auto rest = guard(
    condition, X_exprt{abort_ranged(0, *to - 1, op, condition, conjunctive)});

  if(conjunctive)
    return and_exprt{op, std::move(rest)};
  else
    return or_exprt{op, std::move(rest)};
}

/// The rewrite of one of the bounded or unbounded ranged operators.
static exprt
abort_ranged(const exprt &property, const exprt &condition, bool conjunctive)
{
  auto &ranged = to_sva_ranged_predicate_exprt(property);
  auto from = numeric_cast_v<mp_integer>(ranged.from());

  // op1() is nil for a single index, and infinity for an unbounded range
  std::optional<mp_integer> to;

  if(!ranged.is_range())
    to = from;
  else if(!ranged.is_unbounded())
    to = numeric_cast_v<mp_integer>(to_constant_expr(ranged.to()));

  return abort_ranged(
    from, to, abort_rec(ranged.op(), condition), condition, conjunctive);
}

/// The rewrite A(\p property) of the operand of accept_on(\p condition).
/// The property is expected to be in negation normal form.
static exprt abort_rec(const exprt &property, const exprt &condition)
{
  // A state predicate is excused by the abort condition.
  if(!has_temporal_operator(property))
    return guard(condition, property);

  auto id = property.id();

  if(id == ID_and || id == ID_or)
  {
    // The abort condition distributes over the Boolean connectives.
    auto result = property;

    for(auto &op : result.operands())
      op = abort_rec(op, condition);

    return result;
  }
  else if(id == ID_X)
  {
    return guard(
      condition, X_exprt{abort_rec(to_X_expr(property).op(), condition)});
  }
  else if(id == ID_F)
  {
    return F_exprt{abort_rec(to_F_expr(property).op(), condition)};
  }
  else if(id == ID_sva_s_eventually)
  {
    return F_exprt{
      abort_rec(to_sva_s_eventually_expr(property).op(), condition)};
  }
  else if(id == ID_G)
  {
    return weak_U_exprt{
      abort_rec(to_G_expr(property).op(), condition), condition};
  }
  else if(id == ID_sva_always)
  {
    return weak_U_exprt{
      abort_rec(to_sva_always_expr(property).op(), condition), condition};
  }
  else if(id == ID_U || id == ID_sva_s_until)
  {
    auto &binary = to_binary_expr(property);
    return U_exprt{
      abort_rec(binary.lhs(), condition), abort_rec(binary.rhs(), condition)};
  }
  else if(id == ID_weak_U || id == ID_sva_until)
  {
    auto &binary = to_binary_expr(property);
    return weak_U_exprt{
      abort_rec(binary.lhs(), condition), abort_rec(binary.rhs(), condition)};
  }
  else if(id == ID_R)
  {
    auto &binary = to_binary_expr(property);
    return R_exprt{
      abort_rec(binary.lhs(), condition), abort_rec(binary.rhs(), condition)};
  }
  else if(id == ID_strong_R)
  {
    auto &binary = to_binary_expr(property);
    return strong_R_exprt{
      abort_rec(binary.lhs(), condition), abort_rec(binary.rhs(), condition)};
  }
  else if(id == ID_sva_until_with)
  {
    // weak release with swapped operands
    auto &binary = to_binary_expr(property);
    return R_exprt{
      abort_rec(binary.rhs(), condition), abort_rec(binary.lhs(), condition)};
  }
  else if(id == ID_sva_s_until_with)
  {
    // strong release with swapped operands
    auto &binary = to_binary_expr(property);
    return strong_R_exprt{
      abort_rec(binary.rhs(), condition), abort_rec(binary.lhs(), condition)};
  }
  else if(id == ID_sva_ranged_always || id == ID_sva_s_always)
  {
    return abort_ranged(property, condition, true);
  }
  else if(id == ID_sva_ranged_s_eventually || id == ID_sva_eventually)
  {
    return abort_ranged(property, condition, false);
  }
  else if(id == ID_not)
  {
    // property_nnf was unable to push the negation inwards; report the
    // operator that it got stuck on.
    throw rewrite_abort_unsupportedt{to_not_expr(property).op()};
  }
  else
  {
    // Sequences, in particular, end up here.
    throw rewrite_abort_unsupportedt{property};
  }
}

exprt rewrite_abort(exprt expr)
{
  // Bottom-up, so that a nested abort is eliminated first.
  for(auto &op : expr.operands())
    op = rewrite_abort(op);

  auto id = expr.id();

  if(id == ID_sva_accept_on || id == ID_sva_sync_accept_on)
  {
    auto &abort_expr = to_sva_abort_expr(expr);

    return abort_rec(
      property_nnf(abort_expr.property()), abort_expr.condition());
  }
  else if(id == ID_sva_reject_on || id == ID_sva_sync_reject_on)
  {
    // reject_on(b) φ is ¬accept_on(b) ¬φ, 1800-2017 16.12.14
    auto &abort_expr = to_sva_abort_expr(expr);

    return not_exprt{abort_rec(
      property_nnf(not_exprt{abort_expr.property()}), abort_expr.condition())};
  }

  return expr;
}
