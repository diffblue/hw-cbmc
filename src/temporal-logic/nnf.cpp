/*******************************************************************\

Module: Negation Normal Form for temporal logic

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "nnf.h"

#include <util/invariant.h>
#include <util/rewrite_dag.h>

#include <verilog/sva_expr.h>

#include "ltl.h"
#include "temporal_expr.h"

#include <unordered_set>

std::optional<exprt> negate_property_node(const exprt &expr)
{
  if(expr.id() == ID_U)
  {
    // ¬(φ U ψ) ≡ (¬φ R ¬ψ)
    auto &U = to_U_expr(expr);
    return R_exprt{not_exprt{U.lhs()}, not_exprt{U.rhs()}};
  }
  else if(expr.id() == ID_R)
  {
    // ¬(φ R ψ) ≡ (¬φ U ¬ψ)
    auto &R = to_R_expr(expr);
    return U_exprt{not_exprt{R.lhs()}, not_exprt{R.rhs()}};
  }
  else if(expr.id() == ID_G)
  {
    // ¬G φ ≡ F ¬φ
    auto &G = to_G_expr(expr);
    return F_exprt{not_exprt{G.op()}};
  }
  else if(expr.id() == ID_F)
  {
    // ¬F φ ≡ G ¬φ
    auto &F = to_F_expr(expr);
    return G_exprt{not_exprt{F.op()}};
  }
  else if(expr.id() == ID_X)
  {
    // ¬X φ ≡ X ¬φ
    auto &X = to_X_expr(expr);
    return X_exprt{not_exprt{X.op()}};
  }
  else if(expr.id() == ID_implies)
  {
    // ¬(a->b) ≡ a && ¬b
    auto &implies_expr = to_implies_expr(expr);
    return and_exprt{implies_expr.lhs(), not_exprt{implies_expr.rhs()}};
  }
  else if(expr.id() == ID_and)
  {
    auto operands = expr.operands();
    for(auto &op : operands)
      op = not_exprt{op};
    return or_exprt{std::move(operands)};
  }
  else if(expr.id() == ID_or)
  {
    auto operands = expr.operands();
    for(auto &op : operands)
      op = not_exprt{op};
    return and_exprt{std::move(operands)};
  }
  else if(expr.id() == ID_not)
  {
    return to_not_expr(expr).op();
  }
  else if(expr.id() == ID_if)
  {
    // ¬(c ? a : b) ≡ (c ? ¬a : ¬b)
    auto &if_expr = to_if_expr(expr);
    return if_exprt{
      if_expr.cond(),
      not_exprt{if_expr.true_case()},
      not_exprt{if_expr.false_case()},
      if_expr.type()};
  }
  else if(
    expr.id() == ID_equal && to_equal_expr(expr).lhs().type().id() == ID_bool)
  {
    // ¬(a ↔ b) ≡ (a ∧ ¬b) ∨ (¬a ∧ b)
    auto &equal = to_equal_expr(expr);
    return or_exprt{
      and_exprt{equal.lhs(), not_exprt{equal.rhs()}},
      and_exprt{not_exprt{equal.lhs()}, equal.rhs()}};
  }
  else if(expr.id() == ID_sva_always)
  {
    // not always p --> s_eventually not p
    return sva_s_eventually_exprt{not_exprt{to_sva_always_expr(expr).op()}};
  }
  else if(expr.id() == ID_sva_ranged_always)
  {
    // not always [x:y] p --> s_eventually [x:y] not p
    auto &always = to_sva_ranged_always_expr(expr);
    return sva_ranged_s_eventually_exprt{
      always.from(), always.to(), not_exprt{always.op()}};
  }
  else if(expr.id() == ID_sva_s_always)
  {
    // not s_always [x:y] p --> eventually [x:y] not p
    auto &s_always = to_sva_s_always_expr(expr);
    return sva_eventually_exprt{
      s_always.from(), s_always.to(), not_exprt{s_always.op()}};
  }
  else if(expr.id() == ID_sva_s_eventually)
  {
    // not s_eventually p --> always not p
    return sva_always_exprt{not_exprt{to_sva_s_eventually_expr(expr).op()}};
  }
  else if(expr.id() == ID_sva_ranged_s_eventually)
  {
    // not s_eventually [x:y] p --> always [x:y] not p
    auto &s_eventually = to_sva_ranged_s_eventually_expr(expr);
    return sva_ranged_always_exprt{
      s_eventually.from(), s_eventually.to(), not_exprt{s_eventually.op()}};
  }
  else if(expr.id() == ID_sva_eventually)
  {
    // not eventually[i:j] p --> s_always[i:j] not p
    auto &eventually = to_sva_eventually_expr(expr);
    return sva_s_always_exprt{
      eventually.from(), eventually.to(), not_exprt{eventually.op()}};
  }
  else if(
    expr.id() == ID_sva_accept_on || expr.id() == ID_sva_reject_on ||
    expr.id() == ID_sva_sync_accept_on || expr.id() == ID_sva_sync_reject_on)
  {
    // 1800 2017 16.12.14
    // not accept_on(c) p --> reject_on(c) not p
    // not reject_on(c) p --> accept_on(c) not p
    // and the same for the sync_ variants
    auto &abort = to_sva_abort_expr(expr);
    irep_idt dual_id;
    if(expr.id() == ID_sva_accept_on)
      dual_id = ID_sva_reject_on;
    else if(expr.id() == ID_sva_reject_on)
      dual_id = ID_sva_accept_on;
    else if(expr.id() == ID_sva_sync_accept_on)
      dual_id = ID_sva_sync_reject_on;
    else
      dual_id = ID_sva_sync_accept_on;
    return sva_abort_exprt{
      dual_id, abort.condition(), not_exprt{abort.property()}};
  }
  else if(expr.id() == ID_sva_until)
  {
    // ¬(φ weakU ψ) ≡ (¬φ strongR ¬ψ) ≡ (¬ψ strongU (¬ψ ∧ ¬φ)) ≡ (¬ψ s_until_with ¬φ)
    // Note that LHS and RHS are swapped.
    auto &until = to_sva_until_expr(expr);
    return sva_s_until_with_exprt{
      not_exprt{until.rhs()}, not_exprt{until.lhs()}};
  }
  else if(expr.id() == ID_sva_s_until)
  {
    // ¬(φ strongU ψ) ≡ (¬φ weakR ¬ψ) ≡ (¬ψ weakU (¬ψ ∧ ¬φ)) ≡ (¬ψ until_with ¬φ)
    // Note that LHS and RHS are swapped.
    auto &s_until = to_sva_s_until_expr(expr);
    return sva_until_with_exprt{
      not_exprt{s_until.rhs()}, not_exprt{s_until.lhs()}};
  }
  else if(expr.id() == ID_sva_until_with)
  {
    // ¬(φ until_with ψ) ≡ ¬(φ until (φ ∧ ψ)) ≡ ¬(ψ weakR φ) ≡ (¬ψ strongU ¬φ)
    // Note LHS and RHS are swapped.
    auto &until_with = to_sva_until_with_expr(expr);
    return sva_s_until_exprt{
      not_exprt{until_with.rhs()}, not_exprt{until_with.lhs()}};
  }
  else if(expr.id() == ID_sva_s_until_with)
  {
    // ¬(φ s_until_with ψ) ≡ ¬(φ s_until (φ ∧ ψ)) ≡ ¬(ψ strongR φ) ≡ (¬φ weakU ¬ψ)
    // Note LHS and RHS are swapped.
    auto &s_until_with = to_sva_s_until_with_expr(expr);
    return sva_until_exprt{
      not_exprt{s_until_with.rhs()}, not_exprt{s_until_with.lhs()}};
  }
  else if(expr.id() == ID_sva_overlapped_followed_by)
  {
    // 1800 2017 16.12.9
    // !(a #-# b)   --->   a |-> !b
    auto &followed_by = to_sva_followed_by_expr(expr);
    auto not_b = not_exprt{followed_by.consequent()};
    return sva_overlapped_implication_exprt{followed_by.antecedent(), not_b};
  }
  else if(expr.id() == ID_sva_nonoverlapped_followed_by)
  {
    // 1800 2017 16.12.9
    // !(a #=# b)   --->   a |=> !b
    auto &followed_by = to_sva_followed_by_expr(expr);
    auto not_b = not_exprt{followed_by.consequent()};
    return sva_non_overlapped_implication_exprt{
      followed_by.antecedent(), not_b};
  }
  else if(expr.id() == ID_sva_overlapped_implication)
  {
    // 1800 2017 16.12.9
    // !(a |-> b)   --->   a #-# !b
    auto &implication = to_sva_implication_base_expr(expr);
    auto not_b = not_exprt{implication.consequent()};
    return sva_followed_by_exprt{
      implication.antecedent(), ID_sva_overlapped_followed_by, not_b};
  }
  else if(expr.id() == ID_sva_non_overlapped_implication)
  {
    // 1800 2017 16.12.9
    // !(a |=> b)   --->   a #=# !b
    auto &implication = to_sva_implication_base_expr(expr);
    auto not_b = not_exprt{implication.consequent()};
    return sva_followed_by_exprt{
      implication.antecedent(), ID_sva_nonoverlapped_followed_by, not_b};
  }
  else
    return {};
}

namespace
{
/// The results for shared sub-expressions, which are rewritten once
struct nnf_cachet
{
  expr_dag_cachet positive, negated;
};
} // namespace

static exprt property_nnf_rec(const exprt &, nnf_cachet &);

static exprt property_nnf_node(exprt expr, nnf_cachet &cache)
{
  auto rec = [&cache](const exprt &op) { return property_nnf_rec(op, cache); };

  // Do the node
  if(expr.id() == ID_not)
  {
    const auto &op = to_not_expr(std::as_const(expr)).op();

    // The negation of a shared operand may be a new node each time.
    if(auto cached = cache.negated.find(op))
      return *cached;

    auto node_opt = negate_property_node(op);
    exprt result;

    if(node_opt.has_value())
    {
      // The root of the result may itself need rewriting, e.g.,
      // ¬¬(a → b) yields a → b, and ¬¬¬φ yields ¬φ. Hence, recurse on
      // the full result, not just its operands. This terminates, as any
      // negation in the result is applied to a proper subterm of op.
      result = rec(*node_opt);
    }
    else
    {
      // We cannot push the negation further. The operand is not an
      // implication, Boolean equality or negation, as negate_property_node
      // handles these. Do the operands of the operand, recursively.
      exprt new_op = op;
      rewrite_operands(new_op, rec);

      if(&std::as_const(new_op).read() == &op.read())
        result = expr;
      else
        result = not_exprt{std::move(new_op)};
    }

    cache.negated.insert(op, result);
    return result;
  }
  else if(expr.id() == ID_implies)
  {
    auto &implies = to_implies_expr(std::as_const(expr));
    expr = or_exprt{not_exprt{implies.lhs()}, implies.rhs()};
  }
  else if(
    expr.id() == ID_equal &&
    to_equal_expr(std::as_const(expr)).lhs().type().id() == ID_bool)
  {
    auto &equal = to_equal_expr(std::as_const(expr));
    expr = and_exprt{
      implies_exprt{equal.lhs(), equal.rhs()},
      implies_exprt{equal.rhs(), equal.lhs()}};
  }

  // Do the operands, recursively
  rewrite_operands(expr, rec);

  return expr;
}

static exprt property_nnf_rec(const exprt &expr, nnf_cachet &cache)
{
  if(auto cached = cache.positive.find(expr))
    return *cached;

  auto result = property_nnf_node(expr, cache);
  cache.positive.insert(expr, result);
  return result;
}

exprt property_nnf(exprt expr)
{
  nnf_cachet cache;
  auto result = property_nnf_rec(expr, cache);
  POSTCONDITION(is_property_nnf(result));
  return result;
}

static bool is_property_nnf_rec(
  const exprt &expr,
  std::unordered_set<const void *> &visited)
{
  // shared sub-expressions are checked once
  if(!visited.insert(&expr.read()).second)
    return true;

  if(expr.id() == ID_not)
  {
    // Negations must not be pushable any further.
    if(negate_property_node(to_not_expr(expr).op()).has_value())
      return false;
  }
  else if(expr.id() == ID_implies)
    return false;
  else if(
    expr.id() == ID_equal && to_equal_expr(expr).lhs().type().id() == ID_bool)
  {
    return false;
  }

  for(auto &op : expr.operands())
    if(!is_property_nnf_rec(op, visited))
      return false;

  return true;
}

bool is_property_nnf(const exprt &expr)
{
  std::unordered_set<const void *> visited;
  return is_property_nnf_rec(expr, visited);
}
