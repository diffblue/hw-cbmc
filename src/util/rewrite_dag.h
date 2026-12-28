/*******************************************************************\

Module: Rewriting of Expressions with Shared Sub-Expressions

Author: Yakir Vizel, yvizel@amazon.com

\*******************************************************************/

#ifndef CPROVER_UTIL_REWRITE_DAG_H
#define CPROVER_UTIL_REWRITE_DAG_H

#include <util/expr_dag_cache.h>

#include <functional>
#include <unordered_set>
#include <vector>

/// Rewrites the operands of \p expr using \p rec. The node is only copied if
/// an operand changes; a non-const access to an unchanged node would un-share
/// it, which turns a DAG into a tree.
template <typename rect>
void rewrite_operands(exprt &expr, rect rec)
{
  exprt::operandst operands;
  bool changed = false;

  for(const auto &op : std::as_const(expr).operands())
  {
    operands.push_back(rec(op));
    changed = changed || &operands.back().read() != &op.read();
  }

  if(changed)
    expr.operands() = std::move(operands);
}

/// Rewrites an expression, applying \p pre to each node before its operands
/// are rewritten, and \p post afterwards. Sub-expressions that are shared are
/// rewritten once, and remain shared. This matters for expressions that are
/// exponentially larger when viewed as a tree, e.g., those obtained from
/// inlining functions. The functions \p pre and \p post take and return an
/// exprt, and must not call a non-const method on a node that they do not
/// change.
template <typename pret, typename postt>
exprt rewrite_dag(
  const exprt &src,
  const pret &pre,
  const postt &post,
  expr_dag_cachet &cache)
{
  if(auto cached = cache.find(src))
    return *cached;

  exprt expr = pre(src);

  rewrite_operands(
    expr,
    [&pre, &post, &cache](const exprt &op)
    { return rewrite_dag(op, pre, post, cache); });

  exprt result = post(std::move(expr));
  cache.insert(src, result);
  return result;
}

template <typename pret, typename postt>
exprt rewrite_dag(const exprt &src, const pret &pre, const postt &post)
{
  expr_dag_cachet cache;
  return rewrite_dag(src, pre, post, cache);
}

/// Like has_subexpr, but visits shared sub-expressions once. This matters
/// for expressions that are exponentially larger when viewed as a tree.
inline bool has_shared_subexpr(
  const exprt &expr,
  const std::function<bool(const exprt &)> &pred)
{
  std::vector<const exprt *> stack = {&expr};
  std::unordered_set<const void *> visited;

  while(!stack.empty())
  {
    const exprt &node = *stack.back();
    stack.pop_back();

    if(!visited.insert(&node.read()).second)
      continue;

    if(pred(node))
      return true;

    for(const auto &op : node.operands())
      stack.push_back(&op);
  }

  return false;
}

/// Like has_subexpr, but visits shared sub-expressions once
inline bool has_shared_subexpr(const exprt &expr, const irep_idt &id)
{
  return has_shared_subexpr(
    expr, [&id](const exprt &subexpr) { return subexpr.id() == id; });
}

#endif // CPROVER_UTIL_REWRITE_DAG_H
