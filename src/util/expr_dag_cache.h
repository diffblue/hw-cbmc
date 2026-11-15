/*******************************************************************\

Module: Cache for Transformations of Expression DAGs

Author: Yakir Vizel, yvizel@amazon.com

\*******************************************************************/

#ifndef CPROVER_UTIL_EXPR_DAG_CACHE_H
#define CPROVER_UTIL_EXPR_DAG_CACHE_H

#include <util/expr.h>

#include <unordered_map>
#include <utility>

/// The expressions built for a design are DAGs, which may be
/// exponentially larger when expanded into trees, e.g., the value of a
/// variable that is updated by a sequence of if statements. A recursive
/// transformation that rewrites the operands of each node visits each
/// path through the DAG, and returns a tree. This cache maps the nodes
/// of the DAG that have been transformed already to the result, by node
/// identity, so that each node is transformed once, and the result is
/// a DAG again.
/// The cache must only be used for transformations whose result depends
/// on the node only.
class expr_dag_cachet
{
public:
  /// \return the cached result for \p src, or nullptr
  const exprt *find(const exprt &src) const
  {
    auto it = map.find(&src.read());
    return it == map.end() ? nullptr : &it->second.second;
  }

  void insert(const exprt &src, exprt result)
  {
    map.emplace(&src.read(), std::make_pair(src, std::move(result)));
  }

private:
  // The source expression is kept, so that its node is not freed and
  // the address of the node is not reused for a different node.
  std::unordered_map<const void *, std::pair<exprt, exprt>> map;
};

#endif // CPROVER_UTIL_EXPR_DAG_CACHE_H
