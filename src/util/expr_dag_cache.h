/*******************************************************************\

Module: Cache for Transformations of Expression DAGs

Author: Yakir Vizel, yvizel@amazon.com

\*******************************************************************/

#ifndef CPROVER_UTIL_EXPR_DAG_CACHE_H
#define CPROVER_UTIL_EXPR_DAG_CACHE_H

#include <util/expr.h>

#include <optional>
#include <unordered_map>
#include <utility>

/// False iff there is only one reference to the node of \p src. A traversal
/// of a DAG reaches such a node only once, given that it visits each node
/// with more than one reference once. The answer must be taken before the
/// traversal copies the parent of \p src, which adds references.
inline bool is_shared_node(const exprt &src)
{
  return src.read().ref_count > 1;
}

/// The expressions built for a design are DAGs, which may be
/// exponentially larger when expanded into trees, e.g., the value of a
/// variable that is updated by a sequence of if statements. A recursive
/// transformation that rewrites the operands of each node visits each
/// path through the DAG, and returns a tree. This cache maps the nodes
/// of the DAG that have been transformed already to the result, by node
/// identity, so that each node is transformed once, and the result is
/// a DAG again.
/// A rewrite returns {} for a node that it leaves as it is, so that the
/// caller keeps the original node, which stays shared with its other uses;
/// the cache records that, too.
/// The cache must only be used for transformations whose result depends
/// on the node only.
/// Only nodes with more than one reference are kept, see is_shared_node.
/// Much of the RTL construction yields expressions that are large trees,
/// for which an entry per node would increase the memory use and the run
/// time noticeably.
class expr_dag_cachet
{
public:
  /// \return the cached result for \p src, which is {} if the
  /// transformation leaves \p src as it is, or nullptr if there is none
  const std::optional<exprt> *find(const exprt &src) const
  {
    auto it = map.find(&src.read());
    return it == map.end() ? nullptr : &it->second.second;
  }

  /// Records the result for \p src, which is shared, see is_shared_node
  void insert(const exprt &src, std::optional<exprt> result)
  {
    map.emplace(&src.read(), std::make_pair(src, std::move(result)));
  }

private:
  // The source expression is kept, so that its node is not freed and
  // the address of the node is not reused for a different node.
  std::unordered_map<const void *, std::pair<exprt, std::optional<exprt>>> map;
};

#endif // CPROVER_UTIL_EXPR_DAG_CACHE_H
