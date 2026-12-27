/*******************************************************************\

Module: Interpolant AIG

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// A structurally hashed And-Inverter Graph for Craig interpolants.
/// The leaves stand for solver variables that are shared between the
/// A and the B partition. Literals are encoded as 2*node+sign, where
/// node 0 is the constant false.

#ifndef CPROVER_INTERPOLATION_ITP_AIG_H
#define CPROVER_INTERPOLATION_ITP_AIG_H

#include <solvers/prop/literal.h>

#include <cstdint>
#include <functional>
#include <unordered_map>
#include <vector>

class cnft;

class itp_aigt
{
public:
  using litt = std::uint32_t;

  static constexpr litt const_false = 0;
  static constexpr litt const_true = 1;

  static litt neg(litt l)
  {
    return l ^ 1;
  }

  static std::size_t node_of(litt l)
  {
    return l >> 1;
  }

  static bool sign_of(litt l)
  {
    return l & 1;
  }

  static bool is_constant(litt l)
  {
    return node_of(l) == 0;
  }

  itp_aigt() : nodes{{0, 0, leaf_none}}
  {
  }

  /// The leaf for the external variable \p id, which is created if
  /// it does not exist yet.
  litt leaf(unsigned id);

  litt land(litt a, litt b);

  litt lor(litt a, litt b)
  {
    return neg(land(neg(a), neg(b)));
  }

  std::size_t number_of_nodes() const
  {
    return nodes.size();
  }

  bool is_leaf(std::size_t n) const
  {
    return nodes[n].leaf != leaf_none;
  }

  unsigned leaf_id(std::size_t n) const
  {
    return nodes[n].leaf;
  }

  /// The number of 'and' nodes in the cone of \p l.
  std::size_t cone_size(litt l) const;

  /// Evaluates \p l given the values of the leaves.
  bool evaluate(litt l, const std::function<bool(unsigned)> &leaf_value) const;

  /// Encodes the cone of \p l into \p dest, with Tseitin clauses,
  /// and returns the literal in \p dest. The leaves are mapped by
  /// \p leaf_literal.
  literalt encode(
    litt l,
    cnft &dest,
    const std::function<literalt(unsigned)> &leaf_literal) const;

  /// Copies the cone of \p l of \p src into this AIG, mapping the
  /// leaf ids using \p leaf_map. Returns the literal in this AIG.
  litt copy(const itp_aigt &src, litt l, const std::function<litt(unsigned)> &);

protected:
  static constexpr unsigned leaf_none = ~0u;

  struct nodet
  {
    litt a, b;
    unsigned leaf;
  };

  std::vector<nodet> nodes;

  std::unordered_map<std::uint64_t, litt> and_cache;
  std::unordered_map<unsigned, litt> leaf_cache;

  litt new_node(const nodet &n)
  {
    nodes.push_back(n);
    return litt(nodes.size() - 1) << 1;
  }

  /// the nodes in the cone of l, in topological order
  std::vector<std::size_t> cone(litt l) const;
};

#endif // CPROVER_INTERPOLATION_ITP_AIG_H
