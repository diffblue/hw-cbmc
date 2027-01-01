/*******************************************************************\

Module: Simplification of AIG Transition Systems

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Simplification of AIG transition systems. See README.md for the passes
/// and their soundness.

#ifndef CPROVER_TRANS_NETLIST_AIG_SIMPLIFY_H
#define CPROVER_TRANS_NETLIST_AIG_SIMPLIFY_H

#include "transition_aig.h"

/// Maps the nodes of an AIG to literals of an AIG that is derived from it
class aig_mapt
{
public:
  aig_mapt() = default;

  explicit aig_mapt(std::size_t number_of_nodes) : nodes(number_of_nodes)
  {
  }

  /// The literal for \p l, or nothing if its node was removed
  std::optional<literalt> operator()(literalt l) const
  {
    if(l.is_constant())
      return l;

    const auto &entry = nodes.at(l.var_no());
    if(!entry.has_value())
      return {};

    return *entry ^ l.sign();
  }

  /// Composition: *this is from A to B, \p next from B to C, and the result
  /// is from A to C.
  aig_mapt compose(const aig_mapt &next) const;

  /// indexed by node number
  std::vector<std::optional<literalt>> nodes;
};

struct simplified_aigt
{
  transition_aigt aig;

  /// the roots, as literals of aig
  bvt roots;

  aig_mapt map;
};

/// Copies the nodes of \p source that \p roots, the constraints, and the
/// initial-state constraint \p initial depend on, where each node n is
/// replaced by the literal \p substitution[n]. An empty substitution
/// replaces nothing. The result has \p initial in place of source.initial.
///
/// Constant folding and structural hashing apply to the result of the
/// substitution. The registers and inputs remain in the same order, and so
/// do the AND nodes if nothing is replaced.
///
/// The substitution must be acyclic: no node may depend on itself, other
/// than via a next-state function, once it has been applied.
simplified_aigt rebuild(
  const transition_aigt &source,
  const bvt &substitution,
  const bvt &roots,
  const bvt &initial);

/// Turns the conjuncts of the initial-state constraint that fix the value of
/// a register into the initial value of that register. What remains is in
/// aig.initial.
void split_initial_state(transition_aigt &aig);

/// Reduces \p source, for which split_initial_state was called, to what
/// \p roots and the constraints depend on.
///
/// A conjunct of the initial-state constraint that shares no register or
/// input with that cone is dropped, provided that the dropped conjuncts are
/// satisfiable together. Otherwise, there is no initial state, and the
/// initial-state constraint of the result is false.
simplified_aigt
cone_of_influence(const transition_aigt &source, const bvt &roots);

/// Removes inputs that are defined by a constraint i <-> f, where f does not
/// depend on i, by replacing i by f. This only uses the constraints that
/// hold in every state.
simplified_aigt
eliminate_inputs(const transition_aigt &source, const bvt &roots);

#endif // CPROVER_TRANS_NETLIST_AIG_SIMPLIFY_H
