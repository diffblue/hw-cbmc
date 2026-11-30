/*******************************************************************\

Module: FastPPA AIG netlist and its cone of influence

Author: Kiro

\*******************************************************************/

#ifndef CPROVER_FASTPPA_FASTPPA_NETLIST_H
#define CPROVER_FASTPPA_FASTPPA_NETLIST_H

#include <trans-netlist/netlist.h>

#include <map>
#include <vector>

class message_handlert;
struct fastppa_modelt;

/// The AIG netlist of a design, and the cone of influence of its
/// top-level outputs: the AND gates and latches that reach an output,
/// directly or through latches.
class fastppa_netlistt
{
public:
  /// Converts the transition system of \p model to an AIG.
  fastppa_netlistt(fastppa_modelt &model, message_handlert &);

  netlistt netlist;
  std::size_t n_nodes = 0;

  /// latch node -> next-state literal
  std::map<std::size_t, literalt> latch_next;

  /// the bits of the top-level output ports, which may be latches
  std::vector<literalt> outputs;

  /// The inputs of instantiated modules are inputs of the netlist, and
  /// are connected by constraints x == e (conjunctions of these for
  /// inputs of several bits, and x or !x for constants) or by
  /// equivalences. Such an input stands for the literal e: connected_to
  /// maps the node of x to e.
  std::vector<bool> is_instance_input;
  std::map<std::size_t, literalt> connected_to;

  /// the constraints that connect an input of an instance
  std::vector<bool> is_connection;

  /// Nodes whose value is not given by the netlist's gates: the results
  /// of relationally encoded operators, and the inputs of instances that
  /// are not connected. These are constrained by the constraints.
  std::vector<bool> is_nondet;

  /// the nodes in the cone of influence of the outputs
  std::vector<bool> live;

  /// whether a nondet node is in the cone of influence of the outputs,
  /// which then contains the constraints
  bool constraints_added = false;

  bool is_and(literalt l) const
  {
    return !l.is_constant() && l.var_no() < n_nodes &&
           netlist.nodes[l.var_no()].is_and();
  }

  /// The nodes that the literals \p roots depend on: through AND gates,
  /// the next-state functions of latches, and the connections of inputs
  /// of instances. When a nondet node is reached, the constraints (other
  /// than connections) are added to the roots, and \p constraints_added
  /// is set.
  std::vector<bool>
  cone(const std::vector<literalt> &roots, bool &constraints_added) const;
};

#endif // CPROVER_FASTPPA_FASTPPA_NETLIST_H
