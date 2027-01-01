/*******************************************************************\

Module: AND-Inverter Graph

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// AND-Inverter Graph

#ifndef CPROVER_TRANS_NETLIST_AIG_H
#define CPROVER_TRANS_NETLIST_AIG_H

#include <solvers/prop/literal.h>

#include "bv_varid.h"

#include <map>
#include <optional>
#include <string>
#include <vector>

/// A node is an AND gate, a register, or an input. Registers and inputs are
/// the leaves of the graph; their data is in aigt::registers and
/// aigt::inputs, which keeps the node at eight bytes.
class aig_nodet {
public:
  // AND nodes: the operands.
  // Leaves: 'a' has the variable number literalt::unused_var_no(), and its
  // sign distinguishes registers from inputs. 'b' is the table index.
  literalt a, b;

  /// an 'and' node
  aig_nodet(literalt _a, literalt _b) : a(_a), b(_b)
  {
  }

  /// the input with the given index into aigt::inputs
  static aig_nodet input(std::size_t index)
  {
    return leaf(false, index);
  }

  /// the register with the given index into aigt::registers
  static aig_nodet register_node(std::size_t index)
  {
    return leaf(true, index);
  }

  bool is_and() const
  {
    return a.var_no() != literalt::unused_var_no();
  }

  /// a register or an input
  bool is_var() const
  {
    return !is_and();
  }

  bool is_input() const
  {
    return is_var() && !a.sign();
  }

  bool is_register() const
  {
    return is_var() && a.sign();
  }

  /// the index into aigt::registers or aigt::inputs
  std::size_t index() const
  {
    PRECONDITION(is_var());
    return b.get();
  }

protected:
  static aig_nodet leaf(bool is_register, std::size_t index)
  {
    literalt b;
    b.set(narrow_cast<literalt::var_not>(index));
    return {literalt{literalt::unused_var_no(), is_register}, b};
  }
};

/// An And-Inverter Graph with registers. See README.md for the invariants.
class aigt {
public:
  aigt() {}

  ~aigt() {}

  typedef aig_nodet nodet;
  typedef std::vector<nodet> nodest;

  struct registert
  {
    registert(literalt::var_not _node, const bv_varidt &_label)
      : node(_node), init(_node, false), label(_label)
    {
    }

    /// the node of this register
    literalt::var_not node;

    /// The next-state function, or nothing if not set yet. This is not an
    /// operand, and may refer to any node.
    std::optional<literalt> next;

    /// The initial value: a constant, or the register itself if the register
    /// has no fixed initial value.
    literalt init;

    bv_varidt label;
  };

  using registerst = std::vector<registert>;

  struct inputt
  {
    /// the node of this input
    literalt::var_not node;

    /// nothing if this is a nondeterministic choice
    std::optional<bv_varidt> label;
  };

  using inputst = std::vector<inputt>;

  // convenience constructor; the leaves become inputs without label
  explicit aigt(std::initializer_list<nodet>);

  // factory for a primary input, for the convenience constructor
  static nodet input_node()
  {
    return nodet::input(0);
  }

  // factory for an 'and' node
  static nodet and_node(literalt a, literalt b)
  {
    return nodet{a, b};
  }

  // The nodes are in dependency order, see check_ordering().
  // Do not modify; use land, new_register, new_input and truncate.
  nodest nodes;

  // in the order of the nodes
  registerst registers;
  inputst inputs;

  // An (optional) labeling, mapping labels to nodes or their negation.
  using labelingt = std::map<std::string, literalt>;
  labelingt labeling;

  void clear()
  {
    nodes.clear();
    registers.clear();
    inputs.clear();
    labeling.clear();
    hash_table.clear();
    number_of_hashed = 0;
  }

  const aig_nodet &get_node(literalt l) const { return nodes[l.var_no()]; }

  nodest::size_type number_of_nodes() const { return nodes.size(); }

  /// Adds an input. Without label, it is a nondeterministic choice.
  literalt new_input(std::optional<bv_varidt> label = {});

  literalt new_input(const std::string &_label)
  {
    auto l = new_input();
    label(l, _label);
    return l;
  }

  /// Adds a register without next-state function and initial value
  literalt new_register(const bv_varidt &label);

  /// Is \p l a register or its negation?
  bool is_register(literalt l) const
  {
    return !l.is_constant() && get_node(l).is_register();
  }

  /// The register given by \p l, which must be a register. The sign
  /// is ignored.
  const registert &get_register(literalt l) const
  {
    PRECONDITION(is_register(l));
    return registers[get_node(l).index()];
  }

  /// Sets the next-state function of the register \p l, which must not be
  /// negated.
  void set_next(literalt l, literalt next);

  /// Sets the initial value of the register \p l, which must not be negated.
  void set_init(literalt l, bool value);

  // label a node
  void label(literalt l, const std::string &label)
  {
    PRECONDITION(l.is_constant() || l.var_no() < number_of_nodes());
    labeling[label] = l;
  }

  /// A literal for the conjunction of \p a and \p b. This folds constants,
  /// applies simplifications that consider the operands of \p a and \p b,
  /// and re-uses an existing node, if there is one.
  literalt land(literalt a, literalt b);

  /// Removes all nodes with number \p new_size or larger. No remaining
  /// next-state function or label may refer to them.
  void truncate(nodest::size_type new_size);

  bool empty() const { return nodes.empty(); }

  void print(std::ostream &) const;
  void output_dot(std::ostream &) const;

  /// Check that the nodes are in topological order,
  /// otherwise fails a DATA_INVARIANT.
  void check_ordering() const;

protected:
  using reverse_labelingt = std::map<literalt::var_not, std::string>;
  reverse_labelingt reverse_labeling() const;

  std::string label(literalt::var_not, const reverse_labelingt &) const;

  void print(std::ostream &out, const reverse_labelingt &, literalt) const;
  void output_dot_node(
    std::ostream &out,
    const reverse_labelingt &,
    literalt::var_not) const;
  void output_dot_edge(std::ostream &out, literalt::var_not, literalt l) const;

  // Structural hashing: open addressing with linear probing. The entries
  // are the numbers of the AND nodes, or literalt::unused_var_no() if the slot
  // is empty. The size is a power of two.
  std::vector<literalt::var_not> hash_table;
  std::size_t number_of_hashed = 0;

  /// The slot of the AND node with the operands \p a and \p b,
  /// or the slot to insert it into
  std::size_t find_slot(literalt a, literalt b) const;

  /// Rebuilds the table with at least \p size slots
  void rehash(std::size_t size);

  /// The AND node with the given operands, which is added if there is none
  literalt find_or_add_and_node(literalt a, literalt b);
};

std::ostream &operator<<(std::ostream &, const aigt &);

class aig_plus_constraintst : public aigt
{
public:
  typedef std::vector<literalt> constraintst;
  constraintst constraints;

  // An equivalence between two nodes, given as literalt.
  // This avoids the need to re-discover functionally
  // equivalent nodes via SAT sweeping or the like.
  // The use of constants true/false is allowed.
  // These are redundantly stored as constraints as well.
  using equivalencet = std::pair<literalt, literalt>;
  using equivalencest = std::vector<equivalencet>;

  equivalencest equivalences;

  void clear()
  {
    aigt::clear();
    constraints.clear();
    equivalences.clear();
  }
};

#endif // CPROVER_TRANS_NETLIST_AIG_H
