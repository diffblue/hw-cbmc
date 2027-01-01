/*******************************************************************\

Module: Simplification of AIG Transition Systems

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "aig_simplify.h"

#include <util/message.h>

#include <solvers/sat/satcheck.h>

#include <set>
#include <unordered_set>

aig_mapt aig_mapt::compose(const aig_mapt &next) const
{
  aig_mapt result{nodes.size()};

  for(std::size_t n = 0; n < nodes.size(); n++)
    if(nodes[n].has_value())
      result.nodes[n] = next(*nodes[n]);

  return result;
}

/// \p l after the substitution, which may replace the replacement
static literalt resolve(const bvt &substitution, literalt l)
{
  std::size_t steps = 0;

  while(!l.is_constant())
  {
    const literalt replacement = substitution[l.var_no()];
    if(replacement == literalt(l.var_no(), false))
      break;
    DATA_INVARIANT(
      ++steps <= substitution.size(), "substitution must be acyclic");
    l = replacement ^ l.sign();
  }

  return l;
}

namespace
{
/// The set of nodes that the added literals depend on, closed under the
/// operands of AND nodes and, optionally, under the next-state functions
class conet
{
public:
  conet(const aigt &_aig, const bvt &_substitution, bool _sequential)
    : aig(_aig),
      substitution(_substitution),
      sequential(_sequential),
      contains(_aig.number_of_nodes(), false)
  {
    PRECONDITION(
      substitution.empty() || substitution.size() == aig.number_of_nodes());
  }

  /// \p l after the substitution
  literalt resolve(literalt l) const
  {
    return substitution.empty() ? l : ::resolve(substitution, l);
  }

  void add(literalt l)
  {
    push(l);

    while(!stack.empty())
    {
      const auto n = stack.back();
      stack.pop_back();

      const auto &node = aig.nodes[n];
      if(node.is_and())
      {
        push(node.a);
        push(node.b);
      }
      else
      {
        leaves.push_back(n);
        if(sequential && node.is_register())
          push(*aig.registers[node.index()].next);
      }
    }
  }

  void add(const bvt &literals)
  {
    for(auto l : literals)
      add(l);
  }

protected:
  const aigt &aig;
  const bvt &substitution;
  const bool sequential;
  std::vector<literalt::var_not> stack;

  void push(literalt l)
  {
    l = resolve(l);
    if(!l.is_constant() && !contains[l.var_no()])
    {
      contains[l.var_no()] = true;
      stack.push_back(l.var_no());
    }
  }

public:
  /// indexed by node number
  std::vector<bool> contains;

  /// the registers and inputs in the set
  std::vector<literalt::var_not> leaves;
};
} // namespace

simplified_aigt rebuild(
  const transition_aigt &source,
  const bvt &substitution,
  const bvt &roots,
  const bvt &initial)
{
  conet cone{source, substitution, true};
  cone.add(roots);
  cone.add(initial);
  cone.add(source.constraints);
  cone.add(source.transition);

  simplified_aigt result;
  result.map = aig_mapt{source.number_of_nodes()};

  auto &dest = result.aig;
  auto &map = result.map;

  // the literal of dest for a literal of source, after the substitution
  auto new_literal = [&cone, &map](literalt l) { return map(cone.resolve(l)); };

  // First the leaves, to retain their order.
  for(literalt::var_not n = 0; n < source.number_of_nodes(); n++)
  {
    if(!cone.contains[n])
      continue;

    const auto &node = source.nodes[n];

    if(node.is_register())
      map.nodes[n] = dest.new_register(source.registers[node.index()].label);
    else if(node.is_input())
      map.nodes[n] = dest.new_input(source.inputs[node.index()].label);
  }

  // Then the AND nodes, operands first. This cannot go by node number, as a
  // node may be replaced by one with a larger number.
  std::vector<bool> in_progress(source.number_of_nodes(), false);
  std::vector<literalt::var_not> stack;

  for(literalt::var_not n = 0; n < source.number_of_nodes(); n++)
  {
    if(!cone.contains[n])
      continue;

    stack.push_back(n);

    while(!stack.empty())
    {
      const auto m = stack.back();

      if(map.nodes[m].has_value())
      {
        stack.pop_back();
        continue;
      }

      const auto &node = source.nodes[m];
      const auto a = new_literal(node.a), b = new_literal(node.b);

      if(a.has_value() && b.has_value())
      {
        map.nodes[m] = dest.land(*a, *b);
        stack.pop_back();
      }
      else
      {
        DATA_INVARIANT(!in_progress[m], "substitution must be acyclic");
        in_progress[m] = true;
        if(!b.has_value())
          stack.push_back(cone.resolve(node.b).var_no());
        if(!a.has_value())
          stack.push_back(cone.resolve(node.a).var_no());
      }
    }
  }

  // a literal that is in the cone
  auto get = [&new_literal](literalt l)
  {
    const auto result = new_literal(l);
    CHECK_RETURN(result.has_value());
    return *result;
  };

  for(const auto &reg : source.registers)
  {
    if(!cone.contains[reg.node])
      continue;

    const literalt current = *map.nodes[reg.node];
    dest.set_next(current, get(*reg.next));
    if(reg.init.is_constant())
      dest.set_init(current, reg.init.is_true());
  }

  // Duplicates and the constant true are of no use in a conjunction.
  auto copy_conjunction = [&get](const bvt &src, bvt &dest)
  {
    std::unordered_set<literalt::var_not> seen;
    for(auto l : src)
    {
      const auto new_l = get(l);
      if(!new_l.is_true() && seen.insert(new_l.get()).second)
        dest.push_back(new_l);
    }
  };

  copy_conjunction(initial, dest.initial);
  copy_conjunction(source.constraints, dest.constraints);
  copy_conjunction(source.transition, dest.transition);

  for(auto l : roots)
    result.roots.push_back(get(l));

  // Nodes that were replaced map to what they were replaced by.
  for(literalt::var_not n = 0; n < source.number_of_nodes(); n++)
    if(!map.nodes[n].has_value())
      map.nodes[n] = new_literal(literalt{n, false});

  return result;
}

void split_initial_state(transition_aigt &aig)
{
  bvt residual;

  for(auto l : flatten_conjunction(aig, aig.initial))
  {
    if(aig.is_register(l))
    {
      const bool value = !l.sign();
      const auto init = aig.get_register(l).init;

      if(!init.is_constant())
      {
        aig.set_init(literalt{l.var_no(), false}, value);
        continue;
      }
      else if(init.is_true() == value)
        continue; // redundant

      // This contradicts the initial value: there is no initial state.
    }

    residual.push_back(l);
  }

  aig.initial = std::move(residual);
}

/// Are the given conjuncts satisfiable, given the initial values of the
/// registers?
static bool initial_state_satisfiable(const aigt &aig, const bvt &conjuncts)
{
  const bvt no_substitution;
  conet cone{aig, no_substitution, false};
  cone.add(conjuncts);

  null_message_handlert message_handler;
  satcheckt solver{message_handler};
  std::vector<literalt> solver_literal(aig.number_of_nodes());

  auto translate = [&solver_literal](literalt l)
  { return l.is_constant() ? l : solver_literal[l.var_no()] ^ l.sign(); };

  for(std::size_t n = 0; n < aig.number_of_nodes(); n++)
  {
    if(!cone.contains[n])
      continue;

    const auto &node = aig.nodes[n];

    if(node.is_and())
      solver_literal[n] = solver.land(translate(node.a), translate(node.b));
    else if(
      node.is_register() && aig.registers[node.index()].init.is_constant())
      solver_literal[n] = aig.registers[node.index()].init;
    else
      solver_literal[n] = solver.new_variable();
  }

  for(auto l : conjuncts)
    solver.l_set_to_true(translate(l));

  return solver.prop_solve() == propt::resultt::P_SATISFIABLE;
}

// Lean model, in lean/netlist_coi/NetlistCoi:
//   Impl/Netlist.lean: Cone, Cone.system
// Lean theorems:
//   Proof/Soundness.lean: coi_sound
simplified_aigt
cone_of_influence(const transition_aigt &source, const bvt &roots)
{
  const bvt no_substitution;
  conet cone{source, no_substitution, true};
  cone.add(roots);
  cone.add(source.constraints);
  cone.add(source.transition);

  // The conjuncts of the initial-state constraint that share a register or
  // an input with the cone join the cone, which may add further registers
  // and inputs, until saturation. Hence, go from the leaves of the cone to
  // the conjuncts that depend on them.
  const auto &conjuncts = source.initial;
  std::vector<std::vector<std::size_t>> leaf_conjuncts(
    source.number_of_nodes());

  for(std::size_t i = 0; i < conjuncts.size(); i++)
  {
    conet conjunct_cone{source, no_substitution, false};
    conjunct_cone.add(conjuncts[i]);
    for(auto leaf : conjunct_cone.leaves)
      leaf_conjuncts[leaf].push_back(i);
  }

  std::vector<bool> kept(conjuncts.size(), false);

  // cone.leaves grows
  for(std::size_t i = 0; i < cone.leaves.size(); i++)
    for(auto c : leaf_conjuncts[cone.leaves[i]])
      if(!kept[c])
      {
        kept[c] = true;
        cone.add(conjuncts[c]);
      }

  bvt initial, dropped;

  for(std::size_t i = 0; i < conjuncts.size(); i++)
    (kept[i] ? initial : dropped).push_back(conjuncts[i]);

  if(!dropped.empty() && !initial_state_satisfiable(source, dropped))
  {
    initial = {const_literal(false)};
  }

  return rebuild(source, {}, roots, initial);
}

namespace
{
/// Finds definitions i <-> f of inputs in the constraints
class input_definitionst
{
public:
  explicit input_definitionst(const transition_aigt &_aig)
    : aig(_aig), mark(_aig.number_of_nodes(), 0)
  {
    substitution.reserve(aig.number_of_nodes());
    for(std::size_t n = 0; n < aig.number_of_nodes(); n++)
      substitution.emplace_back(n, false);
  }

  /// Returns false if there are none
  bool operator()()
  {
    // The pairs (a, b) such that a & b is false in every state
    std::set<std::pair<literalt, literalt>> exclusive;

    for(auto l : flatten_conjunction(aig, aig.constraints))
    {
      if(l.is_constant())
        continue;

      const auto &node = aig.get_node(l);

      if(node.is_input())
        define(l, const_literal(true));
      else if(node.is_and() && l.sign())
        exclusive.emplace(node.a, node.b);
    }

    // !(a & b) and !(!a & !b) is a <-> !b
    for(const auto &[a, b] : exclusive)
      if(!a.sign() && exclusive.find({!a, !b}) != exclusive.end())
      {
        // The node with the larger number tends to be the auxiliary one.
        if(!define(b, !a))
          define(a, !b);
      }

    return found;
  }

  bvt substitution;

protected:
  const transition_aigt &aig;
  bool found = false;

  /// Use \p f as the definition of \p l, if possible
  bool define(literalt l, literalt f)
  {
    if(!aig.get_node(l).is_input())
      return false;

    // already defined?
    if(substitution[l.var_no()] != literalt(l.var_no(), false))
      return false;

    if(depends_on(f, l.var_no()))
      return false;

    substitution[l.var_no()] = f ^ l.sign();
    found = true;
    return true;
  }

  // For depends_on: the nodes that were visited by the most recent call
  // have the number of that call as mark.
  std::vector<unsigned> mark;
  unsigned number_of_calls = 0;

  // Each call of depends_on visits the cone of f, which is quadratic in
  // the worst case.
  std::size_t visits_left = 100000000;

  /// Does \p l depend on the leaf \p leaf, given the substitution? This may
  /// return true when it does not, to limit the effort.
  bool depends_on(literalt l, literalt::var_not leaf)
  {
    number_of_calls++;
    std::vector<literalt> stack{l};

    while(!stack.empty())
    {
      const literalt top = resolve(substitution, stack.back());
      stack.pop_back();

      if(top.is_constant() || mark[top.var_no()] == number_of_calls)
        continue;

      if(top.var_no() == leaf)
        return true;

      if(visits_left == 0)
        return true;

      visits_left--;
      mark[top.var_no()] = number_of_calls;

      const auto &node = aig.nodes[top.var_no()];
      if(node.is_and())
      {
        stack.push_back(node.a);
        stack.push_back(node.b);
      }
    }

    return false;
  }
};
} // namespace

simplified_aigt
eliminate_inputs(const transition_aigt &source, const bvt &roots)
{
  input_definitionst definitions{source};

  if(!definitions())
    return rebuild(source, {}, roots, source.initial);

  auto result =
    rebuild(source, definitions.substitution, roots, source.initial);

  // The replacement may turn further constraints into definitions. Each
  // iteration removes at least one input.
  while(true)
  {
    input_definitionst more_definitions{result.aig};

    if(!more_definitions())
      return result;

    auto next = rebuild(
      result.aig,
      more_definitions.substitution,
      result.roots,
      result.aig.initial);

    next.map = result.map.compose(next.map);
    result = std::move(next);
  }
}
