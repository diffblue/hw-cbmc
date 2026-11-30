/*******************************************************************\

Module: FastPPA AIG netlist and its cone of influence

Author: Kiro

\*******************************************************************/

#include "fastppa_netlist.h"

#include <util/expr_iterator.h>

#include <ebmc/ebmc_error.h>
#include <trans-netlist/trans_to_netlist.h>
#include <verilog/verilog_types.h>

#include "fastppa_frontend.h"

#include <algorithm>
#include <optional>
#include <set>

fastppa_netlistt::fastppa_netlistt(
  fastppa_modelt &model,
  message_handlert &message_handler)
{
  // Put the operands of commutative operators into a canonical order, so
  // that a*b and b*a become the same gates. Equalities are left alone:
  // the definitions of wires and next states are equalities.
  transt trans = model.transition_system.trans_expr;
  for(auto it = trans.depth_begin(); it != trans.depth_end(); ++it)
  {
    const auto &id = it->id();
    if(
      id == ID_plus || id == ID_mult || id == ID_bitand || id == ID_bitor ||
      id == ID_bitxor || id == ID_and || id == ID_or)
    {
      if(std::is_sorted(it->operands().begin(), it->operands().end()))
        continue;
      auto &operands = it.mutate().operands();
      std::sort(operands.begin(), operands.end());
    }
  }

  std::map<irep_idt, exprt> no_properties;
  convert_trans_to_netlist(
    model.transition_system.symbol_table,
    model.transition_system.main_symbol->name,
    trans,
    no_properties,
    netlist,
    message_handler);

  n_nodes = netlist.nodes.size();

  for(const auto &[id, var] : netlist.var_map.map)
    if(var.is_latch())
      for(const auto &bit : var.bits)
        latch_next[bit.current.var_no()] = bit.next;

  for(const auto &output : model.outputs)
  {
    auto it = netlist.var_map.map.find(output.get_identifier());
    if(it == netlist.var_map.map.end())
      throw ebmc_errort{} << "output " << output.get_identifier()
                          << " is not in the netlist";
    for(const auto &bit : it->second.bits)
      outputs.push_back(bit.current);
  }

  // The operands p, q if the gate v is !(p & q) & !(!p & !q), i.e.,
  // p XOR q.
  auto xor_operands =
    [&](std::size_t v) -> std::optional<std::pair<literalt, literalt>>
  {
    const auto &node = netlist.nodes[v];
    if(!node.is_and() || !node.a.sign() || !node.b.sign())
      return {};
    if(!is_and(node.a) || !is_and(node.b))
      return {};
    const auto &x = netlist.nodes[node.a.var_no()];
    const auto &y = netlist.nodes[node.b.var_no()];
    if((x.a == !y.a && x.b == !y.b) || (x.a == !y.b && x.b == !y.a))
      return std::pair<literalt, literalt>{x.a, x.b};
    return {};
  };

  std::set<irep_idt> top_level_inputs;
  for(auto &port :
      to_module_type(model.transition_system.main_symbol->type).ports())
  {
    if(port.input())
      top_level_inputs.insert(port.identifier());
  }
  is_instance_input.assign(n_nodes, false);
  for(const auto &[id, var] : netlist.var_map.map)
    if(var.is_input() && top_level_inputs.count(id) == 0)
      for(const auto &bit : var.bits)
        if(bit.current.var_no() < n_nodes)
          is_instance_input[bit.current.var_no()] = true;

  // records x == e, where x is a literal of an input of an instance
  auto connect = [&](literalt x, literalt e)
  {
    if(x.is_constant() || x.var_no() >= n_nodes)
      return false;
    if(!is_instance_input[x.var_no()] || connected_to.count(x.var_no()) != 0)
      return false;
    connected_to[x.var_no()] = e ^ x.sign();
    return true;
  };
  // records the connection given by a conjunct c of a constraint, which
  // holds: x == e or x != e (an XOR gate), or x or !x (a connection to a
  // constant), where x is an input of an instance
  auto connect_conjunct = [&](literalt c)
  {
    if(c.is_true())
      return true;
    if(c.is_constant() || c.var_no() >= n_nodes)
      return false;
    if(auto operands = xor_operands(c.var_no()); operands.has_value())
    {
      // p XOR q is !c.sign(), i.e., p == q ^ !c.sign()
      auto [p, q] = *operands;
      return connect(p, q ^ !c.sign()) || connect(q, p ^ !c.sign());
    }
    if(!netlist.nodes[c.var_no()].is_and())
      return connect(c, const_literal(true));
    return false;
  };

  // A connection of an input of several bits is the conjunction of the
  // connections of its bits. A constraint is a connection if all its
  // conjuncts are.
  is_connection.assign(netlist.constraints.size(), false);
  std::vector<literalt> conjuncts;
  for(std::size_t i = 0; i < netlist.constraints.size(); ++i)
  {
    bool all_connected = true;
    conjuncts.assign(1, netlist.constraints[i]);
    while(!conjuncts.empty())
    {
      const auto c = conjuncts.back();
      conjuncts.pop_back();
      if(!c.sign() && is_and(c) && !xor_operands(c.var_no()).has_value())
      {
        conjuncts.push_back(netlist.nodes[c.var_no()].a);
        conjuncts.push_back(netlist.nodes[c.var_no()].b);
      }
      else if(!connect_conjunct(c))
        all_connected = false;
    }
    is_connection[i] = all_connected;
  }
  for(auto &[a, b] : netlist.equivalences)
    if(!connect(a, b))
      connect(b, a);

  is_nondet.assign(n_nodes, false);
  for(const auto &[id, var] : netlist.var_map.map)
    if(var.is_nondet())
      for(const auto &bit : var.bits)
        if(bit.current.var_no() < n_nodes)
          is_nondet[bit.current.var_no()] = true;
  // an input of an instance that is not connected is constrained in some
  // other way
  for(std::size_t v = 0; v < n_nodes; ++v)
    if(is_instance_input[v] && connected_to.count(v) == 0)
      is_nondet[v] = true;

  live = cone(outputs, constraints_added);
}

std::vector<bool> fastppa_netlistt::cone(
  const std::vector<literalt> &roots,
  bool &constraints_added) const
{
  // The bit-blaster encodes some operators (e.g., division, and array
  // accesses) relationally: their results are fresh variables,
  // constrained by netlist.constraints and netlist.equivalences. When
  // such a variable is reached, the constraints are part of the cone.
  std::vector<bool> in_cone(n_nodes, false);
  std::vector<std::size_t> stack;
  auto push = [&](literalt l)
  {
    if(!l.is_constant() && l.var_no() < n_nodes && !in_cone[l.var_no()])
      stack.push_back(l.var_no());
  };
  for(auto l : roots)
    push(l);
  constraints_added = false;
  while(!stack.empty())
  {
    auto v = stack.back();
    stack.pop_back();
    if(in_cone[v])
      continue;
    in_cone[v] = true;
    const auto &node = netlist.nodes[v];
    if(node.is_and())
    {
      push(node.a);
      push(node.b);
    }
    else if(auto it = latch_next.find(v); it != latch_next.end())
      push(it->second);
    else if(auto c = connected_to.find(v); c != connected_to.end())
      push(c->second);
    else if(is_nondet[v] && !constraints_added)
    {
      constraints_added = true;
      for(std::size_t i = 0; i < netlist.constraints.size(); ++i)
        if(!is_connection[i])
          push(netlist.constraints[i]);
      for(auto &[a, b] : netlist.equivalences)
      {
        push(a);
        push(b);
      }
    }
  }

  return in_cone;
}
