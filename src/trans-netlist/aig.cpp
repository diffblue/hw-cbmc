/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "aig.h"

#include <algorithm>
#include <cstdint>
#include <ostream>
#include <string>

aigt::aigt(std::initializer_list<nodet> _nodes)
{
  for(auto &node : _nodes)
  {
    if(node.is_and())
    {
      PRECONDITION(node.a.var_no() < number_of_nodes());
      PRECONDITION(node.b.var_no() < number_of_nodes());
      const auto expected = number_of_nodes();
      const auto l = find_or_add_and_node(node.a, node.b);
      PRECONDITION(l.var_no() == expected);
    }
    else
      new_input();
  }
}

literalt aigt::new_input(std::optional<bv_varidt> label)
{
  const auto node = narrow_cast<literalt::var_not>(nodes.size());
  nodes.push_back(nodet::input(inputs.size()));
  inputs.push_back({node, std::move(label)});
  return {node, false};
}

literalt aigt::new_register(const bv_varidt &label)
{
  const auto node = narrow_cast<literalt::var_not>(nodes.size());
  nodes.push_back(nodet::register_node(registers.size()));
  registers.emplace_back(node, label);
  return {node, false};
}

void aigt::set_next(literalt l, literalt next)
{
  PRECONDITION(is_register(l) && !l.sign());
  PRECONDITION(next.is_constant() || next.var_no() < number_of_nodes());
  registers[get_node(l).index()].next = next;
}

void aigt::set_init(literalt l, bool value)
{
  PRECONDITION(is_register(l) && !l.sign());
  registers[get_node(l).index()].init = const_literal(value);
}

literalt aigt::land(literalt a, literalt b)
{
  PRECONDITION(a.is_constant() || a.var_no() < number_of_nodes());
  PRECONDITION(b.is_constant() || b.var_no() < number_of_nodes());

  // Each iteration replaces one of the operands by one with a smaller node
  // number, and hence, this terminates.
  while(true)
  {
    if(a.is_true() || b.is_false())
      return b;
    if(b.is_true() || a.is_false())
      return a;
    if(a == b)
      return a;
    if(a == !b)
      return const_literal(false);

    // An operand can only be an operand of a node with a larger number.
    if(b < a)
      std::swap(a, b);

    const nodet &node = get_node(b);

    if(!node.is_and())
      break;

    if(node.a == !a || node.b == !a)
    {
      // a & (!a & x) = false, a & !(!a & x) = a
      return b.sign() ? a : const_literal(false);
    }

    if(node.a != a && node.b != a)
      break;

    // a & (a & x) = a & x
    if(!b.sign())
      return b;

    // a & !(a & x) = a & !x
    b = !(node.a == a ? node.b : node.a);
  }

  return find_or_add_and_node(a, b);
}

std::size_t aigt::find_slot(literalt a, literalt b) const
{
  const std::size_t mask = hash_table.size() - 1;

  std::uint64_t h = (std::uint64_t{a.get()} << 32) | b.get();
  h *= 0x9e3779b97f4a7c15ull;
  h ^= h >> 32;

  for(std::size_t slot = h & mask;; slot = (slot + 1) & mask)
  {
    const auto n = hash_table[slot];
    if(n == literalt::unused_var_no() || (nodes[n].a == a && nodes[n].b == b))
      return slot;
  }
}

void aigt::rehash(std::size_t size)
{
  std::size_t new_size = 16;
  while(new_size < size)
    new_size *= 2;

  hash_table.assign(new_size, literalt::unused_var_no());
  number_of_hashed = 0;

  for(std::size_t n = 0; n < nodes.size(); n++)
    if(nodes[n].is_and())
    {
      hash_table[find_slot(nodes[n].a, nodes[n].b)] =
        narrow_cast<literalt::var_not>(n);
      number_of_hashed++;
    }
}

literalt aigt::find_or_add_and_node(literalt a, literalt b)
{
  if(b < a)
    std::swap(a, b);

  // at most half of the slots are in use
  if(2 * (number_of_hashed + 1) > hash_table.size())
    rehash(4 * (number_of_hashed + 1));

  auto &entry = hash_table[find_slot(a, b)];

  if(entry == literalt::unused_var_no())
  {
    entry = narrow_cast<literalt::var_not>(nodes.size());
    nodes.emplace_back(a, b);
    number_of_hashed++;
  }

  return {entry, false};
}

void aigt::truncate(nodest::size_type new_size)
{
  if(new_size >= nodes.size())
    return;

  nodes.erase(nodes.begin() + new_size, nodes.end());

  while(!registers.empty() && registers.back().node >= new_size)
    registers.pop_back();

  while(!inputs.empty() && inputs.back().node >= new_size)
    inputs.pop_back();

  rehash(hash_table.size());
}

aigt::reverse_labelingt aigt::reverse_labeling() const
{
  reverse_labelingt result;

  for(auto &[label, literal] : labeling)
  {
    auto &labels = result[literal.var_no()];
    if(!labels.empty())
      labels += ',';
    if(literal.sign())
      labels += '!';
    labels += label;
  }

  return result;
}

std::string aigt::label(
  literalt::var_not v,
  const reverse_labelingt &reverse_labeling) const
{
  auto labeling_it = reverse_labeling.find(v);
  if(labeling_it != reverse_labeling.end())
    return labeling_it->second;
  else
    return std::to_string(v);
}

void aigt::print(
  std::ostream &out,
  const reverse_labelingt &reverse_labeling,
  literalt a) const
{
  if(a == const_literal(false))
  {
    out << "FALSE";
    return;
  }
  else if(a == const_literal(true))
  {
    out << "TRUE";
    return;
  }

  literalt::var_not node_nr = a.var_no();

  {
    const aig_nodet &node = nodes[node_nr];

    if(node.is_and())
    {
      if (a.sign())
        out << "!(";
      print(out, reverse_labeling, node.a);
      out << " & ";
      print(out, reverse_labeling, node.b);
      if (a.sign())
        out << ')';
    }
    else if(node.is_var())
    {
      if (a.sign())
        out << "!(";
      out << label(node_nr, reverse_labeling);
      if(a.sign())
        out << ')';
    }
    else
    {
      if (a.sign())
        out << "!";
      out << "unknown(" << node_nr << ")";
    }
  }
}

void aigt::output_dot_node(
  std::ostream &out,
  const reverse_labelingt &reverse_labeling,
  literalt::var_not v) const
{
  const aig_nodet &node = nodes[v];

  if(node.is_and())
  {
    out << v << " [label=\"" << label(v, reverse_labeling) << "\"]" << '\n';
    output_dot_edge(out, v, node.a);
    output_dot_edge(out, v, node.b);
  }
  else // the node is a terminal
  {
    out << v << " [label=\"" << label(v, reverse_labeling) << "\""
        << ",shape=box]" << '\n';
  }
}

void aigt::output_dot_edge(std::ostream &out, literalt::var_not v, literalt l)
  const
{
  if(l.is_true())
  {
    out << "TRUE -> " << v;
  }
  else if(l.is_false())
  {
    out << "TRUE -> " << v;
    out << " [arrowhead=odiamond]";
  }
  else
  {
    out << l.var_no() << " -> " << v;
    if (l.sign())
      out << " [arrowhead=odiamond]";
  }

  out << '\n';
}

void aigt::output_dot(std::ostream &out) const
{
  auto reverse_labeling = this->reverse_labeling();

  // constant TRUE
  out << "TRUE [label=\"TRUE\", shape=box]" << '\n';

  // now the nodes
  for (nodest::size_type n = 0; n < number_of_nodes(); n++)
    output_dot_node(out, reverse_labeling, n);
}

void aigt::print(std::ostream &out) const
{
  auto reverse_labeling = this->reverse_labeling();

  for (nodest::size_type n = 0; n < number_of_nodes(); n++) {
    out << "n" << n << " = ";
    literalt l;
    l.set(n, false);
    print(out, reverse_labeling, l);
    out << "\n";
  }
}

std::ostream &operator<<(std::ostream &out, const aigt &aig) {
  aig.print(out);
  return out;
}

void aigt::check_ordering() const
{
  for(std::size_t node_index = 0; node_index < nodes.size(); node_index++)
  {
    auto &node = nodes[node_index];
    if(node.is_and())
    {
      DATA_INVARIANT(node.a.var_no() < node_index, "aig topsort failure");
      DATA_INVARIANT(node.b.var_no() < node_index, "aig topsort failure");
      DATA_INVARIANT(node.a < node.b, "aig operands are ordered");
    }
  }

  for(auto &reg : registers)
  {
    DATA_INVARIANT(
      reg.next.has_value(), "aig register has next-state function");
    DATA_INVARIANT(
      reg.next->is_constant() || reg.next->var_no() < nodes.size(),
      "aig next-state function in range");
  }
}
