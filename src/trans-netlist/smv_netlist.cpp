/*******************************************************************\

Module: SMV Netlists

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "smv_netlist.h"
#include <smvlang/expr2smv_class.h>

#include <util/namespace.h>
#include <util/string_utils.h>
#include <util/symbol_table.h>

#include <smvlang/smv_keywords.h>
#include <solvers/prop/literal_expr.h>
#include <temporal-logic/temporal_logic.h>
#include <verilog/sva_expr.h>

std::string id2smv(const irep_idt &id)
{
  std::string result;

  // replace characters that are not allowed in SMV identifiers
  for(std::size_t i = 0; i < id.size(); i++)
  {
    const bool first = i == 0;
    char ch = id[i];
    if(
      isalnum(ch) || ch == '_' || (ch == '.' && !first) ||
      (ch == '#' && !first) || (ch == '-' && !first))
    {
      result += ch;
    }
    else if(ch == ':')
    {
      result += '.';
      if((i - 1) < id.size() && id[i + 1] == ':')
        i++;
    }
    else
    {
      result += '$';
      result += std::to_string(ch);
      result += '$';
    }
  }

  // escape any dot-separated components that are SMV keywords
  auto components = split_string(result, '.');
  std::string escaped;
  bool first = true;

  for(auto &component : components)
  {
    if(first)
      first = false;
    else
      escaped += '.';

    if(is_smv_keyword(component))
      escaped += '\\';

    escaped += component;
  }

  return escaped;
}

void print_smv(
  const netlistt &netlist,
  const std::map<literalt::var_not, std::string> &variable_names,
  std::ostream &out,
  literalt a)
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

  auto node_nr = a.var_no();
  DATA_INVARIANT(node_nr < netlist.number_of_nodes(), "node_nr in range");

  if(a.sign())
    out << "!";

  auto &nodes = netlist.nodes;

  if(nodes[node_nr].is_and())
    out << "node" << node_nr;
  else if(nodes[node_nr].is_var())
  {
    auto name_it = variable_names.find(node_nr);
    DATA_INVARIANT(
      name_it != variable_names.end(), "AIG variable node must have name");
    out << name_it->second;
  }
  else
    out << "unknown";
}

void print_smv(
  const netlistt &netlist,
  const std::map<literalt::var_not, std::string> &variable_names,
  std::ostream &out,
  const exprt &expr)
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};

  class expr2smv_netlistt : public expr2smvt
  {
  public:
    expr2smv_netlistt(
      const namespacet &ns,
      const netlistt &__netlist,
      const std::map<literalt::var_not, std::string> &_variable_names)
      : expr2smvt(ns), netlist(__netlist), variable_names(_variable_names)
    {
    }

  protected:
    const netlistt &netlist;
    const std::map<literalt::var_not, std::string> &variable_names;

    resultt convert_rec(const exprt &expr) override
    {
      if(expr.id() == ID_literal)
      {
        std::ostringstream buffer;
        auto l = to_literal_expr(expr).get_literal();
        print_smv(netlist, variable_names, buffer, l);
        if(l.sign() && !l.is_constant())
          return {precedencet::NOT, buffer.str()};
        else
          return {precedencet::MAX, buffer.str()};
      }
      else
        return expr2smvt::convert_rec(expr);
    }
  };

  out << expr2smv_netlistt{ns, netlist, variable_names}.convert(expr);
}

/// The SMV name of each bit of the variables of the design, and of the
/// nondeterministic inputs
std::map<literalt::var_not, std::string>
smv_names(const netlistt &netlist, const namespacet &ns)
{
  std::map<literalt::var_not, std::string> smv_names;

  auto map_name = [&smv_names](const irep_idt &name, const bvt &bits)
  {
    for(std::size_t i = 0; i < bits.size(); i++)
    {
      std::string smv_name = id2smv(name);
      if(bits.size() != 1)
        smv_name += '[' + std::to_string(i) + ']';

      smv_names.emplace(bits[i].var_no(), smv_name);
    }
  };

  // The names of the registers have priority
  for(const bool registers : {true, false})
    for(const auto &[identifier, netlist_symbol] : netlist.symbols)
      if(netlist_symbol.is_register() == registers)
      {
        const symbolt *symbol_ptr;
        map_name(
          ns.lookup(identifier, symbol_ptr) ? identifier
                                            : symbol_ptr->display_name(),
          netlist_symbol.bits);
      }

  bvt nondet;
  for(const auto &input : netlist.inputs)
    if(!input.label.has_value())
      nondet.emplace_back(input.node, false);

  map_name("nondet", nondet);

  return smv_names;
}

void smv_netlist(
  const netlistt &netlist,
  const namespacet &ns,
  std::ostream &out)
{
  out << "MODULE main" << '\n';

  // produce the SMV versions of the identifiers
  auto variable_names = smv_names(netlist, ns);

  auto name = [&variable_names](literalt::var_not node) -> const std::string &
  {
    auto name_it = variable_names.find(node);
    DATA_INVARIANT(
      name_it != variable_names.end(), "must have variable in renaming");
    return name_it->second;
  };

  out << '\n';
  out << "-- Variables" << '\n';
  out << '\n';

  for(const auto &reg : netlist.registers)
    out << "VAR " << name(reg.node) << ": boolean;" << '\n';

  out << '\n';
  out << "-- Inputs" << '\n';
  out << '\n';

  for(const auto &input : netlist.inputs)
    if(input.label.has_value())
      out << "VAR " << name(input.node) << ": boolean;" << '\n';

  out << '\n';
  out << "-- Nondeterministic nodes" << '\n';
  out << '\n';

  for(const auto &input : netlist.inputs)
    if(!input.label.has_value())
      out << "VAR " << name(input.node) << ": boolean;" << '\n';

  out << '\n';
  out << "-- AND Nodes" << '\n';
  out << '\n';

  auto &nodes = netlist.nodes;

  for(std::size_t node_nr = 0; node_nr < nodes.size(); node_nr++)
  {
    const aig_nodet &node = nodes[node_nr];

    if(node.is_and())
    {
      out << "DEFINE node" << node_nr << ":=";
      print_smv(netlist, variable_names, out, node.a);
      out << " & ";
      print_smv(netlist, variable_names, out, node.b);
      out << ";" << '\n';
    }
  }

  out << '\n';
  out << "-- Next state functions" << '\n';
  out << '\n';

  for(const auto &reg : netlist.registers)
  {
    out << "ASSIGN next(" << name(reg.node) << "):=";
    print_smv(netlist, variable_names, out, *reg.next);
    out << ";" << '\n';
  }

  out << '\n';
  out << "-- Initial state" << '\n';
  out << '\n';

  for(auto initial_l : netlist.initial_state())
  {
    if(!initial_l.is_true())
    {
      out << "INIT ";
      print_smv(netlist, variable_names, out, initial_l);
      out << '\n';
    }
  }

  out << '\n';
  out << "-- in-state constraints" << '\n';
  out << '\n';

  for(auto &constraint_l : netlist.constraints)
  {
    if(!constraint_l.is_true())
    {
      out << "INVAR ";
      print_smv(netlist, variable_names, out, constraint_l);
      out << '\n';
    }
  }

  out << '\n';
  out << "-- TRANS" << '\n';
  out << '\n';

  for(auto &trans_l : netlist.transition)
  {
    if(!trans_l.is_true())
    {
      out << "TRANS ";
      print_smv(netlist, variable_names, out, trans_l);
      out << '\n';
    }
  }

  out << '\n';
  out << "-- Properties" << '\n';
  out << '\n';

  for(auto &[id, netlist_expr] : netlist.properties)
  {
    auto &symbol = ns.lookup(id);
    auto display_name = symbol.display_name();

    if(!netlist_expr.has_value())
    {
      // translation has failed
      out << "-- " << display_name << '\n';
      out << "-- not translated\n";
      out << '\n';
    }
    else if(is_CTL(*netlist_expr))
    {
      out << "-- " << display_name << '\n';
      out << "CTLSPEC ";
      print_smv(netlist, variable_names, out, *netlist_expr);
      out << '\n';
    }
    else if(is_LTL(*netlist_expr))
    {
      out << "-- " << display_name << '\n';
      out << "LTLSPEC ";
      print_smv(netlist, variable_names, out, *netlist_expr);
      out << '\n';
    }
    else if(is_SVA(*netlist_expr))
    {
      // Should have been mapped to LTL
      DATA_INVARIANT(false, "smv_netlist got SVA");
    }
    else
    {
      // translated to something we can't print
      out << "-- " << display_name << '\n';
      out << "-- cannot output\n";
      out << '\n';
    }
  }
}
