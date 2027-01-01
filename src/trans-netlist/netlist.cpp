/*******************************************************************\

Module: Graph representing Netlist

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "netlist.h"

#include <util/std_expr.h>

#include <solvers/flattening/boolbv_width.h>
#include <solvers/prop/literal_expr.h>

#include <ctype.h>
#include <sstream>

/*******************************************************************\

Function: netlistt::print

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void netlistt::print(std::ostream &out) const
{
  print_variables(out);

  auto reverse_labeling = this->reverse_labeling();

  out << '\n';
  out << "Next state functions:" << '\n';

  for(const auto &reg : registers)
  {
    out << "  NEXT(" << reg.label.id;
    if(symbols.at(reg.label.id).bits.size() != 1)
      out << "[" << reg.label.bit_nr << "]";
    out << ")=";
    print(out, reverse_labeling, *reg.next);
    out << '\n';
  }

  out << '\n';

  out << "Initial state: " << '\n';

  for(auto &c : initial)
  {
    out << "  ";
    print(out, reverse_labeling, c);
    out << '\n';
  }

  out << '\n';

  out << "State invariant constraints: " << '\n';

  for(auto &c : constraints)
  {
    out << "  ";
    print(out, reverse_labeling, c);
    out << '\n';
  }

  out << '\n' << std::flush;

  out << "Transition constraints: " << '\n';

  for(auto &c : transition)
  {
    out << "  ";
    print(out, reverse_labeling, c);
    out << '\n';
  }
  
  out << '\n' << std::flush;
}

std::optional<literalt>
netlistt::invariant_literal(const irep_idt &property_identifier) const
{
  auto entry = properties.find(property_identifier);

  if(entry == properties.end() || !entry->second.has_value())
    return {};

  auto &expr = *entry->second;

  if(expr.id() != ID_G && expr.id() != ID_AG && expr.id() != ID_sva_always)
    return {};

  auto &body = to_unary_expr(expr).op();

  if(body.id() != ID_literal)
    return {};

  return to_literal_expr(body).get_literal();
}

/// The name of a bit of a variable with \p width bits
static std::string
bit_name(const irep_idt &identifier, std::size_t bit_nr, std::size_t width)
{
  std::string result = id2string(identifier);
  if(width != 1)
    result += '[' + std::to_string(bit_nr) + ']';
  return result;
}

/// the inputs without label
static bvt nondet_literals(const aigt &aig)
{
  bvt result;
  for(const auto &input : aig.inputs)
    if(!input.label.has_value())
      result.emplace_back(input.node, false);
  return result;
}

static std::string kind_string(netlist_symbolt::kindt kind)
{
  switch(kind)
  {
  case netlist_symbolt::kindt::REGISTER:
    return "latch";
  case netlist_symbolt::kindt::INPUT:
    return "input";
  case netlist_symbolt::kindt::OUTPUT:
    return "output";
  case netlist_symbolt::kindt::WIRE:
    return "wire";
  }

  UNREACHABLE;
}

static std::string literal_string(literalt l)
{
  if(l.is_true())
    return "true";
  else if(l.is_false())
    return "false";
  else
    return (l.sign() ? "!" : "") + std::to_string(l.var_no());
}

void netlistt::print_variables(std::ostream &out) const
{
  out << "Variable map:" << '\n';

  std::size_t output_bits = 0;

  for(const auto &[identifier, symbol] : symbols)
  {
    for(std::size_t i = 0; i < symbol.bits.size(); i++)
    {
      const literalt l = symbol.bits[i];

      out << "  " << bit_name(identifier, i, symbol.bits.size()) << "="
          << literal_string(l);

      if(symbol.is_register())
        out << "->" << literal_string(*get_register(l).next);

      out << " (" << kind_string(symbol.kind) << ")\n";

      if(symbol.kind == netlist_symbolt::kindt::OUTPUT)
        output_bits++;
    }
  }

  const auto nondet = nondet_literals(*this);

  for(std::size_t i = 0; i < nondet.size(); i++)
  {
    out << "  " << bit_name("nondet", i, nondet.size()) << "="
        << literal_string(nondet[i]) << " (nondet)\n";
  }

  out << '\n'
      << "Total no. of latch bits: " << registers.size() << '\n'
      << "Total no. of nondet bits: " << nondet.size() << '\n'
      << "Total no. of input bits: " << inputs.size() - nondet.size() << '\n'
      << "Total no. of output bits: " << output_bits << '\n';
}

void netlistt::label_nodes()
{
  for(const auto &[identifier, symbol] : symbols)
    for(std::size_t i = 0; i < symbol.bits.size(); i++)
    {
      const literalt l = symbol.bits[i];
      const auto name = bit_name(identifier, i, symbol.bits.size());
      label(l, name);
      if(symbol.is_register())
        label(*get_register(l).next, name + '\'');
    }

  const auto nondet = nondet_literals(*this);
  for(std::size_t i = 0; i < nondet.size(); i++)
    label(nondet[i], bit_name("nondet", i, nondet.size()));
}
