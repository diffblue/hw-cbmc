/*******************************************************************\

Module: Latch Dependency Graph

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "ldg.h"

#include "aig_terminals.h"

#include <cassert>
#include <iostream>

/*******************************************************************\

Function: ldgt::compute

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void ldgt::compute(const netlistt &netlist)
{
  latchest all;
  for(const auto &reg : netlist.registers)
    all.insert(reg.node);

  compute(netlist, all);
}

/*******************************************************************\

Function: ldgt::compute

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void ldgt::compute(
  const netlistt &netlist,
  const latchest &localization)
{
  // we start with a node for each variable
  nodes.clear();
  nodes.resize(netlist.nodes.size());
  
  for(latchest::const_iterator
      l_it=localization.begin();
      l_it!=localization.end();
      l_it++)
    nodes[*l_it].is_source_latch=true;

  // get the next state nodes

  latches.clear();

  for(const auto &reg : netlist.registers)
  {
    latches.insert(reg.node);
    nodes[reg.node].next_state = *reg.next;
  }

  auto terminals = ::terminals(netlist);

  for(latchest::const_iterator
      l_it=localization.begin();
      l_it!=localization.end();
      l_it++)
  {
    unsigned v=*l_it;
    literalt next_state=nodes[v].next_state;
    const auto &t = terminals[next_state.var_no()];

    for(std::set<unsigned>::const_iterator
        it=t.begin(); it!=t.end(); it++)
    {
      unsigned v2=*it;
      if(nodes[v2].is_source_latch)
      {
        add_edge(v2, v);
        #if 0
        std::cout << "DEP: " << v2 << " -> " << v << std::endl;
        #endif
      }
    }
  }
}

void ldgt::output(const netlistt &netlist, std::ostream &out) const
{
  for(const auto &reg : netlist.registers)
  {
    out << "  " << reg.label.id << "[" << reg.label.bit_nr << "] = " << reg.node
        << ":";

    for(const auto &edge : (*this)[reg.node].in)
      out << " " << edge.first;

    out << '\n';
  }
}
