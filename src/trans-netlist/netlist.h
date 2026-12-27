/*******************************************************************\

Module: Graph representing Netlist

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_TRANS_NETLIST_H
#define CPROVER_TRANS_NETLIST_H

#include <util/expr.h>

#include "aig.h"
#include "var_map.h"

#include <iosfwd>
#include <variant>

class netlistt:public aig_plus_constraintst
{
public:
  var_mapt var_map;
  
  netlistt()
  {
  }
  
  virtual ~netlistt()
  {
  }

  unsigned get_no_vars() const
  {
    return var_map.get_no_vars();
  }

  using aig_plus_constraintst::print;
  void print(std::ostream &) const;

  void swap(netlistt &other)
  {
    aigt::swap(other);
    other.var_map.swap(var_map);
    initial.swap(other.initial);
    transition.swap(other.transition);
  }
  
  // additional constraints, given as netlist literals
  // these are implicit conjunctions
  bvt initial;
  bvt transition;

  // Map from property ID to a netlist property,
  // which uses literal_exprt.
  // Maps to {} if translation was not possible.
  using propertiest = std::map<irep_idt, std::optional<exprt>>;
  propertiest properties;

  // Literals for the atomic (non-propositional, non-temporal) state
  // predicates that occur in the properties, converted while the
  // properties are converted, using the solver and var_map of the
  // netlist under construction. Any AIG node that this conversion
  // creates is therefore picked up, like any other node, by the pass
  // that records unclaimed AIG variables as nondet (see
  // convert_trans_to_netlistt::operator()), rather than being left
  // for a client to discover later.
  using atomic_propositionst = std::map<exprt, literalt>;
  atomic_propositionst atomic_propositions;
};

#endif
