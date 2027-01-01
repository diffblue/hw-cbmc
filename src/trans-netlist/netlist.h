/*******************************************************************\

Module: Graph representing Netlist

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_TRANS_NETLIST_H
#define CPROVER_TRANS_NETLIST_H

#include <util/expr.h>

#include "netlist_symbols.h"
#include "transition_aig.h"

#include <iosfwd>
#include <variant>

class netlistt : public transition_aigt
{
public:
  // the variables of the design
  netlist_symbolst symbols;

  netlistt()
  {
  }
  
  virtual ~netlistt()
  {
  }

  using transition_aigt::print;
  void print(std::ostream &) const;

  /// The literals of the variables of the design, and of the
  /// nondeterministic inputs
  void print_variables(std::ostream &) const;

  /// Labels the nodes with the names of the variables, for the printers.
  /// To be called once the netlist is complete.
  void label_nodes();

  // The properties and the assumptions. These are converted together with
  // the design; the engines do not convert expressions.
  // Map from property ID to a netlist property,
  // which uses literal_exprt.
  // Maps to {} if translation was not possible.
  using propertiest = std::map<irep_idt, std::optional<exprt>>;
  propertiest properties;

  /// The literal p of a property of the form G p, AG p or sva_always p,
  /// where p is a state predicate, and nothing for any other property.
  std::optional<literalt>
  invariant_literal(const irep_idt &property_identifier) const;

  // Literals for the atomic (non-propositional, non-temporal) state
  // predicates that occur in the properties, for the BDD engine.
  using atomic_propositionst = std::map<exprt, literalt>;
  atomic_propositionst atomic_propositions;
};

#endif
