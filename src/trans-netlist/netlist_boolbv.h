/*******************************************************************\

Module: boolbvt for Netlists

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_TRANS_NETLIST_NETLIST_BOOLBV_H
#define CPROVER_TRANS_NETLIST_NETLIST_BOOLBV_H

#include <solvers/flattening/boolbv.h>

#include "var_map.h"

/*******************************************************************\

   Class: netlist_boolbvt

 Purpose:

\*******************************************************************/

class netlist_boolbvt : public boolbvt
{
public:
  netlist_boolbvt(
    const namespacet &_ns,
    propt &solver,
    message_handlert &message_handler,
    const var_mapt &_var_map)
    : boolbvt(_ns, solver, message_handler), var_map(_var_map)
  {
  }

  typedef boolbvt SUB;

  // overloading
  literalt convert_bool(const exprt &) override;
  bvt convert_bitvector(const exprt &expr) override;

  // The literals of a symbol are looked up in the var_map, and may change
  // while the netlist is built: the bits of a wire are set when the wire's
  // definition is converted, which may be after an earlier read of other
  // bits of the same wire. Symbols, and the expressions that rearrange
  // their bits (is_wiring), are hence not served from the cache.
  const bvt &convert_bv(
    const exprt &expr,
    const std::optional<std::size_t> expected_width = {}) override;

  using boolbvt::convert_index;
  bvt convert_index(const exprt &array, const mp_integer &index) override;

  using boolbvt::get_literal;
  literalt get_literal(const std::string &symbol, const unsigned bit);

protected:
  static bool is_wiring(const exprt &);

  // disable smart variable allocation,
  // we already have literals for all variables
  bool boolbv_set_equality_to_true(const equal_exprt &) override
  {
    return true;
  }
  bool set_equality_to_true(const equal_exprt &expr) override
  {
    return true;
  }

  const var_mapt &var_map;
};

#endif // CPROVER_TRANS_NETLIST_NETLIST_BOOLBV_H
