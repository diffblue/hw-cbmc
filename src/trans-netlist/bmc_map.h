/*******************************************************************\

Module: Variable Mapping

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_TRANS_BMC_MAP_H
#define CPROVER_TRANS_BMC_MAP_H

#include <solvers/prop/prop.h>

#include "netlist.h"

#include <assert.h>

class bmc_mapt
{
public:
  // number of valid timeframes
  // this is number of cycles +1!
  bmc_mapt(const netlistt &, std::size_t no_timeframes, propt &);

  /// Adds a timeframe with a fresh solver variable for each netlist node
  void add_timeframe(const netlistt &, propt &);

  // translate netlist variable to solver literal
  inline literalt get(std::size_t timeframe, unsigned var_no) const
  {
    assert(timeframe<timeframe_map.size());
    assert(var_no<timeframe_map[timeframe].size());
    return timeframe_map[timeframe][var_no].solver_literal;
  }

  // translate netlist literal to solver literal
  inline literalt translate(std::size_t timeframe, literalt l) const
  {
    if(l.is_constant()) return l;
    return get(timeframe, l.var_no())^l.sign();
  }

  // set the solver literal for a netlist variable
  void set(std::size_t timeframe, unsigned var_no, literalt l)
  {
    assert(timeframe<timeframe_map.size());
    assert(var_no<timeframe_map[timeframe].size());
    timeframe_map[timeframe][var_no].solver_literal=l;
  }

  struct nodet
  {
    literalt solver_literal;
  };

  typedef std::vector<nodet> timeframet;
  typedef std::vector<timeframet> timeframe_mapt;
  timeframe_mapt timeframe_map;

  std::size_t get_no_timeframes() const
  {
    return timeframe_map.size();
  }
   
  bmc_mapt() { }
  
  virtual ~bmc_mapt()
  {
  }
  
  void clear()
  {
    timeframe_map.clear();
  }
};

#endif
