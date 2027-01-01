/*******************************************************************\

Module: CEGAR for BMC: Simulation

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <solvers/sat/satcheck_minisat2.h>
#include <trans-netlist/bmc_map.h>
#include <trans-netlist/trans_trace_netlist.h>

#include "bmc_cegar.h"

/// Checks whether there is a counterexample with the given bound on
/// the concrete model, i.e., with all latches visible.
bmc_cegart::concrete_resultt bmc_cegart::simulate(
  ebmc_propertiest::propertyt &property,
  literalt p,
  std::size_t bound)
{
  message.status() << "Simulating counterexample on concrete model"
                   << messaget::eom;

  satcheck_minisat_no_simplifiert solver{message.get_message_handler()};

  bmc_mapt bmc_map{netlist, 1, solver};

  latch_sett all_latches;
  for(auto &[v, _] : latch_bits)
    all_latches.insert(v);

  bvt prop_bv;

  for(std::size_t t = 0; t <= bound; t++)
  {
    if(t != 0)
      bmc_map.add_timeframe(netlist, solver);

    unwind_timeframe(all_latches, true, bmc_map, solver, t);

    prop_bv.push_back(bmc_map.translate(t, p));
  }

  // the property fails in some timeframe
  solver.l_set_to_false(solver.land(prop_bv));

  switch(solver.prop_solve())
  {
  case propt::resultt::P_SATISFIABLE:
    property.timeframe_literals = prop_bv;
    property.witness_trace = compute_trans_trace(prop_bv, bmc_map, solver, ns);
    return concrete_resultt::REFUTED;

  case propt::resultt::P_UNSATISFIABLE:
    return concrete_resultt::SPURIOUS;

  case propt::resultt::P_ERROR:
  default:
    message.error() << "Error from SAT solver" << messaget::eom;
    return concrete_resultt::ERROR;
  }
}
