/*******************************************************************\

Module: Interpolation-Based Model Checking

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_INTERPOLATION_INTERPOLATION_ENGINE_H
#define CPROVER_INTERPOLATION_INTERPOLATION_ENGINE_H

#include <ebmc/property_checker.h>

class cmdlinet;
class message_handlert;
class transition_systemt;

/// McMillan's interpolation-based model checking (CAV 2003) on the
/// netlist encoding of the transition system.
property_checker_resultt interpolation_engine(
  const cmdlinet &,
  transition_systemt &,
  ebmc_propertiest &,
  message_handlert &);

#endif // CPROVER_INTERPOLATION_INTERPOLATION_ENGINE_H
