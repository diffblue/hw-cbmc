/*******************************************************************\

Module: Bounded Model Checking

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Bounded Model Checking

#ifndef EBMC_BMC_H
#define EBMC_BMC_H

#include "ebmc_solver_factory.h"
#include "property_checker.h"

class exprt;
class transition_systemt;

/// This is word-level BMC.
/// When \p cone_of_influence is set, the transition system is reduced
/// to the cone of influence of the properties before unwinding.
/// When \p dead_end_depth is not zero, and the transition system or the
/// assumptions may have states without successor, each counterexample is
/// checked to extend by \p dead_end_depth transitions; a property whose
/// counterexample does not is reported as a failure.
[[nodiscard]] property_checker_resultt bmc(
  std::size_t bound,
  bool convert_only,
  bool bmc_with_assumptions,
  bool cone_of_influence,
  const transition_systemt &,
  const ebmc_propertiest &,
  const ebmc_solver_factoryt &,
  message_handlert &,
  std::size_t dead_end_depth);

#endif // EBMC_BMC_H
