/*******************************************************************\

Module: Joint Induction

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Joint k-induction (experimental)

#ifndef CPROVER_EBMC_JOINT_INDUCTION_H
#define CPROVER_EBMC_JOINT_INDUCTION_H

#include <util/cmdline.h>
#include <util/message.h>

#include "ebmc_solver_factory.h"
#include "property_checker.h"

class transition_systemt;
class ebmc_propertiest;

/// Joint k-induction, as selected by --joint-induction.
///
/// The inductive step is not done for each property separately, but for
/// a set of properties together: all properties of the set are assumed
/// in the first k timeframes, and the step case checks that they hold
/// in timeframe k. Properties that are not inductive together with the
/// others are dropped from the set (and reported as INCONCLUSIVE), until
/// the step succeeds for the remaining set.
///
/// Properties that are already refuted are disregarded, and properties
/// that are already proved are used as additional assumptions.
[[nodiscard]] property_checker_resultt joint_induction(
  const cmdlinet &,
  const transition_systemt &,
  ebmc_propertiest &,
  message_handlert &);

/// Joint k-induction for given k and given solver.
/// When \p cone_of_influence is set, the transition system is reduced
/// to the cone of influence of the properties.
[[nodiscard]] property_checker_resultt joint_induction(
  std::size_t k,
  bool cone_of_influence,
  const transition_systemt &,
  const ebmc_propertiest &,
  const ebmc_solver_factoryt &,
  message_handlert &);

#endif // CPROVER_EBMC_JOINT_INDUCTION_H
