/*******************************************************************\

Module: Ranking Function Check

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Ranking Function Check

#ifndef EBMC_RANKING_FUNCTION_H
#define EBMC_RANKING_FUNCTION_H

#include <util/expr.h>
#include <util/threeval.h>

#include "ebmc_solver_factory.h"

class exprt;
class transition_systemt;
class trans_tracet;

int do_ranking_function(
  transition_systemt &,
  const cmdlinet &,
  message_handlert &);

/// $past in the ranking function adds auxiliary state variables to the
/// transition system.
exprt parse_ranking_function(
  const std::string &,
  transition_systemt &,
  message_handlert &);

std::pair<tvt, std::optional<trans_tracet>> is_ranking_function(
  const transition_systemt &,
  const exprt &property,
  const exprt &ranking_function,
  const ebmc_solver_factoryt &,
  message_handlert &);

/// Checks \p ranking_function for \p property on the transitions whose
/// states satisfy the \p invariants. With a \p fairness_condition q,
/// the ranking function needs to decrease only on transitions from a
/// state that satisfies q, and must not increase on the others.
std::pair<tvt, std::optional<trans_tracet>> is_ranking_function(
  const transition_systemt &,
  const exprt &property,
  const exprt &ranking_function,
  const exprt::operandst &invariants,
  const std::optional<exprt> &fairness_condition,
  const ebmc_solver_factoryt &,
  message_handlert &);

#endif // EBMC_RANKING_FUNCTION_H
