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
  const transition_systemt &,
  const cmdlinet &,
  message_handlert &);

exprt parse_ranking_function(
  const std::string &,
  const transition_systemt &,
  message_handlert &);

std::pair<tvt, std::optional<trans_tracet>> is_ranking_function(
  const transition_systemt &,
  const exprt &property,
  const exprt &ranking_function,
  const ebmc_solver_factoryt &,
  message_handlert &);

/// Checks \p ranking_function for \p property on the transitions whose
/// states satisfy the \p invariants. Without \p fairness_conditions, the
/// ranking function must decrease on every transition. Otherwise, it must
/// never increase, and for each of its values there must be a fairness
/// condition q such that it decreases on every transition from a state
/// that has this value and satisfies q.
std::pair<tvt, std::optional<trans_tracet>> is_ranking_function(
  const transition_systemt &,
  const exprt &property,
  const exprt &ranking_function,
  const exprt::operandst &invariants,
  const exprt::operandst &fairness_conditions,
  const ebmc_solver_factoryt &,
  message_handlert &);

#endif // EBMC_RANKING_FUNCTION_H
