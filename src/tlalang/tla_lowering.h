/*******************************************************************\

Module: TLA+ to Transition System

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ to Transition System

#ifndef CPROVER_TLALANG_TLA_LOWERING_H
#define CPROVER_TLALANG_TLA_LOWERING_H

#include "tla_config.h"
#include "tla_parse_tree.h"

#include <cstddef>

class message_handlert;
class transition_systemt;

struct tla_lowering_optionst
{
  /// bit width of integer values
  std::size_t int_width = 32;

  /// the largest set that is enumerated
  std::size_t max_enumeration = 100000;
};

/// Translates the modules (the root module first) together with the
/// configuration into a transition system with properties.  Throws
/// ebmc_errort; unsupported constructs give exit code 2.
transition_systemt tla_lowering(
  const std::vector<tla_modulet> &modules,
  const tla_configt &config,
  const tla_lowering_optionst &options,
  message_handlert &message_handler);

#endif // CPROVER_TLALANG_TLA_LOWERING_H
