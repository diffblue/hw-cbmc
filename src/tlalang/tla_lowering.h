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

  /// Check TLA+'s semantics where TLC's differs (--tla-strict): CHOOSE
  /// and CASE with several candidates take any candidate, by a choice
  /// function that is fixed for a behaviour, rather than TLC's choice;
  /// integers are not limited to TLC's 32 bits; CONSTRAINT is rejected,
  /// and AXIOMs are checked.
  bool strict = false;

  /// Integers can be model values' neighbours: an integer that is mixed
  /// with a string or model value is represented as an atom.  The
  /// translation is repeated with this option when it throws
  /// tla_needs_int_atomst.
  bool int_atoms = false;
};

/// Thrown by tla_lowering when a conditional value is either an integer
/// or a string/model value, and options.int_atoms is not set.
struct tla_needs_int_atomst
{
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
