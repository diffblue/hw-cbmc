/*******************************************************************\

Module: TLA+ Language Interface

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Language Interface

#ifndef CPROVER_TLALANG_TLA_EBMC_LANGUAGE_H
#define CPROVER_TLALANG_TLA_EBMC_LANGUAGE_H

#include <ebmc/ebmc_language.h>

class tla_ebmc_languaget : public ebmc_languaget
{
public:
  tla_ebmc_languaget(
    const cmdlinet &_cmdline,
    message_handlert &_message_handler)
    : ebmc_languaget(_cmdline, _message_handler)
  {
  }

  // produce the transition system, and return it
  std::optional<transition_systemt> transition_system() override;
};

#endif // CPROVER_TLALANG_TLA_EBMC_LANGUAGE_H
