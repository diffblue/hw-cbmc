/*******************************************************************\

Module: The SystemVerilog Front End Written in Lean

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// The SystemVerilog front end written in Lean (lean/systemverilog),
/// selected with --lean-frontend

#ifndef CPROVER_LEAN_FRONTEND_LEAN_FRONTEND_EBMC_LANGUAGE_H
#define CPROVER_LEAN_FRONTEND_LEAN_FRONTEND_EBMC_LANGUAGE_H

#include <ebmc/ebmc_language.h>

#include <string>
#include <vector>

class lean_frontend_ebmc_languaget : public ebmc_languaget
{
public:
  lean_frontend_ebmc_languaget(
    const cmdlinet &_cmdline,
    message_handlert &_message_handler)
    : ebmc_languaget(_cmdline, _message_handler)
  {
  }

  std::optional<transition_systemt> transition_system() override;

  /// whether ebmc is linked with the Lean front end
  static bool available();

protected:
  /// the arguments for the Lean front end, from the command line
  std::vector<std::string> arguments() const;
};

#endif // CPROVER_LEAN_FRONTEND_LEAN_FRONTEND_EBMC_LANGUAGE_H
