/*******************************************************************\

Module: Command Line Parsing

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef VLSIM_PARSEOPTIONS_H
#define VLSIM_PARSEOPTIONS_H

#include <util/parse_options.h>
#include <util/ui_message.h>

#include "vlsim_version.h"

class vlsim_parse_optionst : public parse_options_baset
{
public:
  int doit() override;
  void help() override;

  vlsim_parse_optionst(int argc, const char **argv)
    : parse_options_baset(
        "(version)"
        "(show-parse)(show-modules)(preprocess)E"
        "(top):(parameter):"
        "(systemverilog)"
        "(1800-2023)(1800-2017)(1800-2012)(1800-2009)(1800-2005)"
        "(1364-2005)(1364-2001)(1364-2001-noconfig)(1364-1995)"
        "(warn-implicit-nets)"
        "(max-steps):"
        "(verbosity):"
        "I:(incdir):D:(define):",
        argc,
        argv,
        std::string("VLSIM ") + VLSIM_VERSION),
      ui_message_handler(cmdline, std::string("VLSIM ") + VLSIM_VERSION)
  {
  }

  ~vlsim_parse_optionst() override = default;

protected:
  ui_message_handlert ui_message_handler;
};

#endif
