/*******************************************************************\

Module: The --parameter Options

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "verilog_parameter_options.h"

#include <util/cmdline.h>

#include <ebmc/ebmc_error.h>

std::vector<std::pair<std::string, std::string>>
parameter_options(const cmdlinet &cmdline)
{
  std::vector<std::pair<std::string, std::string>> result;

  for(auto &option : cmdline.get_values("parameter"))
  {
    auto eq = option.find('=');

    if(eq == std::string::npos || eq == 0)
      throw ebmc_errort{}.with_exit_code(1)
        << "--parameter expects name=value, but got '" << option << "'";

    result.emplace_back(option.substr(0, eq), option.substr(eq + 1));
  }

  return result;
}
