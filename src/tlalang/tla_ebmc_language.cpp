/*******************************************************************\

Module: TLA+ Language Interface

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Language Interface

#include "tla_ebmc_language.h"

#include <util/cmdline.h>
#include <util/unicode.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>

#include "tla_parser.h"

#include <fstream>
#include <iostream>
#include <sstream>

static std::string read_file(const std::string &file_name)
{
  std::ifstream in{widen_if_needed(file_name), std::ios::binary};

  if(!in)
    throw ebmc_errort{}.with_exit_code(1) << "failed to open " << file_name;

  std::ostringstream buffer;
  buffer << in.rdbuf();
  return buffer.str();
}

std::optional<transition_systemt> tla_ebmc_languaget::transition_system()
{
  if(cmdline.args.size() != 1)
    throw ebmc_errort{}.with_exit_code(1) << "TLA+ uses a single root module";

  const std::string &file_name = cmdline.args.front();

  auto module = tla_parse(read_file(file_name), file_name);

  if(cmdline.isset("show-parse"))
  {
    module.output(std::cout);
    return {};
  }

  throw ebmc_errort{}.with_exit_code(2)
    << "unsupported: TLA+ translation is not implemented yet";
}
