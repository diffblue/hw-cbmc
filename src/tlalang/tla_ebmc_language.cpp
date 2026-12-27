/*******************************************************************\

Module: TLA+ Language Interface

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Language Interface

#include "tla_ebmc_language.h"

#include <util/cmdline.h>
#include <util/string2int.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>

#include "tla_config.h"
#include "tla_load.h"
#include "tla_lowering.h"
#include "tla_parser.h"
#include "tla_scope.h"

#include <filesystem>
#include <iostream>

std::optional<transition_systemt> tla_ebmc_languaget::transition_system()
{
  if(cmdline.args.size() != 1)
    throw ebmc_errort{}.with_exit_code(1) << "TLA+ uses a single root module";

  const std::string &file_name = cmdline.args.front();

  if(cmdline.isset("show-parse"))
  {
    auto module = tla_parse(tla_read_file(file_name), file_name);
    module.output(std::cout);
    return {};
  }

  auto modules = tla_load_modules(file_name);
  tla_check_scopes(modules);

  std::string config_file;
  if(cmdline.isset("tla-config"))
    config_file = cmdline.get_value("tla-config");
  else
  {
    config_file = file_name;
    if(
      config_file.size() >= 4 &&
      config_file.substr(config_file.size() - 4) == ".tla")
      config_file.resize(config_file.size() - 4);
    config_file += ".cfg";
  }

  if(!std::filesystem::exists(config_file))
    throw ebmc_errort{}.with_exit_code(1)
      << "TLC configuration " << config_file << " not found (use --tla-config)";

  auto config = tla_parse_config(tla_read_file(config_file), config_file);

  tla_lowering_optionst options;

  if(cmdline.isset("tla-int-width"))
  {
    auto w = unsafe_string2unsigned(cmdline.get_value("tla-int-width"));
    if(w < 2 || w > 62)
      throw ebmc_errort{}.with_exit_code(1)
        << "--tla-int-width must be between 2 and 62";
    options.int_width = w;
  }

  options.strict = cmdline.isset("tla-strict");

  auto result = tla_lowering(modules, config, options, message_handler);

  if(cmdline.isset("show-symbol-table"))
  {
    std::cout << result.symbol_table;
    return {};
  }

  return result;
}
