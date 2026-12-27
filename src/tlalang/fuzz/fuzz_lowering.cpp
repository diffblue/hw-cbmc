/*******************************************************************\

Module: libFuzzer harness for the TLA+ type checking and lowering

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

// The input is a module, optionally followed by a NUL byte and a TLC
// configuration.  Without a configuration, INIT Init / NEXT Next /
// INVARIANT Inv is used.

#include <util/message.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/transition_system.h>
#include <tlalang/tla_config.h>
#include <tlalang/tla_lowering.h>
#include <tlalang/tla_parser.h>
#include <tlalang/tla_scope.h>

#include <string>

extern "C" int LLVMFuzzerTestOneInput(const unsigned char *data, size_t size)
{
  std::string input(reinterpret_cast<const char *>(data), size);
  std::string module_text = input, config_text;

  auto nul = input.find('\0');
  if(nul != std::string::npos)
  {
    module_text = input.substr(0, nul);
    config_text = input.substr(nul + 1);
  }
  else
    config_text = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

  null_message_handlert message_handler;

  try
  {
    std::vector<tla_modulet> modules;
    modules.push_back(tla_parse(module_text, "fuzz.tla"));
    tla_check_scopes(modules);
    auto config = tla_parse_config(config_text, "fuzz.cfg");
    tla_lowering_optionst options;
    options.max_enumeration = 2000;
    auto ts = tla_lowering(modules, config, options, message_handler);
  }
  catch(const ebmc_errort &)
  {
  }

  return 0;
}
