/*******************************************************************\

Module: libFuzzer harness for the TLA+ scanner and parser

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <ebmc/ebmc_error.h>
#include <tlalang/tla_parser.h>

#include <sstream>
#include <string>

extern "C" int LLVMFuzzerTestOneInput(const unsigned char *data, size_t size)
{
  std::string text(reinterpret_cast<const char *>(data), size);

  try
  {
    auto module = tla_parse(text, "fuzz.tla");
    std::ostringstream out;
    module.output(out);
  }
  catch(const ebmc_errort &)
  {
  }

  return 0;
}
