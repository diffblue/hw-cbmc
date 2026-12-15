// Loads a TLA+ root module and the modules it EXTENDS/INSTANCEs with
// tla_load_modules, as ebmc does, and runs the scope check.  Prints "OK" or
// "ERROR<TAB>file<TAB>line<TAB>column<TAB>exit<TAB>message".
#include <ebmc/ebmc_error.h>
#include <tlalang/tla_load.h>
#include <tlalang/tla_scope.h>

#include <iostream>
int main(int argc, char **argv)
{
  try
  {
    auto modules = tla_load_modules(argv[1]);
    tla_check_scopes(modules);
    std::cout << "OK\n";
  }
  catch(const ebmc_errort &e)
  {
    std::cout << "ERROR\t" << e.location().get_file() << '\t'
              << e.location().get_line() << '\t' << e.location().get_column()
              << '\t' << e.exit_code().value_or(0) << '\t' << e.what() << '\n';
  }
  return 0;
}
