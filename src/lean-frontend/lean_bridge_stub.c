/*******************************************************************\

Module: C Interface of the SystemVerilog Front End Written in Lean

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// The C interface of the Lean front end when ebmc is built without it

#include "lean_bridge.h"

#include <stddef.h>

int ebmc_lean_available(void)
{
  return 0;
}

char *ebmc_lean_run(int argc, const char *const *argv)
{
  (void)argc;
  (void)argv;
  return NULL;
}
