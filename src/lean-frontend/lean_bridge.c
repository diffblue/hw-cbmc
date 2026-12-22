/*******************************************************************\

Module: C Interface of the SystemVerilog Front End Written in Lean

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// The C interface of the Lean front end, on top of the Lean runtime.
/// This file is compiled against lean.h of the toolchain of
/// lean/systemverilog, and linked with the static libraries of the
/// bridge, of the front end and of the Lean runtime into one relocatable
/// object, in which all symbols except those of lean_bridge.h are made
/// local (see Makefile).

#include "lean_bridge.h"

#include <lean/lean.h>

#include <stdlib.h>
#include <string.h>

// not declared in lean.h
void lean_initialize_runtime_module(void);

// the module initializer of bridge/Bridge.lean, which initializes the
// modules it imports, and the exported entry point
lean_object *initialize_systemverilog_bridge_Bridge(uint8_t builtin);
lean_object *ebmc_lean_synthesize(lean_object *args);

// 0: not initialized, 1: initialized, 2: initialization failed
static int lean_state = 0;

// the arguments for run_synthesize
static lean_object *pending_args = NULL;

static int initialize(void)
{
  if(lean_state == 0)
  {
    lean_object *res;
    // as the main function of a Lean executable does
    lean_initialize_runtime_module();
    res = initialize_systemverilog_bridge_Bridge(1 /* builtin */);
    lean_io_mark_end_initialization();
    if(lean_io_result_is_ok(res))
      lean_state = 1;
    else
    {
      lean_io_result_show_error(res);
      lean_state = 2;
    }
    lean_dec_ref(res);
  }

  return lean_state == 1;
}

// Called by lean_run_main, which runs it with the stack size of the
// main thread of a Lean executable.
static lean_object *run_synthesize(int argc, char **argv)
{
  lean_object *args = pending_args;
  (void)argc;
  (void)argv;
  pending_args = NULL;
  return ebmc_lean_synthesize(args);
}

int ebmc_lean_available(void)
{
  return 1;
}

char *ebmc_lean_run(int argc, const char *const *argv)
{
  lean_object *args, *res;
  char *result = NULL;
  int i;

  if(!initialize())
    return NULL;

  args = lean_mk_empty_array();
  for(i = 0; i < argc; i++)
    args = lean_array_push(args, lean_mk_string(argv[i]));

  pending_args = args;
  res = lean_run_main(run_synthesize, 0, NULL);

  if(lean_io_result_is_ok(res))
    result = strdup(lean_string_cstr(lean_io_result_get_value(res)));
  else
    lean_io_result_show_error(res);

  lean_dec_ref(res);
  return result;
}
