/*******************************************************************\

Module: C Interface of the SystemVerilog Front End Written in Lean

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// C interface of the SystemVerilog front end written in Lean
/// (lean/systemverilog/bridge). The functions are defined either by
/// lean_bridge.c, linked with the Lean libraries, or by
/// lean_bridge_stub.c, when ebmc is built without the Lean front end.

#ifndef CPROVER_LEAN_FRONTEND_LEAN_BRIDGE_H
#define CPROVER_LEAN_FRONTEND_LEAN_BRIDGE_H

#ifdef __cplusplus
extern "C"
{
#endif

  /// 1 if the Lean front end is linked in, 0 otherwise
  int ebmc_lean_available(void);

  /// Runs the front end and the synthesis on the given arguments, which
  /// are those of svsynth (options and files). Returns the result object
  /// as JSON (see lean/systemverilog/bridge/Bridge.lean), allocated with
  /// malloc, or NULL if the Lean runtime failed. Initializes the Lean
  /// runtime on the first call. Not thread-safe.
  char *ebmc_lean_run(int argc, const char *const *argv);

#ifdef __cplusplus
}
#endif

#endif // CPROVER_LEAN_FRONTEND_LEAN_BRIDGE_H
