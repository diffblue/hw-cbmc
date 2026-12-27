/*******************************************************************\

Module: TLA+ Module Loading

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Module Loading

#ifndef CPROVER_TLALANG_TLA_LOAD_H
#define CPROVER_TLALANG_TLA_LOAD_H

#include "tla_parse_tree.h"

#include <string>
#include <vector>

/// The contents of a file; throws ebmc_errort if it cannot be read.
std::string tla_read_file(const std::string &file_name);

/// Loads the root module and the modules it EXTENDS or INSTANCEs from
/// the directory of the root module.  The root module comes first, the
/// others follow in breadth-first order.  Built-in modules are not
/// loaded, and library modules that are not found are skipped (they are
/// rejected later).  Circular dependencies are rejected, as by SANY.
std::vector<tla_modulet> tla_load_modules(const std::string &root_file);

#endif // CPROVER_TLALANG_TLA_LOAD_H
