/*******************************************************************\

Module: TLA+ Scopes

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Scopes

#ifndef CPROVER_TLALANG_TLA_SCOPE_H
#define CPROVER_TLALANG_TLA_SCOPE_H

#include "tla_parse_tree.h"

#include <vector>

/// Checks that every identifier and operator is declared or defined
/// before it is used, in the module or in a module that it extends or
/// instantiates, as SANY does.  The operators of the standard modules
/// (e.g., + and Cardinality) are only available when the module that
/// defines them is extended.  As in SANY, bound identifiers, parameters
/// and LET definitions must not have the name of a visible symbol, an
/// operator must not refer to itself, definitions must not redefine a
/// visible symbol, and INSTANCE must substitute every CONSTANT and
/// VARIABLE of the instantiated module.  Throws an ebmc_errort otherwise.
/// Modules that extend or instantiate a library module that is not
/// implemented (e.g., Bags) are not checked; they are rejected later.
void tla_check_scopes(const std::vector<tla_modulet> &);

#endif // CPROVER_TLALANG_TLA_SCOPE_H
