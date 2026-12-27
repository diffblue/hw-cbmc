/*******************************************************************\

Module: TLA+ INSTANCE

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ INSTANCE
///
/// `N == INSTANCE M WITH a <- e, ...` makes the definitions of M
/// available as `N!Op`.  Here, this is done by copying: every
/// definition Op of M (and of the modules M extends) becomes a
/// definition `N!Op` whose body has the constants and variables of M
/// replaced by the expressions of the WITH clause, and whose references
/// to other definitions of M renamed to `N!...`.  The copies are
/// ordinary definitions.  An unnamed `INSTANCE M WITH ...` is the same
/// with an empty prefix.
///
/// Instantiation does not distribute over ENABLED (Specifying Systems,
/// section 17.8): inside ENABLED, the primed variables of M are bound by
/// ENABLED, and only their unprimed occurrences are substituted.  The
/// argument of an ENABLED, and the subscript and action of WF and SF for
/// their ENABLED, are therefore copied a second time, with each variable
/// x of M replaced by its substitution marked with bound_by_enabled, and
/// with references to the definitions of M renamed to a second set of
/// copies made the same way.  The evaluator reads a marked node as the
/// substitution when it is unprimed and as a variable that ENABLED
/// binds when it is primed.  Arguments of operators and bodies of LET
/// definitions of M carry such a copy as well (enabled_twin), which the
/// evaluator uses when they are evaluated inside ENABLED of the instance.

#ifndef CPROVER_TLALANG_TLA_INSTANCE_H
#define CPROVER_TLALANG_TLA_INSTANCE_H

#include "tla_parse_tree.h"

#include <functional>
#include <list>
#include <set>
#include <string>
#include <utility>
#include <vector>

/// A definition that was made by instantiating a module, and the file
/// of the module it comes from.
using tla_instance_definitiont = std::pair<tla_definitiont, std::string>;

/// The names of the modules that are part of the module `root`, i.e.,
/// the modules reachable via EXTENDS and via INSTANCE without WITH.
/// Other modules are only available through named instances.
std::set<std::string> tla_merged_modules(const std::vector<tla_modulet> &);

/// Makes the definitions for all named instances, and for unnamed
/// instances with WITH, in the merged modules.
/// \param error called to report an unsupported construct; must not return
std::list<tla_instance_definitiont> tla_instantiate(
  const std::vector<tla_modulet> &modules,
  const std::set<std::string> &merged,
  const std::function<
    void(const tla_nodet &, const std::string &file, const std::string &what)>
    &unsupported);

#endif // CPROVER_TLALANG_TLA_INSTANCE_H
