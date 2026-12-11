/*******************************************************************\

Module: TLA+ Parser

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Parser

#ifndef CPROVER_TLALANG_TLA_PARSER_H
#define CPROVER_TLALANG_TLA_PARSER_H

#include "tla_parse_tree.h"

#include <string>

/// Parses one TLA+ module.  Throws ebmc_errort on syntax errors (exit
/// code 1) and on constructs that are recognised but not supported
/// (exit code 2).
tla_modulet tla_parse(const std::string &text, const std::string &file);

/// Parses a TLA+ expression; used for the configuration file and for
/// annotations.  Throws ebmc_errort.
tla_nodet tla_parse_expression(
  const std::string &text,
  const std::string &file,
  unsigned line,
  unsigned column);

#endif // CPROVER_TLALANG_TLA_PARSER_H
