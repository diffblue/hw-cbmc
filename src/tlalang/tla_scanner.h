/*******************************************************************\

Module: TLA+ Scanner

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Scanner

#ifndef CPROVER_TLALANG_TLA_SCANNER_H
#define CPROVER_TLALANG_TLA_SCANNER_H

#include <string>
#include <vector>

class tla_tokent
{
public:
  enum class kindt
  {
    IDENT,
    KEYWORD,
    NUMBER,
    STRING,
    OP,         // operators and punctuation
    DASHES,     // ---- (four or more)
    MODULE_END, // ==== (four or more)
    PROOF_STEP, // <1>, <2>3., <*>, <+>; proofs are not supported
    END_OF_FILE
  };

  kindt kind;
  std::string text;
  unsigned line, column;

  /// The text of a `@type:` annotation in a comment directly before
  /// this token, if any.
  std::string annotation;

  bool is_op(const char *s) const
  {
    return kind == kindt::OP && text == s;
  }

  bool is_keyword(const char *s) const
  {
    return kind == kindt::KEYWORD && text == s;
  }
};

/// Splits a TLA+ module into tokens.  Text before the first
/// `---- MODULE` and after the matching `====` is ignored.
/// Throws ebmc_errort on lexical errors.
std::vector<tla_tokent>
tla_scan(const std::string &text, const std::string &file);

/// Splits a TLA+ expression (without module header) into tokens.
std::vector<tla_tokent> tla_scan_expression(
  const std::string &text,
  const std::string &file,
  unsigned line,
  unsigned column);

#endif // CPROVER_TLALANG_TLA_SCANNER_H
