/*******************************************************************\

Module: TLA+ Language Registration

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Language Registration, used for printing expressions and
/// trace values of symbols with mode "TLA"

#ifndef CPROVER_TLALANG_TLA_LANGUAGE_H
#define CPROVER_TLALANG_TLA_LANGUAGE_H

#include <smvlang/smv_language.h>

class tla_languaget : public smv_languaget
{
public:
  bool from_expr(const exprt &expr, std::string &code, const namespacet &ns)
    override;

  std::string id() const override
  {
    return "TLA";
  }

  std::string description() const override
  {
    return "TLA+";
  }

  std::set<std::string> extensions() const override
  {
    return {"tla"};
  }

  std::unique_ptr<languaget> new_language() override
  {
    return std::make_unique<tla_languaget>();
  }
};

std::unique_ptr<languaget> new_tla_language();

/// the identifier of the symbol that records the name of an atom
std::string tla_atom_identifier(std::size_t);

#endif // CPROVER_TLALANG_TLA_LANGUAGE_H
