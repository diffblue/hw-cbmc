/*******************************************************************\

Module: TLA+ Language Registration

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Language Registration

#include "tla_language.h"

#include <util/arith_tools.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/symbol.h>

std::string tla_atom_identifier(std::size_t n)
{
  return "tla::atom::" + std::to_string(n);
}

bool tla_languaget::from_expr(
  const exprt &expr,
  std::string &code,
  const namespacet &ns)
{
  if(expr.is_constant())
  {
    const auto &type = expr.type();
    if(type.id() == ID_bool)
    {
      code = to_constant_expr(expr).is_true() ? "TRUE" : "FALSE";
      return false;
    }
    if(type.id() == ID_signedbv)
    {
      code = integer2string(numeric_cast_v<mp_integer>(to_constant_expr(expr)));
      return false;
    }
    if(type.id() == ID_unsignedbv)
    {
      // atoms (strings and model values) are the only unsigned values
      auto n = numeric_cast_v<std::size_t>(to_constant_expr(expr));
      const symbolt *symbol;
      if(!ns.lookup(tla_atom_identifier(n), symbol))
        code = id2string(symbol->pretty_name);
      else
        code = std::to_string(n);
      return false;
    }
  }

  return smv_languaget::from_expr(expr, code, ns);
}

std::unique_ptr<languaget> new_tla_language()
{
  return std::make_unique<tla_languaget>();
}
