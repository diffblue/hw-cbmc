/*******************************************************************\

Module: CTL

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "ctl.h"

#include "temporal_logic.h"

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: isAGp, temporalFree
// Lean theorems:
//   Proof/Engine.lean: temporalFree_of_isAGp
bool is_AGp(const exprt &expr)
{
  return expr.id() == ID_AG && !has_temporal_operator(to_AG_expr(expr).op());
}

bool is_AFp(const exprt &expr)
{
  return expr.id() == ID_AF && !has_temporal_operator(to_AF_expr(expr).op());
}
