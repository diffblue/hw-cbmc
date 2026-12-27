/*******************************************************************\

Module: Negation Normal Form for temporal logic

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_TEMPORAL_LOGIC_NNF_H
#define CPROVER_TEMPORAL_LOGIC_NNF_H

#include <util/expr.h>

/// Negates a single node (i.e., not recursively) of a temporal logic formula.
/// Returns {} if no negation is known.
std::optional<exprt> negate_property_node(const exprt &);

/// Turn a full property into negation normal form. The result satisfies
/// is_property_nnf. Negations that cannot be pushed further, e.g., those
/// applied to atomic propositions or sequence properties, remain.
exprt property_nnf(exprt);

/// Returns true iff the property is in negation normal form, i.e.,
/// it contains no implication and no Boolean equality, and every negation
/// is applied to an expression for which negate_property_node yields {}.
bool is_property_nnf(const exprt &);

#endif
