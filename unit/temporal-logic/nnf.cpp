/*******************************************************************\

Module: NNF Unit Tests

Author: Daniel Kroening, Amazon, dkr@amazon.com

\*******************************************************************/

#include <temporal-logic/ltl.h>
#include <temporal-logic/nnf.h>
#include <testing-utils/use_catch.h>

// Note that not_exprt{not_exprt{x}} invokes the copy constructor.
static exprt negate(exprt expr)
{
  return not_exprt{std::move(expr)};
}

SCENARIO("Generating NNF")
{
  GIVEN("A formula not in NNF")
  {
    auto p = symbol_exprt{"p", bool_typet{}};
    auto formula = not_exprt{G_exprt{p}};
    REQUIRE(property_nnf(formula) == F_exprt{not_exprt{p}});
  }

  GIVEN("A triple negation")
  {
    auto p = symbol_exprt{"p", bool_typet{}};
    auto formula = negate(negate(negate(G_exprt{p})));
    auto result = property_nnf(formula);
    REQUIRE(result == F_exprt{not_exprt{p}});
    REQUIRE(is_property_nnf(result));
  }

  GIVEN("A double negation of an implication")
  {
    auto p = symbol_exprt{"p", bool_typet{}};
    auto q = symbol_exprt{"q", bool_typet{}};
    auto formula = negate(negate(implies_exprt{p, q}));
    REQUIRE(!is_property_nnf(formula));
    auto result = property_nnf(formula);
    REQUIRE(result == or_exprt{not_exprt{p}, q});
    REQUIRE(is_property_nnf(result));
  }

  GIVEN("A double negation of an equivalence")
  {
    auto p = symbol_exprt{"p", bool_typet{}};
    auto q = symbol_exprt{"q", bool_typet{}};
    auto formula = negate(negate(equal_exprt{p, G_exprt{q}}));
    REQUIRE(is_property_nnf(property_nnf(formula)));
  }

  GIVEN("A negation nested below an atom")
  {
    // The outer negation cannot be pushed, but the inner one can.
    auto p = symbol_exprt{"p", bool_typet{}};
    auto q = symbol_exprt{"q", bool_typet{}};
    auto atom = notequal_exprt{p, negate(negate(q))};
    auto formula = not_exprt{atom};
    auto result = property_nnf(formula);
    REQUIRE(result == not_exprt{notequal_exprt{p, q}});
    REQUIRE(is_property_nnf(result));
  }
}
