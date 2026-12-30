/*******************************************************************\

Module: SVA to LTL

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/std_expr.h>

#include <temporal-logic/ltl.h>
#include <temporal-logic/sva_to_ltl.h>
#include <testing-utils/use_catch.h>
#include <verilog/sva_expr.h>

SCENARIO("Generating LTL from SVA")
{
  GIVEN("A boolean formula")
  {
    auto p = symbol_exprt{"p", bool_typet{}};
    auto q = symbol_exprt{"q", bool_typet{}};

    REQUIRE(SVA_to_LTL(true_exprt{}) == true_exprt{});
    REQUIRE(SVA_to_LTL(p) == p);
    REQUIRE(SVA_to_LTL(equal_exprt{p, q}) == equal_exprt{p, q});
  }

  GIVEN("(s_nexttime p) implies q")
  {
    auto p = symbol_exprt{"p", bool_typet{}};
    auto q = symbol_exprt{"q", bool_typet{}};

    REQUIRE(
      SVA_to_LTL(sva_implies_exprt{sva_s_nexttime_exprt{p}, q}) ==
      implies_exprt{X_exprt{p}, q});
  }
}
