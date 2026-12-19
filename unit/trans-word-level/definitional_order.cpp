/*******************************************************************\

Module: Definitional Order Unit Tests

Author: Daniel Kroening, Amazon, dkr@amazon.com

\*******************************************************************/

#include <util/mathematical_expr.h>
#include <util/std_expr.h>

#include <testing-utils/use_catch.h>
#include <trans-word-level/next_symbol.h>
#include <trans-word-level/unwind.h>

static symbol_exprt bool_symbol(const irep_idt &id)
{
  return symbol_exprt{id, bool_typet{}};
}

SCENARIO("definitional_order")
{
  const auto a = bool_symbol("a"), b = bool_symbol("b"), i = bool_symbol("i");
  const auto n1 = bool_symbol("n1"), n2 = bool_symbol("n2");

  GIVEN("Definitions in reverse dependency order")
  {
    // n2 = n1 | b, a | b, n1 = a & i
    const equal_exprt def_n2{n2, or_exprt{n1, b}};
    const or_exprt general{a, b};
    const equal_exprt def_n1{n1, and_exprt{a, i}};

    auto result = definitional_order(and_exprt{def_n2, general, def_n1});

    THEN("Definitions precede their uses, and other constraints follow")
    {
      REQUIRE(result == exprt::operandst{def_n1, def_n2, general});
    }
  }

  GIVEN("Nested conjunctions and true")
  {
    const equal_exprt def_n2{n2, n1};
    const equal_exprt def_n1{n1, a};

    auto result = definitional_order(
      and_exprt{and_exprt{def_n2, true_exprt{}}, and_exprt{def_n1, b}});

    THEN("The conjunction is flattened, and true is dropped")
    {
      REQUIRE(result == exprt::operandst{def_n1, def_n2, b});
    }
  }

  GIVEN("A definitional cycle")
  {
    // n1 = !n2, n2 = !n1
    const equal_exprt def_n1{n1, not_exprt{n2}};
    const equal_exprt def_n2{n2, not_exprt{n1}};

    auto result = definitional_order(and_exprt{def_n1, def_n2});

    THEN("Every conjunct is kept exactly once")
    {
      REQUIRE(result.size() == 2);
      REQUIRE(
        (result == exprt::operandst{def_n2, def_n1} ||
         result == exprt::operandst{def_n1, def_n2}));
    }
  }

  GIVEN("A second definition of the same symbol")
  {
    const equal_exprt def1{n1, a};
    const equal_exprt def2{n1, b};

    auto result = definitional_order(and_exprt{def1, def2});

    THEN("Only the first one is treated as a definition")
    {
      REQUIRE(result == exprt::operandst{def1, def2});
    }
  }

  GIVEN("next-state definitions")
  {
    // next(a) = next(b) & i, next(b) = a
    const next_symbol_exprt next_a{"a", bool_typet{}};
    const next_symbol_exprt next_b{"b", bool_typet{}};
    const equal_exprt def_a{next_a, and_exprt{next_b, i}};
    const equal_exprt def_b{next_b, a};

    auto result = definitional_order(and_exprt{def_a, def_b});

    THEN("next(b) is defined before it is read")
    {
      REQUIRE(result == exprt::operandst{def_b, def_a});
    }
  }
}
