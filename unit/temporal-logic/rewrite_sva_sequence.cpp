/*******************************************************************\

Module: Rewrite SVA Sequences

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <temporal-logic/rewrite_sva_sequence.h>
#include <testing-utils/use_catch.h>
#include <verilog/sva_expr.h>

SCENARIO("Checking whether an SVA sequence admits an empty match")
{
  auto p = sva_boolean_exprt{
    symbol_exprt{"p", bool_typet{}}, verilog_sva_sequence_typet{}};
  auto q = sva_boolean_exprt{
    symbol_exprt{"q", bool_typet{}}, verilog_sva_sequence_typet{}};

  GIVEN("A boolean formula")
  {
    REQUIRE(admits_empty(p) == false);
  }

  GIVEN("p ##0 q")
  {
    auto seq = sva_cycle_delay_exprt{p, from_integer(0, natural_typet{}), q};
    REQUIRE(admits_empty(seq) == false);
  }

  GIVEN("p[+]")
  {
    auto seq = sva_sequence_repetition_plus_exprt{p}.lower();
    REQUIRE(admits_empty(seq) == false);
  }

  GIVEN("p[*]")
  {
    auto seq = sva_sequence_repetition_star_exprt{p};
    REQUIRE(admits_empty(seq) == true);
  }

  GIVEN("p[*] ##n q[*]")
  {
    auto p_star = sva_sequence_repetition_star_exprt{p};
    auto q_star = sva_sequence_repetition_star_exprt{q};
    auto delay = [&](int n)
    {
      return sva_cycle_delay_exprt{
        p_star, from_integer(n, natural_typet{}), q_star};
    };
    REQUIRE(admits_empty(delay(0)) == false);
    REQUIRE(admits_empty(delay(1)) == true);
    REQUIRE(admits_empty(delay(2)) == false);
  }
}

SCENARIO("Rewriting SVA sequences that admit an empty match")
{
  const auto type = verilog_sva_sequence_typet{};
  const auto p = sva_boolean_exprt{symbol_exprt{"p", bool_typet{}}, type};
  const auto q = sva_boolean_exprt{symbol_exprt{"q", bool_typet{}}, type};
  const auto zero = from_integer(0, integer_typet{});
  const auto one = from_integer(1, integer_typet{});
  const auto two = from_integer(2, integer_typet{});

  // 1[*0]
  const auto empty = sva_sequence_repetition_star_exprt{
    sva_boolean_exprt{true_exprt{}, type}, zero};

  // p[*0:1] and p[*1:1]
  const auto p_opt = sva_sequence_repetition_star_exprt{p, zero, one};
  const auto p_one = sva_sequence_repetition_star_exprt{p, one, one};

  GIVEN("A sequence that does not admit an empty match")
  {
    REQUIRE(rewrite_sva_sequence(p) == p);
  }

  GIVEN("p[*0:1]")
  {
    REQUIRE(rewrite_sva_sequence(p_opt) == sva_or_exprt{empty, p_one, type});
  }

  GIVEN("p[*0:1][*2]")
  {
    REQUIRE(
      rewrite_sva_sequence(sva_sequence_repetition_star_exprt{p_opt, two}) ==
      sva_or_exprt{
        empty, sva_sequence_repetition_star_exprt{p_one, one, two}, type});
  }

  GIVEN("p[*0:1] and q")
  {
    auto sva_and = [&type](exprt lhs, exprt rhs)
    {
      auto result = sva_and_exprt{std::move(lhs), std::move(rhs), type};
      return result;
    };

    REQUIRE(
      rewrite_sva_sequence(sva_and(p_opt, q)) ==
      sva_or_exprt{q, sva_and(p_one, q), type});
  }

  GIVEN("1[*0] ##0 q")
  {
    REQUIRE(
      rewrite_sva_sequence(sva_cycle_delay_exprt{empty, zero, q}) ==
      sva_boolean_exprt{false_exprt{}, type});
  }
}
