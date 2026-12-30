/*******************************************************************\

Module: SVA Sequence Matches

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <temporal-logic/sva_sequence_match.h>
#include <testing-utils/use_catch.h>
#include <verilog/sva_expr.h>

SCENARIO("Generating the matches for an SVA sequence")
{
  const auto sequence_type = verilog_sva_sequence_typet{};

  GIVEN("A boolean formula")
  {
    auto p = symbol_exprt{"p", bool_typet{}};

    REQUIRE(
      LTL_sequence_matches(sva_boolean_exprt{p, sequence_type}) ==
      std::vector<sva_sequence_matcht>{sva_sequence_matcht{p}});
  }

  GIVEN("##1 p")
  {
    auto p = symbol_exprt{"p", bool_typet{}};
    auto one = from_integer(1, integer_typet{});

    REQUIRE(
      LTL_sequence_matches(
        sva_cycle_delay_exprt{one, sva_boolean_exprt{p, sequence_type}}) ==
      std::vector<sva_sequence_matcht>{sva_sequence_matcht{{true_exprt{}, p}}});
  }

  GIVEN("##[*] p")
  {
    auto p = symbol_exprt{"p", bool_typet{}};

    CHECK_THROWS_AS(
      LTL_sequence_matches(sva_cycle_delay_star_exprt{
        nil_exprt{}, sva_boolean_exprt{p, sequence_type}}),
      sva_sequence_match_unsupportedt);
  }

  GIVEN("p throughout (q ##1 r)")
  {
    auto p = symbol_exprt{"p", bool_typet{}};
    auto q = symbol_exprt{"q", bool_typet{}};
    auto r = symbol_exprt{"r", bool_typet{}};
    auto one = from_integer(1, integer_typet{});

    auto throughout = sva_sequence_throughout_exprt{
      p,
      sva_cycle_delay_exprt{
        sva_boolean_exprt{q, sequence_type},
        one,
        sva_boolean_exprt{r, sequence_type}}};
    throughout.type() = sequence_type;

    REQUIRE(
      LTL_sequence_matches(throughout) ==
      std::vector<sva_sequence_matcht>{
        sva_sequence_matcht{{and_exprt{p, q}, and_exprt{p, r}}}});
  }

  GIVEN("(p or q)[*n]")
  {
    auto p = symbol_exprt{"p", bool_typet{}};
    auto q = symbol_exprt{"q", bool_typet{}};

    auto p_or_q = sva_or_exprt{
      sva_boolean_exprt{p, sequence_type},
      sva_boolean_exprt{q, sequence_type},
      sequence_type};

    // the repetitions may have different matches
    REQUIRE(
      LTL_sequence_matches(sva_sequence_repetition_star_exprt{
        p_or_q, from_integer(2, integer_typet{})}) ==
      std::vector<sva_sequence_matcht>{
        sva_sequence_matcht{{p, p}},
        sva_sequence_matcht{{p, q}},
        sva_sequence_matcht{{q, p}},
        sva_sequence_matcht{{q, q}}});

    // too many matches
    CHECK_THROWS_AS(
      LTL_sequence_matches(sva_sequence_repetition_star_exprt{
        p_or_q, from_integer(100, integer_typet{})}),
      sva_sequence_match_unsupportedt);
  }
}
