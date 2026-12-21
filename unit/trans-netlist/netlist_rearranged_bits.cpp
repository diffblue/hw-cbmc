/*******************************************************************\

Module: netlist_rearranged_bits Unit Tests

Author: Michael Tautschnig

\*******************************************************************/

#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <solvers/flattening/boolbv_width.h>
#include <testing-utils/use_catch.h>
#include <trans-netlist/netlist_boolbv.h>

SCENARIO("netlist_rearranged_bits of concatenations")
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  boolbv_widtht boolbv_width{ns};

  const symbol_exprt a{"a", unsignedbv_typet{4}};
  const symbol_exprt b{"b", unsignedbv_typet{4}};

  GIVEN("A concatenation {a, b} of two 4-bit operands")
  {
    const concatenation_exprt concat{{a, b}, unsignedbv_typet{8}};

    THEN("bits [2, 5] are bits [2, 3] of b and bits [0, 1] of a")
    {
      auto slices = netlist_rearranged_bits(concat, 2, 5, boolbv_width);
      REQUIRE(slices.has_value());
      REQUIRE(slices->size() == 2);
      REQUIRE(*(*slices)[0].expr == b);
      REQUIRE((*slices)[0].from == 2);
      REQUIRE((*slices)[0].to == 3);
      REQUIRE(*(*slices)[1].expr == a);
      REQUIRE((*slices)[1].from == 0);
      REQUIRE((*slices)[1].to == 1);
    }
  }

  GIVEN("A concatenation whose operands are narrower than its type")
  {
    const concatenation_exprt concat{{a, b}, unsignedbv_typet{9}};

    THEN("the bits are left to the conversion as a whole")
    {
      REQUIRE(!netlist_rearranged_bits(concat, 0, 3, boolbv_width).has_value());
    }
  }
}
