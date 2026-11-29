/*******************************************************************\

Module: VHDL Lowering Unit Tests

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/floatbv_expr.h>
#include <util/ieee_float.h>
#include <util/namespace.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <testing-utils/use_catch.h>
#include <vhdl/vhdl_expr.h>
#include <vhdl/vhdl_lowering.h>
#include <vhdl/vhdl_types.h>

SCENARIO("VHDL lowering of types")
{
  GIVEN("The scalar types")
  {
    REQUIRE(vhdl_lowering(vhdl_boolean_type()) == bool_typet{});
    REQUIRE(vhdl_lowering(vhdl_bit_type()) == bool_typet{});
    REQUIRE(vhdl_lowering(vhdl_std_logic_type()) == bool_typet{});
    REQUIRE(vhdl_lowering(vhdl_integer_type()) == signedbv_typet{32});
    REQUIRE(vhdl_lowering(vhdl_natural_type()) == signedbv_typet{32});

    vhdl_enumeration_typet state{"state_t", {irept{"idle"}, irept{"run"}}};
    auto lowered = vhdl_lowering(state);
    REQUIRE(lowered.id() == ID_enumeration);
    REQUIRE(to_enumeration_type(lowered).elements().size() == 2);
  }

  GIVEN("The array types")
  {
    vhdl_ranget range{7, 0, vhdl_directiont::DOWNTO};
    REQUIRE(
      vhdl_lowering(vhdl_vector_type("std_logic_vector", range)) ==
      unsignedbv_typet{8});
    REQUIRE(
      vhdl_lowering(vhdl_vector_type("bit_vector", range)) ==
      unsignedbv_typet{8});
    REQUIRE(
      vhdl_lowering(vhdl_vector_type("unsigned", range)) ==
      unsignedbv_typet{8});
    REQUIRE(
      vhdl_lowering(vhdl_vector_type("signed", range)) == signedbv_typet{8});

    vhdl_array_typet mem{
      "mem_t", vhdl_integer_type(), {0, 3, vhdl_directiont::TO}};
    auto lowered = vhdl_lowering(mem);
    REQUIRE(lowered.id() == ID_array);
    REQUIRE(to_array_type(lowered).element_type() == signedbv_typet{32});
    REQUIRE(
      numeric_cast_v<mp_integer>(
        to_constant_expr(to_array_type(lowered).size())) == 4);
  }

  GIVEN("A record type")
  {
    vhdl_record_typet::componentst components;
    components.emplace_back("a", vhdl_bit_type());
    components.emplace_back("b", vhdl_integer_type());
    vhdl_record_typet record{"rec_t", std::move(components)};
    auto lowered = vhdl_lowering(record);
    REQUIRE(lowered.id() == ID_struct);
    REQUIRE(to_struct_type(lowered).get_component("a").type() == bool_typet{});
    REQUIRE(
      to_struct_type(lowered).get_component("b").type() == signedbv_typet{32});
  }

  GIVEN("The floating-point type real")
  {
    // IEEE 754 double precision, with or without a range constraint
    auto double_type = ieee_float_spect::double_precision().to_type();
    REQUIRE(vhdl_lowering(vhdl_real_type()) == double_type);
    vhdl_real_typet unit_interval{
      "unit_interval",
      {*vhdl_real_literal_value("0.0"),
       *vhdl_real_literal_value("1.0"),
       vhdl_directiont::TO}};
    REQUIRE(vhdl_lowering(unit_interval) == double_type);
  }

  GIVEN("A CBMC type")
  {
    REQUIRE(vhdl_lowering(bool_typet{}) == bool_typet{});
  }
}

SCENARIO("VHDL lowering of expressions")
{
  const vhdl_ranget range{3, 0, vhdl_directiont::DOWNTO};
  const auto slv = vhdl_vector_type("std_logic_vector", range);
  const auto u = vhdl_vector_type("unsigned", range);
  const symbol_exprt v{"v", slv};
  const symbol_exprt n{"n", vhdl_integer_type()};

  GIVEN("Constants")
  {
    REQUIRE(
      vhdl_lowering(constant_exprt{"'1'", vhdl_bit_type()}) == true_exprt{});
    REQUIRE(
      vhdl_lowering(constant_exprt{"'0'", vhdl_std_logic_type()}) ==
      false_exprt{});

    // 'L' is a distinct value of std_ulogic, and only supported where
    // it is read as '0', by the condition operator
    REQUIRE_THROWS(vhdl_lowering(constant_exprt{"'L'", vhdl_std_logic_type()}));
    REQUIRE(
      vhdl_lowering(typecast_exprt{
        constant_exprt{"'L'", vhdl_std_logic_type()}, vhdl_boolean_type()}) ==
      false_exprt{});
    REQUIRE(
      vhdl_lowering(constant_exprt{"true", vhdl_boolean_type()}) ==
      true_exprt{});
    REQUIRE(
      vhdl_lowering(vhdl_integer_constant(-3, vhdl_integer_type())) ==
      from_integer(-3, signedbv_typet{32}));

    // an array value "1010", most significant bit first
    multi_ary_exprt bits{
      ID_array,
      {constant_exprt{"'1'", vhdl_std_logic_type()},
       constant_exprt{"'0'", vhdl_std_logic_type()},
       constant_exprt{"'1'", vhdl_std_logic_type()},
       constant_exprt{"'0'", vhdl_std_logic_type()}},
      slv};
    REQUIRE(vhdl_lowering(bits) == from_integer(10, unsignedbv_typet{4}));
  }

  GIVEN("A symbol")
  {
    auto lowered = vhdl_lowering(v);
    REQUIRE(lowered.id() == ID_symbol);
    REQUIRE(lowered.type() == unsignedbv_typet{4});
  }

  GIVEN("The attributes 'pos and 'val (IEEE 1076-2008 16.2.2)")
  {
    const signedbv_typet integer{32};
    vhdl_enumeration_typet color{
      "color", {irept{"red"}, irept{"green"}, irept{"blue"}}};
    auto lowered_color = vhdl_lowering(color);
    symbol_exprt c{"c", color};

    // 'pos of an enumeration value is a chain of comparisons with the
    // literals, as a 32-bit integer
    unary_exprt pos{ID_vhdl_pos, c, vhdl_integer_type()};
    auto lowered_pos = vhdl_lowering(pos);
    REQUIRE(lowered_pos.type() == integer);
    REQUIRE(lowered_pos.id() == ID_if);
    auto &pos_if = to_if_expr(lowered_pos);
    REQUIRE(
      pos_if.cond() == equal_exprt{
                         symbol_exprt{"c", lowered_color},
                         constant_exprt{"red", lowered_color}});
    REQUIRE(pos_if.true_case() == from_integer(0, integer));
    REQUIRE(pos_if.false_case().id() == ID_if);
    REQUIRE(
      to_if_expr(pos_if.false_case()).false_case() == from_integer(2, integer));

    // 'pos of an integer is the integer
    unary_exprt pos_n{ID_vhdl_pos, n, vhdl_integer_type()};
    REQUIRE(vhdl_lowering(pos_n) == symbol_exprt{"n", integer});

    // 'pos of bit and boolean: '1' and true have position 1
    symbol_exprt b{"b", vhdl_bit_type()};
    unary_exprt pos_b{ID_vhdl_pos, b, vhdl_integer_type()};
    REQUIRE(
      vhdl_lowering(pos_b) == if_exprt{
                                symbol_exprt{"b", bool_typet{}},
                                from_integer(1, integer),
                                from_integer(0, integer)});

    // 'pos of std_ulogic: '0' has position 2, '1' has position 3
    symbol_exprt sl{"sl", vhdl_std_logic_type()};
    unary_exprt pos_sl{ID_vhdl_pos, sl, vhdl_integer_type()};
    REQUIRE(
      vhdl_lowering(pos_sl) == if_exprt{
                                 symbol_exprt{"sl", bool_typet{}},
                                 from_integer(3, integer),
                                 from_integer(2, integer)});

    // 'val of an enumeration type selects the literal by position
    unary_exprt val{ID_vhdl_val, n, color};
    auto lowered_val = vhdl_lowering(val);
    REQUIRE(lowered_val.type() == lowered_color);
    REQUIRE(lowered_val.id() == ID_if);
    auto &val_if = to_if_expr(lowered_val);
    REQUIRE(
      val_if.cond() ==
      equal_exprt{symbol_exprt{"n", integer}, from_integer(0, integer)});
    REQUIRE(val_if.true_case() == constant_exprt{"red", lowered_color});
    REQUIRE(
      to_if_expr(val_if.false_case()).false_case() ==
      constant_exprt{"blue", lowered_color});

    // 'val of an integer type is the integer
    unary_exprt val_n{ID_vhdl_val, n, vhdl_natural_type()};
    REQUIRE(vhdl_lowering(val_n) == symbol_exprt{"n", integer});

    // 'val of boolean is true for position 1
    unary_exprt val_b{ID_vhdl_val, n, vhdl_boolean_type()};
    REQUIRE(
      vhdl_lowering(val_b) ==
      equal_exprt{symbol_exprt{"n", integer}, from_integer(1, integer)});

    // std_ulogic has nine values, of which two are modelled
    unary_exprt val_sl{ID_vhdl_val, n, vhdl_std_logic_type()};
    REQUIRE_THROWS(vhdl_lowering(val_sl));
  }

  GIVEN("Indexing and slicing (IEEE 1076-2008 8.4, 8.5)")
  {
    // v(3) is the most significant bit of v(3 downto 0)
    binary_exprt index{
      v,
      ID_index,
      vhdl_integer_constant(3, vhdl_integer_type()),
      vhdl_std_logic_type()};
    auto lowered = vhdl_lowering(index);
    REQUIRE(lowered.id() == ID_extractbit);
    REQUIRE(
      to_extractbit_expr(lowered).index() ==
      from_integer(3, signedbv_typet{32}));

    // v(2 downto 1)
    vhdl_slice_exprt slice{
      v,
      vhdl_range_exprt{
        vhdl_integer_constant(2, vhdl_integer_type()),
        ID_vhdl_downto,
        vhdl_integer_constant(1, vhdl_integer_type())}};
    slice.type() =
      vhdl_vector_type("std_logic_vector", {2, 1, vhdl_directiont::DOWNTO});
    auto lowered_slice = vhdl_lowering(slice);
    REQUIRE(lowered_slice.id() == ID_extractbits);
    REQUIRE(
      numeric_cast_v<mp_integer>(
        to_constant_expr(to_extractbits_expr(lowered_slice).index())) == 1);
    REQUIRE(lowered_slice.type() == unsignedbv_typet{2});

    // with a "to" range, the left-most element is the most significant bit
    auto to_type = vhdl_vector_type("bit_vector", {0, 3, vhdl_directiont::TO});
    symbol_exprt w{"w", to_type};
    binary_exprt to_index{
      w,
      ID_index,
      vhdl_integer_constant(0, vhdl_integer_type()),
      vhdl_bit_type()};
    REQUIRE(
      to_extractbit_expr(vhdl_lowering(to_index)).index() ==
      from_integer(3, signedbv_typet{32}));
  }

  GIVEN("An object alias with a different index range (IEEE 1076-2008 6.6.2)")
  {
    // alias rev : std_logic_vector(0 to 3) is v; rev(0) is v(3)
    auto rev_type =
      vhdl_vector_type("std_logic_vector", {0, 3, vhdl_directiont::TO});
    vhdl_alias_exprt rev{v, rev_type};
    REQUIRE(is_vhdl_alias_expr(rev));

    // the typecast is dropped; the CBMC types agree
    REQUIRE(vhdl_lowering(rev) == vhdl_lowering(v));

    binary_exprt index{
      rev,
      ID_index,
      vhdl_integer_constant(0, vhdl_integer_type()),
      vhdl_std_logic_type()};
    auto lowered = vhdl_lowering(index);
    REQUIRE(lowered.id() == ID_extractbit);
    REQUIRE(
      to_extractbit_expr(lowered).index() ==
      from_integer(3, signedbv_typet{32}));
    REQUIRE(to_extractbit_expr(lowered).src() == vhdl_lowering(v));
  }

  GIVEN("Relational operators")
  {
    // the predefined operators on arrays are lexicographic
    symbol_exprt a{
      "a", vhdl_vector_type("bit_vector", {2, 0, vhdl_directiont::DOWNTO})};
    symbol_exprt b{
      "b", vhdl_vector_type("bit_vector", {1, 0, vhdl_directiont::DOWNTO})};
    binary_relation_exprt lt{a, ID_lt, b};
    lt.type() = vhdl_boolean_type();
    auto lowered = vhdl_lowering(lt);
    REQUIRE(lowered.type() == bool_typet{});
    REQUIRE(lowered.id() == ID_or); // prefix less, or equal and shorter

    // arrays of different lengths are not equal
    binary_relation_exprt eq{a, ID_equal, b};
    eq.type() = vhdl_boolean_type();
    REQUIRE(vhdl_lowering(eq) == false_exprt{});

    // numeric_std compares at full precision
    symbol_exprt un{"un", u};
    binary_relation_exprt numeric{
      un, ID_equal, vhdl_integer_constant(300, vhdl_integer_type())};
    numeric.type() = vhdl_boolean_type();
    auto lowered_numeric = vhdl_lowering(numeric);
    REQUIRE(lowered_numeric.id() == ID_equal);
    REQUIRE(to_equal_expr(lowered_numeric).lhs().type() == signedbv_typet{33});
  }

  GIVEN("Arithmetic")
  {
    // integer mod follows the sign of the right operand
    binary_exprt mod{
      n,
      ID_mod,
      vhdl_integer_constant(3, vhdl_integer_type()),
      vhdl_integer_type()};
    // the sum is computed one bit wider, and the result cast back
    auto lowered = vhdl_lowering(mod);
    REQUIRE(lowered.id() == ID_typecast);
    REQUIRE(lowered.type() == signedbv_typet{32});
    auto &wide_mod = to_typecast_expr(lowered).op();
    REQUIRE(wide_mod.id() == ID_mod);
    REQUIRE(wide_mod.type() == signedbv_typet{33});
    REQUIRE(to_binary_expr(wide_mod).lhs().id() == ID_plus);

    // division is done at the width of the wider operand, then resized
    symbol_exprt wide_u{
      "wu", vhdl_vector_type("unsigned", {7, 0, vhdl_directiont::DOWNTO})};
    symbol_exprt narrow_u{"nu", u};
    binary_exprt div{narrow_u, ID_div, wide_u, u}; // L'length
    auto lowered_div = vhdl_lowering(div);
    REQUIRE(lowered_div.id() == ID_typecast);
    REQUIRE(lowered_div.type() == unsignedbv_typet{4});
    REQUIRE(to_typecast_expr(lowered_div).op().type() == unsignedbv_typet{8});

    // numeric_std multiplication extends the operands to the result
    symbol_exprt un{"un", u};
    auto wide = vhdl_vector_type("unsigned", {7, 0, vhdl_directiont::DOWNTO});
    binary_exprt mult{un, ID_mult, un, wide};
    auto lowered_mult = vhdl_lowering(mult);
    REQUIRE(lowered_mult.type() == unsignedbv_typet{8});
    REQUIRE(to_binary_expr(lowered_mult).lhs().id() == ID_typecast);
  }

  GIVEN("Logical operators and concatenation")
  {
    binary_exprt and_v{v, ID_and, v, slv};
    REQUIRE(vhdl_lowering(and_v).id() == ID_bitand);

    binary_exprt and_b{
      constant_exprt{"'1'", vhdl_bit_type()},
      ID_and,
      constant_exprt{"'0'", vhdl_bit_type()},
      vhdl_bit_type()};
    REQUIRE(vhdl_lowering(and_b) == and_exprt{true_exprt{}, false_exprt{}});

    concatenation_exprt concat{
      constant_exprt{"'1'", vhdl_std_logic_type()},
      v,
      vhdl_vector_type("std_logic_vector", {0, 4, vhdl_directiont::TO})};
    auto lowered = vhdl_lowering(concat);
    REQUIRE(lowered.id() == ID_concatenation);
    REQUIRE(lowered.type() == unsignedbv_typet{5});
  }

  GIVEN("A partial assignment, as produced by the synthesis")
  {
    with_exprt with{
      v,
      vhdl_integer_constant(0, vhdl_integer_type()),
      constant_exprt{"'1'", vhdl_std_logic_type()}};
    with.type() = slv;
    auto lowered = vhdl_lowering(with);
    REQUIRE(lowered.id() == ID_update_bit);
    REQUIRE(lowered.type() == unsignedbv_typet{4});
  }

  GIVEN("An array indexed by an enumeration type (IEEE 1076-2008 5.3.2.1)")
  {
    irept::subt literals;
    for(auto l : {"red", "green", "blue"})
      literals.push_back(irept{l});
    vhdl_enumeration_typet color{"color", literals};

    // type flags is array (color) of bit; the range is 0 to 2, as
    // position numbers, so the left-most element, red, is bit 2
    vhdl_array_typet flags{
      "flags", vhdl_bit_type(), color, {0, 2, vhdl_directiont::TO}};
    REQUIRE(vhdl_lowering(flags) == unsignedbv_typet{3});
    symbol_exprt f{"f", flags};

    // f(green): a static index folds to a constant bit position
    binary_exprt index_green{
      f, ID_index, constant_exprt{"green", color}, vhdl_bit_type()};
    auto lowered = vhdl_lowering(index_green);
    REQUIRE(lowered.id() == ID_extractbit);
    REQUIRE(
      to_extractbit_expr(lowered).index() ==
      from_integer(1, signedbv_typet{32}));

    // f(c) with a symbol: the position number of c
    symbol_exprt c{"c", color};
    binary_exprt index_c{f, ID_index, c, vhdl_bit_type()};
    auto lowered_c = vhdl_lowering(index_c);
    REQUIRE(lowered_c.id() == ID_extractbit);
    REQUIRE(!to_extractbit_expr(lowered_c).index().is_constant());

    // type counts is array (boolean) of integer; the index is a bool
    vhdl_array_typet counts{
      "counts",
      vhdl_integer_type(),
      vhdl_boolean_type(),
      {0, 1, vhdl_directiont::TO}};
    symbol_exprt cnt{"cnt", counts};
    binary_exprt index_true{
      cnt,
      ID_index,
      constant_exprt{"true", vhdl_boolean_type()},
      vhdl_integer_type()};
    auto lowered_true = vhdl_lowering(index_true);
    REQUIRE(lowered_true.id() == ID_index);
    REQUIRE(
      to_index_expr(lowered_true).index() ==
      from_integer(1, signedbv_typet{32}));

    symbol_exprt b{"b", vhdl_boolean_type()};
    binary_exprt index_b{cnt, ID_index, b, vhdl_integer_type()};
    auto lowered_b = vhdl_lowering(index_b);
    REQUIRE(lowered_b.id() == ID_index);
    REQUIRE(to_index_expr(lowered_b).index().type() == signedbv_typet{32});

    // a partial assignment f(blue) := '1'
    with_exprt with{
      f, constant_exprt{"blue", color}, constant_exprt{"'1'", vhdl_bit_type()}};
    with.type() = flags;
    auto lowered_with = vhdl_lowering(with);
    REQUIRE(lowered_with.id() == ID_update_bit);
    REQUIRE(
      to_update_bit_expr(lowered_with).index() ==
      from_integer(0, signedbv_typet{32}));
  }

  GIVEN("Real arithmetic, relations and conversions")
  {
    const auto real = vhdl_real_type();
    const auto double_type = ieee_float_spect::double_precision().to_type();
    const symbol_exprt r{"r", real};
    const symbol_tablet symbol_table;
    const namespacet ns{symbol_table};

    auto literal = [&real](const char *text)
    { return vhdl_real_constant(*vhdl_real_literal_value(text), real); };

    // a literal becomes an IEEE 754 constant
    auto half = vhdl_lowering(literal("0.5"));
    REQUIRE(half.is_constant());
    REQUIRE(half.type() == double_type);
    REQUIRE(ieee_float_valuet{to_constant_expr(half)}.to_double() == 0.5);

    // the operators, with round to nearest, ties to even
    binary_exprt sum{r, ID_plus, literal("0.5"), real};
    auto lowered_sum = vhdl_lowering(sum);
    REQUIRE(lowered_sum.id() == ID_floatbv_plus);
    REQUIRE(lowered_sum.type() == double_type);
    REQUIRE(
      to_ieee_float_op_expr(lowered_sum).rounding_mode() ==
      ieee_floatt::rounding_mode_expr(ieee_floatt::ROUND_TO_EVEN));
    REQUIRE(
      vhdl_lowering(binary_exprt{r, ID_minus, r, real}).id() ==
      ID_floatbv_minus);
    REQUIRE(
      vhdl_lowering(binary_exprt{r, ID_mult, r, real}).id() == ID_floatbv_mult);
    REQUIRE(
      vhdl_lowering(binary_exprt{r, ID_div, r, real}).id() == ID_floatbv_div);
    REQUIRE(vhdl_lowering(unary_exprt{ID_abs, r, real}).id() == ID_abs);
    REQUIRE(
      vhdl_lowering(unary_exprt{ID_unary_minus, r, real}).id() ==
      ID_unary_minus);

    // the relations use IEEE 754 equality
    binary_relation_exprt eq{r, ID_equal, literal("0.0")};
    eq.type() = vhdl_boolean_type();
    REQUIRE(vhdl_lowering(eq).id() == ID_ieee_float_equal);
    binary_relation_exprt lt{r, ID_lt, literal("0.0")};
    lt.type() = vhdl_boolean_type();
    REQUIRE(vhdl_lowering(lt).id() == ID_lt);

    // a static expression folds, with double precision arithmetic:
    // 0.1 + 0.2 is not 0.3
    binary_exprt tenth_plus_fifth{
      literal("0.1"), ID_plus, literal("0.2"), real};
    auto folded = simplify_expr(vhdl_lowering(tenth_plus_fifth), ns);
    REQUIRE(folded.is_constant());
    REQUIRE(
      ieee_float_valuet{to_constant_expr(folded)}.to_double() == 0.1 + 0.2);
    REQUIRE(ieee_float_valuet{to_constant_expr(folded)}.to_double() != 0.3);

    // IEEE 1076-2008 9.3.6: integer(r) rounds to the nearest integer,
    // ties away from zero; real(i) is exact for 32-bit integers
    auto to_integer = [&](const char *text)
    {
      typecast_exprt conversion{literal(text), vhdl_integer_type()};
      auto lowered = vhdl_lowering(conversion);
      REQUIRE(lowered.id() == ID_floatbv_typecast);
      REQUIRE(lowered.type() == signedbv_typet{32});
      return numeric_cast_v<mp_integer>(
        to_constant_expr(simplify_expr(lowered, ns)));
    };
    REQUIRE(to_integer("2.5") == 3);
    REQUIRE(to_integer("-2.5") == -3);
    REQUIRE(to_integer("2.4") == 2);
    REQUIRE(to_integer("-2.6") == -3);
    REQUIRE(to_integer("0.0") == 0);

    typecast_exprt to_real{
      vhdl_integer_constant(-7, vhdl_integer_type()), real};
    auto lowered_to_real = vhdl_lowering(to_real);
    REQUIRE(lowered_to_real.id() == ID_floatbv_typecast);
    REQUIRE(lowered_to_real.type() == double_type);
    auto folded_to_real = simplify_expr(lowered_to_real, ns);
    REQUIRE(folded_to_real.is_constant());
    REQUIRE(
      ieee_float_valuet{to_constant_expr(folded_to_real)}.to_double() == -7.0);

    // a conversion between subtypes of real is the identity
    vhdl_real_typet unit_interval{
      "unit_interval",
      {*vhdl_real_literal_value("0.0"),
       *vhdl_real_literal_value("1.0"),
       vhdl_directiont::TO}};
    REQUIRE(
      vhdl_lowering(typecast_exprt{r, unit_interval}) ==
      symbol_exprt{"r", double_type});
  }
}
