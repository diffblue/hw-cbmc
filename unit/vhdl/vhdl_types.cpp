/*******************************************************************\

Module: VHDL Type Unit Tests

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>

#include <testing-utils/use_catch.h>
#include <vhdl/vhdl_types.h>

SCENARIO("VHDL ranges")
{
  GIVEN("A downto range")
  {
    vhdl_ranget range{7, 0, vhdl_directiont::DOWNTO};
    REQUIRE(range.low() == 0);
    REQUIRE(range.high() == 7);
    REQUIRE(range.length() == 8);
    REQUIRE(range.position(0) == 0);
    REQUIRE(range.to_string() == "7 downto 0");
  }

  GIVEN("A to range")
  {
    vhdl_ranget range{2, 5, vhdl_directiont::TO};
    REQUIRE(range.low() == 2);
    REQUIRE(range.high() == 5);
    REQUIRE(range.length() == 4);
    REQUIRE(range.position(2) == 0);
    REQUIRE(range.position(5) == 3);
    REQUIRE(range.to_string() == "2 to 5");
  }

  GIVEN("A null range (IEEE 1076-2008 5.2.1)")
  {
    vhdl_ranget range{1, 0, vhdl_directiont::TO};
    REQUIRE(range.length() == 0);
  }
}

SCENARIO("VHDL types")
{
  GIVEN("The predefined enumeration types")
  {
    auto boolean = vhdl_boolean_type();
    REQUIRE(boolean.id() == ID_vhdl_enumeration);
    REQUIRE(boolean.name() == "boolean");
    REQUIRE(boolean.elements().size() == 2);
    REQUIRE(boolean.position("true") == 1);
    REQUIRE(!boolean.position("'1'").has_value());

    // character literals are keyed with their quotes, apart from
    // identifiers and case sensitive
    REQUIRE(vhdl_bit_type().position("'1'") == 1);
    REQUIRE(vhdl_enumeration_typet::character_literal('Z') == "'Z'");
    REQUIRE(vhdl_enumeration_typet::is_character_literal("'Z'"));
    REQUIRE(!vhdl_enumeration_typet::is_character_literal("z"));
    REQUIRE(boolean.literal(0) == "false");

    REQUIRE(is_vhdl_scalar_bit_type(vhdl_std_logic_type()));
    REQUIRE(is_vhdl_scalar_bit_type(vhdl_bit_type()));
    REQUIRE(!is_vhdl_scalar_bit_type(vhdl_boolean_type()));

    // IEEE 1076-2008 std_logic_1164: std_logic is a subtype of std_ulogic
    auto std_logic = vhdl_std_logic_type();
    REQUIRE(std_logic.name() == "std_logic");
    REQUIRE(std_logic.base_name() == "std_ulogic");
    REQUIRE(std_logic.elements().size() == 9);
    REQUIRE(std_logic.position("'H'") == 7);

    // IEEE 1076-2008 16.3: character has the 256 characters of
    // ISO 8859-1, and the position of a character is its code; the
    // non-graphic characters are identifiers
    auto character = vhdl_character_type();
    REQUIRE(character.name() == "character");
    REQUIRE(character.elements().size() == 256);
    REQUIRE(character.position("nul") == 0);
    REQUIRE(character.position("lf") == 10);
    REQUIRE(character.position("cr") == 13);
    REQUIRE(character.position("usp") == 31);
    REQUIRE(character.position("' '") == 32);
    REQUIRE(character.position("'A'") == 65);
    REQUIRE(character.position("'a'") == 97);
    REQUIRE(character.position("'~'") == 126);
    REQUIRE(character.position("del") == 127);
    REQUIRE(character.position("c128") == 128);
    REQUIRE(character.position("c159") == 159);
    REQUIRE(
      character.position(vhdl_enumeration_typet::character_literal('\xa0')) ==
      160);
    REQUIRE(
      character.position(vhdl_enumeration_typet::character_literal('\xff')) ==
      255);
    REQUIRE(!character.position("A").has_value());
    REQUIRE(!character.position("'\x7f'").has_value());
    REQUIRE(character.literal(0) == "nul");
    REQUIRE(character.literal(255) == "'\xff'");
    REQUIRE(!is_vhdl_scalar_bit_type(character));

    // string is array (positive range <>) of character
    auto string_type = vhdl_string_type();
    REQUIRE(string_type.name() == "string");
    REQUIRE(!string_type.is_constrained());
    REQUIRE(string_type.element_type() == character);
    REQUIRE(string_type.index_type() == vhdl_positive_type());
    REQUIRE(string_type.range_for_length(3).left == 1);
    REQUIRE(string_type.range_for_length(3).right == 3);
  }

  GIVEN("The integer types")
  {
    auto integer = vhdl_integer_type();
    REQUIRE(integer.id() == ID_vhdl_integer);
    REQUIRE(is_vhdl_integer_type(integer));
    REQUIRE(integer.range().low() == -power(2, 31));
    REQUIRE(integer.range().high() == power(2, 31) - 1);

    auto natural = vhdl_natural_type();
    REQUIRE(natural.name() == "natural");
    REQUIRE(natural.base_name() == "integer");
    REQUIRE(natural.range().low() == 0);

    auto small = vhdl_integer_type({0, 7, vhdl_directiont::TO});
    REQUIRE(small.range().length() == 8);
    REQUIRE(vhdl_type_to_string(small) == "integer range 0 to 7");
    REQUIRE(vhdl_type_to_string(integer) == "integer");
    REQUIRE(vhdl_type_to_string(vhdl_positive_type()) == "positive");

    auto c = vhdl_integer_constant(-5, integer);
    REQUIRE(vhdl_integer_value(c) == -5);
  }

  GIVEN("The vector types")
  {
    vhdl_ranget range{7, 0, vhdl_directiont::DOWNTO};
    auto slv = vhdl_vector_type("std_logic_vector", range);
    auto u = vhdl_vector_type("unsigned", range);
    auto s = vhdl_vector_type("signed", range);
    REQUIRE(is_vhdl_vector_type(slv));
    REQUIRE(is_vhdl_vector_type(u));
    REQUIRE(is_vhdl_vector_type(s));
    REQUIRE(!is_vhdl_numeric_vector_type(slv));
    REQUIRE(is_vhdl_numeric_vector_type(u));
    REQUIRE(is_vhdl_numeric_vector_type(s));
    REQUIRE(!is_vhdl_integer_type(s));
    REQUIRE(slv.is_constrained());
    REQUIRE(slv.length() == 8);
    REQUIRE(slv.range().direction == vhdl_directiont::DOWNTO);
    REQUIRE(slv.element_type() == vhdl_std_logic_type());
    REQUIRE(
      vhdl_vector_type("bit_vector", range).element_type() == vhdl_bit_type());
    REQUIRE(vhdl_type_to_string(slv) == "std_logic_vector(7 downto 0)");

    auto unconstrained = vhdl_unconstrained_array_type("unsigned");
    REQUIRE(!unconstrained.is_constrained());
    REQUIRE(!is_vhdl_vector_type(unconstrained));
    REQUIRE(vhdl_type_to_string(unconstrained) == "unsigned");
    REQUIRE(vhdl_constrained_array_type(unconstrained, range) == u);
    REQUIRE(u.unconstrained() == unconstrained);
    REQUIRE(is_unconstrained_array(unconstrained));
    REQUIRE(!is_unconstrained_array(u));

    // the index subtype of the predefined vectors is natural, so a
    // value without a range from the context gets 0 to N-1
    REQUIRE(unconstrained.index_type() == vhdl_natural_type());
    auto literal_range = unconstrained.range_for_length(4);
    REQUIRE(literal_range.left == 0);
    REQUIRE(literal_range.right == 3);
    REQUIRE(literal_range.direction == vhdl_directiont::TO);

    // array (positive range <>) of bit
    vhdl_array_typet pvec{"pvec", vhdl_bit_type(), vhdl_positive_type()};
    REQUIRE(pvec.range_for_length(2).left == 1);
    REQUIRE(pvec.range_for_length(2).right == 2);

    // array (d range <>) of bit, with a descending d
    vhdl_array_typet dvec{
      "dvec",
      vhdl_bit_type(),
      vhdl_integer_type({5, 0, vhdl_directiont::DOWNTO})};
    auto d_range = dvec.range_for_length(3);
    REQUIRE(d_range.left == 5);
    REQUIRE(d_range.right == 3);
    REQUIRE(d_range.direction == vhdl_directiont::DOWNTO);
  }

  GIVEN("The floating-point type real (IEEE 1076-2008 5.2.5)")
  {
    auto real = vhdl_real_type();
    REQUIRE(real.id() == ID_vhdl_real);
    REQUIRE(is_vhdl_real_type(real));
    REQUIRE(!is_vhdl_integer_type(real));
    REQUIRE(real.name() == "real");
    REQUIRE(real.base_name() == "real");
    REQUIRE(!real.has_range());
    REQUIRE(vhdl_type_to_string(real) == "real");
    REQUIRE(vhdl_base_type(real) == real);

    // the literals are rounded to the nearest double, ties to even
    auto pi = vhdl_real_literal_value("3.14159");
    REQUIRE(pi.has_value());
    REQUIRE(pi->spec == vhdl_real_spec());
    REQUIRE(pi->to_double() == 3.14159);
    REQUIRE(vhdl_real_literal_value("1_000.5E-3")->to_double() == 1.0005);
    REQUIRE(vhdl_real_literal_value("6.02E+23")->to_double() == 6.02e23);
    REQUIRE(vhdl_real_literal_value("-2.5")->to_double() == -2.5);
    REQUIRE(vhdl_real_literal_value("1.0E400")->is_infinity());
    REQUIRE(!vhdl_real_literal_value("1.").has_value());
    REQUIRE(!vhdl_real_literal_value("abc").has_value());

    // constants keep the shortest decimal that reads back exactly
    auto c = vhdl_real_constant(*pi, real);
    REQUIRE(c.get_value() == "3.14159");
    REQUIRE(vhdl_real_value(c) == *pi);
    ieee_floatt thousand{vhdl_real_spec(), ieee_floatt::ROUND_TO_EVEN, 1000};
    REQUIRE(vhdl_real_to_string(thousand) == "1000.0");
    REQUIRE(
      vhdl_real_to_string(*vhdl_real_literal_value("1.0e300")) == "1.0e+300");
    REQUIRE(vhdl_real_to_string(*vhdl_real_literal_value("0.1")) == "0.1");
    REQUIRE(vhdl_real_to_string(vhdl_real_high()) == "1.7976931348623157e+308");

    // a subtype with a range constraint
    vhdl_real_ranget unit{
      *vhdl_real_literal_value("0.0"),
      *vhdl_real_literal_value("1.0"),
      vhdl_directiont::TO};
    REQUIRE(!unit.is_null());
    REQUIRE(unit.contains(*vhdl_real_literal_value("0.5")));
    REQUIRE(unit.contains(*vhdl_real_literal_value("1.0")));
    REQUIRE(!unit.contains(*vhdl_real_literal_value("1.5")));
    REQUIRE(!unit.contains(*vhdl_real_literal_value("-0.5")));
    REQUIRE(unit.to_string() == "0.0 to 1.0");

    auto unit_interval = real;
    unit_interval.set_name("unit_interval");
    unit_interval.set_range(unit);
    REQUIRE(unit_interval.has_range());
    REQUIRE(unit_interval.range().low() == unit.low());
    REQUIRE(unit_interval.range().high() == unit.high());
    REQUIRE(
      vhdl_type_to_string(unit_interval) == "unit_interval range 0.0 to 1.0");
    REQUIRE(vhdl_types_compatible(unit_interval, real));
    REQUIRE(vhdl_base_type(unit_interval) == real);
    REQUIRE(!unit_interval.unconstrained().has_range());

    // a downto range, and a null range
    vhdl_real_ranget reversed{
      *vhdl_real_literal_value("1.0"),
      *vhdl_real_literal_value("0.0"),
      vhdl_directiont::DOWNTO};
    REQUIRE(!reversed.is_null());
    REQUIRE(reversed.low() == unit.low());
    vhdl_real_ranget null_range{
      *vhdl_real_literal_value("1.0"),
      *vhdl_real_literal_value("0.0"),
      vhdl_directiont::TO};
    REQUIRE(null_range.is_null());

    // a user-defined floating-point type is a distinct type
    vhdl_real_typet voltage{"voltage", reversed};
    REQUIRE(voltage.base_name() == "voltage");
    REQUIRE(!vhdl_types_compatible(voltage, real));
  }

  GIVEN("A user-defined array and a record type")
  {
    vhdl_array_typet mem{
      "mem_t", vhdl_integer_type(), {0, 3, vhdl_directiont::TO}};
    REQUIRE(!is_vhdl_vector_type(mem));
    REQUIRE(mem.element_type() == vhdl_integer_type());
    REQUIRE(vhdl_type_to_string(mem) == "mem_t(0 to 3)");

    vhdl_record_typet::componentst components;
    components.emplace_back("a", vhdl_bit_type());
    components.emplace_back("b", vhdl_integer_type());
    vhdl_record_typet record{"rec_t", std::move(components)};
    REQUIRE(record.has_component("b"));
    REQUIRE(!record.has_component("c"));
    REQUIRE(record.get_component("a").type() == vhdl_bit_type());
    REQUIRE(vhdl_type_to_string(record) == "rec_t");
  }

  GIVEN("Type compatibility (IEEE 1076-2008 5.1)")
  {
    vhdl_ranget range{7, 0, vhdl_directiont::DOWNTO};
    auto slv = vhdl_vector_type("std_logic_vector", range);
    auto sulv = vhdl_vector_type("std_ulogic_vector", range);
    auto u = vhdl_vector_type("unsigned", range);

    THEN("the same type is compatible with itself")
    {
      REQUIRE(vhdl_types_compatible(slv, slv));
    }

    THEN("integer and its subtypes are compatible")
    {
      REQUIRE(vhdl_types_compatible(vhdl_integer_type(), vhdl_natural_type()));
      REQUIRE(vhdl_types_compatible(
        vhdl_integer_type(), vhdl_integer_type({0, 15, vhdl_directiont::TO})));
    }

    THEN("std_logic is a subtype of std_ulogic")
    {
      REQUIRE(
        vhdl_types_compatible(vhdl_std_logic_type(), vhdl_std_ulogic_type()));
      REQUIRE(vhdl_types_compatible(slv, sulv));
    }

    THEN("distinct types are incompatible even when the values agree")
    {
      REQUIRE(
        !vhdl_types_compatible(vhdl_boolean_type(), vhdl_std_logic_type()));
      REQUIRE(!vhdl_types_compatible(vhdl_bit_type(), vhdl_std_logic_type()));
      REQUIRE(!vhdl_types_compatible(slv, u));
    }

    THEN("subtypes with different constraints are compatible")
    {
      auto narrow =
        vhdl_vector_type("std_logic_vector", {3, 0, vhdl_directiont::DOWNTO});
      REQUIRE(vhdl_types_compatible(slv, narrow));
      REQUIRE(slv != narrow);
    }

    THEN("a user-defined type is distinct from its base type")
    {
      auto small = vhdl_integer_type({0, 7, vhdl_directiont::TO});
      small.set_name("small");
      REQUIRE(small.base_name() == "integer");
      REQUIRE(vhdl_types_compatible(small, vhdl_integer_type()));

      vhdl_integer_typet my_int{"my_int", {0, 7, vhdl_directiont::TO}};
      REQUIRE(!vhdl_types_compatible(my_int, vhdl_integer_type()));
    }
  }

  GIVEN("An enumeration subtype with a range constraint (IEEE 1076-2008 5.2.1)")
  {
    irept::subt literals;
    for(auto l : {"red", "green", "blue", "yellow"})
      literals.push_back(irept{l});
    vhdl_enumeration_typet color{"color", literals};

    // without a constraint, the range covers all literals
    REQUIRE(!color.has_range());
    REQUIRE(color.range().left == 0);
    REQUIRE(color.range().right == 3);
    REQUIRE(color.range().direction == vhdl_directiont::TO);
    REQUIRE(color.in_range(3));
    REQUIRE(!color.in_range(4));
    REQUIRE(vhdl_type_to_string(color) == "color");

    // subtype warm is color range red to green
    auto warm = color;
    warm.set_name("warm");
    warm.set_range({0, 1, vhdl_directiont::TO});
    REQUIRE(warm.has_range());
    REQUIRE(warm.range().length() == 2);
    REQUIRE(warm.in_range(1));
    REQUIRE(!warm.in_range(2));
    REQUIRE(warm.elements().size() == 4);
    REQUIRE(warm.base_name() == "color");
    REQUIRE(vhdl_types_compatible(warm, color));
    REQUIRE(warm.range_to_string() == "red to green");
    REQUIRE(vhdl_type_to_string(warm) == "warm range red to green");
    REQUIRE(vhdl_range_to_string(warm.range(), warm) == "red to green");
    REQUIRE(vhdl_value_to_string(2, color) == "blue");
    REQUIRE(vhdl_scalar_range(warm).high() == 1);
    REQUIRE(vhdl_scalar_range(vhdl_natural_type()).low() == 0);

    // the base type has no constraint
    auto base = vhdl_base_type(warm);
    REQUIRE(base.id() == ID_vhdl_enumeration);
    REQUIRE(!to_vhdl_enumeration_type(base).has_range());
    REQUIRE(to_vhdl_enumeration_type(base).name() == "color");

    // a descending range: subtype cool is color range yellow downto blue
    auto cool = color;
    cool.set_range({3, 2, vhdl_directiont::DOWNTO});
    REQUIRE(cool.range().low() == 2);
    REQUIRE(cool.range().high() == 3);
    REQUIRE(cool.range_to_string() == "yellow downto blue");

    cool.remove_range();
    REQUIRE(!cool.has_range());
    REQUIRE(cool == color);
  }

  GIVEN("The subtypes of std_ulogic of IEEE 1164")
  {
    auto x01 = vhdl_std_ulogic_subtype("x01");
    REQUIRE(x01.name() == "x01");
    REQUIRE(x01.base_name() == "std_ulogic");
    REQUIRE(x01.elements().size() == 9);
    REQUIRE(x01.has_range());
    REQUIRE(x01.range_to_string() == "'X' to '1'");
    REQUIRE(x01.in_range(*x01.position("'0'")));
    REQUIRE(!x01.in_range(*x01.position("'Z'")));
    REQUIRE(vhdl_types_compatible(x01, vhdl_std_logic_type()));
    REQUIRE(is_vhdl_scalar_bit_type(x01));

    REQUIRE(vhdl_std_ulogic_subtype("x01z").range_to_string() == "'X' to 'Z'");
    REQUIRE(vhdl_std_ulogic_subtype("ux01").range_to_string() == "'U' to '1'");
    REQUIRE(vhdl_std_ulogic_subtype("ux01z").range_to_string() == "'U' to 'Z'");
    REQUIRE(vhdl_std_ulogic_subtype("ux01z").range().length() == 5);
  }

  GIVEN("An array indexed by an enumeration type (IEEE 1076-2008 5.3.2.1)")
  {
    irept::subt literals;
    for(auto l : {"red", "green", "blue"})
      literals.push_back(irept{l});
    vhdl_enumeration_typet color{"color", literals};

    // type uflags is array (color range <>) of bit
    vhdl_array_typet uflags{"uflags", vhdl_bit_type(), color};
    REQUIRE(!uflags.is_constrained());
    REQUIRE(uflags.index_type() == color);
    REQUIRE(uflags.index_range().left == 0);
    REQUIRE(uflags.index_range().right == 2);
    // a value of two elements gets red to green
    REQUIRE(uflags.range_for_length(2).left == 0);
    REQUIRE(uflags.range_for_length(2).right == 1);

    // type flags is array (color) of bit
    vhdl_array_typet flags{
      "flags", vhdl_bit_type(), color, {0, 2, vhdl_directiont::TO}};
    REQUIRE(flags.is_constrained());
    REQUIRE(flags.length() == 3);
    REQUIRE(is_vhdl_vector_type(flags));
    REQUIRE(vhdl_type_to_string(flags) == "flags(red to blue)");
    REQUIRE(flags.unconstrained().index_type() == color);

    // the predefined vectors have an integer index subtype
    REQUIRE(
      vhdl_unconstrained_array_type("bit_vector").index_type().id() ==
      ID_vhdl_integer);
    REQUIRE(
      vhdl_unconstrained_array_type("bit_vector").index_range().low() == 0);
  }

  GIVEN("Universal types")
  {
    REQUIRE(is_vhdl_universal_type(typet{ID_natural}));
    REQUIRE(is_vhdl_universal_type(typet{ID_char}));
    REQUIRE(is_vhdl_universal_type(typet{ID_string}));
    REQUIRE(is_vhdl_universal_type(typet{ID_vhdl_overloaded_literal}));
    REQUIRE(!is_vhdl_universal_type(vhdl_integer_type()));
  }
}
