/*******************************************************************\

Module: Verilog Simulator Nets Unit Tests

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <testing-utils/use_catch.h>
#include <vlsim/vl_nets.h>

static vl_valuet bit(vl_logict value)
{
  return vl_valuet::from_bits({value});
}

/// The value of a net of the given type with two drivers
static vl_logict resolve(const irep_idt &kind, vl_logict a, vl_logict b)
{
  vl_netst nets;
  nets.add("n", 1, kind);
  const auto d0 = nets.add_driver({"n", 0, 1});
  const auto d1 = nets.add_driver({"n", 0, 1});
  nets.drive(d0, bit(a));
  nets.drive(d1, bit(b));
  return nets.value("n").bits(1).front();
}

SCENARIO("vl_valuet")
{
  const auto O = vl_logict::ZERO, I = vl_logict::ONE;
  const auto X = vl_logict::X, Z = vl_logict::Z;

  REQUIRE(
    vl_valuet::from_bits({I, O, X, Z}).bits(4) ==
    std::vector<vl_logict>{I, O, X, Z});
  REQUIRE(vl_valuet::from_bits({I, O, X, Z}).number() == 1);
  REQUIRE(vl_valuet::all_x(2) == vl_valuet::from_bits({X, X}));
  REQUIRE(vl_valuet::all_z(2) == vl_valuet::from_bits({Z, Z}));
  REQUIRE(vl_valuet{mp_integer{-2}}.bits(3) == std::vector<vl_logict>{O, I, I});
}

SCENARIO("vl_netst resolves the values of two drivers")
{
  const auto O = vl_logict::ZERO, I = vl_logict::ONE;
  const auto X = vl_logict::X, Z = vl_logict::Z;
  const std::vector<vl_logict> values = {O, I, X, Z};

  // 1800-2017 Tables 6-2 to 6-6
  using tablet = std::vector<std::vector<vl_logict>>;
  const std::vector<std::pair<irep_idt, tablet>> tables = {
    {ID_wire, {{O, X, X, O}, {X, I, X, I}, {X, X, X, X}, {O, I, X, Z}}},
    {ID_tri, {{O, X, X, O}, {X, I, X, I}, {X, X, X, X}, {O, I, X, Z}}},
    {ID_wand, {{O, O, O, O}, {O, I, X, I}, {O, X, X, X}, {O, I, X, Z}}},
    {ID_triand, {{O, O, O, O}, {O, I, X, I}, {O, X, X, X}, {O, I, X, Z}}},
    {ID_wor, {{O, I, X, O}, {I, I, I, I}, {X, I, X, X}, {O, I, X, Z}}},
    {ID_trior, {{O, I, X, O}, {I, I, I, I}, {X, I, X, X}, {O, I, X, Z}}},
    {ID_tri0, {{O, X, X, O}, {X, I, X, I}, {X, X, X, X}, {O, I, X, O}}},
    {ID_tri1, {{O, X, X, O}, {X, I, X, I}, {X, X, X, X}, {O, I, X, I}}},
    {ID_supply0, {{O, O, O, O}, {O, O, O, O}, {O, O, O, O}, {O, O, O, O}}},
    {ID_supply1, {{I, I, I, I}, {I, I, I, I}, {I, I, I, I}, {I, I, I, I}}}};

  for(const auto &[kind, table] : tables)
    for(std::size_t a = 0; a < 4; a++)
      for(std::size_t b = 0; b < 4; b++)
        REQUIRE(resolve(kind, values[a], values[b]) == table[a][b]);
}

SCENARIO("vl_netst keeps the charge of a trireg net")
{
  vl_netst nets;
  nets.add("n", 1, ID_trireg);
  const auto driver = nets.add_driver({"n", 0, 1});
  REQUIRE(nets.value("n") == bit(vl_logict::X));
  nets.drive(driver, bit(vl_logict::ONE));
  REQUIRE(nets.value("n") == bit(vl_logict::ONE));
  nets.drive(driver, bit(vl_logict::Z));
  REQUIRE(nets.value("n") == bit(vl_logict::ONE));
}

SCENARIO("vl_netst collapses nets")
{
  vl_netst nets;
  nets.add("outer", 4, ID_wire);
  nets.add("inner", 2, ID_tri1);
  nets.collapse({"outer", 1, 2}, {"inner", 0, 2});
  const auto d_outer = nets.add_driver({"outer", 0, 4});
  const auto d_inner = nets.add_driver({"inner", 0, 1});

  // the type of the inner net dominates a wire
  REQUIRE(
    nets.value("outer") ==
    vl_valuet::from_bits(
      {vl_logict::Z, vl_logict::ONE, vl_logict::ONE, vl_logict::Z}));

  // a driver of one of the nets changes both
  REQUIRE(
    nets.drive(d_inner, mp_integer{0}) == std::set<irep_idt>{"inner", "outer"});
  REQUIRE(nets.value("inner") == mp_integer{2});

  nets.drive(d_outer, mp_integer{15});
  REQUIRE(
    nets.value("inner") ==
    vl_valuet::from_bits({vl_logict::X, vl_logict::ONE}));

  // no change
  REQUIRE(nets.drive(d_outer, mp_integer{15}).empty());
}
