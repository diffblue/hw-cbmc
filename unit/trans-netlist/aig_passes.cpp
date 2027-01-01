/*******************************************************************\

Module: Unit tests for the simplification passes for AIGs

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/message.h>

#include <testing-utils/use_catch.h>
#include <trans-netlist/aig_passes.h>

#include "random_aig.h"

static literalt lequal(aigt &aig, literalt a, literalt b)
{
  return aig.land(!aig.land(a, !b), !aig.land(!a, b));
}

static literalt lxor(aigt &aig, literalt a, literalt b)
{
  return !lequal(aig, a, b);
}

/// the values of the nodes for an assignment to the inputs
static valuest values(const aigt &aig, std::size_t choice)
{
  valuest result(aig.number_of_nodes());
  for(std::size_t i = 0; i < aig.inputs.size(); i++)
    result[aig.inputs[i].node] = (choice >> i) & 1;
  evaluate(aig, result);
  return result;
}

SCENARIO("eliminate_inputs")
{
  transition_aigt aig;
  const auto r = aig.new_register(bv_varidt{"r", 0});
  const auto i0 = aig.new_input(bv_varidt{"i", 0});
  const auto i1 = aig.new_input(bv_varidt{"i", 1});
  const auto i2 = aig.new_input(bv_varidt{"i", 2});
  aig.set_next(r, i0);

  GIVEN("a definition in terms of a register")
  {
    aig.constraints = {lequal(aig, i0, aig.land(r, i1))};
    const auto result = eliminate_inputs(aig, {i0});

    REQUIRE(result.aig.constraints.empty());
    REQUIRE(result.aig.inputs.size() == 1);
    REQUIRE(result.map(i0) == result.map(aig.land(r, i1)));
    REQUIRE(result.aig.get_register(*result.map(r)).next == result.map(i0));
  }

  GIVEN("a fixed value")
  {
    aig.constraints = {aig.land(!i0, i1)};
    const auto result = eliminate_inputs(aig, {i0, i1});

    REQUIRE(result.aig.constraints.empty());
    REQUIRE(result.aig.inputs.empty());
    REQUIRE(result.roots == bvt{const_literal(false), const_literal(true)});
  }

  GIVEN("a chain of definitions")
  {
    aig.constraints = {
      lequal(aig, i0, !aig.land(r, i1)), lequal(aig, i1, aig.land(r, i2))};
    const auto result = eliminate_inputs(aig, {i0});

    REQUIRE(result.aig.constraints.empty());
    REQUIRE(result.aig.inputs.size() == 1);
    REQUIRE(result.map(i0) == !*result.map(aig.land(r, i2)));
  }

  GIVEN("a constraint in which the input depends on itself")
  {
    aig.constraints = {lequal(aig, i0, aig.land(i0, r))};
    const auto result = eliminate_inputs(aig, {i0});

    REQUIRE(result.aig.inputs.size() == 1);
    REQUIRE(result.aig.constraints.size() == 1);
  }

  GIVEN("definitions that are cyclic together")
  {
    // i0 = r & i1, i1 = !(r & i0)
    aig.constraints = {
      lequal(aig, i0, aig.land(r, i1)), lequal(aig, i1, !aig.land(r, i0))};
    const auto result = eliminate_inputs(aig, {i0, i1});

    REQUIRE(!result.aig.constraints.empty());
    REQUIRE(traces(result.aig, result.roots, 2) == traces(aig, {i0, i1}, 2));
  }

  GIVEN("a definition that only holds on transitions")
  {
    aig.transition = {lequal(aig, i0, r)};
    const auto result = eliminate_inputs(aig, {i0});

    REQUIRE(result.aig.inputs.size() == 1);
    REQUIRE(result.aig.transition.size() == 1);
  }
}

SCENARIO("sat_sweep")
{
  null_message_handlert message_handler;
  transition_aigt aig;
  const auto a = aig.new_input(bv_varidt{"i", 0});
  const auto b = aig.new_input(bv_varidt{"i", 1});
  const auto c = aig.new_input(bv_varidt{"i", 2});

  GIVEN("two different circuits for the same function")
  {
    const auto x = lxor(aig, lxor(aig, a, b), c);
    const auto y = lxor(aig, a, lxor(aig, b, c));
    REQUIRE(x != y);

    const auto result =
      sat_sweep(aig, {x, !y}, sat_sweeping_optionst{}, message_handler);

    REQUIRE(result.roots[0] == !result.roots[1]);
    REQUIRE(result.aig.number_of_nodes() < aig.number_of_nodes());
  }

  GIVEN("a node that is constant")
  {
    // a <-> b, b <-> c, a <-> !c
    const auto x = aig.land(
      aig.land(lequal(aig, a, b), lequal(aig, b, c)), lequal(aig, a, !c));
    REQUIRE(!x.is_constant());

    const auto result =
      sat_sweep(aig, {x}, sat_sweeping_optionst{}, message_handler);

    REQUIRE(result.roots.front().is_false());
  }

  GIVEN("an equivalence that follows from a constraint")
  {
    aig.constraints = {lequal(aig, a, aig.land(b, c))};

    const auto result =
      sat_sweep(aig, {a}, sat_sweeping_optionst{}, message_handler);

    REQUIRE(result.aig.constraints.size() == 1);
    REQUIRE(traces(result.aig, result.roots, 1) == traces(aig, {a}, 1));
  }

  GIVEN("a node that is rarely true")
  {
    // Random patterns make this look constant.
    literalt all = const_literal(true);
    for(std::size_t i = 0; i < 40; i++)
      all = aig.land(all, aig.new_input(bv_varidt{"j", i}));

    const auto result =
      sat_sweep(aig, {all}, sat_sweeping_optionst{}, message_handler);

    REQUIRE(!result.roots.front().is_constant());
    REQUIRE(result.aig.number_of_nodes() == 40 + 39);
  }
}

SCENARIO("sat_sweep merges all equivalent nodes of small graphs")
{
  null_message_handlert message_handler;

  for(unsigned seed = 0; seed < 200; seed++)
  {
    transition_aigt aig;
    std::mt19937 generator{seed};
    bvt pool;

    auto pick = [&pool, &generator]()
    {
      std::uniform_int_distribution<std::size_t> index{0, pool.size() - 1};
      const auto l = pool[index(generator)];
      return l ^ ((generator() & 1) == 1);
    };

    for(std::size_t i = 0; i < 5; i++)
      pool.push_back(aig.new_input(bv_varidt{"i", i}));
    for(std::size_t i = 0; i < 60; i++)
      pool.push_back(aig.land(pick(), pick()));

    // With few initial patterns, there are many wrong candidates.
    sat_sweeping_optionst options;
    options.simulation_rounds = seed % 2 == 0 ? 1 : 16;
    const auto result = sat_sweep(aig, pool, options, message_handler);
    result.aig.check_ordering();

    // the truth table of each node that remains, up to negation
    std::vector<std::vector<bool>> tables(result.aig.number_of_nodes());

    for(std::size_t choice = 0; choice < 32; choice++)
    {
      const auto before = values(aig, choice);
      const auto after = values(result.aig, choice);
      for(std::size_t i = 0; i < pool.size(); i++)
        REQUIRE(value_of(before, pool[i]) == value_of(after, result.roots[i]));
      for(std::size_t n = 0; n < tables.size(); n++)
        tables[n].push_back(after[n]);
    }

    std::set<std::vector<bool>> distinct;
    for(auto table : tables)
    {
      if(table.front())
        table.flip();
      REQUIRE(table != std::vector<bool>(32, false));
      REQUIRE(distinct.insert(table).second);
    }
  }
}

SCENARIO("the passes preserve the traces of random systems")
{
  null_message_handlert message_handler;

  for(unsigned seed = 0; seed < 300; seed++)
  {
    random_aigt random{seed};
    auto &aig = random.aig;

    for(std::size_t i = random.random(3); i != 0; i--)
      aig.initial.push_back(random.pick());
    if(random.random(3) == 0)
      aig.transition.push_back(random.pick());

    // constraints, including definitions of inputs
    for(std::size_t i = random.random(3); i != 0; i--)
    {
      const literalt input{
        aig.inputs[random.random(aig.inputs.size())].node, false};
      aig.constraints.push_back(
        random.random(2) == 0 ? random.pick()
                              : lequal(aig, input, random.pick()));
    }

    const bvt roots = {random.pick(), random.pick()};
    const auto expected = traces(aig, roots, 3);

    const auto eliminated = eliminate_inputs(aig, roots);
    eliminated.aig.check_ordering();
    REQUIRE(traces(eliminated.aig, eliminated.roots, 3) == expected);

    const auto swept =
      sat_sweep(aig, roots, sat_sweeping_optionst{}, message_handler);
    swept.aig.check_ordering();
    REQUIRE(traces(swept.aig, swept.roots, 3) == expected);

    const auto result =
      simplify(aig, roots, aig_simplify_optionst{}, message_handler);
    result.aig.check_ordering();
    REQUIRE(traces(result.aig, result.roots, 3) == expected);

    for(std::size_t i = 0; i < roots.size(); i++)
      REQUIRE(result.map(roots[i]) == result.roots[i]);
  }
}
