/*******************************************************************\

Module: Unit tests for the simplification of AIG transition systems

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <testing-utils/use_catch.h>
#include <trans-netlist/aig_simplify.h>

#include <random>
#include <set>

namespace
{
using valuest = std::vector<bool>;

bool value_of(const valuest &values, literalt l)
{
  return l.is_constant() ? l.is_true() : values[l.var_no()] != l.sign();
}

bool all_true(const valuest &values, const bvt &literals)
{
  for(auto l : literals)
    if(!value_of(values, l))
      return false;
  return true;
}

/// Computes the AND nodes, given the values of the leaves
void evaluate(const aigt &aig, valuest &values)
{
  for(std::size_t n = 0; n < aig.number_of_nodes(); n++)
    if(aig.nodes[n].is_and())
      values[n] =
        value_of(values, aig.nodes[n].a) && value_of(values, aig.nodes[n].b);
}

/// The sequences of the values of \p roots over all traces with the given
/// number of states. \p roots are evaluated in each state.
std::set<std::vector<bool>>
traces(const transition_aigt &aig, const bvt &roots, std::size_t length)
{
  std::set<std::vector<bool>> result;
  const std::size_t no_inputs = aig.inputs.size();
  const std::size_t no_registers = aig.registers.size();
  const std::size_t bits = no_registers + length * no_inputs;
  REQUIRE(bits <= 16);

  for(std::size_t choice = 0; choice < (std::size_t(1) << bits); choice++)
  {
    std::vector<bool> trace;
    valuest state(no_registers);
    for(std::size_t r = 0; r < no_registers; r++)
      state[r] = (choice >> r) & 1;

    bool valid = true;

    for(std::size_t t = 0; valid && t < length; t++)
    {
      valuest values(aig.number_of_nodes());
      for(std::size_t r = 0; r < no_registers; r++)
        values[aig.registers[r].node] = state[r];
      for(std::size_t i = 0; i < no_inputs; i++)
        values[aig.inputs[i].node] =
          (choice >> (no_registers + t * no_inputs + i)) & 1;
      evaluate(aig, values);

      valid = all_true(values, aig.constraints) &&
              (t != 0 || all_true(values, aig.initial_state())) &&
              (t + 1 == length || all_true(values, aig.transition));

      for(auto l : roots)
        trace.push_back(value_of(values, l));

      for(std::size_t r = 0; r < no_registers; r++)
        state[r] = value_of(values, *aig.registers[r].next);
    }

    if(valid)
      result.insert(trace);
  }

  return result;
}

class random_aigt
{
public:
  explicit random_aigt(unsigned seed) : generator(seed)
  {
    for(std::size_t i = 0; i < 4; i++)
      pool.push_back(aig.new_register(bv_varidt{"r", i}));
    for(std::size_t i = 0; i < 2; i++)
      pool.push_back(aig.new_input(bv_varidt{"i", i}));
    const std::size_t number_of_leaves = pool.size();
    for(std::size_t i = 0; i < 12; i++)
      pool.push_back(aig.land(pick(), pick()));
    for(std::size_t i = 0; i < number_of_leaves; i++)
      if(aig.is_register(pool[i]))
        aig.set_next(pool[i], pick());
  }

  std::size_t random(std::size_t n)
  {
    return std::uniform_int_distribution<std::size_t>{0, n - 1}(generator);
  }

  literalt pick()
  {
    return pool[random(pool.size())] ^ (random(2) == 1);
  }

  transition_aigt aig;
  bvt pool;
  std::mt19937 generator;
};
} // namespace

SCENARIO("rebuild without substitution")
{
  transition_aigt aig;
  const auto unused = aig.new_input(bv_varidt{"unused", 0});
  const auto r = aig.new_register(bv_varidt{"r", 0});
  const auto i = aig.new_input(bv_varidt{"i", 0});
  const auto x = aig.land(r, i);
  const auto y = aig.land(unused, i);
  aig.set_next(r, !x);
  aig.set_init(r, true);

  const auto result = rebuild(aig, {}, {!r, const_literal(true)}, {});

  REQUIRE(result.aig.number_of_nodes() == 3);
  REQUIRE(!result.map(unused).has_value());
  REQUIRE(!result.map(y).has_value());
  REQUIRE(result.map(const_literal(false)) == const_literal(false));

  const auto new_r = *result.map(r);
  REQUIRE(result.roots == bvt{!new_r, const_literal(true)});
  REQUIRE(result.aig.get_register(new_r).label == bv_varidt{"r", 0});
  REQUIRE(result.aig.get_register(new_r).init.is_true());
  REQUIRE(result.aig.get_register(new_r).next == !*result.map(x));
  result.aig.check_ordering();
}

SCENARIO("rebuild with a substitution")
{
  transition_aigt aig;
  const auto a = aig.new_input(bv_varidt{"a", 0});
  const auto b = aig.new_input(bv_varidt{"b", 0});
  const auto c = aig.new_input(bv_varidt{"c", 0});
  const auto ac = aig.land(a, c);
  const auto bc = aig.land(b, c);
  const auto root = aig.land(!ac, !bc);

  bvt substitution;
  for(std::size_t n = 0; n < aig.number_of_nodes(); n++)
    substitution.emplace_back(n, false);

  GIVEN("an input that is replaced by the negation of another one")
  {
    substitution[b.var_no()] = !a;
    const auto result = rebuild(aig, substitution, {root}, {});

    REQUIRE(result.aig.inputs.size() == 2);
    REQUIRE(result.map(b) == !*result.map(a));
    REQUIRE(result.map(ac).has_value());
    REQUIRE(result.map(bc).has_value());
    result.aig.check_ordering();
  }

  GIVEN("replacements that make two gates the same")
  {
    substitution[b.var_no()] = a;
    const auto result = rebuild(aig, substitution, {root}, {});

    REQUIRE(result.map(ac) == result.map(bc));
    REQUIRE(result.map(root) == !*result.map(ac));
    REQUIRE(result.aig.number_of_nodes() == 3);
  }

  GIVEN("a node that is replaced by one with a larger number")
  {
    substitution[a.var_no()] = bc;
    const auto result = rebuild(aig, substitution, {root}, {});

    REQUIRE(result.map(a) == result.map(bc));
    REQUIRE(result.map(ac) == result.map(bc)); // (b & c) & c
    result.aig.check_ordering();
  }

  GIVEN("a node that is replaced by a constant")
  {
    substitution[c.var_no()] = const_literal(false);
    const auto result = rebuild(aig, substitution, {root}, {});

    REQUIRE(result.roots.front().is_true());
    REQUIRE(result.map(bc) == const_literal(false));
  }
}

SCENARIO("split_initial_state")
{
  transition_aigt aig;
  const auto r0 = aig.new_register(bv_varidt{"r", 0});
  const auto r1 = aig.new_register(bv_varidt{"r", 1});
  const auto i = aig.new_input(bv_varidt{"i", 0});
  const auto either = !aig.land(!r1, !i);

  GIVEN("a conjunction")
  {
    aig.initial = {aig.land(aig.land(!r0, either), !r0)};
    split_initial_state(aig);

    REQUIRE(aig.get_register(r0).init.is_false());
    REQUIRE(aig.get_register(r1).init == r1);
    REQUIRE(aig.initial == bvt{either});
    REQUIRE(aig.initial_state() == bvt{either, !r0});
  }

  GIVEN("a contradiction")
  {
    aig.initial = {r0, !r0};
    split_initial_state(aig);

    REQUIRE(aig.initial_state().size() == 2);
  }
}

SCENARIO("cone_of_influence")
{
  transition_aigt aig;
  bvt r;
  for(std::size_t i = 0; i < 4; i++)
  {
    r.push_back(aig.new_register(bv_varidt{"r", i}));
    aig.set_next(r.back(), r.back());
  }

  GIVEN("initial-state conjuncts that connect registers")
  {
    aig.initial = {!aig.land(r[0], r[1]), !aig.land(r[1], r[2]), r[3]};
    split_initial_state(aig);
    const auto result = cone_of_influence(aig, {r[0]});

    REQUIRE(result.aig.registers.size() == 3);
    REQUIRE(result.aig.initial.size() == 2);
    REQUIRE(!result.map(r[3]).has_value());
  }

  GIVEN("no initial state because of registers outside of the cone")
  {
    // r1 | r2, but both are 0
    aig.initial = {!aig.land(!r[1], !r[2]), !r[1], !r[2]};
    split_initial_state(aig);
    const auto result = cone_of_influence(aig, {r[0]});

    REQUIRE(result.aig.initial == bvt{const_literal(false)});
  }
}

SCENARIO("simplification preserves the traces of random systems")
{
  for(unsigned seed = 0; seed < 300; seed++)
  {
    random_aigt random{seed};
    auto &aig = random.aig;

    for(std::size_t i = random.random(4); i != 0; i--)
      aig.initial.push_back(random.pick());
    if(random.random(3) == 0)
      aig.constraints.push_back(random.pick());
    if(random.random(3) == 0)
      aig.transition.push_back(random.pick());

    const bvt roots = {random.pick(), random.pick()};
    const auto expected = traces(aig, roots, 3);

    auto split = aig;
    split_initial_state(split);
    REQUIRE(traces(split, roots, 3) == expected);

    const auto result = cone_of_influence(split, roots);
    result.aig.check_ordering();
    REQUIRE(traces(result.aig, result.roots, 3) == expected);
  }
}
