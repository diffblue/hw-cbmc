/*******************************************************************\

Module: Random AIG transition systems, for unit tests

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_UNIT_TRANS_NETLIST_RANDOM_AIG_H
#define CPROVER_UNIT_TRANS_NETLIST_RANDOM_AIG_H

#include <testing-utils/use_catch.h>
#include <trans-netlist/transition_aig.h>

#include <random>
#include <set>

using valuest = std::vector<bool>;

inline bool value_of(const valuest &values, literalt l)
{
  return l.is_constant() ? l.is_true() : values[l.var_no()] != l.sign();
}

inline bool all_true(const valuest &values, const bvt &literals)
{
  for(auto l : literals)
    if(!value_of(values, l))
      return false;
  return true;
}

/// Computes the AND nodes, given the values of the leaves
inline void evaluate(const aigt &aig, valuest &values)
{
  for(std::size_t n = 0; n < aig.number_of_nodes(); n++)
    if(aig.nodes[n].is_and())
      values[n] =
        value_of(values, aig.nodes[n].a) && value_of(values, aig.nodes[n].b);
}

/// The sequences of the values of \p roots over all traces with the given
/// number of states. \p roots are evaluated in each state.
inline std::set<std::vector<bool>>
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

#endif // CPROVER_UNIT_TRANS_NETLIST_RANDOM_AIG_H
