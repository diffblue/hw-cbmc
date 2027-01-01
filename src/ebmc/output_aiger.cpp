/*******************************************************************\

Module: Output AIGER

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "output_aiger.h"

#include <util/output_file.h>

#include <trans-netlist/netlist.h>

#include "ebmc_error.h"
#include "ebmc_properties.h"

#include <map>
#include <memory>
#include <ostream>
#include <string>
#include <unordered_set>
#include <vector>

extern "C"
{
#include <aiger-1.9/aiger.h>
}

/// Convert a literalt to an AIGER literal.
/// AIGER uses variable 0 for the constant FALSE.
/// CBMC variables start at 0, so we map var_no v to AIGER variable v+1.
static unsigned to_aiger_lit(literalt l)
{
  if(l.is_false())
    return aiger_false;
  if(l.is_true())
    return aiger_true;
  return ((l.var_no() + 1) << 1) | (l.sign() ? 1u : 0u);
}

/// Sanitize a string for use as an AIGER symbol name. The AIGER
/// symbol-table format is "<type><pos> <name>\n" where the name
/// extends to the end of the line: the reader (aiger.c) consumes
/// characters up to '\n', and the writer asserts the name is
/// non-empty. Spaces are therefore fine (and can occur, e.g., in
/// VHDL extended identifiers), but an embedded newline would
/// corrupt the symbol table, a carriage return would pollute
/// round-trips, and an empty name would trip the writer's
/// assertion. Replace control characters by '_' and map an empty
/// name to "_".
static std::string aiger_symbol_name(const std::string &src)
{
  std::string result = src;
  for(auto &ch : result)
    if(static_cast<unsigned char>(ch) < ' ')
      ch = '_';
  if(result.empty())
    result = "_";
  return result;
}

/// The AIGER symbol name of a bit of a variable
static std::string aiger_symbol_name(const bv_varidt &bit)
{
  return aiger_symbol_name(
    id2string(bit.id) + '[' + std::to_string(bit.bit_nr) + ']');
}

/// Split a netlist literal into the conjuncts given by its
/// (non-negated) AND nodes. The constant TRUE yields no conjunct.
/// This uses an explicit stack, as the conjunction may be deep, and
/// visits shared AND nodes once.
static bvt flatten_conjunction(const netlistt &netlist, const bvt &literals)
{
  bvt conjuncts;
  std::vector<literalt> stack(literals.rbegin(), literals.rend());
  std::unordered_set<literalt::var_not> visited;

  while(!stack.empty())
  {
    literalt l = stack.back();
    stack.pop_back();

    if(l.is_true())
      continue;

    if(!l.is_constant() && !l.sign() && netlist.nodes[l.var_no()].is_and())
    {
      if(!visited.insert(l.var_no()).second)
        continue; // already flattened
      const auto &node = netlist.nodes[l.var_no()];
      stack.push_back(node.b);
      stack.push_back(node.a);
    }
    else
      conjuncts.push_back(l);
  }

  return conjuncts;
}

void output_aiger(
  const netlistt &netlist,
  const ebmc_propertiest &properties,
  const std::string &filename)
{
  const std::unique_ptr<aiger, decltype(&aiger_reset)> model(
    aiger_init(), aiger_reset);
  auto *aig = model.get();

  // Add inputs, named, e.g., "a[3]", so that downstream gate-level tools
  // can check the operand ordering.
  for(const auto &input : netlist.inputs)
    if(input.label.has_value())
    {
      aiger_add_input(
        aig,
        to_aiger_lit(literalt{input.node, false}),
        aiger_symbol_name(*input.label).c_str());
    }

  // Non-deterministic variables, e.g., wires without a driver, are
  // AIGER inputs as well. They differ from inputs in that they are
  // chosen in every state, which is what AIGER inputs are.
  for(const auto &input : netlist.inputs)
    if(!input.label.has_value())
      aiger_add_input(aig, to_aiger_lit(literalt{input.node, false}), nullptr);

  // The initial-state constraint is a conjunction. Conjuncts that fix
  // the value of a latch become its AIGER reset value. Any other
  // conjuncts are 'residual' and are encoded below.
  std::map<unsigned, bool> reset_values;
  bvt residual_initial;

  {
    bvt conjuncts = flatten_conjunction(netlist, netlist.initial);

    for(auto l : conjuncts)
    {
      if(netlist.is_register(l))
      {
        bool value = !l.sign();
        auto result = reset_values.emplace(l.var_no(), value);
        if(result.second || result.first->second == value)
          continue; // reset value recorded or already given
      }

      residual_initial.push_back(l);
    }
  }

  // Add latches
  for(const auto &reg : netlist.registers)
  {
    unsigned lit = to_aiger_lit(literalt{reg.node, false});
    unsigned next_lit = to_aiger_lit(*reg.next);
    aiger_add_latch(aig, lit, next_lit, aiger_symbol_name(reg.label).c_str());

    // Latches without reset value are uninitialised, which AIGER 1.9
    // denotes by using the latch literal as reset value.
    auto reset_it = reset_values.find(reg.node);
    if(reset_it == reset_values.end())
      aiger_add_reset(aig, lit, lit);
    else
      aiger_add_reset(aig, lit, reset_it->second ? 1 : 0);
  }

  // Residual initial-state constraints use an additional latch
  // 'first', which is 1 in the initial state only, and an AIGER
  // constraint !first || c, i.e., !(first && !c), for each residual
  // constraint c.
  unsigned next_aiger_var = netlist.number_of_nodes() + 1;

  if(!residual_initial.empty())
  {
    unsigned first_lit = aiger_var2lit(next_aiger_var++);
    aiger_add_latch(aig, first_lit, aiger_false, nullptr);
    aiger_add_reset(aig, first_lit, 1);

    for(auto l : residual_initial)
    {
      unsigned and_lit = aiger_var2lit(next_aiger_var++);
      aiger_add_and(aig, and_lit, first_lit, aiger_not(to_aiger_lit(l)));
      aiger_add_constraint(aig, aiger_not(and_lit), nullptr);
    }
  }

  // Add AND gates
  for(literalt::var_not i = 0; i < netlist.number_of_nodes(); i++)
  {
    const auto &node = netlist.nodes[i];
    if(node.is_and())
    {
      unsigned lhs = to_aiger_lit(literalt{i, false});
      unsigned rhs0 = to_aiger_lit(node.a);
      unsigned rhs1 = to_aiger_lit(node.b);
      aiger_add_and(aig, lhs, rhs0, rhs1);
    }
  }

  // Add constraints. The state invariant constraints, e.g., the
  // equality of connected ports of module instances, hold in all
  // states, and so do AIGER constraints.
  for(auto l : netlist.constraints)
  {
    if(l.is_true())
      continue;
    aiger_add_constraint(aig, to_aiger_lit(l), nullptr);
  }

  for(auto l : netlist.transition)
  {
    unsigned lit = to_aiger_lit(l);
    aiger_add_constraint(aig, lit, nullptr);
  }

  // Add module outputs. These are circuit outputs in the AIGER
  // sense (e.g. the product bits of a multiplier), as consumed by
  // gate-level tools such as AMulet. Emitted per bit, LSB first,
  // named "id[bit]". Note the bit's current literal may be negated;
  // to_aiger_lit preserves the sign. Output ports that are state
  // variables (e.g. `output reg`) remain latches, and the output
  // is driven by the current latch value.
  for(const auto &[id, symbol] : netlist.symbols)
  {
    if(!symbol.is_output_port)
      continue;
    for(std::size_t bit_nr = 0; bit_nr < symbol.bits.size(); bit_nr++)
    {
      unsigned lit = to_aiger_lit(symbol.bits[bit_nr]);
      aiger_add_output(
        aig, lit, aiger_symbol_name(bv_varidt{id, bit_nr}).c_str());
    }
  }

  // The netlist stores normalized expressions without the assume wrapper.
  // Keep the existing order of property identifiers for the bad indices.
  std::map<irep_idt, const ebmc_propertiest::propertyt *> active_properties;
  for(const auto &property : properties.properties)
    if(!property.is_disabled())
      active_properties.emplace(property.identifier, &property);

  for(const auto &[id, property] : active_properties)
  {
    auto literal = netlist.invariant_literal(id);
    if(!literal.has_value() || property->is_exists_path())
      throw ebmc_errort{}.with_location(property->location)
        << "AIGER: unsupported "
        << (property->is_assumption() ? "assumption" : "property") << " '"
        << property->name << "' (expected a state invariant)";

    auto name = aiger_symbol_name(id2string(id));
    if(property->is_assumption())
      aiger_add_constraint(aig, to_aiger_lit(*literal), name.c_str());
    else
      aiger_add_bad(aig, to_aiger_lit(!*literal), name.c_str());
  }

  // Write in ASCII mode to the stream
  output_filet output_file{filename};
  auto &out = output_file.stream();
  auto put_fn = [](char ch, void *s) -> int
  {
    auto *os = static_cast<std::ostream *>(s);
    os->put(ch);
    return os->good() ? static_cast<unsigned char>(ch) : EOF;
  };

  aiger_write_generic(aig, aiger_ascii_mode, &out, put_fn);
}
