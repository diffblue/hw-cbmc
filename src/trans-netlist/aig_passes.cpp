/*******************************************************************\

Module: Simplification Passes for AIG Transition Systems

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "aig_passes.h"

#include <util/message.h>

/// Applies a pass to the result of the earlier ones
template <typename passt>
static void apply(simplified_aigt &system, const passt &pass)
{
  auto result = pass(system.aig, system.roots);
  result.map = system.map.compose(result.map);
  system = std::move(result);
}

simplified_aigt simplify(
  transition_aigt source,
  const bvt &roots,
  const aig_simplify_optionst &options,
  message_handlert &message_handler)
{
  const auto registers_before = source.registers.size();
  const auto inputs_before = source.inputs.size();
  const auto nodes_before = source.number_of_nodes();

  split_initial_state(source);

  auto result = cone_of_influence(source, roots);

  apply(result, eliminate_inputs);

  apply(
    result,
    [&options, &message_handler](const transition_aigt &aig, const bvt &roots)
    { return sat_sweep(aig, roots, options.sat_sweeping, message_handler); });

  // The passes above may have removed dependencies.
  apply(result, cone_of_influence);

  messaget message{message_handler};
  message.statistics() << "Simplification: registers " << registers_before
                       << " -> " << result.aig.registers.size() << ", inputs "
                       << inputs_before << " -> " << result.aig.inputs.size()
                       << ", nodes " << nodes_before << " -> "
                       << result.aig.number_of_nodes() << messaget::eom;

  return result;
}
