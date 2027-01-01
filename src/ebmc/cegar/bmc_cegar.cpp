/*******************************************************************\

Module: CEGAR for BMC

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "bmc_cegar.h"

#include <util/cmdline.h>
#include <util/string2int.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/netlist.h>
#include <solvers/prop/literal_expr.h>
#include <trans-netlist/unwind_netlist.h>

#include <chrono>

bmc_cegart::bmc_cegart(
  const netlistt &_netlist,
  bvt _assumptions,
  std::optional<std::size_t> _max_bound,
  const namespacet &_ns,
  message_handlert &_message_handler)
  : netlist(_netlist),
    assumptions(std::move(_assumptions)),
    max_bound(_max_bound),
    ns(_ns),
    message(_message_handler)
{
  for(auto &[_, var] : netlist.var_map.map)
  {
    if(var.is_latch())
    {
      for(auto &bit : var.bits)
      {
        if(!bit.current.is_constant())
          latch_bits[bit.current.var_no()] = {bit.current, bit.next};
      }
    }
  }
}

void bmc_cegart::operator()(ebmc_propertiest::propertyt &property, literalt p)
{
  message.status() << "CEGAR for " << property.name << messaget::eom;

  initial_abstraction(p);

  for(std::size_t iteration = 1;; iteration++)
  {
    message.status() << "CEGAR iteration " << iteration << ": "
                     << visible.size() << " of " << latch_bits.size()
                     << " latch bits visible" << messaget::eom;

    auto abstract_result = verify(p);

    switch(abstract_result.status)
    {
    case abstract_resultt::statust::PROVED:
      message.result() << "Abstract model satisfies " << property.name
                       << messaget::eom;
      property.proved();
      return;

    case abstract_resultt::statust::BOUNDED:
      property.proved_with_bound(abstract_result.bound);
      return;

    case abstract_resultt::statust::ERROR:
      property.failure("error from SAT solver");
      return;

    case abstract_resultt::statust::COUNTEREXAMPLE:
      break;
    }

    switch(simulate(property, p, abstract_result.bound))
    {
    case concrete_resultt::REFUTED:
      message.result() << "Counterexample is concrete for " << property.name
                       << messaget::eom;
      property.refuted();
      return;

    case concrete_resultt::ERROR:
      property.failure("error from SAT solver");
      return;

    case concrete_resultt::SPURIOUS:
      break;
    }

    message.status() << "Counterexample is spurious, refining" << messaget::eom;

    if(!refine())
    {
      // The abstraction is precise, and hence, the abstract
      // counterexample must be concrete.
      message.error() << "CEGAR: spurious counterexample on precise "
                      << "abstraction" << messaget::eom;
      property.failure("spurious counterexample on precise abstraction");
      return;
    }
  }
}

/// Marks the properties that the CEGAR engine cannot check.
/// \return true if there is an assumption that is not supported
static bool mark_unsupported_properties(ebmc_propertiest &properties)
{
  bool assumption_unsupported = false;

  for(auto &property : properties.properties)
  {
    if(property.is_disabled())
      continue;

    if(!netlist_bmc_supports_property(property.normalized_expr))
    {
      if(property.is_assumed())
      {
        // An assumption must not be dropped silently, as properties that
        // hold under the assumption might otherwise be reported as refuted.
        assumption_unsupported = true;
        property.unsupported("assumption not supported by CEGAR engine");
      }
      else
        property.failure("property not supported by CEGAR engine");
    }
    else if(property.is_exists_path() && !property.is_assumed())
      property.failure("property not supported by CEGAR engine");
  }

  return assumption_unsupported;
}

/// the netlist literal for the supported property
static literalt
netlist_literal(const netlistt &netlist, const ebmc_propertiest::propertyt &p)
{
  auto netlist_property = netlist.properties.find(p.identifier);
  CHECK_RETURN(netlist_property != netlist.properties.end());
  CHECK_RETURN(netlist_property->second.has_value());
  auto &op = to_unary_expr(netlist_property->second.value()).op();
  return to_literal_expr(op).get_literal();
}

property_checker_resultt bmc_cegar(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  messaget message{message_handler};

  if(properties.properties.empty())
    throw ebmc_errort{} << "no properties";

  std::optional<std::size_t> max_bound;

  if(cmdline.isset("bound"))
  {
    max_bound = string2optional_size_t(cmdline.get_value("bound"));
    if(!max_bound.has_value())
      throw ebmc_errort{} << "failed to parse bound";
  }

  message.status() << "Generating Netlist" << messaget::eom;

  auto netlist =
    make_netlist(transition_system, properties, cmdline, message_handler);

  message.statistics() << "Latches: " << netlist.var_map.latches.size()
                       << ", nodes: " << netlist.number_of_nodes()
                       << messaget::eom;

  bool assumption_unsupported = mark_unsupported_properties(properties);

  // the assumptions hold in every timeframe
  bvt assumptions;

  for(auto &property : properties.properties)
  {
    if(
      property.is_assumed() &&
      netlist_bmc_supports_property(property.normalized_expr))
    {
      assumptions.push_back(netlist_literal(netlist, property));
    }
  }

  const namespacet ns{transition_system.symbol_table};

  auto start_time = std::chrono::steady_clock::now();

  for(auto &property : properties.properties)
  {
    if(!property.is_unknown())
      continue;

    bmc_cegart bmc_cegar{netlist, assumptions, max_bound, ns, message_handler};
    bmc_cegar(property, netlist_literal(netlist, property));
  }

  auto stop_time = std::chrono::steady_clock::now();

  message.statistics()
    << "CEGAR time: "
    << std::chrono::duration<double>(stop_time - start_time).count()
    << messaget::eom;

  auto result = property_checker_resultt{properties};

  // Any refuted property is inconclusive if there are unsupported
  // assumptions, as the assumption might have proven the property.
  if(assumption_unsupported)
  {
    for(auto &property : result.properties)
      if(property.is_refuted())
        property.inconclusive();
  }

  return result;
}
