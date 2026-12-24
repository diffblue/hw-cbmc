/*******************************************************************\

Module: EBMC Property Checker

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "property_checker.h"

#include <util/output_file.h>
#include <util/string2int.h>

#include <ic3/ic3_engine.h>
#include <interpolation/interpolation_engine.h>
#include <solvers/sat/satcheck.h>
#include <trans-netlist/trans_trace_netlist.h>
#include <trans-netlist/unwind_netlist.h>

#include "bdd_engine.h"
#include "bmc.h"
#include "dimacs_writer.h"
#include "ebmc_error.h"
#include "ebmc_solver_factory.h"
#include "engine_heuristic.h"
#include "instrument_past.h"
#include "joint_induction.h"
#include "k_induction.h"
#include "netlist.h"
#include "old_ic3_engine.h"
#include "report_results.h"

#include <algorithm>
#include <chrono>
#include <iostream>

property_checker_resultt word_level_bmc(
  const cmdlinet &cmdline,
  const transition_systemt &transition_system,
  const ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  auto solver_factory = ebmc_solver_factory(cmdline);

  bool convert_only = cmdline.isset("smt2") || cmdline.isset("outfile") ||
                      cmdline.isset("show-formula");

  try
  {
    if(cmdline.isset("max-bound"))
    {
      // With --outfile, the problem for each bound is written to a file.
      if(convert_only && !cmdline.isset("outfile"))
        throw ebmc_errort() << "please set a specific bound";

      if(cmdline.isset("bound"))
        throw ebmc_errort() << "cannot use both --bound and --max-bound";

      auto max_bound_opt =
        string2optional_size_t(cmdline.get_value("max-bound"));

      if(!max_bound_opt.has_value())
        throw ebmc_errort() << "failed to parse max-bound";

      if(properties.properties.empty())
        throw "no properties";

      bool bmc_with_assumptions = cmdline.isset("bmc-with-assumptions");
      bool cone_of_influence = cmdline.isset("coi");

      return bmc_incremental(
        *max_bound_opt,
        convert_only,
        bmc_with_assumptions,
        cone_of_influence,
        transition_system,
        properties,
        solver_factory,
        message_handler);
    }
    else
    {
      std::size_t bound;

      if(cmdline.isset("bound"))
      {
        bound = unsafe_string2unsigned(cmdline.get_value("bound"));
      }
      else
      {
        messaget message{message_handler};
        message.warning() << "using default bound 1" << messaget::eom;
        bound = 1;
      }

      if(!convert_only)
        if(properties.properties.empty())
          throw "no properties";

      bool bmc_with_assumptions = cmdline.isset("bmc-with-assumptions");
      bool cone_of_influence = cmdline.isset("coi");

      auto result = bmc(
        bound,
        convert_only,
        bmc_with_assumptions,
        cone_of_influence,
        transition_system,
        properties,
        solver_factory,
        message_handler);

      if(convert_only)
        return property_checker_resultt::success();

      return result;
    }
  }

  catch(const char *e)
  {
    messaget message{message_handler};
    message.error() << e << messaget::eom;
    return property_checker_resultt::error();
  }

  catch(const std::string &e)
  {
    messaget message{message_handler};
    message.error() << e << messaget::eom;
    return property_checker_resultt::error();
  }

  catch(int)
  {
    return property_checker_resultt::error();
  }
}

property_checker_resultt finish_bit_level_bmc(
  std::size_t bound,
  const bmc_mapt &bmc_map,
  propt &solver,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  auto sat_start_time = std::chrono::steady_clock::now();

  messaget message{message_handler};
  message.status() << "Solving with " << solver.solver_text() << messaget::eom;

  for(auto &property : properties.properties)
  {
    if(property.is_disabled())
      continue;

    if(property.is_failure())
      continue;

    if(property.is_unsupported())
      continue;

    if(property.is_assumed())
      continue;

    message.status() << "Checking " << property.name << messaget::eom;

    literalt property_literal = !solver.land(property.timeframe_literals);

    bvt assumptions;
    assumptions.push_back(property_literal);

    propt::resultt prop_result = solver.prop_solve(assumptions);

    switch(prop_result)
    {
    case propt::resultt::P_SATISFIABLE:
    {
      if(property.is_exists_path())
      {
        property.proved();
        message.result() << "SAT: path found" << messaget::eom;
      }
      else // universal path property
      {
        property.refuted();
        message.result() << "SAT: counterexample found" << messaget::eom;
      }

      namespacet ns{transition_system.symbol_table};

      property.witness_trace =
        compute_trans_trace(property.timeframe_literals, bmc_map, solver, ns);
    }
    break;

    case propt::resultt::P_UNSATISFIABLE:
      if(property.is_exists_path())
      {
        message.result() << "UNSAT: No path found within bound"
                         << messaget::eom;
        property.refuted_with_bound(bound);
      }
      else // universal path property
      {
        message.result() << "UNSAT: No counterexample found within bound"
                         << messaget::eom;
        property.proved_with_bound(bound);
      }
      break;

    case propt::resultt::P_ERROR:
      message.error() << "Error from decision procedure" << messaget::eom;
      return property_checker_resultt::error();

    default:
      message.error() << "Unexpected result from decision procedure"
                      << messaget::eom;
      return property_checker_resultt::error();
    }
  }

  auto sat_stop_time = std::chrono::steady_clock::now();

  message.statistics()
    << "Solver time: "
    << std::chrono::duration<double>(sat_stop_time - sat_start_time).count()
    << messaget::eom;

  return property_checker_resultt{properties};
}

/// Marks the properties that the netlist BMC engine cannot check.
/// \return true if there is an assumption that is not supported
static bool mark_unsupported_netlist_properties(ebmc_propertiest &properties)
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
        // An assumption that cannot be added to the netlist must not be
        // silently dropped, as this is unsound: properties that hold under
        // the assumption might otherwise be reported as refuted. Mark the
        // assumption as unsupported, and mark refuted properties as
        // inconclusive.
        assumption_unsupported = true;
        property.unsupported("assumption not supported by netlist BMC engine");
      }
      else
      {
        property.failure("property not supported by netlist BMC engine");
      }
    }
  }

  return assumption_unsupported;
}

/// Any refuted property is really inconclusive if there are unsupported
/// assumptions, as the assumption might have proven the property.
static void refuted_to_inconclusive(property_checker_resultt &result)
{
  if(result.status == property_checker_resultt::statust::VERIFICATION_RESULT)
  {
    for(auto &property : result.properties)
      if(property.is_refuted())
        property.inconclusive();
  }
}

/// This is incremental bit-level BMC. The bounds 0, 1, ..., max_bound
/// are checked in order, using a single solver instance, adding one
/// timeframe of the netlist per bound. A property is refuted at the
/// smallest bound with a counterexample, and hence, the counterexample
/// is a shortest one.
static property_checker_resultt bit_level_bmc_incremental(
  std::size_t max_bound,
  cnft &solver,
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  messaget message{message_handler};

  if(properties.properties.empty())
    throw "no properties";

  // make net-list
  message.status() << "Generating Netlist" << messaget::eom;

  auto netlist =
    make_netlist(transition_system, properties, cmdline, message_handler);

  message.statistics() << "Latches: " << netlist.var_map.latches.size()
                       << ", nodes: " << netlist.number_of_nodes()
                       << messaget::eom;

  bool assumption_unsupported = mark_unsupported_netlist_properties(properties);

  auto is_supported = [](const ebmc_propertiest::propertyt &property)
  {
    return !property.is_disabled() &&
           netlist_bmc_supports_property(property.normalized_expr);
  };

  auto is_open = [&is_supported](const ebmc_propertiest::propertyt &property)
  { return is_supported(property) && property.is_unknown(); };

  const namespacet ns(transition_system.symbol_table);

  message.status() << "Solving with " << solver.solver_text()
                   << " incrementally up to bound " << max_bound
                   << messaget::eom;

  std::chrono::duration<double> solver_time{0};

  // We start with one timeframe, i.e., bound 0.
  bmc_mapt bmc_map{netlist, 1, solver};

  for(std::size_t bound = 0; bound <= max_bound; bound++)
  {
    // stop early once all properties are decided
    if(std::none_of(
         properties.properties.begin(), properties.properties.end(), is_open))
    {
      break;
    }

    message.status() << "Doing BMC with bound " << bound << messaget::eom;

    // Add the new timeframe, and the transition into it from the previous
    // one. Safety is decided by finite reachability: the last state need
    // not have a successor, and hence unwind() adds no transition out of
    // the last timeframe. The transition from bound - 1 to bound is added
    // here, now that timeframe bound exists.
    // The constraints for the earlier timeframes are reused.
    if(bound != 0)
    {
      bmc_map.add_timeframe(netlist, solver);
      unwind_latches(netlist, bmc_map, solver, bound - 1);
      unwind_transition_constraints(netlist, bmc_map, solver, bound - 1);
    }

    ::unwind(netlist, bmc_map, message, solver, unwind_optionst{}, bound);

    // A SAT solver with preprocessing (e.g., MiniSat's SimpSolver) may
    // eliminate any variable that is not frozen. The next timeframe
    // refers to the next-state literals of the latches in this timeframe,
    // and to the transition constraints of this timeframe.
    for(auto &[_, var] : netlist.var_map.map)
    {
      if(var.is_latch())
        for(auto &bit : var.bits)
          solver.set_frozen(bmc_map.translate(bound, bit.next));
    }

    for(const auto &c : netlist.transition)
      solver.set_frozen(bmc_map.translate(bound, c));

    for(auto &property : properties.properties)
    {
      if(!is_supported(property))
        continue;

      if(!property.is_unknown() && !property.is_assumed())
        continue;

      // look up the property in the netlist
      auto netlist_property = netlist.properties.find(property.identifier);
      CHECK_RETURN(netlist_property != netlist.properties.end());
      CHECK_RETURN(netlist_property->second.has_value());

      property.timeframe_literals =
        ::unwind_property(netlist_property->second.value(), bmc_map);

      // The earlier timeframes have been constrained or checked already.
      literalt l = property.timeframe_literals.back();

      if(property.is_assumed())
        solver.l_set_to(l, true);
      else
        solver.set_frozen(l);
    }

    auto sat_start_time = std::chrono::steady_clock::now();

    for(auto &property : properties.properties)
    {
      if(!is_open(property) || property.is_assumed())
        continue;

      message.status() << "Checking " << property.name << messaget::eom;

      // The property holds in the earlier timeframes.
      bvt assumptions = {!property.timeframe_literals.back()};

      switch(solver.prop_solve(assumptions))
      {
      case propt::resultt::P_SATISFIABLE:
        if(property.is_exists_path())
        {
          property.proved();
          message.result() << "SAT: path found for " << property.name
                           << messaget::eom;
        }
        else // universal path property
        {
          property.refuted();
          message.result() << "SAT: counterexample found for " << property.name
                           << messaget::eom;
        }
        property.witness_trace =
          compute_trans_trace(property.timeframe_literals, bmc_map, solver, ns);
        break;

      case propt::resultt::P_UNSATISFIABLE:
        break;

      case propt::resultt::P_ERROR:
        message.error() << "Error from decision procedure" << messaget::eom;
        return property_checker_resultt::error();

      default:
        message.error() << "Unexpected result from decision procedure"
                        << messaget::eom;
        return property_checker_resultt::error();
      }
    }

    solver_time += std::chrono::steady_clock::now() - sat_start_time;
  }

  // The properties that remain unknown hold up to the maximum bound.
  for(auto &property : properties.properties)
  {
    if(is_open(property) && !property.is_assumed())
    {
      if(property.is_exists_path())
        property.refuted_with_bound(max_bound);
      else
        property.proved_with_bound(max_bound);
    }
  }

  message.statistics() << "Solver time: " << solver_time.count()
                       << messaget::eom;

  auto result = property_checker_resultt{properties};

  if(assumption_unsupported)
    refuted_to_inconclusive(result);

  return result;
}

property_checker_resultt bit_level_bmc(
  cnft &solver,
  bool convert_only,
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  messaget message{message_handler};

  if(cmdline.isset("max-bound"))
  {
    if(convert_only)
      throw ebmc_errort() << "please set a specific bound";

    if(cmdline.isset("bound"))
      throw ebmc_errort() << "cannot use both --bound and --max-bound";

    auto max_bound_opt = string2optional_size_t(cmdline.get_value("max-bound"));

    if(!max_bound_opt.has_value())
      throw ebmc_errort() << "failed to parse max-bound";

    try
    {
      return bit_level_bmc_incremental(
        *max_bound_opt,
        solver,
        cmdline,
        transition_system,
        properties,
        message_handler);
    }
    catch(const char *e)
    {
      message.error() << e << messaget::eom;
      return property_checker_resultt::error();
    }
  }

  std::size_t bound;

  if(cmdline.isset("bound"))
  {
    bound = unsafe_string2unsigned(cmdline.get_value("bound"));
  }
  else
  {
    message.warning() << "using default bound 1" << messaget::eom;
    bound = 1;
  }

  try
  {
    if(!convert_only)
      if(properties.properties.empty())
        throw "no properties";

    // make net-list
    message.status() << "Generating Netlist" << messaget::eom;

    auto netlist =
      make_netlist(transition_system, properties, cmdline, message_handler);

    message.statistics() << "Latches: " << netlist.var_map.latches.size()
                         << ", nodes: " << netlist.number_of_nodes()
                         << messaget::eom;

    messaget message{message_handler};
    message.status() << "Unwinding Netlist" << messaget::eom;

    const auto bmc_map = bmc_mapt{netlist, bound + 1, solver};

    // Safety is decided by finite reachability: the last state need not
    // have a successor, and the unwinding has no transition out of the
    // last timeframe.
    ::unwind(netlist, bmc_map, message, solver);

    const namespacet ns(transition_system.symbol_table);

    // convert the properties
    bool assumption_unsupported =
      mark_unsupported_netlist_properties(properties);

    for(auto &property : properties.properties)
    {
      if(property.is_disabled())
        continue;

      if(!netlist_bmc_supports_property(property.normalized_expr))
        continue;

      // look up the property in the netlist
      auto netlist_property = netlist.properties.find(property.identifier);
      CHECK_RETURN(netlist_property != netlist.properties.end());
      CHECK_RETURN(netlist_property->second.has_value());

      property.timeframe_literals =
        ::unwind_property(netlist_property->second.value(), bmc_map);

      if(property.is_assumed())
      {
        // force these to be true
        for(auto l : property.timeframe_literals)
          solver.l_set_to(l, true);
      }
      else
      {
        // freeze for incremental usage
        for(auto l : property.timeframe_literals)
          solver.set_frozen(l);
      }
    }

    if(convert_only)
      return property_checker_resultt::success();
    else
    {
      auto result = finish_bit_level_bmc(
        bound, bmc_map, solver, transition_system, properties, message_handler);

      if(assumption_unsupported)
        refuted_to_inconclusive(result);

      return result;
    }
  }

  catch(const char *e)
  {
    messaget message{message_handler};
    message.error() << e << messaget::eom;
    return property_checker_resultt::error();
  }

  catch(const std::string &e)
  {
    messaget message{message_handler};
    message.error() << e << messaget::eom;
    return property_checker_resultt::error();
  }

  catch(int)
  {
    return property_checker_resultt::error();
  }
}

property_checker_resultt bit_level_bmc(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  if(cmdline.isset("dimacs"))
  {
    if(cmdline.isset("outfile"))
    {
      auto outfile = output_filet{cmdline.get_value("outfile")};

      messaget message{message_handler};
      message.status() << "Writing DIMACS CNF to `" << outfile.name() << "'"
                       << messaget::eom;

      dimacs_cnf_writert dimacs_cnf_writer{outfile.stream(), message_handler};

      return bit_level_bmc(
        dimacs_cnf_writer,
        true,
        cmdline,
        transition_system,
        properties,
        message_handler);
    }
    else
    {
      dimacs_cnf_writert dimacs_cnf_writer{std::cout, message_handler};

      return bit_level_bmc(
        dimacs_cnf_writer,
        true,
        cmdline,
        transition_system,
        properties,
        message_handler);
    }
  }
  else
  {
    if(cmdline.isset("outfile"))
      throw ebmc_errort()
        << "Cannot write to outfile without file format option";

    satcheckt satcheck{message_handler};

    messaget message{message_handler};
    message.status() << "Using " << satcheck.solver_text() << messaget::eom;

    return bit_level_bmc(
      satcheck, false, cmdline, transition_system, properties, message_handler);
  }
}

property_checker_resultt property_checker(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  if(cmdline.isset("joint-induction"))
  {
    for(auto option :
        {"bdd",
         "show-bdds",
         "aig",
         "dimacs",
         "k-induction",
         "ic3",
         "old-ic3",
         "interpolation"})
    {
      if(cmdline.isset(option))
      {
        throw ebmc_errort()
          << "--joint-induction cannot be combined with --" << option;
      }
    }
  }

  bool use_heuristic_engine =
    !cmdline.isset("joint-induction") && !cmdline.isset("bdd") &&
    !cmdline.isset("aig") && !cmdline.isset("k-induction") &&
    !cmdline.isset("ic3") && !cmdline.isset("old-ic3") &&
    !cmdline.isset("interpolation") && !cmdline.isset("bound") &&
    !cmdline.isset("max-bound");

  if(
    cmdline.isset("k-induction") || cmdline.isset("joint-induction") ||
    use_heuristic_engine)
  {
    // The step case of k-induction can't do $past
    instrument_past(transition_system, properties);
  }

  auto result = [&]() -> property_checker_resultt
  {
    if(cmdline.isset("bdd") || cmdline.isset("show-bdds"))
    {
      return bdd_engine(
        cmdline, transition_system, properties, message_handler);
    }
    else if(cmdline.isset("aig") || cmdline.isset("dimacs"))
    {
      // bit-level BMC
      return bit_level_bmc(
        cmdline, transition_system, properties, message_handler);
    }
    else if(cmdline.isset("joint-induction"))
    {
      return joint_induction(
        cmdline, transition_system, properties, message_handler);
    }
    else if(cmdline.isset("k-induction"))
    {
      return k_induction(
        cmdline, transition_system, properties, message_handler);
    }
    else if(cmdline.isset("ic3"))
    {
#ifdef _WIN32
      throw ebmc_errort() << "No support for IC3 on Windows";
#else
      return ic3_engine(
        cmdline, transition_system, properties, message_handler);
#endif
    }
    else if(cmdline.isset("interpolation"))
    {
      return interpolation_engine(
        cmdline, transition_system, properties, message_handler);
    }
    else if(cmdline.isset("old-ic3"))
    {
#ifdef _WIN32
      throw ebmc_errort() << "No support for old IC3 on Windows";
#else
      return old_ic3_engine(
        cmdline, transition_system, properties, message_handler);
#endif
    }
    else if(cmdline.isset("bound") || cmdline.isset("max-bound"))
    {
      // word-level BMC
      instrument_past(transition_system, properties);

      return word_level_bmc(
        cmdline, transition_system, properties, message_handler);
    }
    else
    {
      // heuristic engine selection
      return engine_heuristic(
        cmdline, transition_system, properties, message_handler);
    }
  }();

  if(result.status == property_checker_resultt::statust::VERIFICATION_RESULT)
  {
    ebmc_propertiest::apply_requirements(result.properties);
    const namespacet ns{transition_system.symbol_table};
    report_results(cmdline, use_heuristic_engine, result, ns, message_handler);
  }

  return result;
}

int property_checker_resultt::exit_code() const
{
  switch(status)
  {
  case statust::ERROR:
    return 10;

  case statust::SUCCESS:
    return 0;

  case statust::VERIFICATION_RESULT:
    // We return '0' if all properties are proved,
    // and '10' otherwise.
    return all_properties_proved() ? 0 : 10;
  }

  UNREACHABLE;
}
