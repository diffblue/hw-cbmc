/*******************************************************************\

Module: IC3 Engine

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Bit-level IC3/PDR engine operating on the netlist (AIG) encoding
/// of the transition system. The netlist is encoded once into CNF,
/// with the next-state functions available as literals in the same
/// variable space, so a single timeframe copy suffices.
/// Inspired by rIC3 (arXiv:2502.13605).

#include "ic3_engine.h"

#include <util/ui_message.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/liveness_to_safety.h>
#include <ebmc/netlist.h>
#include <ebmc/report_results.h>
#include <solvers/sat/satcheck.h>
#include <temporal-logic/ctl.h>
#include <temporal-logic/ltl.h>
#include <temporal-logic/temporal_logic.h>
#include <trans-netlist/aig_prop.h>
#include <trans-netlist/bmc_map.h>
#include <trans-netlist/instantiate_netlist.h>
#include <trans-netlist/trans_trace_netlist.h>
#include <trans-netlist/unwind_netlist.h>
#include <verilog/sva_expr.h>

#include "ic3_solver.h"

static bool ic3_supports_property(const exprt &expr)
{
  if(!is_temporal_operator(expr))
    return false;
  if(expr.id() == ID_sva_always)
    return !has_temporal_operator(to_sva_always_expr(expr).op());
  if(expr.id() == ID_G)
    return !has_temporal_operator(to_G_expr(expr).op());
  if(expr.id() == ID_AG)
    return !has_temporal_operator(to_AG_expr(expr).op());
  return false;
}

static literalt build_property_literal(
  netlistt &prop_netlist,
  const exprt &property_expr,
  const namespacet &ns,
  message_handlert &message_handler)
{
  aig_prop_constraintt aig_prop(prop_netlist, message_handler);
  return instantiate_convert(
    aig_prop,
    prop_netlist.var_map,
    to_unary_expr(property_expr).op(),
    ns,
    message_handler);
}

/// Is a trace going to be shown? These are the options that
/// report_results() outputs a trace for.
static bool
trace_requested(const cmdlinet &cmdline, message_handlert &message_handler)
{
  if(
    cmdline.isset("trace") || cmdline.isset("numbered-trace") ||
    cmdline.isset("waveform") || cmdline.isset("vcd") ||
    cmdline.isset("json-result"))
  {
    return true;
  }

  auto ui_message_handler =
    dynamic_cast<ui_message_handlert *>(&message_handler);

  return ui_message_handler != nullptr &&
         ui_message_handler->get_ui() == ui_message_handlert::uit::XML_UI;
}

// Lean model, in lean/ic3/IC3:
//   Unwinding.lean: Unwinding, ExactQuery, AnyFrameQuery (any_frame)
// Lean theorems:
//   Unwinding.lean: exactQuery_of_run, exactQuery_of_bad_initial_state,
//     exactQuery_of_anyFrameQuery, counterexample_of_exactQuery
/// Computes a trace for a refuted property. The IC3 solver reports the
/// number of states of its counterexample, but not the states and the
/// inputs: its proof obligations are cubes. The trace is obtained from a
/// SAT query on the netlist unwound for that number of timeframes, in
/// which the property fails in the last one.
///
/// The unwinding asserts the initial-state constraint in the first
/// timeframe, the invariant constraints, which include the assumptions,
/// in every timeframe, and the transition constraints in every timeframe
/// but the last one. The IC3 solver requires all of these of the states
/// of its counterexample, the last one included, so the query is
/// satisfiable, unless the initial-state constraint restricts the inputs,
/// which --reset does.
/// The last state of the trace need not have a successor, as safety is
/// decided by finite reachability. A last state without successor
/// satisfies the invariant constraints and violates the property, but is
/// not a bad state of the IC3 solver, which also requires the transition
/// constraints to hold in it.
/// If \p any_frame is set, the property may fail in any timeframe, and the
/// trace ends in the first state in which it fails.
/// \return the trace, or nothing if the query is unsatisfiable
static std::optional<trans_tracet> compute_counterexample(
  const netlistt &prop_netlist,
  literalt prop_lit,
  std::size_t number_of_states,
  bool any_frame,
  const namespacet &ns,
  message_handlert &message_handler)
{
  PRECONDITION(number_of_states >= 1);

  messaget message{message_handler};
  message.status() << "Computing counterexample with " << number_of_states
                   << " state(s)" << messaget::eom;

  satcheckt solver{message_handler};
  const bmc_mapt bmc_map{prop_netlist, number_of_states, solver};

  ::unwind(prop_netlist, bmc_map, message, solver);

  // the property literal in each timeframe
  bvt prop_bv;
  prop_bv.reserve(number_of_states);
  for(std::size_t t = 0; t < number_of_states; t++)
    prop_bv.push_back(bmc_map.translate(t, prop_lit));

  if(any_frame)
  {
    // the property fails in some timeframe
    bvt failed;
    for(auto l : prop_bv)
      failed.push_back(!l);
    solver.lcnf(failed);
  }
  else
  {
    // the property fails in the last timeframe
    solver.l_set_to(prop_bv.back(), false);
  }

  if(solver.prop_solve() != propt::resultt::P_SATISFIABLE)
    return {};

  auto trace = compute_trans_trace(prop_bv, bmc_map, solver, ns);

  if(any_frame)
  {
    // drop the states after the first failure
    for(std::size_t t = 0; t < trace.states.size(); t++)
      if(trace.states[t].property_failed)
      {
        trace.states.resize(t + 1);
        break;
      }
  }

  return trace;
}

/// Can the netlist trace code show a value of type \p type?
static bool netlist_trace_type_supported(const typet &type)
{
  if(
    type.id() == ID_unsignedbv || type.id() == ID_signedbv ||
    type.id() == ID_bv || type.id() == ID_floatbv || type.id() == ID_fixedbv ||
    type.id() == ID_range || type.id() == ID_enumeration ||
    type.id() == ID_bool)
  {
    return true;
  }
  else if(type.id() == ID_array)
  {
    const auto &array_type = to_array_type(type);
    return array_type.size().is_constant() &&
           netlist_trace_type_supported(array_type.element_type());
  }
  else
    return false;
}

/// Can the netlist trace code show all variables of the netlist?
static bool netlist_trace_supported(const netlistt &netlist)
{
  for(const auto &[id, var] : netlist.var_map.map)
  {
    if(!var.is_latch() && !var.is_input() && !var.is_wire() && !var.is_output())
      continue;
    if(!netlist_trace_type_supported(var.type))
      return false;
  }
  return true;
}

/// The result of the IC3 solver for one property, with a trace if the
/// property is refuted and \p with_trace is set.
struct ic3_property_resultt
{
  ic3_resultt result;
  std::optional<trans_tracet> trace;
};

// Lean model, in lean/ic3/IC3:
//   Unwinding.lean: ExactQuery, then AnyFrameQuery
// Lean theorems:
//   Unwinding.lean: exactQuery_of_run, exactQuery_of_anyFrameQuery,
//     reset_trace_shape (why the second query is needed)
static ic3_property_resultt check_property(
  const netlistt &netlist,
  const ebmc_propertiest::propertyt &property,
  bool with_trace,
  ic3_sat_solver_kindt sat_solver_kind,
  bool preprocess,
  const namespacet &ns,
  message_handlert &message_handler)
{
  // Add the property cone to a local copy of the netlist and obtain
  // the property literal in the AIG variable space.
  netlistt prop_netlist(netlist);
  literalt prop_lit = build_property_literal(
    prop_netlist, property.normalized_expr, ns, message_handler);

  ic3_solvert solver{
    prop_netlist, prop_lit, message_handler, sat_solver_kind, preprocess};
  auto result = solver.solve();

  std::optional<trans_tracet> trace;

  if(result.outcome == ic3_resultt::outcomet::REFUTED && with_trace)
  {
    trace = compute_counterexample(
      prop_netlist,
      prop_lit,
      result.counterexample_length,
      false,
      ns,
      message_handler);

    // The length that the solver reports can be wrong, e.g., when the
    // initial-state constraint constrains inputs. Do not lose the verdict:
    // look for a counterexample of any length up to the number of frames.
    if(!trace.has_value())
    {
      trace = compute_counterexample(
        prop_netlist,
        prop_lit,
        std::max(result.counterexample_length, solver.number_of_frames() + 1),
        true,
        ns,
        message_handler);
    }
  }

  return {result, std::move(trace)};
}

static void apply_result(
  ebmc_propertiest::propertyt &property,
  ic3_resultt::outcomet outcome)
{
  // record the outcome produced by this engine
  constexpr auto engine = "ic3";

  // For exists-path properties (cover), the normalized expression is
  // the dual safety property: a refutation is a witness trace, and a
  // proof shows that no witness exists.
  switch(outcome)
  {
  case ic3_resultt::outcomet::PROVED:
    if(property.is_exists_path())
      property.refuted(engine);
    else
      property.proved(engine);
    break;
  case ic3_resultt::outcomet::REFUTED:
    if(property.is_exists_path())
      property.proved(engine);
    else
      property.refuted(engine);
    break;
  }
}

property_checker_resultt ic3_engine(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  messaget message{message_handler};

  if(!properties.has_unfinished_property())
    return property_checker_resultt{properties};

  auto sat_solver_kind = ic3_sat_solver_kindt::MINISAT;
  if(cmdline.isset("ic3-sat-solver"))
  {
    const auto solver = cmdline.get_value("ic3-sat-solver");
    if(solver == "domain")
      sat_solver_kind = ic3_sat_solver_kindt::DOMAIN;
    else if(solver != "minisat")
    {
      throw ebmc_errort() << "unknown IC3 SAT solver `" << solver
                          << "', expected `minisat' or `domain'";
    }
  }

  const bool preprocess = cmdline.isset("ic3-preprocess");

  if(cmdline.isset("liveness-to-safety"))
    liveness_to_safety(transition_system, properties);

  // Check whether all assumptions are supported (invariant-only).
  for(auto &property : properties.properties)
  {
    if(property.is_assumed())
    {
      if(!ic3_supports_property(property.normalized_expr))
      {
        message.error()
          << "assumption " << property.name
          << " not supported by IC3 engine (only invariant assumptions)"
          << messaget::eom;
        return property_checker_resultt::error();
      }
    }
  }

  message.progress() << "Creating netlist for IC3" << messaget::eom;

  const namespacet ns(transition_system.symbol_table);

  auto netlist =
    make_netlist(transition_system, properties, cmdline, message_handler);

  message.statistics() << "Latches: " << netlist.var_map.latches.size()
                       << ", nodes: " << netlist.number_of_nodes()
                       << messaget::eom;

  // Convert invariant assumptions to netlist constraints.
  for(auto &property : properties.properties)
  {
    if(property.is_assumed())
    {
      aig_prop_constraintt aig_prop(netlist, message_handler);
      literalt assumption_lit = instantiate_convert(
        aig_prop,
        netlist.var_map,
        to_unary_expr(property.normalized_expr).op(),
        ns,
        message_handler);
      netlist.constraints.push_back(assumption_lit);
    }
  }

  // A trace costs a SAT query over as many timeframes as the counterexample
  // has states, so it is only computed when it is going to be shown.
  bool with_trace = trace_requested(cmdline, message_handler);

  if(with_trace && !netlist_trace_supported(netlist))
  {
    // The netlist trace code cannot show, e.g., structs and unions.
    // Keep the verdicts.
    message.warning() << "IC3 cannot show a trace for a design with variables "
                         "of this type; no trace is produced"
                      << messaget::eom;
    with_trace = false;
  }

  for(auto &property : properties.properties)
  {
    if(property.is_disabled() || !property.is_unknown())
      continue;

    if(!ic3_supports_property(property.normalized_expr))
    {
      property.failure("property not supported by IC3 engine");
      continue;
    }

    message.status() << "Checking " << property.name << " with IC3 engine"
                     << messaget::eom;

    auto [result, trace] = check_property(
      netlist,
      property,
      with_trace,
      sat_solver_kind,
      preprocess,
      ns,
      message_handler);

    if(
      result.outcome == ic3_resultt::outcomet::REFUTED && with_trace &&
      !trace.has_value())
    {
      // The solver's counterexample does not exist. Do not report a
      // verdict that cannot be backed by a trace.
      property.failure("IC3 counterexample cannot be reproduced");
      continue;
    }

    apply_result(property, result.outcome);
    property.witness_trace = std::move(trace);
  }

  return property_checker_resultt{properties};
}
