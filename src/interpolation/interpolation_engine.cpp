/*******************************************************************\

Module: Interpolation-Based Model Checking

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// McMillan's interpolation-based model checking ("Interpolation and
/// SAT-Based Model Checking", CAV 2003) on the netlist encoding of the
/// transition system.
///
/// For a bound k, with R the current over-approximation of the
/// reachable states, initially the initial states, the query is
///
///   A = R(s0) ∧ C(s0) ∧ TC(s0) ∧ T(s0, s1)
///   B = T(s1, ..., sk) ∧ ⋁_{i=1..k} (C(s1..si) ∧ TC(s1..s(i-1)) ∧ ¬P(si))
///
/// where C are the invariant constraints (including the assumptions),
/// and TC are the transition constraints. Constraints are required only
/// up to the state in which the property fails; the transition
/// constraints are not required in that state. This differs from netlist
/// BMC and IC3, which also require the transition constraints in the last
/// state (see the KNOWNBUG tests BMC/trans_dead_end1.aig and
/// ic3/trans_dead_end1). If A ∧ B is unsatisfiable, the interpolant J
/// over the latches of s1 contains the image of R and has no path to a
/// bad state within k-1 steps. If J ⇒ R, then R is an inductive invariant that implies
/// the property. Otherwise, R := R ∨ J. If A ∧ B is satisfiable and R
/// are the initial states, there is a counterexample; otherwise, the
/// bound k is increased, and R is reset to the initial states.

#include "interpolation_engine.h"

#include <util/cmdline.h>
#include <util/string2int.h>
#include <util/ui_message.h>

#include <ebmc/ebmc_error.h>
#include <ebmc/liveness_to_safety.h>
#include <ebmc/netlist.h>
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

#include "itp_aig.h"

#ifdef HAVE_CADICAL
#  include "cadical_itp.h"
#endif

#include <unordered_map>

#ifdef HAVE_CADICAL

static bool interpolation_supports_property(const exprt &expr)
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

namespace
{
struct resultt
{
  enum class outcomet
  {
    PROVED,
    REFUTED,
    INCONCLUSIVE
  } outcome;

  // for REFUTED: an upper bound on the number of states of the
  // shortest counterexample
  std::size_t max_states = 0;
};

class imct
{
public:
  imct(
    const netlistt &_netlist,
    literalt _prop_lit,
    message_handlert &_message_handler)
    : netlist(_netlist),
      prop_lit(_prop_lit),
      message_handler(_message_handler),
      message(_message_handler)
  {
    for(const auto &[id, var] : netlist.var_map.map)
      if(var.is_latch())
        for(const auto &bit : var.bits)
          if(!bit.current.is_constant())
            latch_nodes.push_back(bit.current.var_no());
  }

  resultt operator()(std::optional<std::size_t> max_k);

  /// Finds a counterexample with at most \p max_states states.
  std::optional<trans_tracet>
  counterexample(std::size_t max_states, const namespacet &);

protected:
  const netlistt &netlist;
  const literalt prop_lit;
  message_handlert &message_handler;
  messaget message;

  // the AIG nodes of the latches
  std::vector<literalt::var_not> latch_nodes;

  // The interpolants, over the latch nodes of the netlist.
  itp_aigt reach_aig;
  std::vector<itp_aigt::litt> reach;

  std::size_t queries = 0;

  bool initial_state_is_bad();

  /// The interpolant of A and B for bound \p k, or nothing if A ∧ B is
  /// satisfiable.
  std::optional<itp_aigt::litt> query(std::size_t k);

  /// Is the state set \p J contained in R?
  bool is_contained(itp_aigt::litt J);

  /// The disjunction of the initial state and the interpolants,
  /// in timeframe 0 of \p bmc_map.
  literalt encode_reach(const bmc_mapt &, cnft &);

  /// The conjunction of \p constraints in timeframe \p t.
  static literalt
  conjunction(const bvt &constraints, const bmc_mapt &, std::size_t t, cnft &);
};

literalt imct::conjunction(
  const bvt &constraints,
  const bmc_mapt &bmc_map,
  std::size_t t,
  cnft &solver)
{
  bvt conjuncts;
  for(auto c : constraints)
    conjuncts.push_back(bmc_map.translate(t, c));
  return solver.land(conjuncts);
}

literalt imct::encode_reach(const bmc_mapt &bmc_map, cnft &solver)
{
  bvt disjuncts;
  disjuncts.push_back(conjunction(netlist.initial, bmc_map, 0, solver));

  auto leaf_literal = [&bmc_map](unsigned node)
  { return bmc_map.get(0, node); };

  for(auto J : reach)
    disjuncts.push_back(reach_aig.encode(J, solver, leaf_literal));

  return solver.lor(disjuncts);
}

bool imct::initial_state_is_bad()
{
  satcheckt solver{message_handler};
  const bmc_mapt bmc_map{netlist, 1, solver};

  unwind_optionst options;
  options.add_transition_constraints = false;
  ::unwind(netlist, bmc_map, message, solver, options);

  solver.l_set_to(bmc_map.translate(0, prop_lit), false);

  return solver.prop_solve() == propt::resultt::P_SATISFIABLE;
}

std::optional<itp_aigt::litt> imct::query(std::size_t k)
{
  PRECONDITION(k >= 1);
  queries++;

  cadical_itpt solver{message_handler};
  const bmc_mapt bmc_map{netlist, k + 1, solver};

  // The gates only; the constraints are added below.
  unwind_optionst options;
  options.add_initial_state = false;
  options.add_constraints = false;
  options.add_transition_constraints = false;

  // A: timeframe 0, and the latches of timeframe 1
  solver.set_partition(cadical_itpt::partitiont::A);
  ::unwind(netlist, bmc_map, message, solver, options, 0);
  solver.l_set_to(encode_reach(bmc_map, solver), true);
  solver.l_set_to(conjunction(netlist.constraints, bmc_map, 0, solver), true);
  solver.l_set_to(conjunction(netlist.transition, bmc_map, 0, solver), true);

  // B: timeframes 1 to k, with the property failing in one of them
  solver.set_partition(cadical_itpt::partitiont::B);
  for(std::size_t t = 1; t <= k; t++)
    ::unwind(netlist, bmc_map, message, solver, options, t);

  bvt bad;
  literalt prefix = const_literal(true);
  for(std::size_t t = 1; t <= k; t++)
  {
    prefix =
      solver.land(prefix, conjunction(netlist.constraints, bmc_map, t, solver));
    bad.push_back(solver.land(prefix, !bmc_map.translate(t, prop_lit)));
    prefix =
      solver.land(prefix, conjunction(netlist.transition, bmc_map, t, solver));
  }
  solver.lcnf(bad);

  if(solver.prop_solve() == propt::resultt::P_SATISFIABLE)
    return {};

  itp_aigt itp_aig;
  auto itp = solver.interpolant(itp_aig);

  // The shared variables are the latches of timeframe 1.
  std::unordered_map<unsigned, unsigned> var_to_node;
  for(auto node : latch_nodes)
    var_to_node[bmc_map.get(1, node).var_no()] = node;

  return reach_aig.copy(
    itp_aig,
    itp,
    [this, &var_to_node](unsigned var)
    {
      auto entry = var_to_node.find(var);
      INVARIANT(
        entry != var_to_node.end(),
        "interpolant variables must be latches of timeframe 1");
      return reach_aig.leaf(entry->second);
    });
}

bool imct::is_contained(itp_aigt::litt J)
{
  if(J == itp_aigt::const_false)
    return true;

  satcheckt solver{message_handler};
  const bmc_mapt bmc_map{netlist, 1, solver};

  // the gates, for the initial state predicate
  unwind_optionst options;
  options.add_initial_state = false;
  options.add_constraints = false;
  options.add_transition_constraints = false;
  ::unwind(netlist, bmc_map, message, solver, options);

  auto leaf_literal = [&bmc_map](unsigned node)
  { return bmc_map.get(0, node); };

  // J ∧ ¬R
  solver.l_set_to(reach_aig.encode(J, solver, leaf_literal), true);
  solver.l_set_to(encode_reach(bmc_map, solver), false);

  return solver.prop_solve() == propt::resultt::P_UNSATISFIABLE;
}

// Lean model, in lean/interpolation/Interpolation:
//   Impl/Imc.lean: Reach, QueryA, badLoop, QueryB, ItpAnswer, QuerySat,
//     InitialOk, Contained, Iterates, ProvedRun, TraceQuery
// Lean theorems:
//   Proof/Imc.lean: safe_of_proved, counterexample_of_initial_bad,
//     counterexample_of_querySat, trace_of_querySat, badLoop_snd
//   Sanity.lean: excl_is_needed
resultt imct::operator()(std::optional<std::size_t> max_k)
{
  if(initial_state_is_bad())
    return {resultt::outcomet::REFUTED, 1};

  for(std::size_t k = 1; !max_k.has_value() || k <= *max_k; k++)
  {
    message.status() << "Interpolation with bound " << k << messaget::eom;

    reach_aig = itp_aigt{};
    reach.clear();

    while(true)
    {
      auto J = query(k);

      if(!J.has_value())
      {
        if(reach.empty())
          return {resultt::outcomet::REFUTED, k + 1};
        else
          break; // spurious, increase the bound
      }

      message.statistics() << "Interpolant with " << reach_aig.cone_size(*J)
                           << " AND nodes" << messaget::eom;

      if(is_contained(*J))
      {
        message.statistics() << "Fixpoint after " << reach.size() + 1
                             << " iteration(s) with bound " << k << ", "
                             << queries << " SAT queries" << messaget::eom;
        return {resultt::outcomet::PROVED};
      }

      reach.push_back(*J);
    }
  }

  return {resultt::outcomet::INCONCLUSIVE};
}

std::optional<trans_tracet>
imct::counterexample(std::size_t max_states, const namespacet &ns)
{
  // The shortest counterexample, using the semantics of the query:
  // the constraints hold up to the state in which the property fails.
  for(std::size_t n = 1; n <= max_states; n++)
  {
    satcheckt solver{message_handler};
    const bmc_mapt bmc_map{netlist, n, solver};

    unwind_optionst options;
    options.add_constraints = false;
    options.add_transition_constraints = false;
    ::unwind(netlist, bmc_map, message, solver, options);

    for(std::size_t t = 0; t < n; t++)
    {
      solver.l_set_to(
        conjunction(netlist.constraints, bmc_map, t, solver), true);
      if(t + 1 < n)
      {
        solver.l_set_to(
          conjunction(netlist.transition, bmc_map, t, solver), true);
      }
    }

    bvt prop_bv;
    for(std::size_t t = 0; t < n; t++)
      prop_bv.push_back(bmc_map.translate(t, prop_lit));

    solver.l_set_to(prop_bv.back(), false);

    if(solver.prop_solve() == propt::resultt::P_SATISFIABLE)
      return compute_trans_trace(prop_bv, bmc_map, solver, ns);
  }

  return {};
}
} // namespace

static void
apply_result(ebmc_propertiest::propertyt &property, resultt::outcomet outcome)
{
  constexpr auto engine = "interpolation";

  // For exists-path properties (cover), the normalized expression is
  // the dual safety property.
  switch(outcome)
  {
  case resultt::outcomet::PROVED:
    if(property.is_exists_path())
      property.refuted(engine);
    else
      property.proved(engine);
    break;
  case resultt::outcomet::REFUTED:
    if(property.is_exists_path())
      property.proved(engine);
    else
      property.refuted(engine);
    break;
  case resultt::outcomet::INCONCLUSIVE:
    property.inconclusive();
    break;
  }
}

#endif // HAVE_CADICAL

property_checker_resultt interpolation_engine(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
#ifndef HAVE_CADICAL
  (void)cmdline;
  (void)transition_system;
  (void)properties;
  (void)message_handler;
  throw ebmc_errort() << "interpolation requires CaDiCaL";
#else
  messaget message{message_handler};

  if(!properties.has_unfinished_property())
    return property_checker_resultt{properties};

  if(cmdline.isset("liveness-to-safety"))
    liveness_to_safety(transition_system, properties);

  for(auto &property : properties.properties)
  {
    if(
      property.is_assumed() &&
      !interpolation_supports_property(property.normalized_expr))
    {
      message.error() << "assumption " << property.name
                      << " not supported by interpolation engine (only "
                         "invariant assumptions)"
                      << messaget::eom;
      return property_checker_resultt::error();
    }
  }

  std::optional<std::size_t> max_k;
  if(cmdline.isset("bound"))
  {
    max_k = string2optional_size_t(cmdline.get_value("bound"));
    if(!max_k.has_value())
      throw ebmc_errort() << "failed to parse bound";
  }

  message.progress() << "Creating netlist for interpolation" << messaget::eom;

  const namespacet ns(transition_system.symbol_table);

  auto netlist =
    make_netlist(transition_system, properties, cmdline, message_handler);

  message.statistics() << "Latches: " << netlist.var_map.latches.size()
                       << ", nodes: " << netlist.number_of_nodes()
                       << messaget::eom;

  // invariant assumptions become netlist constraints
  for(auto &property : properties.properties)
  {
    if(property.is_assumed())
    {
      aig_prop_constraintt aig_prop(netlist, message_handler);
      netlist.constraints.push_back(instantiate_convert(
        aig_prop,
        netlist.var_map,
        to_unary_expr(property.normalized_expr).op(),
        ns,
        message_handler));
    }
  }

  bool with_trace = trace_requested(cmdline, message_handler);

  if(with_trace && !netlist_trace_supported(netlist))
  {
    message.warning() << "interpolation cannot show a trace for a design "
                         "with variables of this type; no trace is produced"
                      << messaget::eom;
    with_trace = false;
  }

  for(auto &property : properties.properties)
  {
    if(property.is_disabled() || !property.is_unknown())
      continue;

    if(!interpolation_supports_property(property.normalized_expr))
    {
      property.failure("property not supported by interpolation engine");
      continue;
    }

    message.status() << "Checking " << property.name
                     << " with interpolation engine" << messaget::eom;

    // add the property cone to a copy of the netlist
    netlistt prop_netlist(netlist);
    aig_prop_constraintt aig_prop(prop_netlist, message_handler);
    literalt prop_lit = instantiate_convert(
      aig_prop,
      prop_netlist.var_map,
      to_unary_expr(property.normalized_expr).op(),
      ns,
      message_handler);

    imct imc{prop_netlist, prop_lit, message_handler};
    auto result = imc(max_k);

    if(result.outcome == resultt::outcomet::REFUTED && with_trace)
    {
      auto trace = imc.counterexample(result.max_states, ns);
      if(!trace.has_value())
      {
        property.failure("interpolation counterexample cannot be reproduced");
        continue;
      }
      property.witness_trace = std::move(trace);
    }

    apply_result(property, result.outcome);
  }

  return property_checker_resultt{properties};
#endif
}
