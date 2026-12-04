/*******************************************************************\

Module: Joint Induction

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Joint k-induction (experimental)

#include "joint_induction.h"

#include <util/string2int.h>

#include <temporal-logic/temporal_logic.h>
#include <trans-word-level/cone_of_influence.h>
#include <trans-word-level/instantiate_word_level.h>
#include <trans-word-level/unwind.h>

#include "bmc.h"
#include "ebmc_error.h"
#include "ebmc_solver_factory.h"
#include "instrument_past.h"

#include <set>
#include <unordered_map>

/*******************************************************************\

   Class: joint_inductiont

 Purpose: Joint k-induction. The soundness argument is as follows.

          A set S of properties is proved if
          (1) each property in S holds in the first k+1 timeframes
              starting from an initial state (induction base), and
          (2) there is no path of k+1 timeframes, without initial state
              constraint, that satisfies all properties in S in the first
              k timeframes, and violates one of them in timeframe k
              (joint induction step).
          The step is always checked for exactly the set S that is
          reported as proved, and every property in S passed the base
          case. The heuristics that drop properties from S only decide
          which properties are removed from S, and thus cannot affect
          soundness.

          Properties that are refuted are never used as assumptions
          in the step.

          The assumptions of the step are the user-given assumptions
          and the properties that are proved (without bound) already.

\*******************************************************************/

class joint_inductiont
{
public:
  joint_inductiont(
    const joint_induction_optionst &_options,
    const transition_systemt &_transition_system,
    ebmc_propertiest &_properties,
    const ebmc_solver_factoryt &_solver_factory,
    message_handlert &_message_handler)
    : k(_options.k),
      cone_of_influence(_options.cone_of_influence),
      transition_system(_transition_system),
      properties(_properties),
      solver_factory(_solver_factory),
      message(_message_handler)
  {
  }

  void operator()();

  static bool
  have_supported_property(const ebmc_propertiest::propertiest &properties)
  {
    for(auto &p : properties)
      if(supported(p))
        return true;
    return false;
  }

protected:
  const std::size_t k;
  const bool cone_of_influence;
  const transition_systemt &transition_system;
  ebmc_propertiest &properties;
  const ebmc_solver_factoryt &solver_factory;
  messaget message;

  using propertyt = ebmc_propertiest::propertyt;

  /// A set of properties that is checked together
  using clustert = std::vector<propertyt *>;

  void induction_base();

  /// Partition the properties into clusters of properties that
  /// depend on common state.
  std::vector<clustert> compute_clusters(clustert) const;

  /// Run the joint induction step for the given cluster. Properties of the
  /// cluster that are proved are marked as such. The properties that
  /// are not inductive together with the others are returned.
  [[nodiscard]] clustert induction_step(clustert);

  /// The properties of the form AG p, where p has no temporal operator,
  /// that hold on all reachable states, and can thus be assumed.
  /// These are the assumptions given by the user, and the properties
  /// proved (without bound) so far.
  std::vector<const propertyt *> step_assumptions() const;

  /// Identifiers of the properties checked by this engine
  std::set<std::size_t> candidates;

  /// Is the property of the form AG p, where p has no temporal operator?
  /// Properties that require a witness (e.g., cover) are not supported.
  static bool supported(const propertyt &p)
  {
    if(p.is_exists_path())
      return false;

    auto &expr = p.normalized_expr;
    if(expr.id() == ID_sva_always || expr.id() == ID_AG || expr.id() == ID_G)
    {
      auto &op = to_unary_expr(expr).op();
      return !has_temporal_operator(op);
    }
    else
      return false;
  }

  static const exprt &invariant(const propertyt &p)
  {
    return to_unary_expr(p.normalized_expr).op();
  }
};

/*******************************************************************\

Function: joint_induction

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

property_checker_resultt joint_induction(
  const joint_induction_optionst &options,
  const transition_systemt &transition_system,
  const ebmc_propertiest &properties,
  const ebmc_solver_factoryt &solver_factory,
  message_handlert &message_handler)
{
  // copy
  auto properties_copy = properties;

  // Are there any properties suitable for joint induction?
  // Fail early if not.
  if(!joint_inductiont::have_supported_property(properties.properties))
  {
    for(auto &property : properties_copy.properties)
    {
      if(
        !property.is_assumed() && !property.is_disabled() &&
        !property.is_proved())
      {
        property.unsupported("unsupported by joint-induction");
      }
    }
    return property_checker_resultt{properties_copy};
  }

  joint_inductiont(
    options,
    transition_system,
    properties_copy,
    solver_factory,
    message_handler)();

  return property_checker_resultt{properties_copy};
}

/*******************************************************************\

Function: joint_induction

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

property_checker_resultt joint_induction(
  const cmdlinet &cmdline,
  const transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  messaget message(message_handler);

  message.warning() << "--joint-induction is experimental" << messaget::eom;

  std::size_t k = [&cmdline, &message]() -> std::size_t
  {
    if(!cmdline.isset("bound"))
    {
      message.warning() << "using 1-induction" << messaget::eom;
      return 1;
    }
    else
      return unsafe_string2unsigned(cmdline.get_value("bound"));
  }();

  if(properties.properties.empty())
    throw ebmc_errort() << "no properties";

  if(!joint_inductiont::have_supported_property(properties.properties))
  {
    throw ebmc_errort() << "there is no property suitable for joint induction";
  }

  auto solver_factory = ebmc_solver_factory(cmdline);

  joint_induction_optionst options;
  options.k = k;
  options.cone_of_influence = cmdline.isset("coi");

  return joint_induction(
    options, transition_system, properties, solver_factory, message_handler);
}

/*******************************************************************\

Function: joint_inductiont::operator()

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void joint_inductiont::operator()()
{
  // check that $past is not present
  PRECONDITION(!has_past(transition_system, properties));

  // Unsupported assumption? Mark as such.
  bool assumption_unsupported = false;
  for(auto &property : properties.properties)
  {
    if(property.is_assumed() && !supported(property))
    {
      assumption_unsupported = true;
      property.unsupported("unsupported by joint-induction");
    }
  }

  // Select the properties to check. Properties that are refuted,
  // proved, disabled, etc. already are disregarded.
  for(auto &property : properties.properties)
  {
    if(property.is_unknown())
    {
      if(supported(property))
        candidates.insert(property.number);
      else
        property.unsupported("unsupported by joint-induction");
    }
  }

  // do induction base
  induction_base();

  // Properties that failed the base case are refuted, and must not be
  // part of the step. Properties that passed the base case are checked
  // in the step.
  clustert cluster;

  for(auto &property : properties.properties)
  {
    if(
      candidates.count(property.number) != 0 && property.is_proved_with_bound())
    {
      cluster.push_back(&property);
    }
  }

  // Do the induction step, one cluster at a time.
  auto clusters = compute_clusters(std::move(cluster));

  // The properties of each cluster that are not inductive (yet)
  std::vector<clustert> not_inductive(clusters.size());

  // The number of properties proved when the cluster was last checked
  std::vector<std::size_t> last_checked(clusters.size(), 0);

  std::size_t no_proved = 0;
  bool first_pass = true;
  bool progress = true;

  // Properties proved for one cluster can help another cluster, and
  // can also help the properties that were dropped earlier. We thus
  // repeat the step for the properties that were dropped, until no further
  // property is proved.
  while(progress)
  {
    progress = false;

    for(std::size_t i = 0; i < clusters.size(); i++)
    {
      auto S = first_pass ? clusters[i] : not_inductive[i];

      if(S.empty() || (!first_pass && last_checked[i] == no_proved))
        continue;

      message.status() << "Cluster " << i + 1 << " of " << clusters.size()
                       << ':';
      for(auto p : S)
        message.status() << ' ' << p->identifier;
      message.status() << messaget::eom;

      last_checked[i] = no_proved;
      auto size_before = S.size();
      not_inductive[i] = induction_step(std::move(S));
      auto newly_proved = size_before - not_inductive[i].size();

      if(newly_proved != 0)
      {
        no_proved += newly_proved;
        progress = true;
      }
    }

    first_pass = false;
  }

  // The properties that are not inductive are inconclusive.
  for(auto &dropped : not_inductive)
    for(auto p : dropped)
      p->inconclusive();

  // Any refuted properties are really inconclusive if there are
  // unsupported assumptions, as the assumption might have
  // proven the property.
  if(assumption_unsupported)
  {
    for(auto &property : properties.properties)
    {
      if(property.is_refuted())
        property.inconclusive();
    }
  }
}

/*******************************************************************\

Function: joint_inductiont::induction_base

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void joint_inductiont::induction_base()
{
  // The base case up to bound k + extra_depth implies the base case for k.
  // This is a heuristic: properties that are false, but have no
  // counterexample of length k, are refuted here, and are thus not
  // dropped from the step later. It does not affect soundness.
  const std::size_t extra_depth = 4;
  const std::size_t base_bound = k + extra_depth;

  message.status() << "Induction Base, bound " << base_bound << messaget::eom;

  auto result = bmc(
    base_bound,
    false, // convert_only
    false, // bmc_with_assumptions
    cone_of_influence,
    transition_system,
    properties,
    solver_factory,
    message.get_message_handler());

  properties.properties = std::move(result.properties);
}

/*******************************************************************\

Function: joint_inductiont::compute_clusters

  Inputs: the properties that are checked

 Outputs: a partition of the properties

 Purpose: Two properties are in the same cluster if their cones of
          influence share a variable that is defined by the design.
          The clusters are the connected components of this relation.
          Inputs do not connect properties.

          The clustering is only a heuristic to keep the sets that are
          checked together small, and has no influence on soundness:
          the step for a cluster is done on the full transition system
          (or a cone of influence of it), and every cluster is checked
          against all the assumptions.

\*******************************************************************/

std::vector<joint_inductiont::clustert>
joint_inductiont::compute_clusters(clustert all) const
{
  if(all.size() <= 1)
  {
    // a single cluster
    std::vector<clustert> result;
    result.push_back(std::move(all));
    return result;
  }

  exprt::operandst seeds;
  for(auto p : all)
    seeds.push_back(p->normalized_expr);

  const auto cones =
    cone_of_influence_variables(transition_system.trans_expr, seeds);

  // union-find over the properties
  std::vector<std::size_t> parent(all.size());
  for(std::size_t i = 0; i < parent.size(); i++)
    parent[i] = i;

  auto find = [&parent](std::size_t i)
  {
    while(parent[i] != i)
    {
      parent[i] = parent[parent[i]];
      i = parent[i];
    }
    return i;
  };

  std::unordered_map<irep_idt, std::size_t> first_user;

  for(std::size_t i = 0; i < all.size(); i++)
  {
    for(auto &variable : cones[i])
    {
      auto insertion = first_user.emplace(variable, i);
      if(!insertion.second)
      {
        auto a = find(i), b = find(insertion.first->second);
        // keep the smaller index as the root,
        // to order the clusters by their first property
        if(a < b)
          parent[b] = a;
        else
          parent[a] = b;
      }
    }
  }

  std::vector<clustert> result;
  std::unordered_map<std::size_t, std::size_t> root_to_cluster;

  for(std::size_t i = 0; i < all.size(); i++)
  {
    auto insertion = root_to_cluster.emplace(find(i), result.size());
    if(insertion.second)
      result.emplace_back();
    result[insertion.first->second].push_back(all[i]);
  }

  return result;
}

/*******************************************************************\

Function: joint_inductiont::step_assumptions

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::vector<const joint_inductiont::propertyt *>
joint_inductiont::step_assumptions() const
{
  std::vector<const propertyt *> result;

  for(auto &property : properties.properties)
  {
    // Assumptions given by the user.
    // Properties proved without bound hold on all reachable states.
    // Beware that PROVED_WITH_BOUND does not qualify, and that
    // a proved cover property says the opposite.
    if(property.is_assumed() || property.is_proved())
    {
      if(supported(property))
        result.push_back(&property);
    }
  }

  return result;
}

/*******************************************************************\

Function: joint_inductiont::induction_step

  Inputs: a set of properties, all of which passed the induction base

 Outputs:

 Purpose: Joint induction step with dropping of properties that are
          not inductive together with the others.

\*******************************************************************/

joint_inductiont::clustert joint_inductiont::induction_step(clustert S)
{
  const std::size_t no_timeframes = k + 1;
  const namespacet ns(transition_system.symbol_table);

  message.status() << "Joint Induction Step" << messaget::eom;

  std::size_t iteration = 0;
  clustert dropped;

  // S only shrinks, hence this terminates after at most |S|+1 iterations.
  // TODO: Each iteration unwinds the design again. When the counterexamples
  // to induction violate one property at a time (e.g., c != 200, c != 201,
  // ...), this means one unwinding per property. Unwind once instead, and
  // enable the assumptions and the frame-k obligations of the properties
  // in S using guard literals passed as solver assumptions, where the
  // decision procedure supports them.
  while(!S.empty())
  {
    iteration++;

    message.status() << "Iteration " << iteration << ": " << S.size()
                     << " properties" << messaget::eom;

    auto solver_wrapper = solver_factory(ns, message.get_message_handler());
    auto &solver = solver_wrapper.decision_procedure();

    const auto assumptions = step_assumptions();

    // Reduce the transition system to the cone of influence
    // of the properties and the assumptions, if asked to do so.
    const auto trans_expr = [&]() -> transt
    {
      if(!cone_of_influence)
        return transition_system.trans_expr;

      exprt::operandst seeds;
      for(auto p : S)
        seeds.push_back(p->normalized_expr);
      for(auto p : assumptions)
        seeds.push_back(p->normalized_expr);

      auto coi_result =
        ::cone_of_influence(transition_system.trans_expr, seeds);
      coi_result.report(message);
      return std::move(coi_result.trans);
    }();

    // *no* initial state
    word_level_unwind_optionst unwind_options;
    unwind_options.add_initial_state = false;
    unwind(
      trans_expr,
      message.get_message_handler(),
      solver,
      no_timeframes,
      ns,
      unwind_options);

    // The assumptions hold in all timeframes.
    for(auto p : assumptions)
      for(std::size_t c = 0; c < no_timeframes; c++)
        solver.set_to_true(instantiate(invariant(*p), c, no_timeframes));

    // All properties of S: time frames 0,...,k-1
    for(auto p : S)
      for(std::size_t c = 0; c + 1 < no_timeframes; c++)
        solver.set_to_true(instantiate(invariant(*p), c, no_timeframes));

    // At least one property of S is violated in time frame k.
    exprt::operandst handles, disjuncts;
    for(auto p : S)
    {
      auto h = solver.handle(
        instantiate(invariant(*p), no_timeframes - 1, no_timeframes));
      handles.push_back(h);
      disjuncts.push_back(not_exprt{h});
    }

    solver.set_to_true(disjunction(disjuncts));

    switch(solver())
    {
    case decision_proceduret::resultt::D_UNSATISFIABLE:
      message.result() << "UNSAT: joint inductive proof successful for "
                       << S.size() << " properties" << messaget::eom;
      {
        auto engine = "joint-" + std::to_string(k) + "-induction";
        for(auto p : S)
          p->proved(engine);
      }
      return dropped;

    case decision_proceduret::resultt::D_SATISFIABLE:
    {
      // Drop the properties that are violated in time frame k,
      // as they are not inductive together with the others.
      // The other properties remain, and the step is repeated for them.
      clustert remaining;
      const auto no_dropped_before = dropped.size();

      for(std::size_t i = 0; i < S.size(); i++)
      {
        if(solver.get(handles[i]).is_false())
          dropped.push_back(S[i]);
        else
          remaining.push_back(S[i]);
      }

      message.result() << "SAT: inductive step failed, dropping "
                       << dropped.size() - no_dropped_before << " properties"
                       << messaget::eom;

      // If we can't tell which property is violated, give up on all of them.
      if(dropped.size() == no_dropped_before)
      {
        dropped.insert(dropped.end(), remaining.begin(), remaining.end());
        return dropped;
      }

      S = std::move(remaining);
    }
    break;

    case decision_proceduret::resultt::D_ERROR:
      throw ebmc_errort() << "Error from decision procedure";

    default:
      throw ebmc_errort() << "Unexpected result from decision procedure";
    }
  }

  return dropped;
}
