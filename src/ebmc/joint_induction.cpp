/*******************************************************************\

Module: Joint Induction

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Joint k-induction (experimental)

#include "joint_induction.h"

#include <util/string2int.h>

#include <solvers/prop/prop_conv_solver.h>
#include <solvers/stack_decision_procedure.h>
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
          Both queries also have the transition constraint of timeframe
          k (cf. unwind), i.e., they are about paths whose state in
          timeframe k has a successor. A counterexample is an infinite
          path, and thus has that successor.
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
    std::size_t _k,
    bool _cone_of_influence,
    const transition_systemt &_transition_system,
    ebmc_propertiest &_properties,
    const ebmc_solver_factoryt &_solver_factory,
    message_handlert &_message_handler)
    : k(_k),
      cone_of_influence(_cone_of_influence),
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

  /// Run the joint induction step for the given properties. Properties
  /// that are proved are marked as such, the others are marked as
  /// inconclusive.
  void induction_step(clustert);

  /// The same, for decision procedures that do not support solving
  /// under assumptions. The design is unwound in each iteration.
  void induction_step_non_incremental(clustert);

  /// The transition system for the step, reduced to the cone of
  /// influence if asked to do so.
  transt step_trans(
    const clustert &,
    const std::vector<const propertyt *> &assumptions);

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
  std::size_t k,
  bool cone_of_influence,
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
    k,
    cone_of_influence,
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

  return joint_induction(
    k,
    cmdline.isset("coi"),
    transition_system,
    properties,
    solver_factory,
    message_handler);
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

  // do induction step
  if(!cluster.empty())
    induction_step(std::move(cluster));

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
  message.status() << "Induction Base" << messaget::eom;

  auto result = bmc(
    k,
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

Function: joint_inductiont::step_trans

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

transt joint_inductiont::step_trans(
  const clustert &S,
  const std::vector<const propertyt *> &assumptions)
{
  if(!cone_of_influence)
    return transition_system.trans_expr;

  exprt::operandst seeds;
  for(auto p : S)
    seeds.push_back(p->normalized_expr);
  for(auto p : assumptions)
    seeds.push_back(p->normalized_expr);

  auto coi_result = ::cone_of_influence(transition_system.trans_expr, seeds);
  coi_result.report(message);
  return std::move(coi_result.trans);
}

/*******************************************************************\

Function: joint_inductiont::induction_step

  Inputs: a set of properties, all of which passed the induction base

 Outputs:

 Purpose: Joint induction step with dropping of properties that are
          not inductive together with the others.

          The step is done incrementally. The design is unwound once,
          for k+1 timeframes, without initial state. For each property
          P there is a guard g_P with the constraint g_P ==> P in
          timeframes 0, ..., k-1. The step for a set S is solved under
          the assumptions g_P for P in S, and a fresh activation literal
          for the constraint that a property of S is violated in
          timeframe k. This is the same query as solving the step for S
          with a new solver.

\*******************************************************************/

// Lean model, in lean/joint_induction/JointInduction:
//   Impl/Step.lean: inductionStep, dropped, remaining
//   Impl/Incremental.lean: IncCex, IncOracle (the incremental query)
// Lean theorems:
//   Proof/Step.lean: inductionStep_unsat, inductionStep_partition,
//     dropped_ne_nil
//   Proof/Soundness.lean: joint_induction_sound, induction_step_sound
//   Proof/Incremental.lean: incCex_iff, inductionStep_ofInc_eq,
//     incremental_step_sound
void joint_inductiont::induction_step(clustert S)
{
  message.status() << "Joint Induction Step" << messaget::eom;

  const std::size_t no_timeframes = k + 1;
  const namespacet ns(transition_system.symbol_table);

  auto solver_wrapper = solver_factory(ns, message.get_message_handler());

  // We solve under assumptions with the propositional solvers only.
  auto prop_conv_solver =
    dynamic_cast<prop_conv_solvert *>(&solver_wrapper.decision_procedure());

  if(prop_conv_solver == nullptr)
  {
    induction_step_non_incremental(std::move(S));
    return;
  }

  stack_decision_proceduret &solver = *prop_conv_solver;

  const auto assumptions = step_assumptions();
  const auto trans_expr = step_trans(S, assumptions);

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

  // The guards, and the handles for timeframe k.
  // Handles are frozen, and can thus be used after the solver
  // has been called.
  std::unordered_map<const propertyt *, exprt> guards, handles_k;

  for(auto p : S)
  {
    // g_P ==> P in timeframes 0, ..., k-1
    auto guard = solver.handle(symbol_exprt{
      "joint_induction::guard::" + std::to_string(p->number), bool_typet{}});

    for(std::size_t c = 0; c + 1 < no_timeframes; c++)
    {
      solver.set_to_true(
        implies_exprt{guard, instantiate(invariant(*p), c, no_timeframes)});
    }

    guards.emplace(p, guard);
    handles_k.emplace(
      p,
      solver.handle(
        instantiate(invariant(*p), no_timeframes - 1, no_timeframes)));
  }

  std::size_t iteration = 0;

  // S only shrinks, hence this terminates after at most |S|+1 iterations.
  while(!S.empty())
  {
    iteration++;

    message.status() << "Iteration " << iteration << ": " << S.size()
                     << " properties" << messaget::eom;

    // a ==> at least one property of S is violated in timeframe k.
    // The activation literal a is assumed in this iteration only.
    exprt::operandst disjuncts;
    for(auto p : S)
      disjuncts.push_back(not_exprt{handles_k.at(p)});

    auto activation = solver.handle(symbol_exprt{
      "joint_induction::activation::" + std::to_string(iteration),
      bool_typet{}});

    solver.set_to_true(implies_exprt{activation, disjunction(disjuncts)});

    // Assume the properties of S in timeframes 0, ..., k-1.
    std::vector<exprt> solver_assumptions{activation};
    for(auto p : S)
      solver_assumptions.push_back(guards.at(p));

    solver.push(solver_assumptions);
    auto dec_result = solver();

    switch(dec_result)
    {
    case decision_proceduret::resultt::D_UNSATISFIABLE:
      solver.pop();
      message.result() << "UNSAT: joint inductive proof successful for "
                       << S.size() << " properties" << messaget::eom;
      {
        auto engine = "joint-" + std::to_string(k) + "-induction";
        for(auto p : S)
          p->proved(engine);
      }
      return;

    case decision_proceduret::resultt::D_SATISFIABLE:
    {
      // Drop the properties that are violated in time frame k,
      // as they are not inductive together with the others.
      // The other properties remain, and the step is repeated for them.
      clustert remaining;
      std::size_t dropped = 0;

      for(auto p : S)
      {
        if(solver.get(handles_k.at(p)).is_false())
        {
          p->inconclusive();
          dropped++;
        }
        else
          remaining.push_back(p);
      }

      solver.pop();

      message.result() << "SAT: inductive step failed, dropping " << dropped
                       << " properties" << messaget::eom;

      // If we can't tell which property is violated, give up on all of them.
      if(dropped == 0)
      {
        for(auto p : remaining)
          p->inconclusive();
        return;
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
}

/*******************************************************************\

Function: joint_inductiont::induction_step_non_incremental

  Inputs: a set of properties, all of which passed the induction base

 Outputs:

 Purpose: Joint induction step with dropping of properties that are
          not inductive together with the others, for decision
          procedures that do not support solving under assumptions.
          The design is unwound again in each iteration.

\*******************************************************************/

void joint_inductiont::induction_step_non_incremental(clustert S)
{
  const std::size_t no_timeframes = k + 1;
  const namespacet ns(transition_system.symbol_table);

  std::size_t iteration = 0;

  // S only shrinks, hence this terminates after at most |S|+1 iterations.
  while(!S.empty())
  {
    iteration++;

    message.status() << "Iteration " << iteration << ": " << S.size()
                     << " properties" << messaget::eom;

    auto solver_wrapper = solver_factory(ns, message.get_message_handler());
    auto &solver = solver_wrapper.decision_procedure();

    const auto assumptions = step_assumptions();

    const auto trans_expr = step_trans(S, assumptions);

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
      return;

    case decision_proceduret::resultt::D_SATISFIABLE:
    {
      // Drop the properties that are violated in time frame k,
      // as they are not inductive together with the others.
      // The other properties remain, and the step is repeated for them.
      clustert remaining;
      std::size_t dropped = 0;

      for(std::size_t i = 0; i < S.size(); i++)
      {
        if(solver.get(handles[i]).is_false())
        {
          S[i]->inconclusive();
          dropped++;
        }
        else
          remaining.push_back(S[i]);
      }

      message.result() << "SAT: inductive step failed, dropping " << dropped
                       << " properties" << messaget::eom;

      // If we can't tell which property is violated, give up on all of them.
      if(dropped == 0)
      {
        for(auto p : remaining)
          p->inconclusive();
        return;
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
}
