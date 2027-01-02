/*******************************************************************\

Module: BDD Engine

Author: Daniel Kroening, daniel.kroening@inf.ethz.ch

\*******************************************************************/

#include "bdd_engine.h"

#include <util/expr_util.h>
#include <util/format_expr.h>
#include <util/std_expr.h>

#include <ebmc/liveness_to_safety.h>
#include <ebmc/transition_system.h>
#include <solvers/bdd/miniBDD/miniBDD.h>
#include <solvers/prop/literal_expr.h>
#include <solvers/sat/satcheck.h>
#include <temporal-logic/ctl.h>
#include <temporal-logic/ltl.h>
#include <temporal-logic/sva_to_ltl.h>
#include <temporal-logic/temporal_logic.h>
#include <trans-netlist/aig_prop.h>
#include <trans-netlist/instantiate_netlist.h>
#include <trans-netlist/trans_trace_netlist.h>
#include <trans-netlist/unwind_netlist.h>

#include "bdd_model_checker.h"
#include "netlist.h"

#include <algorithm>
#include <functional>
#include <iostream>
#include <map>
#include <set>

/*******************************************************************\

   Class: bdd_enginet

 Purpose:

\*******************************************************************/

class bdd_enginet
{
public:
  bdd_enginet(
    const cmdlinet &_cmdline,
    transition_systemt &_transition_system,
    ebmc_propertiest &_properties,
    message_handlert &_message_handler)
    : cmdline(_cmdline),
      transition_system(_transition_system),
      properties(_properties),
      message(_message_handler),
      ns(transition_system.symbol_table)
  {
  }

  property_checker_resultt operator()();

protected:
  using propertiest = ebmc_propertiest;
  using propertyt = ebmc_propertiest::propertyt;
  const cmdlinet &cmdline;
  transition_systemt &transition_system;
  propertiest &properties;
  messaget message;
  const namespacet ns;
  netlistt netlist;

  static std::optional<exprt> property_supported(const exprt &);

  // a conjunction that contains F G p
  static bool is_FGp_conjunction(const exprt &);

  // Maps F G p, or a conjunction of F G p and CTL-expressible LTL,
  // to an expression that FGp_conjunction() accepts, if possible.
  static std::optional<exprt> LTL_with_FG(exprt);

  // Can this assumption be added to the transition relation? The BDD
  // engine only supports assumptions of the form "always p" with a state
  // predicate p (no nested temporal operators).
  static bool assumption_supported(const exprt &);

  // the Manager must appear before any BDDs
  // to do the cleanup in the right order
  mini_bdd_mgrt mgr;
  
  typedef mini_bddt BDD;
  
  struct atomic_propositiont
  {
    literalt l;
    BDD bdd;
  };

  typedef std::map<exprt, atomic_propositiont> atomic_propositionst;
  atomic_propositionst atomic_propositions;

  std::vector<BDD> initial_BDDs;

  // The literals of the 'always p' assumptions that build_BDDs adds to
  // the in-state constraints of the transition relation
  std::vector<literalt> assumption_literals;

  bdd_transition_relationt transition_relation;

  class vart
  {
  public:
    bool is_input;
    bool is_choice;
    BDD current_bdd, next_bdd;
    literalt current_aig;
  };
  
  // this is our BDD variable ordering
  class ordering
  {
  public:
    bool operator()(const bv_varidt &a, const bv_varidt &b) const
    {
      if(a.bit_nr==b.bit_nr) return a.id<b.id;
      return a.bit_nr<b.bit_nr;
    }
  };
  
  typedef std::map<bv_varidt, vart, ordering> varst;
  varst vars;
  
  void allocate_vars(const var_mapt &);
  void build_BDDs();
  
  inline BDD aig2bdd(
    literalt l,
    const std::vector<BDD> &BDDs) const
  {
    if(l.is_true()) return mgr.True();
    if(l.is_false()) return mgr.False();
    assert(l.var_no()<BDDs.size());
    BDD result=BDDs[l.var_no()];
    assert(result.is_initialized());
    if(l.sign()) result=!result;
    return result;
  }

  // Returns false if an atomic proposition cannot be converted.
  bool get_atomic_propositions(const exprt &);
  void check_property(propertyt &);

  // a trace of the given number of timeframes that ends in a state
  // that violates the state predicate p
  void compute_counterexample(
    propertyt &,
    const exprt &p,
    unsigned number_of_timeframes);

  // AG p_1 & ... & AG p_n is AG (p_1 & ... & p_n)
  static exprt AGp_conjunction_to_AGp(exprt);

  // Is the verdict for this CTL formula only correct if no reachable
  // state is a dead end (a state without successor)? This holds if the
  // formula contains EF, EU, AU, AG, AR or ER, except for a top-level
  // AG p, which check_AGp handles by backward reachability.
  static bool needs_left_total(const exprt &);

  // Mark the properties for which needs_left_total holds as failed
  // if a dead end is reachable from an initial state.
  void reject_dead_ends(const std::vector<propertyt *> &);

  /// the choices that the atomic propositions in \p expr read
  std::set<std::size_t>
  choices_read(const exprt &, const bdd_model_checkert &) const;

  void check_AGp(propertyt &);
  void check_CTL(propertyt &);
  void check_FGp_conjunction(propertyt &);
  void check_states(propertyt &, const BDD &);
  BDD CTL(const exprt &, bdd_model_checkert &);
  BDD FGp(const F_exprt &, bdd_model_checkert &);
  BDD FGp_conjunction(const exprt &, bdd_model_checkert &);
};

/*******************************************************************\

Function: is_boolean_connective

  Inputs: an expression

 Outputs: true iff bdd_enginet::CTL evaluates the expression by
          combining the BDDs of its operands

 Purpose: Any other expression is an atomic proposition, which is
          converted into an AIG node of the netlist. This must match
          the cases in bdd_enginet::CTL.

\*******************************************************************/

static bool is_boolean_connective(const exprt &expr)
{
  const auto &id = expr.id();

  if(
    id == ID_not || id == ID_and || id == ID_or || id == ID_implies ||
    id == ID_xor || id == ID_xnor || id == ID_nand || id == ID_nor ||
    id == ID_cond)
  {
    return true;
  }
  else if(id == ID_equal || id == ID_notequal)
  {
    return to_binary_expr(expr).lhs().type().id() == ID_bool;
  }
  else if(id == ID_if)
  {
    return expr.type().id() == ID_bool;
  }
  else
    return false;
}

/*******************************************************************\

Function: atomic_propositions_supported

  Inputs: a CTL expression

 Outputs: true iff no atomic proposition of the expression contains a
          temporal operator

 Purpose: The netlist cannot represent a temporal operator, so an
          atomic proposition must be a state predicate. An example
          of an unsupported property is toint(AX x) = 1.

\*******************************************************************/

static bool atomic_propositions_supported(const exprt &expr)
{
  if(is_boolean_connective(expr) || is_temporal_operator(expr))
  {
    for(const auto &op : expr.operands())
      if(op.type().id() == ID_bool && !atomic_propositions_supported(op))
        return false;

    return true;
  }
  else
    return !has_temporal_operator(expr);
}

/*******************************************************************\

Function: bdd_enginet::operator()

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

property_checker_resultt bdd_enginet::operator()()
{
  try
  {
    // any properties left?
    if(!properties.has_unfinished_property())
      return property_checker_resultt{properties};

    // possibly apply liveness-to-safety
    if(cmdline.isset("liveness-to-safety"))
      liveness_to_safety(transition_system, properties);

    message.status() << "Building netlist" << messaget::eom;

    netlist = make_netlist(
      transition_system, properties, cmdline, message.get_message_handler());

    message.statistics() << "Latches: " << netlist.var_map.latches.size()
                         << ", nodes: " << netlist.number_of_nodes()
                         << messaget::eom;

    // Determine whether any assumption is unsupported by the BDD engine.
    // Such assumptions cannot be added to the transition relation, and so
    // any property that is refuted might in fact hold under the assumption.
    // We mark the assumptions as UNSUPPORTED and, below, mark refuted
    // properties as INCONCLUSIVE.
    bool assumption_unsupported = false;

    for(auto &property : properties.properties)
    {
      if(!property.is_disabled() && !property.is_assumed())
      {
        auto converted_opt = property_supported(property.normalized_expr);
        if(
          converted_opt.has_value() &&
          atomic_propositions_supported(*converted_opt) &&
          get_atomic_propositions(*converted_opt))
        {
          *converted_opt = AGp_conjunction_to_AGp(*converted_opt);
          property.normalized_expr = *converted_opt;
        }
        else
          property.failure("property not supported by BDD engine");
      }
      else if(property.is_assumed())
      {
        if(!assumption_supported(property.normalized_expr))
        {
          assumption_unsupported = true;
          property.unsupported("assumption not supported by BDD engine");
        }
      }
    }

    message.status() << "Building BDD for netlist" << messaget::eom;

    allocate_vars(netlist.var_map);
    build_BDDs();

    message.statistics() << "BDD nodes: " << mgr.number_of_nodes()
                         << messaget::eom;

    if(cmdline.isset("show-bdds"))
    {
      mgr.DumpTable(std::cout);
      std::cout << '\n';

      std::cout << "Variables:\n";
      for(const auto &[id, var] : vars)
      {
        std::cout << id << " <-> " << cubes(var.current_bdd);
        std::cout << "next(" << id << ") <-> " << cubes(var.next_bdd);
      }
      std::cout << '\n';

      std::cout << "Initial states:\n";
      for(const auto &bdd : initial_BDDs)
        std::cout << cubes(bdd) << '\n';

      std::cout << "In-state constraints:\n";
      for(const auto &bdd : transition_relation.constraint_conjuncts)
        std::cout << cubes(bdd) << '\n';

      std::cout << "Transition relation:\n";
      for(const auto &bdd : transition_relation.transition_conjuncts)
        std::cout << cubes(bdd) << '\n';

      std::cout << "Atomic propositions:\n";
      for(const auto &a : atomic_propositions)
        std::cout << '`' << format(a.first) << "':\n"
                  << cubes(a.second.bdd) << '\n';

      bdd_model_checkert model_checker(transition_relation);

      std::cout << "Properties:\n";
      for(const auto &property : properties.properties)
      {
        if(
          property.is_disabled() || property.is_assumed() ||
          property.is_failure())
        {
        }
        else
        {
          auto result =
            is_FGp_conjunction(property.normalized_expr)
              ? FGp_conjunction(property.normalized_expr, model_checker)
              : CTL(property.normalized_expr, model_checker);
          std::cout << property.name << ":\n" << cubes(result) << '\n';
        }
      }

      return property_checker_resultt::success();
    }

    if(properties.properties.empty())
    {
      message.error() << "no properties" << messaget::eom;
      return property_checker_resultt::error();
    }

    // A choice that a property reads is part of the state for that
    // property: an atomic proposition reads the value of the state at hand,
    // which is the value of the transition the path takes (NuSMV reads an
    // IVAR at position k of a path as the input of step k).  The other
    // choices stay quantified, which, e.g., EX of CTL needs.  The
    // properties are checked in groups that read the same choices.
    std::map<std::set<std::size_t>, std::vector<propertyt *>> groups;

    {
      bdd_model_checkert model_checker(transition_relation);
      for(propertyt &p : properties.properties)
        groups[choices_read(p.normalized_expr, model_checker)].push_back(&p);
    }

    const bdd_transition_relationt with_all_choices = transition_relation;

    for(const auto &[read, group] : groups)
    {
      transition_relation = with_all_choices;
      for(auto i : read)
        transition_relation.variables[i].is_choice = false;

      reject_dead_ends(group);

      for(propertyt *p : group)
        check_property(*p);
    }

    transition_relation = with_all_choices;

    // Any refuted property is really inconclusive if there are unsupported
    // assumptions, as the assumption might have proven the property.
    if(assumption_unsupported)
    {
      for(auto &property : properties.properties)
        if(property.is_refuted())
          property.inconclusive();
    }

    return property_checker_resultt{properties};
  }
  catch(const char *error_msg)
  {
    message.error() << error_msg << messaget::eom;
    return property_checker_resultt::error();
  }
  catch(int)
  {
    return property_checker_resultt::error();
  }
}

/*******************************************************************\

Function: bdd_enginet::allocate_vars

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void bdd_enginet::allocate_vars(const var_mapt &var_map)
{
  // gather variables according to variable ordering
  for(auto &it : var_map.map)
  {
    if(it.second.is_latch() ||
       it.second.is_input() ||
       it.second.is_nondet())
    {
      for(std::size_t bit_nr=0;
          bit_nr<it.second.bits.size();
          bit_nr++)
      {
        bv_varidt bv_varid{it.first, bit_nr};
        auto &var = vars[bv_varid];
        var.is_input = it.second.is_input() || it.second.is_nondet();
        var.is_choice = it.second.is_choice || it.second.is_nondet();
        var.current_aig = it.second.bits[bit_nr].current;
      }
    }
  }
  
  // now allocate BBD variables
  for(auto &it : vars)
  {
    std::string s=it.first.as_string();
    it.second.current_bdd = mgr.Var(s);
    it.second.next_bdd = mgr.Var(s + "'");
  }
}

/*******************************************************************\

Function: bdd_enginet::compute_counterexample

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Counterexample.lean: computeCex, Unwinds, FailsIn,
//     UnwindingFaithful
// Lean theorems:
//   Proof/Counterexample.lean: computeCex_sound,
//     computeCex_trace_of_refuted, check_AGp_counterexample,
//     transition_counterexample1_sat
// The unwinding asserts netlist.constraints and the 'always' assumptions
// in every timeframe, and netlist.transition in every timeframe but the
// last one.
void bdd_enginet::compute_counterexample(
  propertyt &property,
  const exprt &p,
  unsigned number_of_timeframes)
{
  message.status() << "Computing counterexample with " << number_of_timeframes
                   << " timeframe(s)" << messaget::eom;

  // The netlist literal for p. This adds nodes to the netlist, and hence
  // needs to be done before unwinding it.
  literalt p_literal;

  {
    aig_prop_constraintt aig_prop(netlist, message.get_message_handler());
    p_literal = instantiate_convert(
      aig_prop, netlist.var_map, p, ns, message.get_message_handler());
  }

  satcheckt solver{message.get_message_handler()};
  const auto bmc_map = bmc_mapt{netlist, number_of_timeframes, solver};

  // The counterexample is a finite prefix.  Its last state need not have a
  // successor, and the unwinding does not assert the transition
  // constraints at the last timeframe.
  ::unwind(netlist, bmc_map, message, solver);

  // The 'always' assumptions are in-state constraints of the BDD
  // transition relation, but not of the netlist.
  for(std::size_t t = 0; t < number_of_timeframes; t++)
    for(auto l : assumption_literals)
      solver.l_set_to_true(bmc_map.translate(t, l));

  property.timeframe_literals.clear();
  for(std::size_t t = 0; t < number_of_timeframes; t++)
    property.timeframe_literals.push_back(bmc_map.translate(t, p_literal));

  // we need the propertyt to fail in one of the timeframes
  bvt clause=property.timeframe_literals;
  for(auto & l : clause) l=!l;
  solver.lcnf(clause);
  
  propt::resultt prop_result=
    solver.prop_solve();

  switch(prop_result)
  {
  case propt::resultt::P_SATISFIABLE: break; // this is what we want
  
  case propt::resultt::P_UNSATISFIABLE:
    throw "SAT solver says UNSAT!";
  case propt::resultt::P_ERROR:
  default:
    throw "unexpected result from SAT solver";
  }

  property.witness_trace =
    compute_trans_trace(property.timeframe_literals, bmc_map, solver, ns);
}

/*******************************************************************\

Function: bdd_enginet::LTL_with_FG

  Inputs: an LTL formula

 Outputs: F G p, or a conjunction of F G p and CTL formulas, or
          nothing if the formula does not have that shape

 Purpose: F G p, with a state predicate p, is not expressible in CTL.
          This keeps any F G p conjunct as is, maps the other conjuncts
          to CTL using LTL_to_CTL, and fails if one of them cannot be
          mapped. The result is checked by check_FGp_conjunction.
          G F G p is equivalent to F G p, and is replaced by it. This
          is what a concurrent assertion of s_eventually always p
          outside of an initial block yields.

\*******************************************************************/

/// Returns F G p when given F G p or the equivalent G F G p
static std::optional<exprt> as_FGp(const exprt &expr)
{
  if(is_FGp(expr))
    return expr;

  if(expr.id() == ID_G && is_FGp(to_G_expr(expr).op()))
    return to_G_expr(expr).op();

  return {};
}

std::optional<exprt> bdd_enginet::LTL_with_FG(exprt expr)
{
  if(auto fgp = as_FGp(expr))
    return fgp;

  if(expr.id() == ID_and)
  {
    for(auto &op : expr.operands())
    {
      auto rec = as_FGp(op);
      if(!rec.has_value())
        rec = LTL_to_CTL(op);
      if(!rec.has_value())
        return {};
      op = *rec;
    }
    return expr;
  }

  return {};
}

bool bdd_enginet::is_FGp_conjunction(const exprt &expr)
{
  if(is_FGp(expr))
    return true;

  if(expr.id() != ID_and)
    return false;

  // At least one conjunct is F G p, and the others are CTL.
  return std::all_of(
           expr.operands().begin(),
           expr.operands().end(),
           [](const exprt &op) { return is_FGp(op) || is_CTL(op); }) &&
         std::any_of(expr.operands().begin(), expr.operands().end(), is_FGp);
}

/*******************************************************************\

Function: bdd_enginet::property_supported

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<exprt> bdd_enginet::property_supported(const exprt &expr)
{
  // Our engine knows all of CTL.
  if(is_CTL(expr))
    return expr;

  if(is_LTL(expr))
  {
    // We can map selected path properties to CTL.
    if(auto ctl = LTL_to_CTL(expr))
      return ctl;

    // F G p, with a state predicate p, is not expressible in CTL.
    // The engine checks it with a fair-cycle computation.
    return LTL_with_FG(expr);
  }

  if(is_SVA(expr))
  {
    // We can map some SVA to LTL. In turn, some of that can be mapped to CTL.
    try
    {
      auto ltl = SVA_to_LTL(expr);
      return property_supported(ltl);
    }
    catch(sva_to_ltl_unsupportedt)
    {
      return {};
    }
  }

  return {};
}

/*******************************************************************\

Function: bdd_enginet::AGp_conjunction_to_AGp

  Inputs: a CTL formula

 Outputs: AG (p_1 & ... & p_n) if the formula is AG p_1 & ... & AG p_n
          with state predicates p_i, and the formula otherwise

 Purpose: check_AGp computes a counterexample for a top-level AG p,
          and does not need the transition relation to be left total

\*******************************************************************/

exprt bdd_enginet::AGp_conjunction_to_AGp(exprt expr)
{
  if(
    expr.id() != ID_and || expr.operands().empty() ||
    !std::all_of(expr.operands().begin(), expr.operands().end(), is_AGp))
  {
    return expr;
  }

  exprt::operandst conjuncts;

  for(auto &op : expr.operands())
    conjuncts.push_back(to_AG_expr(op).op());

  return AG_exprt{conjunction(std::move(conjuncts))};
}

/*******************************************************************\

Function: bdd_enginet::assumption_supported

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool bdd_enginet::assumption_supported(const exprt &expr)
{
  // A trivially-true assumption imposes no constraint. This is the shape
  // that a fairness assumption takes after the liveness-to-safety
  // translation has folded it into the asserted properties.
  if(expr == true)
    return true;

  // The BDD engine can only add assumptions of the form "always p" with a
  // state predicate p (i.e., without nested temporal operators) to the
  // transition relation. This must match the logic in build_BDDs().
  return expr.id() == ID_sva_always &&
         !has_temporal_operator(to_unary_expr(expr).op());
}

/*******************************************************************\

Function: bdd_enginet::needs_left_total

  Inputs: a CTL expression

 Outputs: true iff the engine is only correct for the expression when
          every reachable state has a successor

 Purpose: The fixed points for EF, EU, AU, and their duals AG, AR, ER
          extend finite paths to infinite ones, which is only possible
          if the transition relation has no dead ends. EX, AX, EG, AF
          do not need that. A top-level AG p is checked by backwards
          reachability (check_AGp), which does not need it either.

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: needsLeftTotal, needsRec
// Lean theorems:
//   Proof/Engine.lean: eval_eq_sat_of_needsRec, needsLeftTotal_of_isAGp_some,
//     needsLeftTotal_of_isAGp_none
bool bdd_enginet::needs_left_total(const exprt &expr)
{
  if(is_AGp(expr))
    return false;

  std::function<bool(const exprt &)> rec = [&rec](const exprt &e)
  {
    if(
      e.id() == ID_EF || e.id() == ID_AG || e.id() == ID_EU ||
      e.id() == ID_AU || e.id() == ID_ER || e.id() == ID_AR)
      return true;

    for(const auto &op : e.operands())
      if(op.type().id() == ID_bool && rec(op))
        return true;

    return false;
  };

  return rec(expr);
}

/*******************************************************************\

Function: bdd_enginet::reject_dead_ends

  Inputs:

 Outputs:

 Purpose: The state-space of the transition relation, as seen by the
          model checker, consists of the states that satisfy the
          in-state constraints (which include the assumptions). A dead
          end is such a state that has no successor. Dead ends can
          come from TRANS, INVAR or from an 'always' assumption.
          Only dead ends that are reachable from an initial state can
          influence the verdict, since the successors of a reachable
          state are reachable.

          We compute the dead ends D and then check whether
          EF D intersects with the initial states that satisfy the
          constraints.

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: deadEndReachableCode
// Lean theorems:
//   Proof/Engine.lean: deadEndReachableCode_iff, deadEndReachable_iff_of,
//     leftTotalOn_reachable, engine_failure_iff
//   Proof/Netlist.lean: netlist_engine_failure_iff
void bdd_enginet::reject_dead_ends(const std::vector<propertyt *> &group)
{
  std::vector<propertyt *> affected;

  for(auto property : group)
    if(
      !property->is_disabled() && !property->is_assumed() &&
      !property->is_failure() && !property->is_unsupported() &&
      needs_left_total(property->normalized_expr))
    {
      affected.push_back(property);
    }

  if(affected.empty())
    return;

  message.status() << "Checking for reachable dead ends" << messaget::eom;

  bdd_model_checkert model_checker(transition_relation);

  BDD dead_ends = model_checker.dead_ends(mgr);

  if(dead_ends.is_false())
    return;

  BDD reachable_dead_ends = model_checker.EF(dead_ends);

  for(const auto &i : initial_BDDs)
    reachable_dead_ends = reachable_dead_ends & i;

  for(const auto &c : transition_relation.constraint_conjuncts)
    reachable_dead_ends = reachable_dead_ends & c;

  if(reachable_dead_ends.is_false())
    return;

  message.status() << "A dead end is reachable" << messaget::eom;

  for(auto property : affected)
    property->failure("dead-end state is reachable");
}

/*******************************************************************\

Function: bdd_enginet::choices_read

  Inputs:

 Outputs:

 Purpose: the positions in transition_relation.variables of the
          choices that the atomic propositions in the expression read

\*******************************************************************/

std::set<std::size_t> bdd_enginet::choices_read(
  const exprt &expr,
  const bdd_model_checkert &model_checker) const
{
  std::set<std::size_t> result;

  expr.visit_pre(
    [this, &model_checker, &result](const exprt &src)
    {
      auto it = atomic_propositions.find(src);
      if(it != atomic_propositions.end())
      {
        auto read = model_checker.choices_read(it->second.bdd);
        result.insert(read.begin(), read.end());
      }
    });

  return result;
}

/*******************************************************************\

Function: bdd_enginet::check_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

// The Lean model covers this function together with the call of
// reject_dead_ends that precedes it in operator(), for one group of
// properties, i.e., one transition relation with its choices.
// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: engine
// Lean theorems:
//   Proof/Engine.lean: engine_proved_iff, engine_refuted_iff,
//     engine_AGp_proved_iff, engine_AGp_cover_proved_iff
//   Proof/Netlist.lean: netlist_engine_proved_iff, netlist_engine_refuted_iff,
//     netlist_engine_proved_iff_designR
// The branch for is_FGp_conjunction is modelled by engineFG; see
// check_FGp_conjunction.
void bdd_enginet::check_property(propertyt &property)
{
  if(property.is_disabled())
    return;

  if(property.is_assumed())
    return;

  if(property.is_failure())
    return;

  if(property.is_unsupported())
    return;

  message.status() << "Checking " << property.name << messaget::eom;
  property.status=propertyt::statust::UNKNOWN;

  if(is_AGp(property.normalized_expr))
  {
    check_AGp(property);
  }
  else if(is_CTL(property.normalized_expr))
  {
    check_CTL(property);
  }
  else if(is_FGp_conjunction(property.normalized_expr))
  {
    check_FGp_conjunction(property);
  }
  else
    DATA_INVARIANT(false, "unexpected normalized property");
}

/*******************************************************************\

Function: bdd_enginet::check_AGp

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: agpLoop, checkAGp, agpVerdict
// Lean theorems:
//   Proof/Engine.lean: checkAGp_proved_iff, checkAGp_cover_proved_iff,
//     agpLoop_refuted_sound
//   Proof/Counterexample.lean: agpLoop_refuted_min, agpLoop_refuted_path,
//     check_AGp_counterexample (with compute_counterexample)
void bdd_enginet::check_AGp(propertyt &property)
{
  bdd_model_checkert model_checker(transition_relation);

  const exprt &sub_expr = to_unary_expr(property.normalized_expr).op();
  BDD p = CTL(sub_expr, model_checker);

  // Start with !p, and go backwards until saturation or we hit an
  // initial state.

  BDD states = !p;
  unsigned iteration = 0;

  for(const auto &c : transition_relation.constraint_conjuncts)
    states = states & c;

  std::size_t peak_bdd_nodes = 0;

  while(true)
  {
    iteration++;
    message.statistics() << "Iteration " << iteration << messaget::eom;

    // do we have an initial state?
    BDD intersection = states;

    for(const auto &i : initial_BDDs)
      intersection = intersection & i;

    peak_bdd_nodes = std::max(peak_bdd_nodes, mgr.number_of_nodes());

    if(!intersection.is_false())
    {
      if(property.is_exists_path())
      {
        property.proved("BDD");
        message.status() << "Path-exists property proved" << messaget::eom;
      }
      else
      {
        property.refuted("BDD");
        message.status() << "Property refuted" << messaget::eom;
      }
      compute_counterexample(property, sub_expr, iteration);
      break;
    }

    // EX(states) gives us the pre-image
    BDD pre_image = model_checker.EX(states);

    // compute union
    BDD set_union = states | pre_image;

    // have we saturated?
    if((set_union == states).is_true())
    {
      if(property.is_exists_path())
      {
        property.refuted("BDD");
        message.status() << "Path-exists property refuted" << messaget::eom;
      }
      else
      {
        property.proved("BDD");
        message.status() << "Property proved" << messaget::eom;
      }
      break;
    }

    states = set_union;

    peak_bdd_nodes = std::max(peak_bdd_nodes, mgr.number_of_nodes());
  }
}

/*******************************************************************\

Function: bdd_enginet::check_CTL

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: checkCTL
// Lean theorems:
//   Proof/Engine.lean: checkCTL_proved_iff_of_agree, checkCTL_refuted_iff
//   Proof/FGEngine.lean: checkCTL_eq_checkStates
void bdd_enginet::check_CTL(propertyt &property)
{
  bdd_model_checkert model_checker(transition_relation);

  check_states(property, CTL(property.normalized_expr, model_checker));
}

/*******************************************************************\

Function: bdd_enginet::check_FGp_conjunction

  Inputs: a property that is F G p, or a conjunction of F G p and CTL

 Outputs:

 Purpose:

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Liveness.lean: engineFGnet (the check, after reject_dead_ends)
//   Impl/Engine.lean: engineFG (the same, when no F G p reads a choice)
// Lean theorems:
//   Proof/Liveness.lean: netlist_engineFGnet_proved_iff,
//     netlist_engineFGnet_refuted_iff, checkStates_conjunction_proved_iff
//   Proof/FGEngine.lean: engineFG_proved_iff, engineFG_refuted_iff,
//     engineFG_failure_iff, engineFG_ne_failure_of_fg,
//     netlist_engineFG_proved_iff, netlist_engineFG_refuted_iff
void bdd_enginet::check_FGp_conjunction(propertyt &property)
{
  bdd_model_checkert model_checker(transition_relation);

  check_states(
    property, FGp_conjunction(property.normalized_expr, model_checker));
}

/*******************************************************************\

Function: bdd_enginet::check_states

  Inputs: a property, and the set of states that satisfy it

 Outputs:

 Purpose: the property holds iff all initial states are in the set

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: checkStates
// Lean theorems:
//   Proof/FGEngine.lean: checkStates_proved_iff, checkStates_refuted_iff
// A refuted property gets no counterexample: check_states does not call
// compute_counterexample, so this holds for check_CTL and
// check_FGp_conjunction.
void bdd_enginet::check_states(propertyt &property, const BDD &f)
{
  // Calculate the set of states that satisfy !f, and then check
  // if that contains any initial state.
  BDD intersection = !f;

  for(const auto &i : initial_BDDs)
    intersection = intersection & i;

  for(const auto &c : transition_relation.constraint_conjuncts)
    intersection = intersection & c;

  if(intersection.is_false())
  {
    // intersection empty, proved
    property.proved("BDD");
    message.status() << "Property proved" << messaget::eom;
  }
  else
  {
    // refuted
    property.refuted();
    message.status() << "Property refuted" << messaget::eom;
  }
}

/*******************************************************************\

Function: bdd_enginet::CTL

  Inputs: a CTL expression

 Outputs: a BDD for the set of states that satisfies the expression

 Purpose: compute states that satisfy a particular property

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: eval, andN, orN, neqF, xorN, xnorN, nandN, norN, iteF,
//     condN
// Lean theorems:
//   Proof/Engine.lean: eval_iff_sat_on, eval_eq_sat_of_needsRec, eval_andN,
//     eval_orN, eval_neqF, eval_xorN, eval_xnorN, eval_nandN, eval_norN,
//     eval_iteF, eval_condN
bdd_enginet::BDD bdd_enginet::CTL(const exprt &expr, bdd_model_checkert &mc)
{
  if(expr == true)
    return mgr.True();
  else if(expr == false)
    return mgr.False();
  else if(expr.id()==ID_not)
  {
    return !CTL(to_not_expr(expr).op(), mc);
  }
  else if(expr.id() == ID_implies)
  {
    return (!CTL(to_binary_expr(expr).lhs(), mc)) |
           CTL(to_binary_expr(expr).rhs(), mc);
  }
  else if(expr.id()==ID_and)
  {
    BDD result=mgr.True();
    for(const auto & op : expr.operands())
      result = result & CTL(op, mc);
    return result;
  }
  else if(expr.id()==ID_or)
  {
    BDD result=mgr.False();
    for(const auto & op : expr.operands())
      result = result | CTL(op, mc);
    return result;
  }
  else if(
    expr.id() == ID_equal && to_equal_expr(expr).lhs().type().id() == ID_bool)
  {
    return (
      !(CTL(to_binary_expr(expr).lhs(), mc)) ^
      CTL(to_binary_expr(expr).rhs(), mc));
  }
  else if(
    expr.id() == ID_notequal &&
    to_notequal_expr(expr).lhs().type().id() == ID_bool)
  {
    return CTL(to_binary_expr(expr).lhs(), mc) ^
           CTL(to_binary_expr(expr).rhs(), mc);
  }
  else if(expr.id() == ID_xor)
  {
    BDD result = mgr.False();
    for(const auto &op : expr.operands())
      result = result ^ CTL(op, mc);
    return result;
  }
  else if(expr.id() == ID_xnor)
  {
    BDD result = mgr.False();
    for(const auto &op : expr.operands())
      result = result ^ CTL(op, mc);
    return !result;
  }
  else if(expr.id() == ID_nand)
  {
    BDD result = mgr.True();
    for(const auto &op : expr.operands())
      result = result & CTL(op, mc);
    return !result;
  }
  else if(expr.id() == ID_nor)
  {
    BDD result = mgr.False();
    for(const auto &op : expr.operands())
      result = result | CTL(op, mc);
    return !result;
  }
  else if(expr.id() == ID_if)
  {
    auto &if_expr = to_if_expr(expr);
    BDD cond = CTL(if_expr.cond(), mc);
    BDD then_bdd = CTL(if_expr.true_case(), mc);
    BDD else_bdd = CTL(if_expr.false_case(), mc);
    return (cond & then_bdd) | ((!cond) & else_bdd);
  }
  else if(expr.id() == ID_cond)
  {
    // A cond expression is a cascade of if-then-else, with the last
    // value as the default.
    auto &cond_expr = to_cond_expr(expr);
    auto &operands = cond_expr.operands();
    DATA_INVARIANT(
      !operands.empty() && operands.size() % 2 == 0,
      "cond must have pairs of conditions and values");
    BDD result = CTL(operands.back(), mc);
    for(std::size_t i = operands.size() - 2; i > 0; i -= 2)
    {
      BDD cond = CTL(operands[i - 2], mc);
      BDD value = CTL(operands[i - 1], mc);
      result = (cond & value) | ((!cond) & result);
    }
    return result;
  }
  else if(expr.id() == ID_EX)
  {
    return mc.EX(CTL(to_EX_expr(expr).op(), mc));
  }
  else if(expr.id() == ID_EF)
  {
    return mc.EF(CTL(to_EF_expr(expr).op(), mc));
  }
  else if(expr.id() == ID_EG)
  {
    return mc.EG(CTL(to_EG_expr(expr).op(), mc));
  }
  else if(expr.id() == ID_AX)
  {
    return mc.AX(CTL(to_AX_expr(expr).op(), mc));
  }
  else if(expr.id() == ID_AF)
  {
    return mc.AF(CTL(to_AF_expr(expr).op(), mc));
  }
  else if(expr.id() == ID_AG)
  {
    return mc.AG(CTL(to_AG_expr(expr).op(), mc));
  }
  else if(expr.id() == ID_EU)
  {
    auto &EU_expr = to_EU_expr(expr);
    return mc.EU(CTL(EU_expr.lhs(), mc), CTL(EU_expr.rhs(), mc));
  }
  else if(expr.id() == ID_AU)
  {
    auto &AU_expr = to_AU_expr(expr);
    return mc.AU(CTL(AU_expr.lhs(), mc), CTL(AU_expr.rhs(), mc));
  }
  else if(expr.id() == ID_ER)
  {
    auto &ER_expr = to_ER_expr(expr);
    return mc.ER(CTL(ER_expr.lhs(), mc), CTL(ER_expr.rhs(), mc));
  }
  else if(expr.id() == ID_AR)
  {
    auto &AR_expr = to_AR_expr(expr);
    return mc.AR(CTL(AR_expr.lhs(), mc), CTL(AR_expr.rhs(), mc));
  }
  else
  {
    atomic_propositionst::const_iterator it=
      atomic_propositions.find(expr);
    
    if(it!=atomic_propositions.end())
      return it->second.bdd;
  }

  message.error() << "unsupported property -- `" << expr.id()
                  << "' not implemented" << messaget::eom;
  throw 0;
}

/*******************************************************************\

Function: bdd_enginet::FGp

  Inputs: an LTL formula F G p, where p is a state predicate

 Outputs: a BDD for the set of states from which all paths satisfy F G p

 Purpose: F G p holds on all paths iff there is no path on which !p
          holds infinitely often, i.e., the complement of the
          Emerson-Lei fair EG true with fairness !p.

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Liveness.lean: FGcode
//   Impl/Engine.lean: FGsym (the same, when p does not read a choice)
// Lean theorems:
//   Proof/Liveness.lean: FGcode_holds_iff, FGcode_eq, FGcode_eq_FGsym
//   Proof/FairEG.lean: FGsym_eq_satAFG
bdd_enginet::BDD bdd_enginet::FGp(const F_exprt &expr, bdd_model_checkert &mc)
{
  PRECONDITION(is_FGp(expr));
  auto &p = to_G_expr(expr.op()).op();
  return !mc.EG_fair(mgr.True(), {!CTL(p, mc)});
}

/*******************************************************************\

Function: bdd_enginet::FGp_conjunction

  Inputs: F G p, or a conjunction of F G p and CTL formulas

 Outputs: a BDD for the set of states that satisfies the expression

 Purpose:

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Liveness.lean: evalItemNet
//   Impl/Engine.lean: evalItem, evalItems (when no F G p reads a choice)
// Lean theorems:
//   Proof/Liveness.lean: netlist_engineFGnet_proved_iff
//   Proof/FGEngine.lean: evalItem_fg, engineFG_agree
bdd_enginet::BDD
bdd_enginet::FGp_conjunction(const exprt &expr, bdd_model_checkert &mc)
{
  PRECONDITION(is_FGp_conjunction(expr));

  if(is_FGp(expr))
    return FGp(to_F_expr(expr), mc);

  BDD result = mgr.True();

  for(const auto &op : expr.operands())
    result = result & (is_FGp(op) ? FGp(to_F_expr(op), mc) : CTL(op, mc));

  return result;
}

/*******************************************************************\

Function: bdd_enginet::get_atomic_propositions

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool bdd_enginet::get_atomic_propositions(const exprt &expr)
{
  if(is_boolean_connective(expr) || is_temporal_operator(expr))
  {
    for(const auto & op : expr.operands())
      if(op.type().id() == ID_bool && !get_atomic_propositions(op))
        return false;

    return true;
  }
  else
  {
    // do we have it already?
    if(atomic_propositions.find(expr)!=
       atomic_propositions.end())
      return true; // yes

    assert(expr.type().id()==ID_bool);

    // The netlist is built with knowledge of all the properties, and
    // therefore has already converted this predicate -- unless
    // property_supported() has rewritten the property into a form that
    // was not already reachable from the raw property expression, in
    // which case we convert it here, as a fallback.
    auto netlist_it = netlist.atomic_propositions.find(expr);

    literalt l;

    if(netlist_it != netlist.atomic_propositions.end())
    {
      l = netlist_it->second;
    }
    else
    {
      // The fallback conversion must only add AND nodes. A new variable
      // node has no BDD variable (allocate_vars has seen the variable map
      // only), and a new netlist constraint would restrict the model.
      // Both occur, e.g., for a division by a non-constant.
      const auto old_number_of_nodes = netlist.nodes.size();
      const auto old_number_of_constraints = netlist.constraints.size();
      const auto old_number_of_equivalences = netlist.equivalences.size();

      aig_prop_constraintt aig_prop(netlist, message.get_message_handler());

      l = instantiate_convert(
        aig_prop, netlist.var_map, expr, ns, message.get_message_handler());

      bool supported = netlist.constraints.size() == old_number_of_constraints;

      for(std::size_t i = old_number_of_nodes; i < netlist.nodes.size(); i++)
        if(!netlist.nodes[i].is_and())
          supported = false;

      if(!supported)
      {
        // undo the conversion
        netlist.nodes.resize(old_number_of_nodes);
        netlist.constraints.resize(old_number_of_constraints);
        netlist.equivalences.resize(old_number_of_equivalences);
        return false;
      }
    }

    atomic_propositiont &a=atomic_propositions[expr];
    
    a.l=l;
    a.bdd=mgr.False();

    return true;
  }
}

/*******************************************************************\

Function: bdd_enginet::build_BDDs

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void bdd_enginet::build_BDDs()
{
  std::vector<BDD> BDDs(netlist.nodes.size());

  // attach the current-state BDDs to their AIG nodes
  for(const auto &[_, var] : vars)
  {
    auto l = var.current_aig;
    BDD result = var.current_bdd;
    if(l.sign())
      result = !result;
    DATA_INVARIANT(l.var_no() < BDDs.size(), "AIG node in range");
    BDDs[l.var_no()] = result;
  }

  for(std::size_t i=0; i<netlist.nodes.size(); i++)
  {
    const netlistt::nodet &n=netlist.nodes[i];
  
    // A node is either an 'and' or a variable/nondet
    if(n.is_and())
    {
      // This relies on the dependency ordering of the AIG
      BDD a=aig2bdd(n.a, BDDs);
      BDD b=aig2bdd(n.b, BDDs);
    
      BDDs[i]=a & b;
    }
    else
    {
      // already done above
      DATA_INVARIANT(BDDs[i].is_initialized(), "non-AND BDD already done");
    }
  }

  // populate the transition relation variable pairs
  for(const auto &v : vars)
  {
    transition_relation.variables.push_back(
      {v.second.current_bdd,
       v.second.next_bdd,
       v.second.is_input,
       v.second.is_choice});
  }

  // Add the next-state variable constraints for
  // the state-holding elements.
  for(const auto &v : vars)
    if(!v.second.is_input)
    {
      literalt next=netlist.var_map.get_next(v.first);
      transition_relation.transition_conjuncts.push_back(
        aig2bdd(next, BDDs) == v.second.next_bdd);
    }
  
  // general AIG conditions
  for(literalt l : netlist.constraints)
    transition_relation.constraint_conjuncts.push_back(aig2bdd(l, BDDs));

  // initial state conditions
  for(literalt l : netlist.initial)
    initial_BDDs.push_back(aig2bdd(l, BDDs));
    
  // transition conditions
  for(literalt l : netlist.transition)
    transition_relation.transition_conjuncts.push_back(aig2bdd(l, BDDs));

  // atomic propositions
  for(auto & p : atomic_propositions)
    p.second.bdd=aig2bdd(p.second.l, BDDs);

  // assumptions
  for(auto &property : properties.properties)
    if(property.is_assumed())
    {
      // We currently only do sva_always assumptions.
      auto &expr = property.normalized_expr;
      if(
        expr.id() == ID_sva_always &&
        !has_temporal_operator(to_unary_expr(expr).op()))
      {
        // find the netlist property
        auto netlist_property = netlist.properties.find(property.identifier);
        CHECK_RETURN(netlist_property != netlist.properties.end());
        CHECK_RETURN(netlist_property->second.has_value());
        DATA_INVARIANT(
          netlist_property->second.value().id() == ID_G,
          "assumed property must be G");
        auto &p = to_G_expr(netlist_property->second.value()).op();
        DATA_INVARIANT(
          p.id() == ID_literal, "assumed property must be G literal");
        auto l = to_literal_expr(p).get_literal();
        transition_relation.constraint_conjuncts.push_back(aig2bdd(l, BDDs));
        assumption_literals.push_back(l);
      }
    }
}

/*******************************************************************\

Function: bdd_engine

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

property_checker_resultt bdd_engine(
  const cmdlinet &cmdline,
  transition_systemt &transition_system,
  ebmc_propertiest &properties,
  message_handlert &message_handler)
{
  return bdd_enginet{cmdline, transition_system, properties, message_handler}();
}
