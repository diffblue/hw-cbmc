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
#include <limits>
#include <set>
#include <unordered_map>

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
  hw_bdd_mgrt mgr;

  typedef hw_bddt BDD;

  bdd_optionst bdd_options;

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
    BDD current_bdd, next_bdd;
    literalt current_aig;
  };

  // this is our BDD variable ordering
  class ordering
  {
  public:
    bool operator()(const bv_varidt &a, const bv_varidt &b) const
    {
      if(a.bit_nr == b.bit_nr)
        return a.id < b.id;
      return a.bit_nr < b.bit_nr;
    }
  };

  typedef std::map<bv_varidt, vart, ordering> varst;
  varst vars;

  void set_options();
  void allocate_vars(const var_mapt &);
  std::vector<literalt> bdd_roots() const;
  bool dfs_order = true;

  // Cone of influence: remove the variables that neither the properties
  // nor the constraints depend on.
  bool coi = true;
  void cone_of_influence();
  // the initial-state literals that are kept
  std::vector<literalt> initial_literals;

  enum class directiont
  {
    FORWARD,
    BACKWARD,
    BIDIRECTIONAL
  };
  directiont direction = directiont::BIDIRECTIONAL;
  void build_BDDs();

  inline BDD aig2bdd(literalt l, const std::vector<BDD> &BDDs)
  {
    if(l.is_true())
      return mgr.True();
    if(l.is_false())
      return mgr.False();
    assert(l.var_no() < BDDs.size());
    BDD result = BDDs[l.var_no()];
    assert(result.is_initialized());
    if(l.sign())
      result = !result;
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
  void reject_dead_ends();

  void check_AGp(propertyt &);
  void check_CTL(propertyt &);
  void check_FGp_conjunction(propertyt &);

  // !(G F p1 & ... & G F pn), with state predicates p_i: no path visits
  // each p_i infinitely often. Returns the p_i, or nothing.
  static std::optional<std::vector<exprt>> fair_cycle_free(const exprt &);
  void check_fair_cycle_free(propertyt &);

  // whether FGp may compute the fair EG within the reachable states
  bool FGp_within_reachable = false;
  bool reach_restrict = true;
  bool early_exit = true;
  std::optional<BDD> reachable_states;
  // the state of the forward reachability, kept across abandoned steps
  std::optional<BDD> reach_reached, reach_frontier;
  std::optional<BDD> reach_step(bdd_model_checkert &);
  std::function<std::optional<BDD>()> fair_reach_step(bdd_model_checkert &);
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

    set_options();
    initial_literals = netlist.initial;
    allocate_vars(netlist.var_map);
    build_BDDs();

    message.statistics() << "BDD nodes: " << mgr.number_of_nodes()
                         << messaget::eom;

    if(cmdline.isset("show-bdds"))
    {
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

      bdd_model_checkert model_checker(mgr, transition_relation, bdd_options);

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
          auto fair = fair_cycle_free(property.normalized_expr);
          BDD result;
          if(is_FGp_conjunction(property.normalized_expr))
            result = FGp_conjunction(property.normalized_expr, model_checker);
          else if(fair.has_value())
          {
            std::vector<BDD> fairness;
            for(const auto &p : *fair)
              fairness.push_back(CTL(p, model_checker));
            result = !model_checker.EG_fair(mgr.True(), fairness);
          }
          else
            result = CTL(property.normalized_expr, model_checker);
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

    reject_dead_ends();

    for(propertyt &p : properties.properties)
      check_property(p);

    message.statistics() << "BDD peak nodes: " << mgr.peak_nodes()
                         << ", garbage collections: " << mgr.number_of_gcs()
                         << ", reorderings: " << mgr.number_of_reorderings()
                         << " (" << mgr.reorder_time() << "s)" << messaget::eom;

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
    if(it.second.is_latch() || it.second.is_input() || it.second.is_nondet())
    {
      for(std::size_t bit_nr = 0; bit_nr < it.second.bits.size(); bit_nr++)
      {
        bv_varidt bv_varid{it.first, bit_nr};
        auto &var = vars[bv_varid];
        var.is_input = it.second.is_input() || it.second.is_nondet();
        var.current_aig = it.second.bits[bit_nr].current;
      }
    }
  }

  if(coi)
    cone_of_influence();

  // The order of the BDD variables: by default, the order in which a
  // depth-first traversal of the AIG reaches them, starting from the
  // properties and the constraints, and then from the next-state functions
  // of the latches in the order in which the latches are reached. The
  // variables that are not reached come last, in the order of 'vars'.
  std::vector<varst::iterator> order;
  order.reserve(vars.size());

  if(dfs_order)
  {
    std::unordered_map<unsigned, varst::iterator> aig_to_var;
    for(auto it = vars.begin(); it != vars.end(); it++)
      aig_to_var.emplace(it->second.current_aig.var_no(), it);

    std::vector<char> visited(netlist.nodes.size(), 0);
    std::set<bv_varidt, ordering> placed;
    std::vector<literalt> roots = bdd_roots();
    std::size_t next_root = 0;
    std::vector<unsigned> stack;

    auto place = [&](varst::iterator it)
    {
      if(placed.insert(it->first).second)
      {
        order.push_back(it);
        if(!it->second.is_input)
          roots.push_back(netlist.var_map.get_next(it->first));
      }
    };

    auto traverse = [&](literalt root)
    {
      if(root.is_constant())
        return;
      stack.push_back(root.var_no());
      while(!stack.empty())
      {
        unsigned n = stack.back();
        stack.pop_back();
        if(visited[n])
          continue;
        visited[n] = 1;
        const auto &node = netlist.nodes[n];
        if(node.is_and())
        {
          // b is pushed first, so a is visited first
          if(!node.b.is_constant())
            stack.push_back(node.b.var_no());
          if(!node.a.is_constant())
            stack.push_back(node.a.var_no());
        }
        else
        {
          auto v_it = aig_to_var.find(n);
          if(v_it != aig_to_var.end())
            place(v_it->second);
        }
      }
    };

    while(true)
    {
      while(next_root < roots.size())
        traverse(roots[next_root++]);

      // a latch that is not reached yet, and its cone
      auto it = std::find_if(
        vars.begin(),
        vars.end(),
        [&](const auto &v) { return placed.count(v.first) == 0; });

      if(it == vars.end())
        break;

      place(it);
    }
  }
  else
  {
    for(auto it = vars.begin(); it != vars.end(); it++)
      order.push_back(it);
  }

  // now allocate BBD variables
  for(auto it : order)
  {
    std::string s = it->first.as_string();
    it->second.current_bdd = mgr.Var(s);
    it->second.next_bdd = mgr.Var(s + "'");
    // reordering keeps the current and next copy of a variable adjacent
    mgr.make_group(it->second.current_bdd.var(), 2);
  }
}

/*******************************************************************\

Function: bdd_enginet::cone_of_influence

  Inputs:

 Outputs:

 Purpose: Remove from 'vars' the variables outside the cone of
          influence of the properties, the assumptions and the
          constraints, and the initial-state literals on them.
          A removed latch has no constraint, and its next state is a
          function of removed variables only, so every state of the
          remaining variables has the same successors and satisfies the
          same formulas, whatever the values of the removed variables.
          An initial-state literal is only removed when it is a single
          variable or its negation, so that the removed ones are
          satisfiable together; other initial-state constraints are kept,
          with their variables.

\*******************************************************************/

// The AIG traversal is not modelled: assumption M14 (CoiOK).
// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Coi.lean: VarNetlist.reduce, CoiOK, coiProj
// Lean theorems:
//   Proof/CoiNetlist.lean: coi_netlist_engine_eq, coi_netlist_engineFG_eq,
//     coi_netlist_checkAGp_eq, coi_netlist_deadEndReachable_iff
void bdd_enginet::cone_of_influence()
{
  std::unordered_map<unsigned, varst::iterator> aig_to_var;
  for(auto it = vars.begin(); it != vars.end(); it++)
    aig_to_var.emplace(it->second.current_aig.var_no(), it);

  std::vector<char> visited(netlist.nodes.size(), 0);
  std::set<bv_varidt, ordering> in_cone;
  std::vector<unsigned> stack;

  auto traverse = [&](literalt root)
  {
    if(root.is_constant())
      return;
    stack.push_back(root.var_no());
    while(!stack.empty())
    {
      unsigned n = stack.back();
      stack.pop_back();
      if(visited[n])
        continue;
      visited[n] = 1;
      const auto &node = netlist.nodes[n];
      if(node.is_and())
      {
        if(!node.a.is_constant())
          stack.push_back(node.a.var_no());
        if(!node.b.is_constant())
          stack.push_back(node.b.var_no());
      }
      else
      {
        auto v_it = aig_to_var.find(n);
        if(
          v_it != aig_to_var.end() &&
          in_cone.insert(v_it->second->first).second)
        {
          if(!v_it->second->second.is_input)
          {
            literalt next = netlist.var_map.get_next(v_it->second->first);
            if(!next.is_constant())
              stack.push_back(next.var_no());
          }
        }
      }
    }
  };

  // the roots other than the initial states
  initial_literals.clear();
  for(auto l : bdd_roots())
    traverse(l);

  // Initial-state literals: a literal on a single variable is kept iff the
  // variable is in the cone; any other one is kept, with its cone.
  std::vector<char> kept(netlist.initial.size(), 0);
  std::map<unsigned, bool> single_values; // AIG node -> value
  bool consistent = true;

  for(std::size_t i = 0; i < netlist.initial.size(); i++)
  {
    literalt l = netlist.initial[i];
    if(l.is_constant() || !netlist.nodes[l.var_no()].is_var())
    {
      kept[i] = 1;
      traverse(l);
    }
    else
    {
      auto ins = single_values.emplace(l.var_no(), !l.sign());
      if(!ins.second && ins.first->second != !l.sign())
        consistent = false;
    }
  }

  // Keeping the single-variable literals on the cone variables may not add
  // variables, so one pass suffices.
  for(std::size_t i = 0; i < netlist.initial.size(); i++)
  {
    literalt l = netlist.initial[i];
    if(!kept[i])
    {
      auto v_it = aig_to_var.find(l.var_no());
      if(
        !consistent || v_it == aig_to_var.end() ||
        in_cone.count(v_it->second->first) != 0)
      {
        kept[i] = 1;
        traverse(l);
      }
    }
  }

  for(std::size_t i = 0; i < netlist.initial.size(); i++)
    if(kept[i])
      initial_literals.push_back(netlist.initial[i]);

  std::size_t removed = 0;
  for(auto it = vars.begin(); it != vars.end();)
  {
    if(in_cone.count(it->first) == 0)
    {
      it = vars.erase(it);
      removed++;
    }
    else
      it++;
  }

  message.statistics() << "Cone of influence: " << vars.size() << " variables, "
                       << removed << " removed" << messaget::eom;
}

/*******************************************************************\

Function: bdd_enginet::bdd_roots

  Inputs:

 Outputs: the AIG literals that the BDD engine needs BDDs for, other
          than the next-state functions

 Purpose:

\*******************************************************************/

std::vector<literalt> bdd_enginet::bdd_roots() const
{
  std::vector<literalt> roots;

  for(const auto &p : atomic_propositions)
    roots.push_back(p.second.l);

  for(auto l : netlist.constraints)
    roots.push_back(l);

  for(auto l : initial_literals)
    roots.push_back(l);

  for(auto l : netlist.transition)
    roots.push_back(l);

  for(auto &property : properties.properties)
    if(property.is_assumed())
    {
      auto netlist_property = netlist.properties.find(property.identifier);
      if(
        netlist_property != netlist.properties.end() &&
        netlist_property->second.has_value() &&
        netlist_property->second.value().id() == ID_G)
      {
        auto &p = to_G_expr(netlist_property->second.value()).op();
        if(p.id() == ID_literal)
          roots.push_back(to_literal_expr(p).get_literal());
      }
    }

  return roots;
}

/*******************************************************************\

Function: bdd_enginet::set_options

  Inputs:

 Outputs:

 Purpose: read the options of the BDD engine from the command line

\*******************************************************************/

void bdd_enginet::set_options()
{
  if(cmdline.isset("bdd-no-frontier"))
    bdd_options.frontier = false;
  if(cmdline.isset("bdd-no-restrict"))
    bdd_options.frontier_restrict = false;
  if(cmdline.isset("bdd-no-and-exists"))
    bdd_options.and_exists = false;
  if(cmdline.isset("bdd-no-order-conjuncts"))
    bdd_options.order_conjuncts = false;
  if(cmdline.isset("bdd-no-early-quantification"))
    bdd_options.early_quantification = false;
  if(cmdline.isset("bdd-cluster-threshold"))
    bdd_options.cluster_threshold =
      std::stoul(cmdline.get_value("bdd-cluster-threshold"));

  if(cmdline.isset("bdd-no-dfs-order"))
    dfs_order = false;

  if(cmdline.isset("bdd-no-coi"))
    coi = false;

  if(cmdline.isset("bdd-no-reach-restrict"))
    reach_restrict = false;

  if(cmdline.isset("bdd-fair-el"))
    bdd_options.fair_until_within_iterate = false;

  if(cmdline.isset("bdd-no-fair-transitions"))
    bdd_options.fair_on_transitions = false;

  if(cmdline.isset("bdd-no-early-exit"))
    early_exit = false;

  if(cmdline.isset("bdd-direction"))
  {
    auto d = cmdline.get_value("bdd-direction");
    if(d == "forward")
      direction = directiont::FORWARD;
    else if(d == "backward")
      direction = directiont::BACKWARD;
    else if(d == "bidirectional")
      direction = directiont::BIDIRECTIONAL;
    else
      throw "unknown --bdd-direction";
  }

  if(!cmdline.isset("bdd-no-reorder"))
  {
    std::size_t threshold = 20000;
    if(cmdline.isset("bdd-reorder-threshold"))
      threshold = std::stoul(cmdline.get_value("bdd-reorder-threshold"));
    mgr.enable_reordering(true, threshold);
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
//     transition_counterexample1_unsat
// The unwinding asserts netlist.constraints, the 'always' assumptions and
// netlist.transition in every timeframe, the last one included.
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
  bvt clause = property.timeframe_literals;
  for(auto &l : clause)
    l = !l;
  solver.lcnf(clause);

  propt::resultt prop_result = solver.prop_solve();

  switch(prop_result)
  {
  case propt::resultt::P_SATISFIABLE:
    break; // this is what we want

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
    if(fair_cycle_free(expr).has_value())
      return expr;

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
//   Proof/Engine.lean: deadEndReachableCode_iff, leftTotalOn_reachable,
//     engine_failure_iff
void bdd_enginet::reject_dead_ends()
{
  std::vector<propertyt *> affected;

  for(auto &property : properties.properties)
    if(
      !property.is_disabled() && !property.is_assumed() &&
      !property.is_failure() && !property.is_unsupported() &&
      needs_left_total(property.normalized_expr))
    {
      affected.push_back(&property);
    }

  if(affected.empty())
    return;

  message.status() << "Checking for reachable dead ends" << messaget::eom;

  bdd_model_checkert model_checker(mgr, transition_relation, bdd_options);

  BDD dead_ends = model_checker.dead_ends();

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

Function: bdd_enginet::check_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

// The Lean model covers this function together with the call of
// reject_dead_ends that precedes it in operator().
// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: engine
// Lean theorems:
//   Proof/Engine.lean: engine_proved_iff, engine_refuted_iff,
//     engine_AGp_proved_iff, engine_AGp_cover_proved_iff
//   Proof/Netlist.lean: netlist_engine_proved_iff, netlist_engine_refuted_iff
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
  property.status = propertyt::statust::UNKNOWN;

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
  else if(fair_cycle_free(property.normalized_expr).has_value())
  {
    check_fair_cycle_free(property);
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
//   Impl/Engine.lean: checkAGp, agpLoop, agpFrontier, AGpChoices,
//     agpVerdict (the direction choice is an arbitrary AGpChoices)
// Lean theorems:
//   Proof/Engine.lean: checkAGp_proved_iff, checkAGp_cover_proved_iff,
//     checkAGp_found_shortest
//   Proof/Bidirectional.lean: agpLoop_spec, agpLoop_abandon,
//     agpStart_saturated_iff, agpStart_found
//   Proof/Counterexample.lean: agpStart_found_min, agpStart_found_path,
//     check_AGp_counterexample (with compute_counterexample)
// An abandoned (over-budget) step is the a + 1 case of agpLoop; that
// finitely many steps are abandoned in a row is assumption A12.
void bdd_enginet::check_AGp(propertyt &property)
{
  bdd_model_checkert model_checker(mgr, transition_relation, bdd_options);

  const exprt &sub_expr = to_unary_expr(property.normalized_expr).op();
  BDD p = CTL(sub_expr, model_checker);

  // The bad states: !p, within the constraints. We search for a path
  // from an initial state to a bad state, forwards from the initial
  // states, backwards from the bad states, or alternating between the
  // two. A path of length k is found when the states reached forwards
  // in a steps intersect with those reached backwards in b steps, with
  // a+b=k; as the sets grow by one step at a time, the first such
  // intersection gives the shortest path.
  BDD bad = (!p) & model_checker.constraints();

  BDD initial = mgr.True();
  for(const auto &i : initial_BDDs)
    initial = initial & i;

  // forward: the states reachable in at most 'forward_steps' steps
  BDD forward = initial, forward_frontier = initial;
  // backward: the states that reach a bad state in at most
  // 'backward_steps' steps
  BDD backward = bad, backward_frontier = bad;
  unsigned forward_steps = 0, backward_steps = 0;
  std::size_t forward_work = 0, backward_work = 0;

  auto image = [&](const BDD &frontier, const BDD &reached, bool is_forward)
  {
    BDD from = bdd_options.frontier_restrict
                 ? mgr.restrict_care(frontier, frontier | !reached)
                 : frontier;
    return is_forward ? model_checker.post(from) : model_checker.EX(from);
  };

  // Does the path exist? Then the property is refuted (or proved, for a
  // path-exists property), with a counterexample with the given
  // number of states.
  auto found = [&](unsigned states)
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
    compute_counterexample(property, sub_expr, states);
  };

  auto saturated = [&]()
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
  };

  if(!(initial & bad).is_false())
    return found(1);

  while(true)
  {
    message.statistics() << "Iteration " << forward_steps + backward_steps + 1
                         << ", BDD nodes: " << mgr.number_of_nodes()
                         << messaget::eom;

    bool step_forward;
    switch(direction)
    {
    case directiont::FORWARD:
      step_forward = true;
      break;
    case directiont::BACKWARD:
      step_forward = false;
      break;
    case directiont::BIDIRECTIONAL:
    default:
      // Step in the direction that has done less work so far. The total
      // work is then at most about twice that of the better direction.
      step_forward = forward_work <= backward_work;
    }

    // In the bidirectional search, a step may use at most about twice the
    // work done in the other direction so far; a step that needs more is
    // abandoned, leaving the state unchanged, and its direction is charged
    // the budget. The budgets grow geometrically, so a step that is
    // needed is eventually completed.
    std::size_t &work = step_forward ? forward_work : backward_work;
    const std::size_t other_work = step_forward ? backward_work : forward_work;
    const std::size_t steps_before = mgr.number_of_steps();
    const std::size_t budget = std::max(other_work, std::size_t(100000)) * 2;
    bool bounded = direction == directiont::BIDIRECTIONAL;

    BDD next;
    try
    {
      if(bounded)
        mgr.set_step_limit(steps_before + budget);
      next = step_forward ? image(forward_frontier, forward, true)
                          : image(backward_frontier, backward, false);
      mgr.set_step_limit(std::numeric_limits<std::size_t>::max());
    }
    catch(const hw_bdd_mgrt::budget_exceededt &)
    {
      mgr.set_step_limit(std::numeric_limits<std::size_t>::max());
      work = std::max(work, other_work) + budget;
      message.statistics() << (step_forward ? "Forward" : "Backward")
                           << " step abandoned" << messaget::eom;
      continue;
    }

    work += mgr.number_of_steps() - steps_before;

    if(step_forward)
    {
      forward_frontier = next & !forward;
      forward_steps++;
      if(forward_frontier.is_false())
        return saturated();
      forward = forward | forward_frontier;
      if(!(forward_frontier & backward).is_false())
        return found(forward_steps + backward_steps + 1);
    }
    else
    {
      backward_frontier = next & !backward;
      backward_steps++;
      if(backward_frontier.is_false())
        return saturated();
      backward = backward | backward_frontier;
      if(!(backward_frontier & forward).is_false())
        return found(forward_steps + backward_steps + 1);
    }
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
  bdd_model_checkert model_checker(mgr, transition_relation, bdd_options);

  check_states(property, CTL(property.normalized_expr, model_checker));
}

/*******************************************************************\

Function: bdd_enginet::check_FGp_conjunction

  Inputs: a property that is F G p, or a conjunction of F G p and CTL

 Outputs:

 Purpose:

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: engineFG (the check, after reject_dead_ends; with
//     the earlier FGp, which agrees for input-free p: FGcode_eq_FGsym)
//   Impl/Liveness.lean: FGcode (with reach_step, FGp_within_reachable)
// Lean theorems:
//   Proof/FGEngine.lean: engineFG_proved_iff, engineFG_refuted_iff,
//     engineFG_failure_iff, engineFG_ne_failure_of_fg,
//     netlist_engineFG_proved_iff, netlist_engineFG_refuted_iff
//   Proof/LivenessEngine.lean: checkStates_conjunction_proved_iff,
//     FGcode_holds_iff
void bdd_enginet::check_FGp_conjunction(propertyt &property)
{
  bdd_model_checkert model_checker(mgr, transition_relation, bdd_options);

  // only the initial states matter for check_states
  FGp_within_reachable = true;
  BDD states = FGp_conjunction(property.normalized_expr, model_checker);
  FGp_within_reachable = false;
  check_states(property, states);
}

/*******************************************************************\

Function: bdd_enginet::fair_cycle_free

  Inputs: an LTL formula

 Outputs: the p_i if the formula is !(G F p1 & ... & G F pn), or
          !G F p, with state predicates p_i

 Purpose: This is the shape of an AIGER justice property: it fails iff
          a path visits each p_i infinitely often.

\*******************************************************************/

// Not modelled in Lean: the recogniser of the property shape; the Lean
// model of the check (Impl/Liveness.lean: checkFairCycleFree) takes the
// BDDs of the p_i.
std::optional<std::vector<exprt>>
bdd_enginet::fair_cycle_free(const exprt &expr)
{
  if(expr.id() != ID_not)
    return {};

  const exprt &op = to_not_expr(expr).op();

  auto GFp = [](const exprt &e) -> std::optional<exprt>
  {
    if(
      e.id() == ID_G && to_G_expr(e).op().id() == ID_F &&
      !has_temporal_operator(to_F_expr(to_G_expr(e).op()).op()))
    {
      return to_F_expr(to_G_expr(e).op()).op();
    }
    return {};
  };

  std::vector<exprt> result;

  if(auto p = GFp(op))
    result.push_back(*p);
  else if(op.id() == ID_and)
  {
    for(const auto &conjunct : op.operands())
    {
      auto p = GFp(conjunct);
      if(!p.has_value())
        return {};
      result.push_back(*p);
    }
  }
  else
    return {};

  return result;
}

/*******************************************************************\

Function: bdd_enginet::reach_step

  Inputs:

 Outputs: the states reachable from the initial states that satisfy
          the constraints, once complete

 Purpose: one step of forward reachability with frontier sets. A step
          that is abandoned by a step limit leaves the state unchanged,
          so that it can be resumed.

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Liveness.lean: reachNext (abandoned calls: A12)
// Lean theorems:
//   Proof/Liveness.lean: reachNext_inv, reachNext_complete,
//     reachable_netlistR_closed
std::optional<bdd_enginet::BDD> bdd_enginet::reach_step(bdd_model_checkert &mc)
{
  if(reachable_states.has_value())
    return reachable_states;

  if(!reach_reached.has_value())
  {
    BDD init = mc.constraints();
    for(const auto &i : initial_BDDs)
      init = init & i;
    reach_reached = init;
    reach_frontier = init;
  }

  if(!reach_frontier->is_false())
  {
    BDD reached = *reach_reached, frontier = *reach_frontier;
    BDD from = bdd_options.frontier_restrict
                 ? mgr.restrict_care(frontier, frontier | !reached)
                 : frontier;
    BDD new_frontier = mc.post(from) & !reached;
    // commit only once complete
    reach_reached = reached | new_frontier;
    reach_frontier = new_frontier;
  }

  if(reach_frontier->is_false())
  {
    message.statistics() << "Liveness: reachable states complete"
                         << messaget::eom;
    reachable_states = *reach_reached;
  }

  return reachable_states;
}

/*******************************************************************\

Function: bdd_enginet::fair_reach_step

  Inputs:

 Outputs: the reach_step to pass to EG_fair, or none

 Purpose: The verdict of check_states only depends on the initial
          states that satisfy the constraints, all of which are
          reachable. As the reachable states are closed under
          successors, a fair path from a reachable state stays within
          them, so the fair EG can be computed within the reachable
          states. Computing them may cost more than it saves, so
          EG_fair interleaves their computation with its iterations.

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine: the argument reach of
//   Impl/Liveness.lean: EGfairCode (none if !reach_restrict)
std::function<std::optional<bdd_enginet::BDD>()>
bdd_enginet::fair_reach_step(bdd_model_checkert &mc)
{
  if(!reach_restrict)
    return nullptr;
  return [this, &mc]() { return reach_step(mc); };
}

/*******************************************************************\

Function: bdd_enginet::check_fair_cycle_free

  Inputs: a property !(G F p1 & ... & G F pn)

 Outputs:

 Purpose: The property holds in the states without a path on which
          each p_i holds infinitely often: the complement of the fair
          EG true with the fairness sets p_i.

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Liveness.lean: checkFairCycleFree
//   Spec/Liveness.lean: FairCycleFree (the AIGER justice semantics)
// Lean theorems:
//   Proof/LivenessEngine.lean: checkFairCycleFree_proved_iff,
//     checkFairCycleFree_refuted_iff
void bdd_enginet::check_fair_cycle_free(propertyt &property)
{
  bdd_model_checkert model_checker(mgr, transition_relation, bdd_options);

  const auto fair = fair_cycle_free(property.normalized_expr);
  std::vector<BDD> fairness;
  for(const auto &p : *fair)
    fairness.push_back(CTL(p, model_checker));

  // Only the initial states that satisfy the constraints matter for
  // check_states, so the fair EG may stop early once it has none of them.
  BDD care;
  if(early_exit)
  {
    care = model_checker.constraints();
    for(const auto &i : initial_BDDs)
      care = care & i;
  }

  check_states(
    property,
    !model_checker.EG_fair(
      mgr.True(), fairness, care, fair_reach_step(model_checker)));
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
  else if(expr.id() == ID_not)
  {
    return !CTL(to_not_expr(expr).op(), mc);
  }
  else if(expr.id() == ID_implies)
  {
    return (!CTL(to_binary_expr(expr).lhs(), mc)) |
           CTL(to_binary_expr(expr).rhs(), mc);
  }
  else if(expr.id() == ID_and)
  {
    BDD result = mgr.True();
    for(const auto &op : expr.operands())
      result = result & CTL(op, mc);
    return result;
  }
  else if(expr.id() == ID_or)
  {
    BDD result = mgr.False();
    for(const auto &op : expr.operands())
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
    atomic_propositionst::const_iterator it = atomic_propositions.find(expr);

    if(it != atomic_propositions.end())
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
//   (the earlier version: Impl/Engine.lean: FGsym)
// Lean theorems:
//   Proof/LivenessEngine.lean: FGcode_holds_iff, FGcode_eq_satAFG,
//     FGcode_eq_FGsym
//   Proof/FairEG.lean: FGsym_eq_satAFG
bdd_enginet::BDD bdd_enginet::FGp(const F_exprt &expr, bdd_model_checkert &mc)
{
  PRECONDITION(is_FGp(expr));
  auto &p = to_G_expr(expr.op()).op();
  return !mc.EG_fair(
    mgr.True(),
    {!CTL(p, mc)},
    BDD(),
    FGp_within_reachable ? fair_reach_step(mc) : nullptr);
}

/*******************************************************************\

Function: bdd_enginet::FGp_conjunction

  Inputs: F G p, or a conjunction of F G p and CTL formulas

 Outputs: a BDD for the set of states that satisfies the expression

 Purpose:

\*******************************************************************/

// Lean model, in lean/bdd_engine/BddEngine:
//   Impl/Engine.lean: evalItem, evalItems
// Lean theorems:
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
    for(const auto &op : expr.operands())
      if(op.type().id() == ID_bool && !get_atomic_propositions(op))
        return false;

    return true;
  }
  else
  {
    // do we have it already?
    if(atomic_propositions.find(expr) != atomic_propositions.end())
      return true; // yes

    assert(expr.type().id() == ID_bool);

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

    atomic_propositiont &a = atomic_propositions[expr];

    a.l = l;
    a.bdd = mgr.False();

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

  // Only the nodes in the cone of the roots are needed. The BDD of a node
  // is released once all the nodes that use it have been built.
  std::vector<literalt> roots = bdd_roots();
  for(const auto &v : vars)
    if(!v.second.is_input)
      roots.push_back(netlist.var_map.get_next(v.first));

  std::vector<std::size_t> uses(netlist.nodes.size(), 0);
  std::vector<char> needed(netlist.nodes.size(), 0);
  {
    std::vector<unsigned> stack;
    for(auto l : roots)
      if(!l.is_constant())
      {
        uses[l.var_no()]++; // a root is never released
        stack.push_back(l.var_no());
      }
    while(!stack.empty())
    {
      unsigned i = stack.back();
      stack.pop_back();
      if(needed[i])
        continue;
      needed[i] = 1;
      const netlistt::nodet &n = netlist.nodes[i];
      if(n.is_and())
      {
        for(auto l : {n.a, n.b})
          if(!l.is_constant())
          {
            uses[l.var_no()]++;
            stack.push_back(l.var_no());
          }
      }
    }
  }

  for(std::size_t i = 0; i < netlist.nodes.size(); i++)
  {
    const netlistt::nodet &n = netlist.nodes[i];

    if(!needed[i])
      continue;

    // A node is either an 'and' or a variable/nondet
    if(n.is_and())
    {
      // This relies on the dependency ordering of the AIG
      BDDs[i] = aig2bdd(n.a, BDDs) & aig2bdd(n.b, BDDs);

      for(auto l : {n.a, n.b})
        if(!l.is_constant() && --uses[l.var_no()] == 0)
          BDDs[l.var_no()].clear();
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
      {v.second.current_bdd, v.second.next_bdd, v.second.is_input});
  }

  // Add the next-state variable constraints for
  // the state-holding elements.
  for(const auto &v : vars)
    if(!v.second.is_input)
    {
      literalt next = netlist.var_map.get_next(v.first);
      transition_relation.transition_conjuncts.push_back(
        aig2bdd(next, BDDs) == v.second.next_bdd);
    }

  // general AIG conditions
  for(literalt l : netlist.constraints)
    transition_relation.constraint_conjuncts.push_back(aig2bdd(l, BDDs));

  // initial state conditions
  for(literalt l : initial_literals)
    initial_BDDs.push_back(aig2bdd(l, BDDs));

  // transition conditions
  for(literalt l : netlist.transition)
    transition_relation.transition_conjuncts.push_back(aig2bdd(l, BDDs));

  // atomic propositions
  for(auto &p : atomic_propositions)
    p.second.bdd = aig2bdd(p.second.l, BDDs);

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
