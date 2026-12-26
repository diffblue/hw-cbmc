/*******************************************************************\

Module: CEGAR for BMC: IC3 and BDDs for the Abstract Model

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <ebmc/bdd_model_checker.h>
#include <ebmc/ebmc_error.h>
#ifndef _WIN32
#  include <ic3/ic3_solver.h>
#endif
#include <solvers/bdd/miniBDD/miniBDD.h>

#include "bmc_cegar.h"

#include <algorithm>

bmc_cegart::abstract_resultt bmc_cegart::check_abstraction(literalt p)
{
  switch(abstract_checker)
  {
  case abstract_checkert::BMC:
    return verify(p);
  case abstract_checkert::IC3:
    return verify_ic3(p);
  case abstract_checkert::BDD:
    return verify_bdd(p);
  }

  UNREACHABLE;
}

netlistt bmc_cegart::abstract_netlist() const
{
  netlistt result = netlist;

  // the latch bits that are not visible
  std::vector<var_mapt::vart::bitt *> cut;

  for(auto &[_, var] : result.var_map.map)
  {
    if(var.is_latch())
    {
      for(auto &bit : var.bits)
      {
        if(
          !bit.current.is_constant() &&
          visible.find(bit.current.var_no()) == visible.end())
        {
          cut.push_back(&bit);
        }
      }
    }
  }

  // Their next-state function is a fresh input. Their initial-state
  // constraint remains.
  std::vector<literalt> fresh;
  for(auto bit : cut)
  {
    bit->next = result.new_input();
    fresh.push_back(bit->next);
  }

  // record_as_nondet adds to the map, which invalidates the pointers
  for(auto l : fresh)
    result.var_map.record_as_nondet(l.var_no());

  // the assumptions hold in every timeframe
  for(auto a : assumptions)
    result.constraints.push_back(a);

  return result;
}

bmc_cegart::abstract_resultt bmc_cegart::verify_ic3(literalt p)
{
#ifdef _WIN32
  // The IC3 engine is not built on Windows.
  (void)p;
  throw ebmc_errort{} << "No support for IC3 on Windows";
#else
  message.status() << "Checking abstract model with IC3" << messaget::eom;

  const auto abstract = abstract_netlist();

  ic3_solvert solver{abstract, p, message.get_message_handler()};
  auto result = solver.solve();

  switch(result.outcome)
  {
  case ic3_resultt::outcomet::PROVED:
    return {abstract_resultt::statust::PROVED, solver.number_of_frames()};

  case ic3_resultt::outcomet::REFUTED:
  {
    // The length that IC3 reports may be wrong, e.g., when the initial-state
    // constraint constrains inputs; a counterexample has at most as many
    // transitions as there are frames (see ic3_engine.cpp).
    PRECONDITION(result.counterexample_length >= 1);
    auto bound =
      std::max(result.counterexample_length - 1, solver.number_of_frames());
    message.status() << "Abstract counterexample with at most " << bound
                     << " transitions" << messaget::eom;
    return {abstract_resultt::statust::COUNTEREXAMPLE, bound};
  }
  }

  UNREACHABLE;
#endif
}

namespace
{
// the BDD variable ordering of the BDD engine
struct orderingt
{
  bool operator()(const bv_varidt &a, const bv_varidt &b) const
  {
    if(a.bit_nr == b.bit_nr)
      return a.id < b.id;
    return a.bit_nr < b.bit_nr;
  }
};
} // namespace

/// Backward reachability from the states that violate the property, as
/// in bdd_enginet::check_AGp.
bmc_cegart::abstract_resultt bmc_cegart::verify_bdd(literalt p)
{
  message.status() << "Checking abstract model with BDDs" << messaget::eom;

  const auto abstract = abstract_netlist();

  // the manager must be destroyed after all BDDs
  mini_bdd_mgrt mgr;

  struct vart
  {
    bool is_input;
    mini_bddt current, next;
    literalt current_aig;
  };

  // The cone of influence of the property, the constraints and the
  // initial-state constraint. This omits the next-state functions of the
  // latches that are not visible, e.g., data paths.
  std::vector<bool> in_cone(abstract.nodes.size(), false);
  {
    std::map<literalt::var_not, literalt> next_state;
    for(auto &[_, var] : abstract.var_map.map)
      if(var.is_latch())
        for(auto &bit : var.bits)
          if(!bit.current.is_constant())
            next_state[bit.current.var_no()] = bit.next;

    std::vector<literalt::var_not> stack;
    auto add = [&](literalt l)
    {
      if(!l.is_constant() && !in_cone[l.var_no()])
      {
        in_cone[l.var_no()] = true;
        stack.push_back(l.var_no());
      }
    };

    add(p);
    for(auto l : abstract.constraints)
      add(l);
    for(auto l : abstract.transition)
      add(l);
    for(auto l : abstract.initial)
      add(l);

    while(!stack.empty())
    {
      auto n = stack.back();
      stack.pop_back();
      auto &node = abstract.nodes[n];
      if(node.is_and())
      {
        add(node.a);
        add(node.b);
      }
      else
      {
        auto next_it = next_state.find(n);
        if(next_it != next_state.end())
          add(next_it->second);
      }
    }
  }

  std::map<bv_varidt, vart, orderingt> vars;

  for(auto &[id, var] : abstract.var_map.map)
  {
    if(var.is_latch() || var.is_input() || var.is_nondet())
    {
      for(std::size_t bit_nr = 0; bit_nr < var.bits.size(); bit_nr++)
      {
        auto current = var.bits[bit_nr].current;
        if(current.is_constant() || !in_cone[current.var_no()])
          continue;
        auto &v = vars[bv_varidt{id, bit_nr}];
        v.is_input = !var.is_latch();
        v.current_aig = var.bits[bit_nr].current;
      }
    }
  }

  for(auto &[id, var] : vars)
  {
    std::string s = id.as_string();
    var.current = mgr.Var(s);
    var.next = mgr.Var(s + "'");
  }

  // the BDDs of the AIG nodes
  std::vector<mini_bddt> BDDs(abstract.nodes.size());

  for(auto &[_, var] : vars)
  {
    auto l = var.current_aig;
    if(l.is_constant())
      continue;
    BDDs[l.var_no()] = l.sign() ? !var.current : var.current;
  }

  auto aig2bdd = [&](literalt l) -> mini_bddt
  {
    if(l.is_true())
      return mgr.True();
    if(l.is_false())
      return mgr.False();
    auto &result = BDDs[l.var_no()];
    DATA_INVARIANT(result.is_initialized(), "BDD of AIG node");
    return l.sign() ? !result : result;
  };

  for(std::size_t i = 0; i < abstract.nodes.size(); i++)
  {
    auto &n = abstract.nodes[i];
    if(n.is_and() && in_cone[i])
      BDDs[i] = aig2bdd(n.a) & aig2bdd(n.b);
  }

  bdd_transition_relationt transition_relation;

  for(auto &[id, var] : vars)
  {
    transition_relation.variables.push_back(
      {var.current, var.next, var.is_input});
    if(!var.is_input)
    {
      transition_relation.transition_conjuncts.push_back(
        aig2bdd(abstract.var_map.get_next(id)) == var.next);
    }
  }

  for(auto l : abstract.constraints)
    transition_relation.constraint_conjuncts.push_back(aig2bdd(l));

  for(auto l : abstract.transition)
    transition_relation.transition_conjuncts.push_back(aig2bdd(l));

  mini_bddt initial = mgr.True();
  for(auto l : abstract.initial)
    initial = initial & aig2bdd(l);

  bdd_model_checkert model_checker{transition_relation};

  // Start with the states that violate p, and go backwards until
  // saturation or until reaching an initial state.
  mini_bddt states = !aig2bdd(p);
  for(auto &c : transition_relation.constraint_conjuncts)
    states = states & c;

  for(std::size_t iteration = 1;; iteration++)
  {
    if(!(states & initial).is_false())
    {
      // a counterexample with 'iteration' states
      message.status() << "Abstract counterexample with " << iteration - 1
                       << " transitions" << messaget::eom;
      return {abstract_resultt::statust::COUNTEREXAMPLE, iteration - 1};
    }

    auto set_union = states | model_checker.EX(states);

    if((set_union == states).is_true())
      return {abstract_resultt::statust::PROVED, iteration};

    states = set_union;
  }
}
