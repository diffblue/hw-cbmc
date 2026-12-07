/*******************************************************************\

Module: Dead-End Detection for Word-Level BMC

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "dead_end_check.h"

#include <util/expr_util.h>
#include <util/find_symbols.h>
#include <util/namespace.h>

#include <temporal-logic/temporal_logic.h>
#include <trans-word-level/instantiate_word_level.h>
#include <trans-word-level/unwind.h>

#include "transition_system.h"

#include <map>
#include <set>

static void collect_conjuncts(const exprt &expr, exprt::operandst &dest)
{
  if(expr.id() == ID_and)
  {
    for(auto &op : expr.operands())
      collect_conjuncts(op, dest);
  }
  else if(expr != true)
    dest.push_back(expr);
}

/// The operand p of an assumption 'always p' with a state predicate p,
/// or nullptr.
const exprt *always_state_predicate(const exprt &expr)
{
  if(expr.id() == ID_sva_always || expr.id() == ID_G || expr.id() == ID_AG)
  {
    auto &op = to_unary_expr(expr).op();
    if(!has_temporal_operator(op))
      return &op;
  }

  return nullptr;
}

/// Are the definitions in \p definitions (lhs identifier -> rhs) acyclic?
static bool acyclic(const std::map<irep_idt, exprt> &definitions)
{
  // 0: not visited, 1: on the stack, 2: done
  std::map<irep_idt, int> mark;

  std::function<bool(const irep_idt &)> visit = [&](const irep_idt &id)
  {
    auto def_it = definitions.find(id);
    if(def_it == definitions.end())
      return true; // not defined here

    int &m = mark[id];
    if(m == 1)
      return false; // cycle
    if(m == 2)
      return true;

    m = 1;
    for(auto &dep : find_symbol_identifiers(def_it->second))
      if(!visit(dep))
        return false;
    mark[id] = 2;
    return true;
  };

  for(auto &[id, _] : definitions)
    if(!visit(id))
      return false;

  return true;
}

bool may_have_dead_ends(
  const transt &trans,
  const transition_systemt &transition_system,
  const ebmc_propertiest &properties)
{
  // An assumption 'always p' can rule out the successors of a state.
  for(auto &property : properties.properties)
    if(
      property.is_assumed() &&
      always_state_predicate(property.normalized_expr) != nullptr)
    {
      return true;
    }

  const namespacet ns(transition_system.symbol_table);

  auto is_state_var_or_input = [&ns](const irep_idt &id)
  {
    const symbolt *symbol;
    if(ns.lookup(id, symbol))
      return false;
    return symbol->is_state_var || symbol->is_input;
  };

  // The in-state constraints must be definitions w == e of distinct
  // variables that are neither state variables nor inputs.
  std::map<irep_idt, exprt> definitions;
  exprt::operandst invar_conjuncts;
  collect_conjuncts(trans.invar(), invar_conjuncts);

  for(auto &c : invar_conjuncts)
  {
    if(c.id() != ID_equal || has_subexpr(c, ID_next_symbol))
      return true;
    auto &lhs = to_equal_expr(c).lhs();
    if(lhs.id() != ID_symbol)
      return true;
    auto &id = to_symbol_expr(lhs).identifier();
    if(is_state_var_or_input(id))
      return true;
    if(!definitions.emplace(id, to_equal_expr(c).rhs()).second)
      return true; // defined twice
  }

  if(!acyclic(definitions))
    return true;

  // The transition constraints must be definitions next(x) == e of
  // distinct state variables, where e does not mention next(...).
  std::set<irep_idt> defined_next;
  exprt::operandst trans_conjuncts;
  collect_conjuncts(trans.trans(), trans_conjuncts);

  for(auto &c : trans_conjuncts)
  {
    if(c.id() != ID_equal)
      return true;
    auto &lhs = to_equal_expr(c).lhs();
    auto &rhs = to_equal_expr(c).rhs();
    if(lhs.id() != ID_next_symbol || has_subexpr(rhs, ID_next_symbol))
      return true;
    if(!defined_next.insert(lhs.get(ID_identifier)).second)
      return true; // defined twice
  }

  return false;
}

dead_end_checkert::dead_end_checkert(
  std::size_t depth,
  const transt &trans,
  const transition_systemt &transition_system,
  const ebmc_propertiest &properties,
  const ebmc_solver_factoryt &solver_factory,
  message_handlert &message_handler)
  : no_timeframes(depth + 1),
    ns(transition_system.symbol_table),
    solver_wrapper(solver_factory(ns, message_handler))
{
  auto &solver = solver_wrapper.decision_procedure();

  // Timeframe 0 is the last state of the trace.
  word_level_unwind_optionst unwind_options;
  unwind_options.add_initial_state = false;
  ::unwind(trans, message_handler, solver, no_timeframes, ns, unwind_options);

  // The assumptions 'always p' hold in every timeframe.
  for(auto &property : properties.properties)
  {
    if(!property.is_assumed())
      continue;

    auto p = always_state_predicate(property.normalized_expr);
    if(p == nullptr)
      continue;

    for(std::size_t t = 0; t < no_timeframes; t++)
      solver.set_to_true(instantiate(*p, t, no_timeframes));
  }

  // The state variables and inputs of timeframe 0 are fixed later, by
  // solver assumptions. Obtain handles now, which freezes them, so that
  // the SAT solver's preprocessing does not eliminate them.
  const auto &module = transition_system.main_symbol->name;
  const auto &symbol_module_map = ns.get_symbol_table().symbol_module_map;
  for(auto it = symbol_module_map.lower_bound(module);
      it != symbol_module_map.upper_bound(module);
      it++)
  {
    const symbolt &symbol = ns.lookup(it->second);
    if(
      (symbol.is_state_var || symbol.is_input) && !symbol.is_type &&
      !symbol.is_macro && symbol.type.id() != ID_module &&
      symbol.type.id() != ID_verilog_module_instance &&
      symbol.type.id() != ID_smv_module_instance)
    {
      (void)solver.handle(instantiate(symbol.symbol_expr(), 0, no_timeframes));
    }
  }
}

bool dead_end_checkert::trace_extends(const trans_tracet &trace)
{
  PRECONDITION(!trace.states.empty());

  // Fix the state variables and the inputs in timeframe 0 to their
  // values in the last state of the trace.
  exprt::operandst equalities;

  for(auto &assignment : trace.states.back().assignments)
  {
    if(assignment.lhs.id() != ID_symbol || assignment.rhs.is_nil())
      continue;

    const symbolt *symbol;
    if(ns.lookup(to_symbol_expr(assignment.lhs).identifier(), symbol))
      continue;

    if(!symbol->is_state_var && !symbol->is_input)
      continue;

    equalities.push_back(instantiate(
      equal_exprt{assignment.lhs, assignment.rhs}, 0, no_timeframes));
  }

  auto &solver = solver_wrapper.decision_procedure();

  // Report a dead end only if the solver says so.
  return solver(conjunction(equalities)) !=
         decision_proceduret::resultt::D_UNSATISFIABLE;
}
