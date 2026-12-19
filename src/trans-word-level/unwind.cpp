/*******************************************************************\

Module: Unwinding Transition Systems

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "unwind.h"

#include <util/expr_util.h>
#include <util/find_symbols.h>
#include <util/namespace.h>

#include <solvers/decision_procedure.h>

#include "instantiate_word_level.h"

#include <unordered_map>
#include <unordered_set>
#include <vector>

/// The identifier defined by a constraint of the form 'x = e' or
/// 'next(x) = e', or the empty identifier. The identifiers of symbols
/// and of next_symbols are kept apart by a prefix.
static irep_idt defined_identifier(const exprt &constraint)
{
  if(constraint.id() != ID_equal)
    return irep_idt{};

  const auto &lhs = to_equal_expr(constraint).lhs();

  if(lhs.id() == ID_symbol)
    return "s::" + id2string(lhs.get(ID_identifier));
  else if(lhs.id() == ID_next_symbol)
    return "n::" + id2string(lhs.get(ID_identifier));
  else
    return irep_idt{};
}

/// The identifiers of the symbols and next_symbols that \p expr reads,
/// with the prefixes of \ref defined_identifier
static std::vector<irep_idt> read_identifiers(const exprt &expr)
{
  std::vector<irep_idt> result;
  std::unordered_set<const void *> visited;
  std::vector<const exprt *> stack{&expr};

  while(!stack.empty())
  {
    const exprt &node = *stack.back();
    stack.pop_back();

    if(!visited.insert(&node.read()).second)
      continue;

    if(node.id() == ID_symbol)
      result.push_back("s::" + id2string(node.get(ID_identifier)));
    else if(node.id() == ID_next_symbol)
      result.push_back("n::" + id2string(node.get(ID_identifier)));

    for(auto &op : node.operands())
      stack.push_back(&op);
  }

  return result;
}

/*******************************************************************\

Function: definitional_order

  Inputs: a conjunction of constraints

 Outputs: the same conjuncts, ordered such that a definition
          'x = e' precedes the conjuncts that read 'x'

 Purpose: The decision procedure binds a symbol to the encoding of
          'e' when it processes a constraint 'x = e' and the symbol
          has not been encoded yet (equality propagation), instead of
          introducing a fresh variable and an equality. This only
          applies when 'x' is not read by an earlier constraint.

\*******************************************************************/

exprt::operandst definitional_order(const exprt &constraints)
{
  exprt::operandst conjuncts;

  // flatten the conjunction
  std::vector<const exprt *> stack{&constraints};
  while(!stack.empty())
  {
    const exprt &e = *stack.back();
    stack.pop_back();
    if(e.id() == ID_and)
    {
      for(auto it = e.operands().rbegin(); it != e.operands().rend(); ++it)
        stack.push_back(&*it);
    }
    else if(e != true)
      conjuncts.push_back(e);
  }

  // the first definition of each identifier
  std::unordered_map<irep_idt, std::size_t> definition;
  for(std::size_t i = 0; i < conjuncts.size(); i++)
  {
    auto id = defined_identifier(conjuncts[i]);
    if(!id.empty())
      definition.emplace(id, i);
  }

  exprt::operandst result;
  result.reserve(conjuncts.size());

  enum class statet
  {
    NEW,
    IN_PROGRESS,
    DONE
  };
  std::vector<statet> state(conjuncts.size(), statet::NEW);

  // Depth-first, emitting a definition after the definitions of the
  // identifiers that its right-hand side reads. A cycle is broken
  // where it closes. This uses an explicit stack, as definitions may
  // form long chains.
  auto emit = [&](std::size_t root)
  {
    // (conjunct, operands visited)
    std::vector<std::pair<std::size_t, bool>> work{{root, false}};
    while(!work.empty())
    {
      auto [i, expanded] = work.back();
      work.pop_back();
      if(expanded)
      {
        state[i] = statet::DONE;
        result.push_back(conjuncts[i]);
      }
      else if(state[i] == statet::NEW)
      {
        state[i] = statet::IN_PROGRESS;
        work.emplace_back(i, true);
        for(auto &id : read_identifiers(to_equal_expr(conjuncts[i]).rhs()))
        {
          auto d = definition.find(id);
          if(d != definition.end() && state[d->second] == statet::NEW)
            work.emplace_back(d->second, false);
        }
      }
    }
  };

  // the definitions first
  for(std::size_t i = 0; i < conjuncts.size(); i++)
  {
    auto id = defined_identifier(conjuncts[i]);
    if(!id.empty() && definition.at(id) == i)
      emit(i);
  }

  // then all other constraints, in their original order
  for(std::size_t i = 0; i < conjuncts.size(); i++)
  {
    if(state[i] == statet::NEW)
      result.push_back(conjuncts[i]);
  }

  return result;
}

transt definitional_order(const transt &trans)
{
  return transt{
    trans.id(),
    conjunction(definitional_order(trans.invar())),
    conjunction(definitional_order(trans.init())),
    conjunction(definitional_order(trans.trans())),
    trans.type()};
}

/*******************************************************************\

Function: unwind

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void unwind(
  const transt &trans,
  message_handlert &message_handler,
  decision_proceduret &decision_procedure,
  const mp_integer &from_timeframe,
  const mp_integer &to_timeframe,
  const mp_integer &no_timeframes,
  const namespacet &ns,
  word_level_unwind_optionst options)
{
  PRECONDITION(from_timeframe >= 0);
  PRECONDITION(from_timeframe <= to_timeframe);
  PRECONDITION(to_timeframe <= no_timeframes);

  messaget message{message_handler};
  const exprt &op_invar=trans.invar();
  const exprt &op_init=trans.init();
  const exprt &op_trans=trans.trans();

  // The constraints are added in the order in which the timeframes
  // are visited: the initial state, then, for each timeframe, the
  // in-state constraints and the transition to the next timeframe.
  // Within these, definitions precede the constraints that read the
  // defined symbol. This enables the decision procedure to bind the
  // symbols of most combinational definitions and of the state
  // variables of the next timeframe to the encoding of their
  // definitions, without fresh variables and equalities (see
  // definitional_order). The conjunction of the constraints, and
  // hence the set of solutions, does not depend on the order.
  const transt ordered =
    options.definitional_order ? trans : definitional_order(trans);
  const exprt &invar_ordered = ordered.invar();
  const exprt &trans_ordered = ordered.trans();

  // initial state
  if(options.add_initial_state && from_timeframe == 0 && op_init != true)
  {
    message.progress() << "Initial state" << messaget::eom;
    decision_procedure.set_to_true(
      instantiate(ordered.init(), 0, no_timeframes));
  }

  if(options.add_constraints && op_invar != true)
    message.progress() << "In-state constraints" << messaget::eom;

  message.progress() << "Transition relation" << messaget::eom;

  for(mp_integer t = from_timeframe; t < to_timeframe; ++t)
  {
    // in-state constraints
    if(options.add_constraints && op_invar != true)
    {
      decision_procedure.set_to_true(
        instantiate(invar_ordered, t, no_timeframes));
    }

    // transition to the next timeframe
    if(op_trans != true)
    {
      bool last = (t == no_timeframes - 1);

      if(last)
        message.progress() << "Transition " << t << messaget::eom;
      else
        message.progress() << "Transition " << t << "->" << t + 1
                           << messaget::eom;

      decision_procedure.set_to_true(
        instantiate(trans_ordered, t, no_timeframes));
    }
  }
}

/*******************************************************************\

Function: unwind

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void unwind(
  const transt &trans,
  message_handlert &message_handler,
  decision_proceduret &decision_procedure,
  const mp_integer &no_timeframes,
  const namespacet &ns,
  word_level_unwind_optionst options)
{
  unwind(
    trans,
    message_handler,
    decision_procedure,
    0,
    no_timeframes,
    no_timeframes,
    ns,
    options);
}
