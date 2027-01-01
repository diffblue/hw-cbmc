/*******************************************************************\

Module: IC3 Preprocessing

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Simplification of the netlist transition system before IC3.

#include "ic3_preprocess.h"

#include <util/invariant.h>
#include <util/message.h>
#include <util/threeval.h>

#include <minisat/core/Solver.h>
#include <solvers/sat/cnf_clause_list.h>
#include <trans-netlist/netlist.h>

#include <chrono>
#include <functional>
#include <iomanip>
#include <map>
#include <random>
#include <set>
#include <unordered_map>

namespace
{
/// A cnf_clause_listt that can be instantiated.
class clause_listt : public cnf_clause_listt
{
public:
  explicit clause_listt(message_handlert &mh) : cnf_clause_listt(mh)
  {
  }
  bool is_in_conflict(literalt) const override
  {
    return false;
  }
  void set_assignment(literalt, bool) override
  {
  }
};

using clockt = std::chrono::steady_clock;

double seconds_since(clockt::time_point start)
{
  return std::chrono::duration<double>(clockt::now() - start).count();
}

IctMinisat::Lit to_minisat(literalt l)
{
  return IctMinisat::mkLit(l.var_no(), l.sign());
}

void add_clause(IctMinisat::Solver &S, const bvt &clause)
{
  IctMinisat::vec<IctMinisat::Lit> mc;
  for(auto l : clause)
  {
    if(l.is_true())
      return;
    if(!l.is_false())
      mc.push(to_minisat(l));
  }
  S.addClause(mc);
}

class ic3_preprocessort
{
public:
  ic3_preprocessort(
    const netlistt &_netlist,
    literalt _property,
    message_handlert &_message_handler)
    : netlist(_netlist),
      property(_property),
      message_handler(_message_handler),
      n(netlist.number_of_nodes())
  {
  }

  void operator()(cnft &dest, ic3_encodingt &);

protected:
  const netlistt &netlist;
  literalt property;
  message_handlert &message_handler;
  const std::size_t n;

  // indexed by node number
  std::vector<bool> is_latch;
  std::vector<literalt> latch_next; // next state of the node (not of bit)
  std::vector<tvt> init_unit;       // initial value of latch nodes
  std::vector<bool> has_rep;
  std::vector<literalt> rep; // replacement of latch nodes

  // latch nodes, ascending
  std::vector<std::size_t> latch_nodes;

  // all free nodes (latches, inputs), in the order of the variable map
  std::vector<std::size_t> var_order;

  // conjuncts of the initial state constraint that are not units
  bvt init_general;

  // property, constraints, transition constraints, init_general
  bvt roots;

  void collect();

  literalt subst(literalt l) const
  {
    if(l.is_constant() || !has_rep[l.var_no()])
      return l;
    return rep[l.var_no()] ^ l.sign();
  }

  std::vector<bool> coi() const;

  std::size_t count_latches(const std::vector<bool> &mark) const
  {
    std::size_t c = 0;
    for(auto v : latch_nodes)
      if(mark[v] && !has_rep[v])
        c++;
    return c;
  }

  // Encode the system modulo 'rep', restricted to the nodes in 'mark'.
  // Returns the map from node numbers to solver literals.
  std::vector<literalt> encode(
    cnft &,
    const std::vector<bool> &mark,
    std::vector<ic3_encodingt::gatet> *gates = nullptr);

  bool ternary_constants(const std::vector<bool> &mark);
  std::size_t scorr(const std::vector<bool> &mark);
};

void ic3_preprocessort::collect()
{
  is_latch.resize(n, false);
  latch_next.resize(n);
  init_unit.resize(n, tvt::unknown());
  has_rep.resize(n, false);
  rep.resize(n);

  for(auto v_it : netlist.var_map.sorted())
  {
    const var_mapt::vart &var = v_it->second;
    if(var.is_input() || var.is_nondet())
    {
      for(const auto &bit : var.bits)
        if(!bit.current.is_constant())
          var_order.push_back(bit.current.var_no());
    }
    if(!var.is_latch())
      continue;
    for(const auto &bit : var.bits)
    {
      if(bit.current.is_constant())
        continue;
      auto v = bit.current.var_no();
      PRECONDITION(v < n && netlist.nodes[v].is_var() && !is_latch[v]);
      is_latch[v] = true;
      latch_next[v] = bit.next ^ bit.current.sign();
      latch_nodes.push_back(v);
      var_order.push_back(v);
    }
  }

  // the remaining free nodes; remove duplicates
  {
    std::vector<bool> listed(n, false);
    std::vector<std::size_t> order;
    for(std::size_t i = 0; i < var_order.size() + n; i++)
    {
      std::size_t v =
        i < var_order.size() ? var_order[i] : i - var_order.size();
      if(v < n && netlist.nodes[v].is_var() && !listed[v])
      {
        listed[v] = true;
        order.push_back(v);
      }
    }
    var_order = std::move(order);
  }

  std::sort(latch_nodes.begin(), latch_nodes.end());

  // Split the initial state constraint into conjuncts; collect the
  // unit literals on latches.
  std::map<std::size_t, bvt> units;
  bvt stack(netlist.initial.begin(), netlist.initial.end());
  std::set<unsigned> seen; // the AND tree may share subtrees
  while(!stack.empty())
  {
    literalt l = stack.back();
    stack.pop_back();
    if(l.is_true() || !seen.insert(l.get()).second)
      continue;
    if(!l.is_constant() && !l.sign() && netlist.get_node(l).is_and())
    {
      stack.push_back(netlist.get_node(l).a);
      stack.push_back(netlist.get_node(l).b);
    }
    else if(!l.is_constant() && is_latch[l.var_no()])
      units[l.var_no()].push_back(l);
    else
      init_general.push_back(l);
  }

  for(auto &[v, lits] : units)
  {
    bool consistent = true;
    for(auto l : lits)
      consistent = consistent && l == lits.front();
    if(consistent)
      init_unit[v] = tvt(!lits.front().sign());
    else
      init_general.insert(init_general.end(), lits.begin(), lits.end());
  }

  roots.push_back(property);
  roots.insert(
    roots.end(), netlist.constraints.begin(), netlist.constraints.end());
  roots.insert(
    roots.end(), netlist.transition.begin(), netlist.transition.end());
  roots.insert(roots.end(), init_general.begin(), init_general.end());
}

std::vector<bool> ic3_preprocessort::coi() const
{
  std::vector<bool> mark(n, false);
  std::vector<std::size_t> stack;

  auto visit = [&](literalt l)
  {
    if(!l.is_constant() && !mark[l.var_no()])
    {
      mark[l.var_no()] = true;
      stack.push_back(l.var_no());
    }
  };

  for(auto l : roots)
    visit(l);

  while(!stack.empty())
  {
    auto v = stack.back();
    stack.pop_back();
    const auto &node = netlist.nodes[v];
    if(node.is_and())
    {
      visit(node.a);
      visit(node.b);
    }
    else if(is_latch[v])
    {
      if(has_rep[v])
        visit(rep[v]);
      else
        visit(latch_next[v]);
    }
  }

  return mark;
}

std::vector<literalt> ic3_preprocessort::encode(
  cnft &dest,
  const std::vector<bool> &mark,
  std::vector<ic3_encodingt::gatet> *gates)
{
  std::vector<literalt> map(n, literalt{});

  auto translate = [&map](literalt l) -> literalt
  {
    if(l.is_constant())
      return l;
    return map[l.var_no()] ^ l.sign();
  };

  // free variables first
  for(std::size_t v = 0; v < n; v++)
    if(mark[v] && netlist.nodes[v].is_var() && !has_rep[v])
      map[v] = dest.new_variable();

  for(std::size_t v = 0; v < n; v++)
    if(mark[v] && has_rep[v])
    {
      PRECONDITION(rep[v].is_constant() || !has_rep[rep[v].var_no()]);
      map[v] = translate(rep[v]);
    }

  // AND gates, with constant propagation and structural hashing
  std::unordered_map<unsigned long long, literalt> strash;

  for(std::size_t v = 0; v < n; v++)
  {
    const auto &node = netlist.nodes[v];
    if(!mark[v] || !node.is_and())
      continue;

    literalt a = translate(node.a), b = translate(node.b);
    if(a.is_false() || b.is_false() || a == !b)
      map[v] = const_literal(false);
    else if(a.is_true())
      map[v] = b;
    else if(b.is_true() || a == b)
      map[v] = a;
    else
    {
      if(b.get() < a.get())
        std::swap(a, b);
      auto key = (static_cast<unsigned long long>(a.get()) << 32) | b.get();
      auto entry = strash.emplace(key, literalt{});
      if(entry.second)
      {
        literalt o = dest.new_variable();
        dest.gate_and(a, b, o);
        if(gates != nullptr)
          gates->push_back({o, a, b});
        entry.first->second = o;
      }
      map[v] = entry.first->second;
    }
  }

  return map;
}

/// Ternary simulation from the initial state with all inputs X,
/// iterated to a fixpoint (a latch whose value changes becomes X).
/// The latches that keep a binary value are constant in all
/// reachable states. Returns false if the time budget was exceeded.
bool ic3_preprocessort::ternary_constants(const std::vector<bool> &mark)
{
  const auto start = clockt::now();
  constexpr double time_limit = 2.0;

  // 0, 1, 2 = X
  std::vector<unsigned char> val(n, 2);

  auto value = [&val](literalt l) -> unsigned char
  {
    if(l.is_constant())
      return l.is_true() ? 1 : 0;
    unsigned char v = val[l.var_no()];
    return v == 2 ? 2 : v ^ (unsigned char)l.sign();
  };

  std::vector<std::size_t> latches, gates;
  for(auto v : latch_nodes)
    if(mark[v] && !has_rep[v])
    {
      latches.push_back(v);
      tvt i = init_unit[v];
      val[v] = i.is_unknown() ? 2 : i.is_true() ? 1 : 0;
    }

  for(std::size_t v = 0; v < n; v++)
    if(mark[v] && netlist.nodes[v].is_and())
      gates.push_back(v);

  std::vector<unsigned char> next_val(latches.size());

  while(true)
  {
    if(seconds_since(start) > time_limit)
      return false;

    for(auto v : gates)
    {
      const auto &node = netlist.nodes[v];
      auto a = value(node.a), b = value(node.b);
      val[v] = (a == 0 || b == 0) ? 0 : (a == 1 && b == 1) ? 1 : 2;
    }

    for(std::size_t i = 0; i < latches.size(); i++)
      next_val[i] = value(latch_next[latches[i]]);

    bool changed = false;
    for(std::size_t i = 0; i < latches.size(); i++)
    {
      auto v = latches[i];
      if(val[v] != 2 && next_val[i] != val[v])
      {
        val[v] = 2;
        changed = true;
      }
    }

    if(!changed)
      break;
  }

  for(auto v : latches)
    if(val[v] != 2)
    {
      has_rep[v] = true;
      rep[v] = const_literal(val[v] == 1);
    }

  return true;
}

struct signature_hasht
{
  std::size_t operator()(const std::vector<std::uint64_t> &s) const
  {
    std::size_t h = 0;
    for(auto w : s)
      h = h * 0x9e3779b97f4a7c15ULL + w;
    return h;
  }
};

/// A literal equivalent to a != b, with constant folding.
static literalt make_xor(IctMinisat::Solver &S, literalt a, literalt b)
{
  if(a.is_constant())
    return a.is_true() ? !b : b;
  if(b.is_constant())
    return b.is_true() ? !a : a;
  if(a == b)
    return const_literal(false);
  if(a == !b)
    return const_literal(true);
  literalt x{static_cast<literalt::var_not>(S.newVar()), false};
  add_clause(S, {!x, a, b});
  add_clause(S, {!x, !a, !b});
  add_clause(S, {x, a, !b});
  add_clause(S, {x, !a, b});
  return x;
}

/// Signal correspondence on latches, by simultaneous induction
/// (van Eijk; cf. rIC3's scorr.rs, which checks pairs separately).
/// Candidate classes of latches with equal or complementary values
/// under random simulation are refined with the initial states, and
/// then with counterexamples to induction, until the conjunction of
/// all candidate equivalences holds initially and is inductive: when
/// all equivalences hold in a state that satisfies the invariant
/// constraints, they hold in every successor. Then they hold in every
/// reachable state, and each latch is merged into the first member of
/// its class (or the constant). Nothing is merged when the time limit
/// is exceeded. Returns the number of merged latches.
std::size_t ic3_preprocessort::scorr(const std::vector<bool> &mark)
{
  const auto start = clockt::now();
  constexpr double time_limit = 5.0;
  constexpr std::size_t steps = 32;
  constexpr int conflict_budget = 1000;
  messaget message{message_handler};

  std::vector<std::size_t> latches, gates, inputs, fixed;
  for(std::size_t v = 0; v < n; v++)
  {
    if(!mark[v])
      continue;
    if(netlist.nodes[v].is_and())
      gates.push_back(v);
    else if(!is_latch[v])
      inputs.push_back(v);
    else if(has_rep[v])
      fixed.push_back(v);
    else
      latches.push_back(v);
  }

  if(latches.empty())
    return 0;

  const bool has_constraints =
    !netlist.constraints.empty() || !netlist.transition.empty();

  // bit-parallel simulation, 64 lanes
  std::mt19937_64 rng(0);
  std::vector<std::uint64_t> val(n, 0);
  auto value = [&val](literalt l) -> std::uint64_t
  {
    if(l.is_constant())
      return l.is_true() ? ~std::uint64_t(0) : 0;
    return val[l.var_no()] ^ (l.sign() ? ~std::uint64_t(0) : 0);
  };
  // evaluate, given the values of the free latches and the inputs
  auto evaluate = [&]()
  {
    for(auto v : fixed)
      val[v] = value(rep[v]);
    for(auto v : latches)
      if(has_rep[v])
        val[v] = value(rep[v]);
    for(auto v : gates)
      val[v] = value(netlist.nodes[v].a) & value(netlist.nodes[v].b);
  };
  auto next_value = [&](literalt l)
  {
    return l.is_constant() ? value(l)
                           : value(latch_next[l.var_no()] ^ l.sign());
  };

  // random simulation from the initial states
  std::vector<std::vector<std::uint64_t>> sig(n);
  for(auto v : latches)
  {
    tvt i = init_unit[v];
    val[v] = i.is_unknown() ? rng() : i.is_true() ? ~std::uint64_t(0) : 0;
  }
  // Random inputs may violate the constraints, and separate latches
  // that are equivalent in the constrained system. Use the initial
  // values only when there are constraints.
  const std::size_t sim_steps = has_constraints ? 1 : steps;
  std::vector<std::uint64_t> next_val(latches.size());
  for(std::size_t step = 0; step < sim_steps; step++)
  {
    for(auto v : latches)
      sig[v].push_back(val[v]);
    for(auto v : inputs)
      val[v] = rng();
    evaluate();
    for(std::size_t i = 0; i < latches.size(); i++)
      next_val[i] = value(latch_next[latches[i]]);
    for(std::size_t i = 0; i < latches.size(); i++)
      val[latches[i]] = next_val[i];
  }

  // The candidate classes; each member is a literal that is equal to
  // the first member. The constant class is first, and has the
  // constant 'false' as first member.
  std::vector<std::vector<literalt>> classes;
  {
    std::unordered_map<std::vector<std::uint64_t>, std::size_t, signature_hasht>
      index;
    index[std::vector<std::uint64_t>(sim_steps, 0)] = 0;
    classes.push_back({const_literal(false)});
    for(auto v : latches)
    {
      auto &s = sig[v];
      bool pol = s.front() & 1;
      if(pol)
        for(auto &w : s)
          w = ~w;
      auto entry = index.emplace(std::move(s), classes.size());
      if(entry.second)
        classes.emplace_back();
      classes[entry.first->second].push_back(
        literalt{static_cast<literalt::var_not>(v), pol});
    }
  }

  // the class of each latch node
  std::vector<std::size_t> class_of(n, 0);
  auto update_class_of = [&]()
  {
    for(std::size_t c = 0; c < classes.size(); c++)
      for(auto l : classes[c])
        if(!l.is_constant())
          class_of[l.var_no()] = c;
  };

  // Split every class by the given valuation of its members.
  auto refine = [&](const std::function<std::uint64_t(literalt)> &value_of)
  {
    std::size_t size = classes.size();
    for(std::size_t c = 0; c < size; c++)
    {
      if(classes[c].size() < 2)
        continue;
      std::uint64_t w0 = value_of(classes[c][0]);
      bool uniform = true;
      for(auto l : classes[c])
        if(value_of(l) != w0)
        {
          uniform = false;
          break;
        }
      if(uniform)
        continue;
      std::vector<literalt> same;
      std::map<std::uint64_t, std::size_t> other;
      for(auto l : classes[c])
      {
        std::uint64_t w = value_of(l);
        if(w == w0)
          same.push_back(l);
        else
        {
          auto entry = other.emplace(w, classes.size());
          if(entry.second)
            classes.emplace_back();
          classes[entry.first->second].push_back(l);
          if(!l.is_constant())
            class_of[l.var_no()] = entry.first->second;
        }
      }
      classes[c] = std::move(same);
    }
  };

  // remove the given member from its class
  auto drop = [&](literalt l)
  {
    auto &c = classes[class_of[l.var_no()]];
    c.erase(std::find(c.begin(), c.end(), l));
    class_of[l.var_no()] = classes.size();
    classes.push_back({l});
  };

  auto same_class = [&](literalt a, literalt b)
  {
    if(a.is_constant())
      return class_of[b.var_no()] == 0;
    return class_of[a.var_no()] == class_of[b.var_no()];
  };

  auto model_value = [](const IctMinisat::Solver &S, literalt l) -> bool
  {
    if(l.is_constant())
      return l.is_true();
    return S.modelValue(to_minisat(l)) == IctMinisat::l_True;
  };

  // Build a solver for the encoding of the current system,
  // deciding on the free variables only.
  auto make_solver = [&](
                       IctMinisat::Solver &S,
                       clause_listt &cnf,
                       const std::vector<literalt> &map,
                       bool decide)
  {
    auto translate = [&map](literalt l)
    { return l.is_constant() ? l : map[l.var_no()] ^ l.sign(); };
    while(S.nVars() < (int)cnf.no_variables())
      S.newVar();
    for(const auto &clause : cnf.get_clauses())
      add_clause(S, clause);
    for(IctMinisat::Var v = 0; v < S.nVars(); v++)
      S.setDecisionVar(v, false);
    for(std::size_t v = 0; v < n && decide; v++)
      if(mark[v] && netlist.nodes[v].is_var() && !map[v].is_constant())
        S.setDecisionVar(map[v].var_no(), true);
    for(auto c : netlist.constraints)
      add_clause(S, {translate(c)});
    for(auto c : netlist.transition)
      add_clause(S, {translate(c)});
  };

  // solve with the single assumption l
  std::size_t sat_calls = 0;
  auto solve = [&](IctMinisat::Solver &S, literalt l) -> IctMinisat::lbool
  {
    if(l.is_false() || !S.okay())
      return IctMinisat::l_False;
    IctMinisat::vec<IctMinisat::Lit> assumptions;
    if(!l.is_true())
      assumptions.push(to_minisat(l));
    S.setConfBudget(conflict_budget);
    sat_calls++;
    return S.solveLimited(assumptions);
  };

  auto next_netlist = [this](literalt l) -> literalt
  { return l.is_constant() ? l : latch_next[l.var_no()] ^ l.sign(); };

  // the free nodes (latches, inputs) that the given literals depend on,
  // modulo the replacements
  std::vector<std::size_t> stamp(n, 0);
  std::size_t current_stamp = 0;
  auto cone_support = [&](const bvt &roots)
  {
    current_stamp++;
    std::vector<std::size_t> result, stack;
    auto visit = [&](literalt l)
    {
      l = subst(l);
      if(!l.is_constant() && stamp[l.var_no()] != current_stamp)
      {
        stamp[l.var_no()] = current_stamp;
        stack.push_back(l.var_no());
      }
    };
    for(auto l : roots)
      visit(l);
    while(!stack.empty())
    {
      auto v = stack.back();
      stack.pop_back();
      const auto &node = netlist.nodes[v];
      if(node.is_and())
      {
        visit(node.a);
        visit(node.b);
      }
      else
        result.push_back(v);
    }
    return result;
  };

  // Nothing to gain when no state violates the property.
  {
    clause_listt cnf(message_handler);
    auto map = encode(cnf, mark);
    IctMinisat::Solver S;
    make_solver(S, cnf, map, true);
    literalt p = property.is_constant()
                   ? property
                   : map[property.var_no()] ^ property.sign();
    if(solve(S, !p) == IctMinisat::l_False)
    {
      message.statistics() << "IC3 preprocessing: property holds in all "
                           << "states, no scorr" << messaget::eom;
      return 0;
    }
  }

  update_class_of();
  bool timeout = false;
  std::size_t iterations = 0;

  // base case: the initial states satisfy the equivalences
  {
    clause_listt cnf(message_handler);
    auto map = encode(cnf, mark);
    auto translate = [&map](literalt l)
    { return l.is_constant() ? l : map[l.var_no()] ^ l.sign(); };

    IctMinisat::Solver S;
    make_solver(S, cnf, map, true);
    for(auto c : init_general)
      add_clause(S, {translate(c)});
    for(auto v : latches)
      if(!init_unit[v].is_unknown())
        add_clause(
          S,
          {translate(literalt{
            static_cast<literalt::var_not>(v), !init_unit[v].is_true()})});

    for(std::size_t c = 0; c < classes.size() && !timeout; c++)
    {
      for(std::size_t i = 1; i < classes[c].size(); i++)
      {
        if(seconds_since(start) > time_limit)
        {
          timeout = true;
          break;
        }
        literalt a = classes[c][0], b = classes[c][i];
        auto r = solve(S, make_xor(S, translate(a), translate(b)));
        if(r == IctMinisat::l_True)
          refine([&](literalt l)
                 { return model_value(S, translate(l)) ? 1 : 0; });
        else if(r == IctMinisat::l_Undef)
          drop(b);
        else
          continue;
        i = 0; // the class has changed
      }
    }
  }

  // induction step
  while(!timeout)
  {
    iterations++;

    // assume the candidate equivalences by merging the latches
    for(const auto &c : classes)
      for(std::size_t i = 1; i < c.size(); i++)
      {
        has_rep[c[i].var_no()] = true;
        rep[c[i].var_no()] = c[0] ^ c[i].sign();
      }

    clause_listt cnf(message_handler);
    auto map = encode(cnf, mark);
    auto translate = [&map](literalt l)
    { return l.is_constant() ? l : map[l.var_no()] ^ l.sign(); };
    auto next = [&](literalt l) {
      return l.is_constant() ? l : translate(latch_next[l.var_no()] ^ l.sign());
    };

    // Without constraints, the decisions are restricted to the support
    // of the query, as GipSAT does with its domain: a partial model
    // extends to a counterexample with any values of the other free
    // variables. Constraints might forbid some of these values.
    IctMinisat::Solver S;
    make_solver(S, cnf, map, has_constraints);

    std::vector<std::pair<literalt, literalt>> pairs;
    for(const auto &c : classes)
      for(std::size_t i = 1; i < c.size(); i++)
        pairs.emplace_back(c[0], c[i]);

    // Check each pair. A counterexample to induction refines all
    // classes; its state satisfies the candidate equivalences of this
    // iteration, hence also those of any refinement.
    bool changed = false;
    for(auto [a, b] : pairs)
    {
      if(seconds_since(start) > time_limit)
      {
        timeout = true;
        break;
      }
      if(!same_class(a, b))
        continue;
      std::vector<std::size_t> support;
      if(!has_constraints)
      {
        support = cone_support({next_netlist(a), next_netlist(b)});
        for(auto v : support)
          S.setDecisionVar(map[v].var_no(), true);
      }
      auto r = solve(S, make_xor(S, next(a), next(b)));
      if(r == IctMinisat::l_True)
      {
        // Simulate the successors of the state. Without constraints,
        // 63 more lanes take random values for the variables that are
        // unassigned in the model, and for the inputs.
        auto lane_value = [&](std::size_t v, bool is_input) -> std::uint64_t
        {
          auto m = S.modelValue(to_minisat(map[v]));
          if(has_constraints)
            return m == IctMinisat::l_True ? ~std::uint64_t(0) : 0;
          std::uint64_t r = rng();
          if(m == IctMinisat::l_True)
            return is_input ? r | 1 : ~std::uint64_t(0);
          if(m == IctMinisat::l_False)
            return is_input ? r & ~std::uint64_t(1) : 0;
          return r;
        };
        for(auto v : latches)
          if(!has_rep[v])
            val[v] = lane_value(v, false);
        for(auto v : inputs)
          val[v] = lane_value(v, true);
        evaluate();
        refine(next_value);
      }
      else if(r == IctMinisat::l_Undef)
        drop(b);

      for(auto v : support)
        S.setDecisionVar(map[v].var_no(), false);

      if(r != IctMinisat::l_False)
        changed = true;
    }

    for(const auto &c : classes)
      for(auto l : c)
        if(!l.is_constant())
          has_rep[l.var_no()] = false;

    if(!changed)
      break;
  }

  std::size_t merged = 0;
  if(!timeout)
  {
    for(const auto &c : classes)
      for(std::size_t i = 1; i < c.size(); i++)
      {
        has_rep[c[i].var_no()] = true;
        rep[c[i].var_no()] = c[0] ^ c[i].sign();
        merged++;
      }
  }

  message.statistics() << "IC3 preprocessing: scorr "
                       << (timeout ? "timeout, " : "") << "merged " << merged
                       << " of " << latches.size() << " latches with "
                       << sat_calls << " SAT calls in " << iterations
                       << " iterations in " << std::fixed
                       << std::setprecision(3) << seconds_since(start) << "s"
                       << messaget::eom;

  return merged;
}

void ic3_preprocessort::operator()(cnft &dest, ic3_encodingt &result)
{
  const auto start = clockt::now();
  messaget message{message_handler};

  collect();

  auto mark = coi();
  const std::size_t latches_in_coi = count_latches(mark);

  std::size_t constant = 0;
  if(ternary_constants(mark))
  {
    mark = coi();
    constant = latches_in_coi - count_latches(mark);
  }

  if(scorr(mark) != 0)
    mark = coi();

  auto map = encode(dest, mark, &result.gates);

  auto translate = [&map](literalt l)
  { return l.is_constant() ? l : map[l.var_no()] ^ l.sign(); };

  for(auto v : var_order)
  {
    if(!mark[v])
      continue;
    if(is_latch[v])
    {
      if(!init_unit[v].is_unknown())
        result.init.push_back(translate(literalt(
          static_cast<literalt::var_not>(v), !init_unit[v].is_true())));
      if(!has_rep[v])
        result.latches.push_back({map[v], translate(latch_next[v])});
    }
    else
      result.inputs.push_back(map[v]);
  }

  for(auto l : init_general)
    result.init.push_back(translate(l));

  for(auto c : netlist.constraints)
    result.constraints.push_back(translate(c));

  for(auto c : netlist.transition)
    result.transition.push_back(translate(c));

  result.property = translate(property);

  message.statistics() << "IC3 preprocessing: " << latch_nodes.size()
                       << " latches, " << latches_in_coi << " in COI, "
                       << constant
                       << " constant; result: " << result.latches.size()
                       << " latches, " << result.inputs.size() << " inputs, "
                       << dest.no_variables() << " variables, "
                       << dest.no_clauses() << " clauses in " << std::fixed
                       << std::setprecision(3) << seconds_since(start) << "s"
                       << messaget::eom;
}

} // namespace

void ic3_preprocess_and_encode(
  const netlistt &netlist,
  literalt property,
  cnft &dest,
  ic3_encodingt &result,
  message_handlert &message_handler)
{
  ic3_preprocessort{netlist, property, message_handler}(dest, result);
}
