/*******************************************************************\

Module: IC3 SAT Solver Interface

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "ic3_sat.h"

#include <util/invariant.h>

#include <minisat/core/Solver.h>

#include <algorithm>
#include <sstream>

void ic3_gatest::analyze(
  std::size_t no_variables,
  const std::list<bvt> &clauses,
  const std::vector<std::pair<literalt, literalt>> &candidate_fanin,
  const std::vector<bool> &has_candidate_fanin,
  std::vector<bool> &is_gate_clause)
{
  fanin_a.assign(no_variables, NO_VAR);
  fanin_b.assign(no_variables, NO_VAR);
  is_gate_clause.assign(clauses.size(), false);

  auto candidate = [&](unsigned v)
  {
    if(v >= has_candidate_fanin.size() || !has_candidate_fanin[v])
      return false;
    const auto &f = candidate_fanin[v];
    if(f.first.is_constant() || f.second.is_constant())
      return false;
    unsigned a = f.first.var_no(), b = f.second.var_no();
    return a != b && a < v && b < v;
  };

  // The clauses that mention a candidate output o and otherwise only the
  // variables of its fan-in, grouped by o. The output is the largest
  // variable of such a clause.
  std::vector<const bvt *> clause_vec;
  clause_vec.reserve(clauses.size());
  for(const auto &c : clauses)
    clause_vec.push_back(&c);

  std::vector<std::vector<std::size_t>> by_output(no_variables);
  for(std::size_t i = 0; i < clause_vec.size(); i++)
  {
    const auto &c = *clause_vec[i];
    unsigned o = 0;
    bool constant = false;
    for(auto l : c)
    {
      if(l.is_constant())
        constant = true;
      else
        o = std::max(o, l.var_no());
    }
    if(constant || o >= no_variables || !candidate(o))
      continue;
    unsigned a = candidate_fanin[o].first.var_no();
    unsigned b = candidate_fanin[o].second.var_no();
    bool inside = true;
    for(auto l : c)
      if(l.var_no() != o && l.var_no() != a && l.var_no() != b)
        inside = false;
    if(inside)
      by_output[o].push_back(i);
  }

  auto same_set = [](bvt x, bvt y)
  {
    auto cmp = [](literalt p, literalt q) { return p.get() < q.get(); };
    std::sort(x.begin(), x.end(), cmp);
    x.erase(std::unique(x.begin(), x.end()), x.end());
    std::sort(y.begin(), y.end(), cmp);
    y.erase(std::unique(y.begin(), y.end()), y.end());
    return x == y;
  };

  for(unsigned o = 0; o < no_variables; o++)
  {
    const auto &group = by_output[o];
    if(group.size() != 3)
      continue;
    unsigned va = candidate_fanin[o].first.var_no();
    unsigned vb = candidate_fanin[o].second.var_no();

    // The ternary clause O | !A | !B determines O, A and B.
    const bvt *ternary = nullptr;
    for(auto i : group)
      if(clause_vec[i]->size() == 3)
        ternary = clause_vec[i];
    if(ternary == nullptr)
      continue;
    literalt O, nA, nB;
    bool have_o = false, have_a = false, have_b = false;
    for(auto l : *ternary)
    {
      if(l.var_no() == o && !have_o)
        O = l, have_o = true;
      else if(l.var_no() == va && !have_a)
        nA = l, have_a = true;
      else if(l.var_no() == vb && !have_b)
        nB = l, have_b = true;
    }
    if(!have_o || !have_a || !have_b)
      continue;

    const std::vector<bvt> expected = {{O, nA, nB}, {!O, !nA}, {!O, !nB}};
    std::vector<bool> matched(3, false);
    bool ok = true;
    for(auto i : group)
    {
      bool found = false;
      for(std::size_t k = 0; k < 3 && !found; k++)
        if(!matched[k] && same_set(*clause_vec[i], expected[k]))
          matched[k] = found = true;
      ok = ok && found;
    }
    if(!ok)
      continue;

    fanin_a[o] = va;
    fanin_b[o] = vb;
    for(auto i : group)
      is_gate_clause[i] = true;
  }
}

namespace
{
class ic3_minisatt : public ic3_satt
{
public:
  void set_no_variables(std::size_t n) override
  {
    while(S.nVars() < (int)n)
      S.newVar();
  }

  void add_clause(const bvt &clause) override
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

  literalt add_temporary_clause(const bvt &clause) override
  {
    literalt act(S.newVar(), false);
    bvt c;
    c.reserve(clause.size() + 1);
    c.push_back(!act);
    c.insert(c.end(), clause.begin(), clause.end());
    add_clause(c);
    return act;
  }

  void release_temporary(literalt act) override
  {
    S.releaseVar(~to_minisat(act));
  }

  bool computes_domain() const override
  {
    return false;
  }

  void set_decision_var(unsigned v, bool b) override
  {
    S.setDecisionVar(v, b);
  }

  void decide_all() override
  {
    for(IctMinisat::Var v = 0; v < S.nVars(); v++)
      S.setDecisionVar(v, true);
  }

  resultt solve(const bvt &assumptions, int conflict_budget) override
  {
    IctMinisat::vec<IctMinisat::Lit> a;
    for(auto l : assumptions)
    {
      if(l.is_true())
        continue;
      // a false assumption is not expected here
      INVARIANT(!l.is_false(), "assumption must not be false");
      a.push(to_minisat(l));
    }
    if(conflict_budget < 0)
      return S.solve(a) ? resultt::SAT : resultt::UNSAT;
    S.setConfBudget(conflict_budget);
    IctMinisat::lbool r = S.solveLimited(a);
    S.budgetOff();
    if(r == IctMinisat::l_True)
      return resultt::SAT;
    if(r == IctMinisat::l_False)
      return resultt::UNSAT;
    return resultt::UNKNOWN;
  }

  tvt model_value(literalt l) const override
  {
    return to_tv(S.modelValue(to_minisat(l)));
  }

  bool failed(literalt assumption) const override
  {
    return const_cast<IctMinisat::LSet &>(S.conflict)
      .has(~to_minisat(assumption));
  }

  tvt fixed_value(unsigned v) const override
  {
    return to_tv(S.value((IctMinisat::Var)v));
  }

  std::string statistics() const override
  {
    std::ostringstream out;
    out << "solves " << S.solves << " decisions " << S.decisions
        << " propagations " << S.propagations << " conflicts " << S.conflicts;
    return out.str();
  }

private:
  IctMinisat::Solver S;

  static IctMinisat::Lit to_minisat(literalt l)
  {
    return IctMinisat::mkLit(l.var_no(), l.sign());
  }

  static tvt to_tv(IctMinisat::lbool v)
  {
    if(v == IctMinisat::l_True)
      return tvt(true);
    if(v == IctMinisat::l_False)
      return tvt(false);
    return tvt::unknown();
  }
};
} // namespace

std::unique_ptr<ic3_satt> new_ic3_minisat()
{
  return std::make_unique<ic3_minisatt>();
}
