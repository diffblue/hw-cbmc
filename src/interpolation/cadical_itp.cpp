/*******************************************************************\

Module: Craig Interpolation with CaDiCaL

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifdef HAVE_CADICAL

#  include "cadical_itp.h"

#  include <util/exception_utils.h>
#  include <util/invariant.h>
#  include <util/narrow.h>
#  include <util/threeval.h>

#  include <algorithm>
#  include <cadical.hpp>
#  include <map>
#  include <tracer.hpp>
#  include <unordered_map>

/// Records the proof that CaDiCaL produces. Clauses are kept after
/// their deletion, since the interpolant is computed from the cone of
/// the empty clause once the solver is done.
class itp_tracert : public CaDiCaL::Tracer
{
public:
  enum class kindt
  {
    A,
    B,
    DERIVED
  };

  struct clauset
  {
    kindt kind;
    std::vector<int> literals;
    std::vector<int64_t> chain;
  };

  explicit itp_tracert(const cadical_itpt &_owner) : owner(_owner)
  {
  }

  std::unordered_map<int64_t, clauset> clauses;
  int64_t empty_clause_id = 0;

  void add_original_clause(
    int64_t id,
    bool,
    const std::vector<int> &literals,
    bool restored) override
  {
    if(restored)
    {
      // A clause that was removed by, e.g., variable elimination and
      // is now needed again. It keeps what it was before.
      auto entry = weakened.find(sorted(literals));
      INVARIANT(
        entry != weakened.end(), "restored clause must have been weakened");
      clauses[id] = entry->second;
    }
    else
    {
      auto kind = owner.get_partition() == cadical_itpt::partitiont::A
                    ? kindt::A
                    : kindt::B;
      clauses[id] = clauset{kind, literals, {}};
    }

    if(literals.empty() && empty_clause_id == 0)
      empty_clause_id = id;
  }

  void add_derived_clause(
    int64_t id,
    bool,
    int witness,
    const std::vector<int> &literals,
    const std::vector<int64_t> &chain) override
  {
    // RAT clauses (with a witness) are not resolution steps; these are
    // produced only by bounded variable addition, which is disabled.
    INVARIANT(witness == 0, "proof must not contain RAT steps");
    for(auto id : chain)
      INVARIANT(id > 0, "proof must not contain extension steps");

    clauses[id] = clauset{kindt::DERIVED, literals, chain};

    if(literals.empty() && empty_clause_id == 0)
      empty_clause_id = id;
  }

  void weaken_minus(int64_t id, const std::vector<int> &literals) override
  {
    auto entry = clauses.find(id);
    if(entry != clauses.end())
      weakened[sorted(literals)] = entry->second;
  }

  void report_status(int status, int64_t id) override
  {
    if(status == 20 && id != 0)
      empty_clause_id = id;
  }

  void conclude_unsat(
    CaDiCaL::ConclusionType type,
    const std::vector<int64_t> &ids) override
  {
    if(type == CaDiCaL::CONFLICT && ids.size() == 1)
      empty_clause_id = ids.front();
  }

protected:
  const cadical_itpt &owner;
  std::map<std::vector<int>, clauset> weakened;

  static std::vector<int> sorted(std::vector<int> literals)
  {
    std::sort(literals.begin(), literals.end());
    return literals;
  }
};

cadical_itpt::cadical_itpt(message_handlert &message_handler)
  : cnf_solvert(message_handler),
    solver(new CaDiCaL::Solver()),
    tracer(new itp_tracert(*this))
{
  solver->set("quiet", 1);
  // Bounded variable addition introduces extension variables, and its
  // proof steps are not resolution steps.
  solver->set("factor", 0);
  solver->connect_proof_tracer(tracer.get(), true);
}

cadical_itpt::~cadical_itpt()
{
  solver->disconnect_proof_tracer(tracer.get());
}

std::string cadical_itpt::solver_text() const
{
  return std::string("CaDiCaL ") + solver->version() + " with interpolation";
}

tvt cadical_itpt::l_get(literalt a) const
{
  if(a.is_constant())
    return tvt(a.sign());

  if(a.var_no() > narrow<unsigned>(solver->vars()))
    return tvt(tvt::tv_enumt::TV_UNKNOWN);

  const int val = solver->val(a.var_no());

  if(val > 0)
    return tvt(!a.sign());
  else if(val < 0)
    return tvt(a.sign());
  else
    return tvt(tvt::tv_enumt::TV_UNKNOWN);
}

void cadical_itpt::lcnf(const bvt &bv)
{
  for(const auto &lit : bv)
  {
    if(lit.is_true())
      return;
    else if(!lit.is_false())
      INVARIANT(lit.var_no() < no_variables(), "reject out of bound variables");
  }

  if(occurrence.size() < no_variables())
    occurrence.resize(no_variables(), 0);

  const unsigned char mask = partition == partitiont::A ? in_A : in_B;

  for(const auto &lit : bv)
  {
    if(!lit.is_false())
    {
      occurrence[lit.var_no()] |= mask;
      solver->add(lit.dimacs());
    }
  }

  solver->add(0);
  clause_counter++;
}

void cadical_itpt::set_assignment(literalt, bool)
{
  INVARIANT(false, "method not supported");
}

bool cadical_itpt::is_in_conflict(literalt) const
{
  INVARIANT(false, "method not supported");
  return false;
}

bool cadical_itpt::is_shared(literalt::var_not var) const
{
  return var < occurrence.size() && occurrence[var] == (in_A | in_B);
}

propt::resultt cadical_itpt::do_prop_solve(const bvt &assumptions)
{
  INVARIANT(status != statust::ERROR, "there cannot be an error");
  INVARIANT(
    assumptions.empty(),
    "the interpolating solver does not support assumptions");

  log.statistics() << (no_variables() - 1) << " variables, " << clause_counter
                   << " clauses" << messaget::eom;

  switch(solver->solve())
  {
  case 10:
    log.status() << "SAT checker: instance is SATISFIABLE" << messaget::eom;
    status = statust::SAT;
    return resultt::P_SATISFIABLE;
  case 20:
    log.status() << "SAT checker: instance is UNSATISFIABLE" << messaget::eom;
    status = statust::UNSAT;
    return resultt::P_UNSATISFIABLE;
  default:
    throw analysis_exceptiont(
      "solving inside CaDiCaL SAT solver has been interrupted");
  }
}

// Lean model, in lean/interpolation/Interpolation:
//   Impl/McMillan.lean: Labels, originalItp, combine, unitOf, forward,
//     backward, replayItp, stepItp, run, interpolant
// Lean theorems:
//   Proof/McMillan.lean: interpolant_sound, Inv.resolve, replay_inv,
//     forward_falsified, inv_originalA, inv_originalB
itp_aigt::litt cadical_itpt::interpolant(itp_aigt &dest)
{
  PRECONDITION(status == statust::UNSAT);
  INVARIANT(tracer->empty_clause_id != 0, "proof must have an empty clause");

  using kindt = itp_tracert::kindt;
  const auto &clauses = tracer->clauses;

  auto var_of = [](int lit) { return std::size_t(lit < 0 ? -lit : lit); };

  // A variable is A-local if it does not occur in B.
  auto is_A_local = [this](std::size_t var)
  { return var < occurrence.size() && occurrence[var] == in_A; };

  // The partial interpolants of the clauses in the cone of the
  // empty clause.
  std::unordered_map<int64_t, itp_aigt::litt> itp;

  // the values of the literals during the replay of a chain,
  // indexed by variable: 0 unassigned, 1 true, -1 false
  std::vector<signed char> value;
  std::vector<std::size_t> trail;

  auto lit_value = [&value, &var_of](int lit) -> int
  {
    auto var = var_of(lit);
    if(var >= value.size())
      return 0;
    return lit < 0 ? -value[var] : value[var];
  };

  auto assign = [&](int lit)
  {
    auto var = var_of(lit);
    if(var >= value.size())
      value.resize(var + 1, 0);
    if(value[var] == 0)
      trail.push_back(var);
    value[var] = lit < 0 ? -1 : 1;
  };

  // the resolvent during the replay of a chain, by variable
  std::vector<signed char> resolvent;
  std::vector<std::size_t> resolvent_vars;

  auto add_to_resolvent = [&](int lit)
  {
    auto var = var_of(lit);
    if(var >= resolvent.size())
      resolvent.resize(var + 1, 0);
    if(resolvent[var] == 0)
      resolvent_vars.push_back(var);
    resolvent[var] = lit < 0 ? -1 : 1;
  };

  auto in_resolvent = [&](int lit)
  {
    auto var = var_of(lit);
    return var < resolvent.size() && resolvent[var] == (lit < 0 ? -1 : 1);
  };

  auto original_interpolant = [&](const itp_tracert::clauset &clause)
  {
    if(clause.kind == kindt::B)
      return itp_aigt::const_true;

    // A clause: the disjunction of its literals over shared variables
    auto result = itp_aigt::const_false;
    for(auto lit : clause.literals)
    {
      auto var = var_of(lit);
      if(is_shared(narrow_cast<literalt::var_not>(var)))
      {
        auto leaf = dest.leaf(narrow_cast<unsigned>(var));
        result = dest.lor(result, lit < 0 ? itp_aigt::neg(leaf) : leaf);
      }
    }
    return result;
  };

  // Replays the chain of a derived clause as a sequence of resolution
  // steps, and combines the partial interpolants of the antecedents.
  auto derived_interpolant = [&](const itp_tracert::clauset &clause)
  {
    const auto &chain = clause.chain;

    for(auto lit : clause.literals)
      assign(-lit);

    // forward: find the unit literal of each antecedent
    std::vector<int> units;
    units.reserve(chain.size());
    std::size_t conflict = chain.size();

    for(std::size_t i = 0; i < chain.size(); i++)
    {
      const auto &antecedent = clauses.at(chain[i]);
      int unit = 0;
      for(auto lit : antecedent.literals)
      {
        if(lit_value(lit) < 0)
          continue;
        INVARIANT(unit == 0 || unit == lit, "chain must be unit propagation");
        unit = lit;
      }

      if(unit == 0)
      {
        conflict = i;
        break;
      }

      units.push_back(unit);
      assign(unit);
    }

    INVARIANT(conflict < chain.size(), "chain must end in a conflict");

    // backward: resolve, starting from the conflicting clause
    for(auto lit : clauses.at(chain[conflict]).literals)
      add_to_resolvent(lit);

    auto result = itp.at(chain[conflict]);

    for(std::size_t i = conflict; i-- > 0;)
    {
      int unit = units[i];
      if(!in_resolvent(-unit))
        continue; // antecedent not needed

      resolvent[var_of(unit)] = 0;

      for(auto lit : clauses.at(chain[i]).literals)
        if(lit != unit)
          add_to_resolvent(lit);

      auto antecedent_itp = itp.at(chain[i]);

      if(is_A_local(var_of(unit)))
        result = dest.lor(result, antecedent_itp);
      else
        result = dest.land(result, antecedent_itp);
    }

    // clean up
    for(auto var : trail)
      value[var] = 0;
    trail.clear();

    for(auto var : resolvent_vars)
      resolvent[var] = 0;
    resolvent_vars.clear();

    return result;
  };

  INVARIANT(
    clauses.at(tracer->empty_clause_id).literals.empty(),
    "the refutation must end in the empty clause");

  // depth-first, post-order traversal of the cone of the empty clause
  std::vector<std::pair<int64_t, bool>> stack{{tracer->empty_clause_id, false}};

  while(!stack.empty())
  {
    auto [id, expanded] = stack.back();
    stack.pop_back();

    if(itp.find(id) != itp.end())
      continue;

    const auto &clause = clauses.at(id);

    if(clause.kind != kindt::DERIVED)
    {
      itp[id] = original_interpolant(clause);
    }
    else if(!expanded)
    {
      stack.emplace_back(id, true);
      for(auto antecedent : clause.chain)
        if(itp.find(antecedent) == itp.end())
          stack.emplace_back(antecedent, false);
    }
    else
    {
      // Only a tautology has no chain, and a tautology is never an
      // antecedent: no partial interpolant would be sound for it.
      INVARIANT(!clause.chain.empty(), "antecedent must have a chain");
      itp[id] = derived_interpolant(clause);
    }
  }

  return itp.at(tracer->empty_clause_id);
}

#endif // HAVE_CADICAL
