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

#  include <cadical.hpp>
#  include <functional>
#  include <optional>
#  include <set>
#  include <tracer.hpp>
#  include <unordered_map>
#  include <unordered_set>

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
    // CaDiCaL restores clauses that it weakened only when solving
    // incrementally, and cadical_itpt solves once.
    INVARIANT(!restored, "proof must not restore clauses");

    auto kind = owner.get_partition() == cadical_itpt::partitiont::A ? kindt::A
                                                                     : kindt::B;
    clauses[id] = clauset{kind, literals, {}};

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

// The interpolant is computed from the LRAT proof following "DRUPing for
// Interpolants" (Gurfinkel and Vizel, FMCAD 2014), with the hints of the
// LRAT chains in place of a DRUP checker:
//
// 1. Trimming: backward from the empty clause, in decreasing order of the
//    ids, each lemma in the core is derived again by unit propagation over
//    the antecedents of its chain, preferring the clauses that are already
//    in the core; only the antecedents that the derivation needs join the
//    core.
// 2. Replay: forward, each lemma of the core is derived again with the
//    propagation ordered by the partition of the antecedents.
// 3. Coloring: a lemma that is derived from A-colored clauses only, over
//    variables of A, is A-colored, and gets the partial interpolant of an
//    A clause; a lemma derived from B-colored clauses only, over variables
//    of B, is B-colored, and gets 'true'.
//
// The derivations of steps 1 and 2 are a search, which need not be trusted:
// the forward pass of the replay checks each chain that is used.
//
// Lean model, in lean/interpolation/Interpolation:
//   Impl/McMillan.lean: Labels, Color, originalItp, combine, unitOf, forward,
//     backward, replayItp, colorOf, stepItp, run, interpolant
// Lean theorems:
//   Proof/McMillan.lean: interpolant_sound, Inv.resolve, replay_inv,
//     forward_falsified, forward_sound, inv_originalA, inv_originalB,
//     inv_coloredA, inv_coloredB
itp_aigt::litt cadical_itpt::interpolant(itp_aigt &dest)
{
  PRECONDITION(status == statust::UNSAT);
  INVARIANT(tracer->empty_clause_id != 0, "proof must have an empty clause");

  using kindt = itp_tracert::kindt;
  const auto &clauses = tracer->clauses;
  const int64_t empty_id = tracer->empty_clause_id;

  INVARIANT(
    clauses.at(empty_id).literals.empty(),
    "the refutation must end in the empty clause");

  auto var_of = [](int lit) { return std::size_t(lit < 0 ? -lit : lit); };

  auto occurs_in = [this](std::size_t var, unsigned char mask)
  { return var < occurrence.size() && (occurrence[var] & mask) != 0; };

  // A variable is A-local if it does not occur in B.
  auto is_A_local = [this](std::size_t var)
  { return var < occurrence.size() && occurrence[var] == in_A; };

  // the values of the literals during the replay of a chain,
  // indexed by variable: 0 unassigned, 1 true, -1 false
  std::vector<signed char> value;
  // the clause that propagated the variable, 0 for the negated lemma
  std::vector<int64_t> reason;
  std::vector<std::size_t> trail;

  auto lit_value = [&value, &var_of](int lit) -> int
  {
    auto var = var_of(lit);
    if(var >= value.size())
      return 0;
    return lit < 0 ? -value[var] : value[var];
  };

  auto assign = [&](int lit, int64_t why)
  {
    auto var = var_of(lit);
    if(var >= value.size())
    {
      value.resize(var + 1, 0);
      reason.resize(var + 1, 0);
    }
    if(value[var] == 0)
      trail.push_back(var);
    value[var] = lit < 0 ? -1 : 1;
    reason[var] = why;
  };

  auto clear_assignment = [&]()
  {
    for(auto var : trail)
    {
      value[var] = 0;
      reason[var] = 0;
    }
    trail.clear();
  };

  // Searches for a derivation of the lemma with the literals D by unit
  // propagation over the candidate clauses. A candidate with a smaller
  // priority is used first; a negative priority excludes it. Returns the
  // antecedents that the conflict needs, in the order of propagation,
  // ending with the conflicting clause.
  auto derive = [&](
                  const std::vector<int> &D,
                  const std::vector<int64_t> &candidates,
                  const std::function<int(int64_t)> &priority)
    -> std::optional<std::vector<int64_t>>
  {
    std::vector<std::vector<int64_t>> classes;
    for(auto id : candidates)
    {
      int p = priority(id);
      if(p < 0)
        continue;
      if(classes.size() <= std::size_t(p))
        classes.resize(p + 1);
      classes[p].push_back(id);
    }

    for(auto lit : D)
    {
      if(lit_value(lit) > 0)
      {
        clear_assignment(); // a tautology
        return {};
      }
      assign(-lit, 0);
    }

    std::unordered_set<int64_t> used;
    std::vector<int64_t> propagated;
    int64_t conflict = 0;

    while(conflict == 0)
    {
      bool progress = false;
      for(const auto &clause_class : classes)
      {
        int64_t unit_id = 0;
        int unit_lit = 0;
        for(auto id : clause_class)
        {
          if(used.count(id) != 0)
            continue;
          int unit = 0;
          bool several = false, satisfied = false;
          for(auto lit : clauses.at(id).literals)
          {
            int v = lit_value(lit);
            if(v < 0)
              continue;
            if(v > 0)
              satisfied = true;
            if(unit != 0 && unit != lit)
              several = true;
            unit = lit;
          }
          if(unit == 0)
          {
            conflict = id;
            break;
          }
          if(!several && !satisfied && unit_id == 0)
          {
            unit_id = id;
            unit_lit = unit;
          }
        }
        if(conflict != 0)
          break;
        if(unit_id != 0)
        {
          assign(unit_lit, unit_id);
          used.insert(unit_id);
          propagated.push_back(unit_id);
          progress = true;
          break; // start again with the first class
        }
      }
      if(conflict == 0 && !progress)
      {
        clear_assignment();
        return {};
      }
    }

    // the antecedents that the conflict needs
    std::unordered_set<int64_t> needed;
    std::vector<int64_t> work{conflict};
    while(!work.empty())
    {
      auto id = work.back();
      work.pop_back();
      for(auto lit : clauses.at(id).literals)
      {
        auto var = var_of(lit);
        auto why = var < reason.size() ? reason[var] : 0;
        if(why != 0 && why != id && needed.insert(why).second)
          work.push_back(why);
      }
    }

    clear_assignment();

    std::vector<int64_t> result;
    for(auto id : propagated)
      if(needed.count(id) != 0)
        result.push_back(id);
    result.push_back(conflict);
    return result;
  };

  // 1. Trimming

  std::unordered_map<int64_t, std::vector<int64_t>> trimmed;
  std::unordered_set<int64_t> core{empty_id};
  std::set<int64_t, std::greater<int64_t>> pending{empty_id};

  while(!pending.empty())
  {
    auto id = *pending.begin();
    pending.erase(pending.begin());

    const auto &clause = clauses.at(id);
    if(clause.kind != kindt::DERIVED)
      continue;

    // Only a tautology has no chain, and a tautology is never an
    // antecedent: no partial interpolant would be sound for it.
    INVARIANT(!clause.chain.empty(), "antecedent must have a chain");

    auto chain = derive(
                   clause.literals,
                   clause.chain,
                   [&core](int64_t a) { return core.count(a) != 0 ? 0 : 1; })
                   .value_or(clause.chain);

    for(auto a : chain)
      if(core.insert(a).second)
        pending.insert(a);

    trimmed.emplace(id, std::move(chain));
  }

  // 2. and 3. Replay and coloring

  enum class colort
  {
    A,
    B,
    MIXED
  };

  // the color and the partial interpolant of each clause of the core
  std::unordered_map<int64_t, std::pair<colort, itp_aigt::litt>> itp;

  // the disjunction of the literals over shared variables
  auto shared_literals = [&](const std::vector<int> &literals)
  {
    auto result = itp_aigt::const_false;
    for(auto lit : literals)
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

  // The forward pass of the replay of the chain of the lemma D: the unit
  // literal of each antecedent under the negation of D and the earlier
  // units. Returns the index of the conflicting antecedent.
  auto forward =
    [&](const std::vector<int> &D, const std::vector<int64_t> &chain)
  {
    for(auto lit : D)
      assign(-lit, 0);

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
      assign(unit, chain[i]);
    }

    INVARIANT(conflict < chain.size(), "chain must end in a conflict");

    clear_assignment();
    return std::make_pair(conflict, std::move(units));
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

  // Replays the chain of a derived clause as a sequence of resolution
  // steps, and combines the partial interpolants of the antecedents.
  auto derived_interpolant =
    [&](const std::vector<int> &D, const std::vector<int64_t> &chain)
  {
    auto [conflict, units] = forward(D, chain);

    // backward: resolve, starting from the conflicting clause
    for(auto lit : clauses.at(chain[conflict]).literals)
      add_to_resolvent(lit);

    auto result = itp.at(chain[conflict]).second;

    for(std::size_t i = conflict; i-- > 0;)
    {
      int unit = units[i];
      if(!in_resolvent(-unit))
        continue; // antecedent not needed

      resolvent[var_of(unit)] = 0;

      for(auto lit : clauses.at(chain[i]).literals)
        if(lit != unit)
          add_to_resolvent(lit);

      auto antecedent_itp = itp.at(chain[i]).second;

      if(is_A_local(var_of(unit)))
        result = dest.lor(result, antecedent_itp);
      else
        result = dest.land(result, antecedent_itp);
    }

    for(auto var : resolvent_vars)
      resolvent[var] = 0;
    resolvent_vars.clear();

    return result;
  };

  // Can the lemma D get the color c? This needs a derivation from clauses
  // of color c, and the variables of D to occur in the partition c.
  auto colored_chain = [&](
                         const std::vector<int> &D,
                         const std::vector<int64_t> &candidates,
                         colort c) -> std::optional<std::vector<int64_t>>
  {
    const unsigned char mask = c == colort::A ? in_A : in_B;
    for(auto lit : D)
      if(!occurs_in(var_of(lit), mask))
        return {};
    return derive(
      D,
      candidates,
      [&itp, c](int64_t a) { return itp.at(a).first == c ? 0 : -1; });
  };

  std::size_t colored_A = 0, colored_B = 0, mixed = 0;

  // depth-first, post-order traversal of the core
  std::vector<std::pair<int64_t, bool>> stack{{empty_id, false}};

  while(!stack.empty())
  {
    auto [id, expanded] = stack.back();
    stack.pop_back();

    if(itp.find(id) != itp.end())
      continue;

    const auto &clause = clauses.at(id);

    if(clause.kind == kindt::A)
    {
      itp[id] = {colort::A, shared_literals(clause.literals)};
    }
    else if(clause.kind == kindt::B)
    {
      itp[id] = {colort::B, itp_aigt::const_true};
    }
    else if(!expanded)
    {
      stack.emplace_back(id, true);
      for(auto antecedent : trimmed.at(id))
        if(itp.find(antecedent) == itp.end())
          stack.emplace_back(antecedent, false);
    }
    else
    {
      const auto &candidates = trimmed.at(id);
      const auto &D = clause.literals;

      if(auto chain_A = colored_chain(D, candidates, colort::A))
      {
        forward(D, *chain_A); // the check of the chain
        itp[id] = {colort::A, shared_literals(D)};
        colored_A++;
      }
      else if(auto chain_B = colored_chain(D, candidates, colort::B))
      {
        forward(D, *chain_B); // the check of the chain
        itp[id] = {colort::B, itp_aigt::const_true};
        colored_B++;
      }
      else
      {
        // propagate with the A-colored clauses first
        auto chain = derive(
                       D,
                       candidates,
                       [&itp](int64_t a)
                       {
                         auto c = itp.at(a).first;
                         return c == colort::A ? 0 : c == colort::B ? 1 : 2;
                       })
                       .value_or(candidates);
        itp[id] = {colort::MIXED, derived_interpolant(D, chain)};
        mixed++;
      }
    }
  }

  log.statistics() << "Interpolant from a core of " << core.size()
                   << " clauses: " << colored_A << " A-colored, " << colored_B
                   << " B-colored and " << mixed << " mixed lemmas"
                   << messaget::eom;

  return itp.at(empty_id).second;
}

#endif // HAVE_CADICAL
