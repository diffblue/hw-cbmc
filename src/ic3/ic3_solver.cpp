/*******************************************************************\

Module: IC3 Solver

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Per-frame SAT solver infrastructure for IC3/PDR, operating on
/// the netlist (AIG) encoding of the transition system.

#include "ic3_solver.h"

#include <util/invariant.h>

#include <old-ic3/minisat/minisat/core/Solver.h>
#include <solvers/sat/cnf_clause_list.h>
#include <solvers/sat/satcheck.h>
#include <solvers/sat/satcheck_cadical.h>
#include <solvers/sat/satcheck_minisat2.h>
#include <trans-netlist/bmc_map.h>
#include <trans-netlist/unwind_netlist.h>

#include <algorithm>
#include <chrono>
#include <iomanip>
#include <queue>
#include <unordered_set>
#include <utility>

/// A cnf_clause_listt that can be instantiated (provides missing virtuals).
class recording_cnft : public cnf_clause_listt
{
public:
  explicit recording_cnft(message_handlert &mh) : cnf_clause_listt(mh)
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

/// A frame clause: literals sorted by literal code, plus a Bloom-style
/// signature for constant-time subsumption rejection.
struct ic3_solvert::frame_clauset
{
  clauset clause; // sorted by literalt::get()
  // Bloom signature: each literal sets bit (lit_code & 63). 64 bits
  // matches the register width on x86-64, giving a single-instruction
  // shift and a cheap early-reject in subsumes().
  uint64_t sig;

  explicit frame_clauset(clauset c) : clause(std::move(c))
  {
    std::sort(
      clause.begin(),
      clause.end(),
      [](literalt a, literalt b) { return a.get() < b.get(); });
    sig = 0;
    for(auto l : clause)
      sig |= uint64_t(1) << (l.get() & 63);
  }

  bool operator==(const frame_clauset &other) const
  {
    return clause == other.clause;
  }
};

clauset negate_cube(const cubet &cube)
{
  clauset clause;
  clause.reserve(cube.size());
  for(auto l : cube)
    clause.push_back(!l);
  return clause;
}

/// Check if clause a subsumes clause b (a ⊆ b as literal sets).
/// Both literal vectors must be sorted by literal code.
bool ic3_solvert::subsumes(
  const ic3_solvert::frame_clauset &a,
  const ic3_solvert::frame_clauset &b)
{
  if(a.clause.size() > b.clause.size())
    return false;
  if((a.sig & ~b.sig) != 0)
    return false;
  return std::includes(
    b.clause.begin(),
    b.clause.end(),
    a.clause.begin(),
    a.clause.end(),
    [](literalt x, literalt y) { return x.get() < y.get(); });
}

/// Translate a (non-constant) CBMC literal to an IC3-MiniSAT literal.
static inline IctMinisat::Lit to_minisat(literalt l)
{
  return IctMinisat::mkLit(l.var_no(), l.sign());
}

/// Add a clause of CBMC literals to an IC3-MiniSAT solver.
/// Tautologies are skipped; false literals are dropped.
static void add_minisat_clause(IctMinisat::Solver &S, const bvt &clause)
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

/// Interface to the SAT solvers used for the IC3 queries, so that the
/// backend can be selected at run time.
class ic3_query_solvert
{
public:
  virtual ~ic3_query_solvert() = default;

  virtual void add_clause(const bvt &) = 0;
  virtual bool solve(const bvt &assumptions) = 0;
  virtual literalt new_variable() = 0;
  virtual tvt l_get(literalt) const = 0;
  virtual bool is_in_conflict(literalt) const = 0;
  virtual void release(literalt)
  {
  }
};

namespace
{
/// IC3's own MiniSAT, which has releaseVar and supports restricting
/// the decision variables.
class ict_minisat_query_solvert final : public ic3_query_solvert
{
public:
  /// \param decision_literals: if non-empty, the solver only branches
  ///   on the variables of these literals.
  ict_minisat_query_solvert(
    cnf_clause_listt &base_cnf,
    const bvt &decision_literals)
  {
    auto nv = base_cnf.no_variables();
    while(solver.nVars() < static_cast<int>(nv))
      solver.newVar();

    for(const auto &clause : base_cnf.get_clauses())
      add_minisat_clause(solver, clause);

    // Restrict decisions to latch and input variables. AIG gates use
    // full Tseitin encoding, so BCP totalizes any latch+input assignment.
    for(IctMinisat::Var v = 0; v < solver.nVars(); v++)
      solver.setDecisionVar(v, false);
    for(auto l : decision_literals)
      solver.setDecisionVar(l.var_no(), true);
  }

  void add_clause(const bvt &clause) override
  {
    add_minisat_clause(solver, clause);
  }

  bool solve(const bvt &assumptions) override
  {
    IctMinisat::vec<IctMinisat::Lit> minisat_assumptions;
    for(auto l : assumptions)
      if(!l.is_true() && !l.is_false())
        minisat_assumptions.push(to_minisat(l));

    return solver.solve(minisat_assumptions);
  }

  literalt new_variable() override
  {
    return literalt{static_cast<unsigned>(solver.newVar()), false};
  }

  tvt l_get(literalt l) const override
  {
    auto value = solver.modelValue(to_minisat(l));
    if(value == IctMinisat::l_True)
      return tvt(true);
    if(value == IctMinisat::l_False)
      return tvt(false);
    return tvt::unknown();
  }

  bool is_in_conflict(literalt l) const override
  {
    return const_cast<IctMinisat::LSet &>(solver.conflict).has(~to_minisat(l));
  }

  void release(literalt l) override
  {
    solver.releaseVar(~to_minisat(l));
  }

private:
  IctMinisat::Solver solver;
};

/// A solver from CBMC's solver library.
class cbmc_query_solvert final : public ic3_query_solvert
{
public:
  explicit cbmc_query_solvert(std::unique_ptr<cnft> solver)
    : solver(std::move(solver))
  {
  }

  void add_clause(const bvt &clause) override
  {
    solver->lcnf(clause);
  }

  bool solve(const bvt &assumptions) override
  {
    return solver->prop_solve(assumptions) == propt::resultt::P_SATISFIABLE;
  }

  literalt new_variable() override
  {
    return solver->new_variable();
  }

  tvt l_get(literalt l) const override
  {
    return solver->l_get(l);
  }

  bool is_in_conflict(literalt l) const override
  {
    return solver->is_in_conflict(l);
  }

private:
  std::unique_ptr<cnft> solver;
};

std::unique_ptr<cnft> make_cbmc_solver(
  ic3_sat_backendt sat_backend,
  message_handlert &message_handler)
{
  switch(sat_backend)
  {
  case ic3_sat_backendt::ICT_MINISAT:
  case ic3_sat_backendt::MINISAT2:
    return std::make_unique<satcheck_no_simplifiert>(message_handler);
  case ic3_sat_backendt::CADICAL:
#ifdef SATCHECK_CADICAL
    return std::make_unique<satcheck_cadical_no_preprocessingt>(
      message_handler);
#else
    UNREACHABLE;
#endif
  }

  UNREACHABLE;
}
} // namespace

// ============================================================
// ic3_solvert implementation
// ============================================================

void ic3_solvert::initialize_base_cnf(
  const netlistt &netlist,
  const bmc_mapt &bmc_map,
  literalt prop_netlist_lit)
{
  {
    // We ask unwind() not to assert the in-state AIG constraints.
    // In the lifting solver they would weaken lift()'s
    // implication "cube ∧ inputs ∧ T ⇒ target" to hold only modulo the
    // constraints, admitting constraint-violating states into widened
    // cubes and hence spurious counterexample chains.
    // The transition relation T is assumed to the left-total, which
    // avoids that a state in s with no successor under i satisfies
    // s ∧ i ∧ T ⇒ cube' vacuously.
    messaget message{message_handler};
    unwind_optionst unwind_options;
    unwind_options.add_initial_state = false;
    unwind_options.add_constraints = false; // see comment above
    ::unwind(netlist, bmc_map, message, *base_cnf, unwind_options, 0);
  }

  prop_current = bmc_map.translate(0, prop_netlist_lit);

  // The initial state constraint, as unit clauses.
  for(auto n : netlist.initial)
  {
    literalt l = bmc_map.translate(0, n);
    if(!l.is_true())
      init_units.push_back(l);
  }

  // The conjunction of the invariant constraints, as a literal at the
  // current frame. It is asserted as a unit clause in the frame and
  // init solvers, weakens the property (a bad state must satisfy the
  // constraints), and is added to every lift target, so that the
  // unsatisfiable core proves "cube ∧ inputs ⊨ target ∧ constraints"
  // unconditionally: no widened cube can contain a
  // constraint-violating state. Together this makes every obligation
  // chain a genuine constraint-satisfying counterexample: the initial
  // state satisfies the constraints via the init solver, each lifted
  // cube via its lift core, each unlifted (full-state) cube via the
  // constraint unit in the frame solver that produced it, and the bad
  // state via the weakened property.
  if(!netlist.constraints.empty())
  {
    literalt c_all = const_literal(true);
    for(auto c : netlist.constraints)
      c_all = base_cnf->land(c_all, bmc_map.translate(0, c));

    if(!c_all.is_true())
    {
      constraint_lit = c_all;

      // weaken the property: bad = c_all ∧ ¬P
      prop_current = base_cnf->lor(!c_all, prop_current);
    }
  }
}

void ic3_solvert::collect_latches_and_inputs(
  const netlistt &netlist,
  const bmc_mapt &bmc_map)
{
  // Collect latch and input literals.
  for(auto v_it : netlist.var_map.sorted())
  {
    const var_mapt::vart &var = v_it->second;
    if(var.is_latch())
    {
      for(const auto &bit : var.bits)
      {
        literalt current = bmc_map.translate(0, bit.current);
        if(current.is_constant())
          continue;
        literalt next = bmc_map.translate(0, bit.next);
        current_to_latch[current.var_no()] = latches.size();
        latches.push_back({current, next});
      }
    }
    else if(var.is_input() || var.is_nondet())
    {
      for(const auto &bit : var.bits)
      {
        literalt current = bmc_map.translate(0, bit.current);
        if(!current.is_constant())
          input_lits.push_back(current);
      }
    }
  }

  lit_activity.resize(latches.size(), 0.0f);
}

void ic3_solvert::initialize_init_solver()
{
  // Create the initial state solver.
  init_solver = make_cbmc_solver(sat_backend, solver_message_handler);
  replay_base_cnf(*init_solver, true);
  if(!constraint_lit.is_true())
    init_solver->lcnf({constraint_lit});

  // Create the lifting solver.
  lift_solver = new_query_solver();
}

void ic3_solvert::analyze_initial_state()
{
  // Determine which latches have forced initial values. If all are
  // forced, the initial state is unique and intersection checks
  // become purely syntactic.
  init_values.resize(latches.size(), tvt::unknown());
  if(init_solver->prop_solve(bvt{}) == propt::resultt::P_SATISFIABLE)
  {
    std::vector<bool> model(latches.size());
    for(std::size_t i = 0; i < latches.size(); i++)
      model[i] = init_solver->l_get(latches[i].current).is_true();

    init_is_unique_state = true;
    for(std::size_t i = 0; i < latches.size(); i++)
    {
      bvt assumption = {model[i] ? !latches[i].current : latches[i].current};
      if(init_solver->prop_solve(assumption) == propt::resultt::P_UNSATISFIABLE)
      {
        init_values[i] = tvt(model[i]);
      }
      else
        init_is_unique_state = false;
    }
  }
}

ic3_solvert::ic3_solvert(
  const netlistt &netlist,
  literalt prop_netlist_lit,
  message_handlert &message_handler,
  ic3_sat_backendt sat_backend)
  : message_handler(message_handler), sat_backend(sat_backend)
{
  // Encode the netlist into CNF: one timeframe only — the next-state
  // functions are nodes in the same variable space.
  base_cnf = std::make_unique<recording_cnft>(message_handler);
  bmc_mapt bmc_map(netlist, 1, *base_cnf);
  initialize_base_cnf(netlist, bmc_map, prop_netlist_lit);
  collect_latches_and_inputs(netlist, bmc_map);
  initialize_init_solver();
  analyze_initial_state();

  // F_0
  frame_clauses.emplace_back();

  messaget message{message_handler};
  message.statistics() << "IC3: " << latches.size() << " latches, "
                       << base_cnf->no_variables() << " variables, "
                       << base_cnf->no_clauses() << " clauses" << messaget::eom;
}

ic3_solvert::~ic3_solvert() = default;

std::size_t ic3_solvert::number_of_frames() const
{
  return frame_clauses.size();
}

std::size_t ic3_solvert::total_clauses() const
{
  std::size_t n = 0;
  for(const auto &f : frame_clauses)
    n += f.size();
  return n;
}

double ic3_solvert::average_clause_size() const
{
  std::size_t n = 0, lits = 0;
  for(const auto &f : frame_clauses)
    for(const auto &c : f)
    {
      n++;
      lits += c.clause.size();
    }
  return n == 0 ? 0.0 : double(lits) / double(n);
}

void ic3_solvert::replay_base_cnf(cnft &dest, bool with_init)
{
  dest.set_no_variables(base_cnf->no_variables());
  for(const auto &clause : base_cnf->get_clauses())
    dest.lcnf(clause);
  if(with_init)
    for(auto l : init_units)
      dest.lcnf({l});
}

literalt ic3_solvert::to_next(literalt l) const
{
  auto it = current_to_latch.find(l.var_no());
  PRECONDITION(it != current_to_latch.end());
  const auto &latch = latches[it->second];
  // l might be positive or negative relative to latch.current
  return latch.next ^ (l.sign() != latch.current.sign());
}

cubet ic3_solvert::extract_state(const ic3_query_solvert &S)
{
  cubet cube;
  cube.reserve(latches.size());
  for(const auto &latch : latches)
  {
    auto val = S.l_get(latch.current);
    if(val.is_true())
      cube.push_back(latch.current);
    else if(val.is_false())
      cube.push_back(!latch.current);
    // skip don't-care (unknown) bits — smaller cubes
  }
  return cube;
}

void ic3_solvert::new_frame()
{
  frame_clauses.emplace_back();
}

std::unique_ptr<ic3_query_solvert> ic3_solvert::new_query_solver()
{
  switch(sat_backend)
  {
  case ic3_sat_backendt::ICT_MINISAT:
  {
    bvt decision_literals;
    for(const auto &latch : latches)
      decision_literals.push_back(latch.current);
    for(auto l : input_lits)
      decision_literals.push_back(l);
    return std::make_unique<ict_minisat_query_solvert>(
      *base_cnf, decision_literals);
  }
  case ic3_sat_backendt::MINISAT2:
  case ic3_sat_backendt::CADICAL:
  {
    auto solver = make_cbmc_solver(sat_backend, solver_message_handler);
    replay_base_cnf(*solver, false);
    return std::make_unique<cbmc_query_solvert>(std::move(solver));
  }
  }

  UNREACHABLE;
}

ic3_query_solvert &ic3_solvert::get_solver(std::size_t level)
{
  while(frame_solvers.size() <= level)
    frame_solvers.emplace_back();
  auto &fs = frame_solvers[level];
  if(!fs)
  {
    fs = new_query_solver();
    if(!constraint_lit.is_true())
      fs->add_clause({constraint_lit});
    if(level == 0)
      for(auto l : init_units)
        fs->add_clause({l});
    for(std::size_t j = level; j < frame_clauses.size(); j++)
      for(const auto &cl : frame_clauses[j])
        fs->add_clause(cl.clause);
  }
  return *fs;
}

void ic3_solvert::add_clause(std::size_t level, const clauset &clause)
{
  PRECONDITION(level < frame_clauses.size());

  frame_clauset new_clause(clause);

  // Redundant if subsumed by a clause at the same or a higher level.
  for(std::size_t j = level; j < frame_clauses.size(); j++)
    for(const auto &existing : frame_clauses[j])
      if(subsumes(existing, new_clause))
        return;

  // Remove clauses the new one subsumes; they are at levels <= level,
  // where the new clause is active as well. The subsumed clauses stay
  // in already-built solvers, which is harmless.
  for(std::size_t j = 0; j <= level; j++)
  {
    auto &cls = frame_clauses[j];
    cls.erase(
      std::remove_if(
        cls.begin(),
        cls.end(),
        [&](const frame_clauset &c) { return subsumes(new_clause, c); }),
      cls.end());
  }

  for(std::size_t i = 0; i <= level && i < frame_solvers.size(); i++)
    if(frame_solvers[i])
      frame_solvers[i]->add_clause(new_clause.clause);

  frame_clauses[level].push_back(std::move(new_clause));
  num_clauses_added++;
}

bool ic3_solvert::is_blocked(const cubet &cube, std::size_t level)
{
  // The cube is blocked iff some frame clause subsumes its negation.
  frame_clauset negated(negate_cube(cube));

  for(std::size_t j = level; j < frame_clauses.size(); j++)
    for(const auto &clause : frame_clauses[j])
      if(subsumes(clause, negated))
        return true;

  return false;
}

bool ic3_solvert::initial_state_is_bad()
{
  bvt assumptions = {!prop_current};
  return init_solver->prop_solve(assumptions) == propt::resultt::P_SATISFIABLE;
}

bool ic3_solvert::init_intersects(const cubet &cube)
{
  // Syntactic check against forced initial values first.
  bool all_bits_known = init_is_unique_state;

  for(auto l : cube)
  {
    auto it = current_to_latch.find(l.var_no());
    if(it == current_to_latch.end())
    {
      all_bits_known = false;
      continue;
    }
    tvt v = init_values[it->second];
    if(v.is_unknown())
    {
      all_bits_known = false;
      continue;
    }
    const auto &latch = latches[it->second];
    bool asserts_true = l.sign() == latch.current.sign();
    if(v.is_true() != asserts_true)
      return false; // contradicts the forced initial value
  }

  if(all_bits_known)
    return true; // consistent with the unique initial state

  // Fall back to the initial-state solver.
  return init_solver->prop_solve(cube) == propt::resultt::P_SATISFIABLE;
}

void ic3_solvert::repair_init(const cubet &cube, cubet &reduced)
{
  if(!init_intersects(reduced))
    return;

  std::unordered_set<unsigned> in_reduced;
  for(auto l : reduced)
    in_reduced.insert(l.get());

  for(auto l : cube)
  {
    if(in_reduced.find(l.get()) != in_reduced.end())
      continue;
    reduced.push_back(l);
    if(!init_intersects(reduced))
      return;
  }

  // cube itself is disjoint from init, so we must have returned above
  UNREACHABLE;
}

cubet ic3_solvert::lift(
  ic3_query_solvert &query_solver,
  const cubet &full_state,
  const bvt &target_clause)
{
  auto &S = *lift_solver;

  // A tautological target cannot be lifted against.
  for(auto l : target_clause)
    if(l.is_true())
      return full_state;

  // Activation literal for the target clause: act -> target_clause.
  // The negated constraint is part of every target, so that the
  // unsatisfiable core also proves that the lifted cube satisfies the
  // invariant constraints — see the constructor.
  literalt act = S.new_variable();
  {
    bvt clause;
    clause.push_back(!act);
    for(auto l : target_clause)
      if(!l.is_false())
        clause.push_back(l);
    if(!constraint_lit.is_true())
      clause.push_back(!constraint_lit);
    S.add_clause(clause);
  }

  // Solve with act + inputs + state as assumptions
  bvt assumptions;
  assumptions.push_back(act);
  for(auto l : input_lits)
  {
    auto val = query_solver.l_get(l);
    if(val.is_true())
      assumptions.push_back(l);
    else if(val.is_false())
      assumptions.push_back(!l);
  }
  for(auto l : full_state)
    assumptions.push_back(l);

  num_lifts++;
  cubet result;
  if(!S.solve(assumptions))
  {
    // UNSAT — extract minimal state from conflict
    for(auto l : full_state)
    {
      if(S.is_in_conflict(l))
        result.push_back(l);
    }
  }

  // Release the activation literal where supported.
  S.release(act);

  return result.empty() ? full_state : result;
}

bool ic3_solvert::relative_induction(
  std::size_t level,
  const cubet &cube,
  cubet *predecessor,
  bool lift_predecessor)
{
  // A literal with constant-false next-state function makes the cube
  // trivially unreachable; the solver's conflict would be stale.
  for(auto l : cube)
    if(to_next(l).is_false())
    {
      core = {l};
      repair_init(cube, core);
      return true;
    }

  auto &S = get_solver(level);

  bvt assumptions;
  literalt act;

  if(WITH_NEGATED_CUBE)
  {
    // Activation literal for ¬cube at timeframe 0
    act = S.new_variable();
    bvt act_clause;
    act_clause.push_back(!act);
    for(auto l : cube)
      act_clause.push_back(!l);
    S.add_clause(act_clause);
    assumptions.push_back(act);
  }

  for(auto l : cube)
  {
    literalt nl = to_next(l);
    if(!nl.is_true())
      assumptions.push_back(nl);
  }

  num_queries++;
  bool unsat = !S.solve(assumptions);

  if(unsat)
  {
    core.clear();
    for(auto l : cube)
    {
      literalt nl = to_next(l);
      if(!nl.is_true() && S.is_in_conflict(nl))
        core.push_back(l);
    }
    if(core.empty())
      core = cube;
    else
      repair_init(cube, core);
  }
  else if(predecessor != nullptr)
  {
    cubet full_state = extract_state(S);
    if(lift_predecessor)
    {
      // act -> ¬cube'
      bvt target_clause;
      target_clause.reserve(cube.size());
      for(auto l : cube)
        target_clause.push_back(!to_next(l));
      *predecessor = lift(S, full_state, target_clause);
    }
    else
      *predecessor = std::move(full_state);
  }

  if(WITH_NEGATED_CUBE)
  {
    // Release the activation literal where supported.
    S.release(act);
  }

  return unsat;
}

std::optional<cubet>
ic3_solvert::solve_relative(std::size_t level, const cubet &cube)
{
  cubet predecessor;
  if(relative_induction(level, cube, &predecessor, true))
    return std::nullopt;
  return predecessor;
}

std::optional<cubet> ic3_solvert::solve_bad(std::size_t level)
{
  if(prop_current.is_true())
    return std::nullopt;

  auto &S = get_solver(level);

  bvt assumptions;
  if(!prop_current.is_false())
    assumptions.push_back(!prop_current);

  num_queries++;
  if(S.solve(assumptions))
  {
    // Lift against the property: act -> prop
    return lift(S, extract_state(S), {prop_current});
  }

  return std::nullopt;
}

bool ic3_solvert::ctg_down(
  std::size_t level,
  cubet &cand,
  std::size_t &ctg_budget)
{
  std::size_t joins = 0;

  while(true)
  {
    if(init_intersects(cand))
      return false;

    cubet predecessor;
    if(relative_induction(level, cand, &predecessor, false))
    {
      cand = core;
      return true;
    }

    // Counterexample-to-generalization: try to block the predecessor.
    // The budget is shared across the enclosing generalize call —
    // unbounded CTG blocking floods the frames with weak clauses.
    if(
      ctg_budget > 0 && level > 0 && !init_intersects(predecessor) &&
      relative_induction(level, predecessor, nullptr, false))
    {
      add_clause(
        std::min(level + 1, frame_clauses.size() - 1), negate_cube(core));
      ctg_budget--;
      continue;
    }

    // Join cand with the predecessor.
    if(++joins > JOIN_MAX)
      return false;
    std::unordered_set<unsigned> pred_lits;
    for(auto l : predecessor)
      pred_lits.insert(l.get());

    cubet joined;
    joined.reserve(cand.size());
    for(auto l : cand)
      if(pred_lits.find(l.get()) != pred_lits.end())
        joined.push_back(l);

    if(joined.empty() || joined.size() >= cand.size())
      return false; // no progress

    cand = std::move(joined);
  }
}

cubet ic3_solvert::generalize(std::size_t level, cubet cube)
{
  std::size_t ctg_budget = CTG_MAX;

  // Parent-lemma optimization: find a clause in frame_clauses[level]
  // that subsumes the negated cube (i.e., is a subset of the clause
  // we're about to learn). Literals appearing in such a parent are
  // important and should be dropped last.
  PRECONDITION(level < frame_clauses.size());

  std::unordered_set<unsigned> parent_lits;
  {
    frame_clauset negated(negate_cube(cube));
    for(const auto &existing : frame_clauses[level])
      if(subsumes(existing, negated))
      {
        for(auto l : existing.clause)
          parent_lits.insert(l.var_no());
        break;
      }
  }

  // Sort by (in parent lemma, activity): literals outside the parent
  // lemma come first, and within each group the least-active literals
  // are dropped first.
  auto sort_key = [&](literalt l)
  {
    auto it = current_to_latch.find(l.var_no());
    float activity =
      (it != current_to_latch.end()) ? lit_activity[it->second] : 0.0f;
    return std::make_pair(parent_lits.count(l.var_no()) != 0, activity);
  };

  std::sort(
    cube.begin(),
    cube.end(),
    [&](literalt a, literalt b) { return sort_key(a) < sort_key(b); });

  // MIC: try dropping each literal, with ctg_down deciding whether the
  // remainder is still relatively inductive. On success, ctg_down has
  // shrunk the candidate further via the unsatisfiable core. Literals
  // are ordered by activity, so after several consecutive failures the
  // remaining literals are unlikely to be droppable — give up early.
  std::size_t i = 0, consecutive_fails = 0;
  while(cube.size() > 1 && i < cube.size() && consecutive_fails < MIC_FAIL_MAX)
  {
    cubet cand;
    cand.reserve(cube.size() - 1);
    for(std::size_t j = 0; j < cube.size(); j++)
      if(j != i)
        cand.push_back(cube[j]);

    if(ctg_down(level, cand, ctg_budget))
    {
      cube = std::move(cand); // retry at the same index
      consecutive_fails = 0;
    }
    else
    {
      i++;
      consecutive_fails++;
    }
  }

  // Bump activity for literals that survived generalization
  for(auto l : cube)
  {
    auto it = current_to_latch.find(l.var_no());
    if(it != current_to_latch.end())
      lit_activity[it->second] += 1.0f;
  }

  return cube;
}

bool ic3_solvert::propagate()
{
  for(std::size_t i = 1; i + 1 < frame_clauses.size(); i++)
  {
    // The clauses of F_i's delta; a copy, since pushing mutates the frame.
    auto clauses = frame_clauses[i];

    for(const auto &fc : clauses)
    {
      // The clause itself is in the level-i solver already, so the
      // query F_i ∧ T ∧ cube' needs no activation literal.
      auto &S = get_solver(i);
      cubet cube = negate_cube(fc.clause);

      bool trivially_unsat = false;
      bvt assumptions;
      for(auto l : cube)
      {
        literalt nl = to_next(l);
        if(nl.is_false())
        {
          trivially_unsat = true;
          break;
        }
        if(!nl.is_true())
          assumptions.push_back(nl);
      }

      num_queries++;
      if(trivially_unsat || !S.solve(assumptions))
      {
        // Holds at F_{i+1}: move the delta entry up. The solvers at
        // levels <= i contain the clause already; only level i+1 needs it.
        auto &cls = frame_clauses[i];
        auto it = std::find(cls.begin(), cls.end(), fc);
        if(it != cls.end())
          cls.erase(it);

        if(i + 1 < frame_solvers.size() && frame_solvers[i + 1])
          frame_solvers[i + 1]->add_clause(fc.clause);
        frame_clauses[i + 1].push_back(fc);
      }
    }

    if(frame_clauses[i].empty())
      return true; // F_i = F_{i+1}: inductive invariant found
  }

  return false;
}

// ============================================================
// Main IC3 algorithm
// ============================================================

/// A proof obligation: a cube that must be blocked at a given frame level.
struct proof_obligationt
{
  cubet cube;
  std::size_t level;
  // Number of transitions from this cube to the property-violating
  // state; used for the counterexample length when refuting.
  std::size_t depth;

  bool operator>(const proof_obligationt &other) const
  {
    return level > other.level;
  }
};

std::optional<ic3_resultt> ic3_solvert::block_frame(std::size_t k)
{
  messaget message{message_handler};

  std::priority_queue<
    proof_obligationt,
    std::vector<proof_obligationt>,
    std::greater<proof_obligationt>>
    obligations;

  while(true)
  {
    auto bad_cube = solve_bad(k);
    if(!bad_cube.has_value())
      return std::nullopt;

    obligations.push({bad_cube.value(), k, 0});

    while(!obligations.empty())
    {
      auto [cube, level, depth] = obligations.top();
      obligations.pop();

      if(is_blocked(cube, level))
        continue;

      if(init_intersects(cube))
      {
        // The cube contains an initial state, and the bad state is
        // depth transitions away: depth + 1 states in total.
        message.status() << "Property refuted with counterexample of length "
                         << depth + 1 << messaget::eom;
        return ic3_resultt::refuted(depth + 1);
      }

      if(level == 0)
      {
        add_clause(0, negate_cube(cube));
        continue;
      }

      auto pred = solve_relative(level - 1, cube);
      if(pred.has_value())
      {
        obligations.push({pred.value(), level - 1, depth + 1});
        obligations.push({std::move(cube), level, depth});
      }
      else
      {
        cubet generalized = generalize(level - 1, core);

        // Eagerly push the generalized clause to the highest frame where
        // it is still relatively inductive: one query per level, instead
        // of a full re-generalization when the obligation is re-queued.
        std::size_t push_to = level;
        while(push_to < k &&
              relative_induction(push_to, generalized, nullptr, false))
        {
          push_to++;
        }

        add_clause(push_to, negate_cube(generalized));

        if(push_to + 1 <= k)
          obligations.push({std::move(cube), push_to + 1, depth});
      }
    }
  }
}

ic3_resultt ic3_solvert::solve()
{
  messaget message{message_handler};

  auto start_time = std::chrono::steady_clock::now();

  // Check: can initial states violate the property?
  if(initial_state_is_bad())
  {
    message.status() << "Property violated in initial state" << messaget::eom;
    return ic3_resultt::refuted(1);
  }

  while(true)
  {
    new_frame();
    std::size_t k = number_of_frames() - 1;

    message.progress() << "IC3: frame " << k << " (" << num_queries
                       << " queries, " << num_lifts << " lifts, "
                       << total_clauses() << " clauses, avg size "
                       << average_clause_size() << ")" << messaget::eom;

    if(auto result = block_frame(k); result.has_value())
      return *result;

    // Propagation: push clauses from F_i to F_{i+1}
    if(propagate())
    {
      auto end_time = std::chrono::steady_clock::now();
      message.status()
        << "IC3: converged at frame " << k << " in " << std::fixed
        << std::setprecision(3)
        << std::chrono::duration<double>(end_time - start_time).count()
        << " seconds (" << num_queries << " queries)" << messaget::eom;
      return ic3_resultt::proved();
    }
  }
}
