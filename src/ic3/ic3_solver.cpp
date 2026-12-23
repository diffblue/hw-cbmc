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

  // Push witness, for a clause in the delta of F_i: the known latch
  // values of the model of a satisfiable query that shows that the
  // clause cannot be pushed to F_{i+1}; null if there is none. It stands
  // for the set of its completions. Every completion has a successor
  // that violates the clause, and one of them is a state of F_i, also
  // with respect to the entries of lemma_log before log_pos. propagate
  // skips the push query as long as the known values satisfy the later
  // entries that belong to F_i as well. Not every completion need be a
  // state of F_i: a witness from the pool (relative_induction) can leave
  // latches of its clause unknown. Shared, since propagate works on a
  // copy of the frame.
  // Lean model, in lean/ic3/IC3: Reuse.lean, the section "The push
  // witness"; see not_pushable_of_witness.
  std::shared_ptr<const partial_assignmentt> witness;
  std::size_t log_pos = 0;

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

// ============================================================
// ic3_solvert implementation
// ============================================================

void ic3_solvert::initialize_base_cnf(
  const netlistt &netlist,
  const bmc_mapt &bmc_map,
  literalt prop_netlist_lit)
{
  {
    // We ask unwind() to assert neither the invariant constraints
    // (netlist.constraints) nor the transition constraints
    // (netlist.transition). The base CNF is then the AIG only, which
    // gives every gate and every next-state function as a total function
    // of the latches and the inputs. The constraints are conjoined into
    // constraint_lit below.
    // In the lifting solver, an asserted constraint would weaken lift()'s
    // implication "cube ∧ inputs ∧ T ⇒ target" to hold only modulo that
    // constraint: a state that violates it under the fixed input values
    // satisfies the implication vacuously. For a transition constraint,
    // these are the states without successor under these input values,
    // e.g., when the constraint ties an input to the state. Such states
    // would enter widened cubes and give spurious counterexample chains.
    messaget message{message_handler};
    unwind_optionst unwind_options;
    unwind_options.add_initial_state = false;
    unwind_options.add_constraints = false;
    unwind_options.add_transition_constraints = false;
    ::unwind(netlist, bmc_map, message, *base_cnf, unwind_options, 0);
  }

  // Record the gate structure: unwind() has given every AND node of the
  // netlist a variable and the three clauses that define it.
  for(std::size_t n = 0; n < netlist.number_of_nodes(); n++)
  {
    const aig_nodet &node = netlist.get_node(literalt(n, false));
    if(node.is_and())
      set_fanin(
        bmc_map.translate(0, literalt(n, false)),
        bmc_map.translate(0, node.a),
        bmc_map.translate(0, node.b));
  }

  prop_current = bmc_map.translate(0, prop_netlist_lit);

  // The initial state constraint, as unit clauses.
  for(auto n : netlist.initial)
  {
    literalt l = bmc_map.translate(0, n);
    if(!l.is_true())
      init_units.push_back(l);
  }

  // The conjunction of the invariant and the transition constraints,
  // as a literal at the current frame. It is asserted as a unit clause
  // in the frame and init solvers, weakens the property (a bad state
  // must satisfy the constraints), and is added to every lift target,
  // so that the unsatisfiable core proves
  // "cube ∧ inputs ⊨ target ∧ constraints" unconditionally: no widened
  // cube can contain a constraint-violating state, and every state of
  // a widened cube has its successor under the fixed input values.
  // lift() hence does not rely on the transition relation being
  // left-total. Together this makes every obligation chain a genuine
  // constraint-satisfying counterexample: the initial state satisfies
  // the constraints via the init solver, each lifted cube via its lift
  // core, each unlifted (full-state) cube via the constraint unit in
  // the frame solver that produced it, and the bad state via the
  // weakened property.
  // What is not established is that the counterexample extends to an
  // infinite path: its last state has a successor, which may be a state
  // without successor.
  if(!netlist.constraints.empty() || !netlist.transition.empty())
  {
    // land and lor either return one of their operands (or a constant),
    // or add a gate with a new variable; the latter is recorded as fan-in.
    literalt c_all = const_literal(true);
    for(auto c : netlist.constraints)
    {
      literalt tc = bmc_map.translate(0, c);
      auto before = base_cnf->no_variables();
      literalt r = base_cnf->land(c_all, tc);
      if(base_cnf->no_variables() > before)
        set_fanin(r, c_all, tc);
      c_all = r;
    }
    for(auto c : netlist.transition)
    {
      literalt tc = bmc_map.translate(0, c);
      auto before = base_cnf->no_variables();
      literalt r = base_cnf->land(c_all, tc);
      if(base_cnf->no_variables() > before)
        set_fanin(r, c_all, tc);
      c_all = r;
    }

    if(!c_all.is_true())
    {
      constraint_lit = c_all;

      // weaken the property: bad = c_all ∧ ¬P
      auto before = base_cnf->no_variables();
      literalt r = base_cnf->lor(!c_all, prop_current);
      if(base_cnf->no_variables() > before)
        set_fanin(r, c_all, prop_current);
      prop_current = r;
      permanent_roots.push_back(constraint_lit);
    }
  }
}

bool ic3_solvert::solve_query(
  std::size_t level,
  const cubet &cube,
  const bvt &roots,
  const bvt &assumption_lits)
{
  using namespace IctMinisat;
  prepare_query(level, cube, roots);
  auto &S = *frame_solvers[level];
  auto &st = solver_states[level];

  vec<Lit> assumptions;
  for(auto l : assumption_lits)
    assumptions.push(to_minisat(l));

  bool sat;
  if(!st.all)
  {
    S.setConfBudget(fallback_conflict_budget);
    lbool r = S.solveLimited(assumptions);
    S.budgetOff();
    if(r == l_Undef)
    {
      // The query is hard when branching on latches and inputs only:
      // let this solver branch on the gates as well. Nothing of the
      // abandoned search is used. The clauses it has learnt stay in the
      // solver; they are implied by the solver's clauses.
      st.all = true;
      num_fallbacks++;
      for(Var v = 0; v < S.nVars(); v++)
        S.setDecisionVar(v, true);
      sat = S.solve(assumptions);
    }
    else
      sat = (r == l_True);
  }
  else
    sat = S.solve(assumptions);
  num_queries++;
  return sat;
}

void ic3_solvert::pool_insert(const IctMinisat::Solver &S, std::size_t level)
{
  if(cti_pool.size() < pool_capacity)
    cti_pool.emplace_back();
  if(cti_next >= cti_pool.size())
    cti_next = 0;
  ctit &e = cti_pool[cti_next++];
  // The model satisfies the clauses of all levels >= level that are in
  // the frames now, i.e., those in lemma_log so far.
  e.vlevel = level;
  e.log_pos = lemma_log.size();

  e.inputs.clear(input_lits.size());
  for(std::size_t i = 0; i < input_lits.size(); i++)
  {
    auto val = S.modelValue(to_minisat(input_lits[i]));
    if(val != IctMinisat::l_Undef)
      e.inputs.set(i, val == IctMinisat::l_True);
  }

  // the values of the latch variables in the state s
  e.s = latch_values(S);

  e.t.clear(latches.size());
  for(std::size_t i = 0; i < latches.size(); i++)
  {
    const auto &latch = latches[i];
    // The value of the latch variable in the successor state t.
    // latch.next is the next-state value of the literal latch.current,
    // which is the negation of the variable if latch.current.sign().
    literalt nl = latch.next ^ latch.current.sign();
    if(nl.is_constant())
      e.t.set(i, nl.is_true());
    else
    {
      auto nval = S.modelValue(to_minisat(nl));
      if(nval != IctMinisat::l_Undef)
        e.t.set(i, nval == IctMinisat::l_True);
    }
  }
}

const ic3_solvert::ctit *
ic3_solvert::pool_lookup(std::size_t level, const cubet &cube)
{
  if(cti_pool.empty())
    return nullptr;

  // The literals of cubes and of frame clauses are over the current-state
  // variables of the latches. A literal l requires its variable to be 1
  // iff !l.sign().
  const std::size_t words = (latches.size() + 63) / 64;
  q_mask.assign(words, 0);
  q_val.assign(words, 0);
  for(auto l : cube)
  {
    std::size_t i = var_latch[l.var_no()];
    q_mask[i >> 6] |= uint64_t(1) << (i & 63);
    if(!l.sign())
      q_val[i >> 6] |= uint64_t(1) << (i & 63);
  }

  for(auto &e : cti_pool)
  {
    // The successor must be in the cube: every latch of the cube has a
    // known value in t, and it is the value the cube requires.
    bool t_in = true;
    for(std::size_t w = 0; w < words && t_in; w++)
      if((q_mask[w] & ~e.t.known[w]) || ((e.t.val[w] ^ q_val[w]) & q_mask[w]))
        t_in = false;
    if(!t_in)
      continue;
    // The predecessor must not be in the cube: some latch of the cube
    // has a different value in s, or no known value; see ctit for the
    // latter.
    bool s_out = false;
    for(std::size_t w = 0; w < words && !s_out; w++)
      if((q_mask[w] & ~e.s.known[w]) || ((e.s.val[w] ^ q_val[w]) & q_mask[w]))
        s_out = true;
    if(!s_out)
      continue;
    // The predecessor must still be in the frame. Replay the clauses
    // added since the entry was last checked. A clause at a level below
    // vlevel is not part of any frame the entry is valid for. Any other
    // clause must be satisfied by a known value of s; otherwise s is no
    // longer known to be in the frames up to the level of the clause.
    for(; e.log_pos < lemma_log.size(); e.log_pos++)
    {
      const auto &entry = lemma_log[e.log_pos];
      if(entry.first < e.vlevel)
        continue;
      if(!known_values_satisfy(e.s, entry.second))
        e.vlevel = entry.first + 1;
    }
    if(e.vlevel <= level)
      return &e;
  }
  return nullptr;
}

void ic3_solvert::set_fanin(literalt o, literalt a, literalt b)
{
  if(o.is_constant())
    return;
  if(fanin.size() <= o.var_no())
  {
    fanin.resize(o.var_no() + 1);
    has_fanin.resize(o.var_no() + 1, false);
  }
  fanin[o.var_no()] = {a, b};
  has_fanin[o.var_no()] = true;
}

void ic3_solvert::cone_begin()
{
  // Stamps of earlier cones must not compare equal to the new counter.
  if(++cone_counter == 0)
  {
    std::fill(cone_stamp.begin(), cone_stamp.end(), 0);
    cone_counter = 1;
  }
  cone_leaves.clear();
}

void ic3_solvert::cone_add(literalt l)
{
  if(l.is_constant())
    return;
  dfs_stack.push_back(l.var_no());
  while(!dfs_stack.empty())
  {
    unsigned v = dfs_stack.back();
    dfs_stack.pop_back();
    if(cone_stamp[v] == cone_counter)
      continue;
    cone_stamp[v] = cone_counter;
    if(has_fanin[v])
    {
      if(!fanin[v].first.is_constant())
        dfs_stack.push_back(fanin[v].first.var_no());
      if(!fanin[v].second.is_constant())
        dfs_stack.push_back(fanin[v].second.var_no());
    }
    else
      cone_leaves.push_back(v);
  }
}

void ic3_solvert::compute_permanent_cones()
{
  auto nv = base_cnf->no_variables();
  fanin.resize(nv);
  has_fanin.resize(nv, false);
  cone_stamp.assign(nv, 0);

  cone_begin();
  for(auto r : permanent_roots)
    cone_add(r);
  perm_base = cone_leaves;

  cone_begin();
  for(auto l : init_units)
    cone_add(l);
  perm_init = cone_leaves;
}

void ic3_solvert::add_lemma_to_solver(std::size_t level, const clauset &clause)
{
  auto &S = *frame_solvers[level];
  add_minisat_clause(S, clause);

  // The latches of a frame clause are decision variables of the solver
  // for as long as the solver has the clause, see prepare_query. A clause
  // that is subsumed later stays in the solver, hence perm is never
  // cleared. After the fallback of solve_query the solver branches on
  // all variables, and there is nothing to record.
  auto &st = solver_states[level];
  if(st.all)
    return;
  for(auto l : clause)
  {
    unsigned v = l.var_no();
    if(!st.perm[v])
    {
      st.perm[v] = true;
      if(!st.dec[v])
      {
        st.dec[v] = true;
        S.setDecisionVar(v, true);
      }
    }
  }
}

// Restricts the decision variables of the solver of frame `level` to the
// leaves that the next query depends on. A leaf is a variable that no
// gate defines: a latch, an input, or an auxiliary variable of the
// conversion of the property or of an assumption (see
// initialize_init_solver). The decision variables are
//  (a) the leaves of the cones of the assumptions, which are the
//      next-state literals of the cube and the given roots,
//  (b) the latches of the cube, as relative_induction adds the clause
//      ¬cube,
//  (c) the leaves of the cone of the constraint literal (perm_base) and,
//      in the solver of frame 0, the leaves of the cones of the
//      initial-state units that these units do not fix (perm_init), see
//      get_solver,
//  (d) the latches of every frame clause that was ever added to the
//      solver, see add_lemma_to_solver.
// (c) and (d) are permanent; (a) and (b) are replaced by the next query.
// The solver does not branch on any other leaf, nor on a gate, and
// leaves them unassigned unless propagation gives them a value.
//
// This does not change the answer of the solver. "Unsatisfiable" and the
// failed assumptions are derived from the clauses, which are the same.
// The solver answers "satisfiable" when all decision variables are
// assigned and propagation finds no conflict. Let A be its assignment
// then. Let M assign the leaves and the activation literals as A does
// where A assigns them and arbitrarily otherwise, and the gates by
// evaluating them. M is a model of all clauses of the solver:
//  1. The clauses that define the gates hold in M by construction.
//  2. If all leaves of the cone of a literal are assigned in A, then A
//     gives the literal the value of its function: every gate has the
//     full three-clause encoding, hence propagation assigns the output of
//     a gate once its inputs are assigned. So A and M agree on such a
//     literal. These are the assumptions by (a), and the constraint
//     literal and the initial-state units by (c); a leaf of an
//     initial-state unit that is not in (c) is assigned by the units. A
//     makes these literals true, and so does M.
//  3. The variables of the frame clauses and of ¬cube are latches, which
//     are assigned in A by (d) and (b). A does not falsify a clause, so
//     it satisfies these, and M agrees with A on the latches. The clauses
//     ¬cube of earlier queries are satisfied by their released activation
//     literals.
//  4. Learnt clauses are implied by the other clauses.
// A value that A gives to any other variable was derived by propagation
// from the clauses, the decisions and the assumptions, which all hold in
// M; hence M has the same value.
//
// So every state of the cube that extract_state returns satisfies the
// query, for the assigned input values and any value of the other
// inputs. lift() assumes the assigned latches and inputs. They include
// the latches and inputs in the cones of its target, which is the
// negation of the assumptions and of the constraint literal, so its
// query is still refuted by propagation, unless the cones contain
// auxiliary variables, see initialize_init_solver. The other users of
// such a cube (ctg_down, init_intersects, repair_init) take any cube, as
// they do for the cubes that lift() returns.
void ic3_solvert::prepare_query(
  std::size_t level,
  const cubet &cube,
  const bvt &roots)
{
  auto &st = solver_states[level];
  auto &S = *frame_solvers[level];

  // After the fallback of solve_query the solver branches on all
  // variables, which makes every model total; nothing to restrict.
  if(st.all)
    return;

  cone_begin();
  for(auto l : cube)
  {
    cone_add(l);
    cone_add(to_next(l));
  }
  for(auto r : roots)
    cone_add(r);

  // Drop the decision variables of the previous query that the new query
  // does not need, unless they have become permanent.
  std::vector<unsigned> new_temp;
  for(auto v : st.temp)
  {
    if(st.perm[v])
      continue;
    if(cone_stamp[v] == cone_counter)
      new_temp.push_back(v);
    else
    {
      st.dec[v] = false;
      S.setDecisionVar(v, false);
    }
  }
  for(auto v : cone_leaves)
    if(!st.dec[v])
    {
      st.dec[v] = true;
      S.setDecisionVar(v, true);
      new_temp.push_back(v);
    }
  st.temp.swap(new_temp);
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

  var_latch.assign(base_cnf->no_variables(), latches.size());
  for(std::size_t i = 0; i < latches.size(); i++)
    var_latch[latches[i].current.var_no()] = i;

  // The pool holds CTI_POOL_SIZE transitions, or fewer (but at least 8)
  // if these would need more than CTI_POOL_MAX_BYTES.
  const std::size_t latch_words = (latches.size() + 63) / 64;
  const std::size_t input_words = (input_lits.size() + 63) / 64;
  const std::size_t entry_bytes = 8 * (4 * latch_words + 2 * input_words);
  pool_capacity = std::max<std::size_t>(
    8,
    std::min<std::size_t>(
      CTI_POOL_SIZE, CTI_POOL_MAX_BYTES / (entry_bytes + 1)));
}

void ic3_solvert::initialize_init_solver()
{
  // Create the initial state solver.
  init_solver =
    std::make_unique<satcheck_no_simplifiert>(solver_message_handler);
  replay_base_cnf(*init_solver, true);
  if(!constraint_lit.is_true())
    init_solver->lcnf({constraint_lit});

  // Create lifting solver using IC3's MiniSAT (has releaseVar).
  // It branches on all latches and inputs, which has no effect: lift()
  // assumes a value for every latch and input in the cones of its
  // target, so its queries are refuted by propagation; see prepare_query.
  // The exception are the auxiliary variables that the conversion of the
  // property or of an assumption to a netlist literal introduces, e.g.,
  // the quotient and the remainder of a division. They are leaves that
  // lift() does not assume and this solver does not branch on. When the
  // target or the constraint literal depends on them, the query can be
  // answered "satisfiable" with them unassigned, and lift() returns the
  // state unchanged. That is sound, but lifting then does not generalize
  // the cubes of such designs, e.g., the states that solve_bad returns
  // for a property with a division.
  lift_minisat = new_minisat_solver(true);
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
  message_handlert &message_handler)
  : message_handler(message_handler)
{
  // Encode the netlist into CNF: one timeframe only — the next-state
  // functions are nodes in the same variable space.
  base_cnf = std::make_unique<recording_cnft>(message_handler);
  bmc_mapt bmc_map(netlist, 1, *base_cnf);
  initialize_base_cnf(netlist, bmc_map, prop_netlist_lit);
  collect_latches_and_inputs(netlist, bmc_map);
  compute_permanent_cones();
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

cubet ic3_solvert::extract_state(const IctMinisat::Solver &S)
{
  cubet cube;
  cube.reserve(latches.size());
  for(const auto &latch : latches)
  {
    auto val = S.modelValue(to_minisat(latch.current));
    if(val == IctMinisat::l_True)
      cube.push_back(latch.current);
    else if(val == IctMinisat::l_False)
      cube.push_back(!latch.current);
    // skip don't-care (unknown) bits — smaller cubes
  }
  return cube;
}

// Lean model, in lean/ic3/IC3:
//   Reuse.lean: the set src of the push witness, the completions of the
//     known values
// Lean theorems:
//   Reuse.lean: witness_of_model
//   Domain.lean: completion_is_model, which makes every completion a
//     model of the query
ic3_solvert::partial_assignmentt
ic3_solvert::latch_values(const IctMinisat::Solver &S) const
{
  // The value of the latch variable, not of the literal latch.current:
  // known_values_satisfy evaluates clause literals over these variables.
  partial_assignmentt result;
  result.clear(latches.size());
  for(std::size_t i = 0; i < latches.size(); i++)
  {
    auto val = S.modelValue((IctMinisat::Var)latches[i].current.var_no());
    if(val != IctMinisat::l_Undef)
      result.set(i, val == IctMinisat::l_True);
  }
  return result;
}

cubet ic3_solvert::to_cube(const partial_assignmentt &s) const
{
  cubet cube;
  for(std::size_t i = 0; i < latches.size(); i++)
    if(s.is_known(i))
      cube.push_back(literalt(latches[i].current.var_no(), !s.value(i)));
  return cube;
}

bool ic3_solvert::known_values_satisfy(
  const partial_assignmentt &s,
  const clauset &clause) const
{
  // The literals of frame clauses are over the current-state variables of
  // the latches. A literal l is true iff its variable is !l.sign().
  for(auto l : clause)
  {
    std::size_t i = var_latch[l.var_no()];
    if(s.is_known(i) && s.value(i) != l.sign())
      return true;
  }
  return false;
}

void ic3_solvert::new_frame()
{
  frame_clauses.emplace_back();
}

std::unique_ptr<IctMinisat::Solver>
ic3_solvert::new_minisat_solver(bool decide_latches_and_inputs)
{
  auto S = std::make_unique<IctMinisat::Solver>();
  auto nv = base_cnf->no_variables();
  while(S->nVars() < (int)nv)
    S->newVar();
  for(const auto &clause : base_cnf->get_clauses())
    add_minisat_clause(*S, clause);
  // Restrict decisions to latch and input variables. AIG gates use
  // full Tseitin encoding, so BCP totalizes any latch+input assignment.
  // solve_query lifts the restriction for a solver on which a query
  // exceeds its conflict budget.
  for(IctMinisat::Var v = 0; v < S->nVars(); v++)
    S->setDecisionVar(v, false);
  if(decide_latches_and_inputs)
  {
    for(const auto &latch : latches)
      S->setDecisionVar(latch.current.var_no(), true);
    for(auto l : input_lits)
      S->setDecisionVar(l.var_no(), true);
  }
  return S;
}

// Lean model, in lean/ic3/IC3:
//   Frames.lean: Frames, Frames.F, the frame F_level in the delta encoding
// Lean theorems:
//   Frames.lean: Frames.F_mono, Invariant.next_mem_succ
IctMinisat::Solver &ic3_solvert::get_solver(std::size_t level)
{
  while(frame_solvers.size() <= level)
  {
    frame_solvers.emplace_back();
    frame_solver_queries.push_back(0);
  }
  if(solver_states.size() < frame_solvers.size())
    solver_states.resize(frame_solvers.size());
  auto &fs = frame_solvers[level];
  if(!fs || frame_solver_queries[level] >= SOLVER_RECYCLE_LIMIT)
  {
    // The solver starts without decision variables other than the
    // permanent ones; prepare_query adds those of the query.
    fs = new_minisat_solver(false);
    frame_solver_queries[level] = 0;
    auto &st = solver_states[level];
    st = solver_statet();
    st.dec.assign(base_cnf->no_variables(), false);
    st.perm.assign(base_cnf->no_variables(), false);
    for(auto v : perm_base)
    {
      st.dec[v] = st.perm[v] = true;
      fs->setDecisionVar(v, true);
    }
    if(!constraint_lit.is_true())
      add_minisat_clause(*fs, {constraint_lit});
    if(level == 0)
    {
      for(auto l : init_units)
        add_minisat_clause(*fs, {l});
      // An initial-state unit can be a gate, say the disjunction of two
      // latches. The leaves of its cone that the units do not fix are
      // decision variables, so that the unit is satisfied by every
      // completion of a model, see prepare_query.
      for(auto v : perm_init)
        if(fs->value(v) == IctMinisat::l_Undef && !st.perm[v])
        {
          st.dec[v] = st.perm[v] = true;
          fs->setDecisionVar(v, true);
        }
    }
    for(std::size_t j = level; j < frame_clauses.size(); j++)
      for(const auto &cl : frame_clauses[j])
        add_lemma_to_solver(level, cl.clause);
  }
  frame_solver_queries[level]++;
  return *fs;
}

// Lean model, in lean/ic3/IC3:
//   Algorithm.lean: the frame update of Step.block and Step.blockAtZero,
//     with the hypotheses hprov and hshrink
// Lean theorems:
//   Frames.lean: Invariant.of_strengthening, Frames.F_subset_of_addLemma
// That deleting a subsumed clause removes no state from a frame (hshrink)
// is not proved in Lean; see lean/ic3/AUDIT.md.
void ic3_solvert::add_clause(
  std::size_t level,
  const clauset &clause,
  std::shared_ptr<const partial_assignmentt> witness)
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
  // in already-built solvers, which is harmless. Their push witnesses
  // go with them; removing a clause does not strengthen any frame, so
  // the witnesses of the other clauses are unaffected.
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
      add_lemma_to_solver(i, new_clause.clause);

  // F_0, ..., F_level get stronger: record that for the pool and for the
  // push witnesses.
  lemma_log.emplace_back(level, new_clause.clause);
  // One completion of the witness is a state of F_level before this call
  // and satisfies the clause, so it is a state of F_level now, with
  // respect to the whole log, the new entry included.
  new_clause.witness = std::move(witness);
  new_clause.log_pos = lemma_log.size();
  frame_clauses[level].push_back(std::move(new_clause));
  num_clauses_added++;
}

// Lean model, in lean/ic3/IC3:
//   Algorithm.lean: Step.drop
// Lean theorems:
//   Generalize.lean: blocked_of_superset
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

// Lean model, in lean/ic3/IC3:
//   Generalize.lean: the cube `reduced` of justified_of_core
// Lean theorems:
//   Generalize.lean: justified_of_core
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

// Lean model, in lean/ic3/IC3:
//   Lift.lean: Netlist, Denotes, PredecessorQuery, BadQuery
//   Refutation.lean: Obligation.LiftsInto, the postcondition when
//     lifting a predecessor
// Lean theorems:
//   Lift.lean: liftsInto_of_query for the lifting of a predecessor,
//     bad_of_query for the lifting in solve_bad.
//     asserted_tied_input_unsound, asserted_bad_unsound and
//     asserted_dead_end_unsound are the reason why the transition
//     constraints are not asserted in the lifting solver.
cubet ic3_solvert::lift(
  const IctMinisat::Solver &query_solver,
  const cubet &full_state,
  const bvt &target_clause)
{
  auto &S = *lift_minisat;
  using namespace IctMinisat;

  // A tautological target cannot be lifted against.
  for(auto l : target_clause)
    if(l.is_true())
      return full_state;

  // Activation literal for the target clause: act -> target_clause.
  // The negated constraint is part of every target, so that the
  // unsatisfiable core also proves that the lifted cube satisfies the
  // invariant and the transition constraints under the fixed input
  // values — see initialize_base_cnf.
  Var act_var = S.newVar();
  Lit act = mkLit(act_var, false);
  {
    vec<Lit> clause;
    clause.push(~act);
    for(auto l : target_clause)
      if(!l.is_false())
        clause.push(to_minisat(l));
    if(!constraint_lit.is_true())
      clause.push(to_minisat(!constraint_lit));
    S.addClause(clause);
  }

  // Solve with act + inputs + state as assumptions. The solver has the
  // AIG only, so the query cannot be unsatisfiable for want of a
  // successor; see initialize_base_cnf.
  vec<Lit> assumptions;
  assumptions.push(act);
  if(lift_inputs_override != nullptr)
  {
    // The input values of a transition from the pool; query_solver is
    // not consulted. The unsatisfiable core below proves the implication
    // for these input values, wherever they come from.
    for(auto l : *lift_inputs_override)
      assumptions.push(to_minisat(l));
  }
  else
  {
    for(auto l : input_lits)
    {
      auto val = query_solver.modelValue(to_minisat(l));
      if(val == l_True)
        assumptions.push(to_minisat(l));
      else if(val == l_False)
        assumptions.push(to_minisat(!l));
    }
  }
  for(auto l : full_state)
    assumptions.push(to_minisat(l));

  num_lifts++;
  cubet result;
  if(!S.solve(assumptions))
  {
    // UNSAT — extract minimal state from conflict
    for(auto l : full_state)
    {
      if(S.conflict.has(~to_minisat(l)))
        result.push_back(l);
    }
  }

  // Release activation literal (permanently set ~act, freeing the variable)
  S.releaseVar(~act);

  return result.empty() ? full_state : result;
}

// Lean model, in lean/ic3/IC3:
//   Frames.lean: Justified, what an unsatisfiable query establishes for
//     the clause that blocks the core
// Lean theorems:
//   Generalize.lean: justified_of_core, justified_of_cube,
//     justified_of_unreachable
//   Reuse.lean: witness_of_hit, witness_of_model, for the witness
bool ic3_solvert::relative_induction(
  std::size_t level,
  const cubet &cube,
  cubet *predecessor,
  bool lift_predecessor,
  std::shared_ptr<const partial_assignmentt> *witness)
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

  // A transition s -> t in the pool with t in the cube, s not in the cube
  // and s in F_level is a model of the query below, so the query is
  // satisfiable and the SAT call is skipped; see ctit for why s is known
  // to be in F_level. core is left as it is, as after a satisfiable SAT
  // call; no caller reads it then.
  if(const ctit *e = pool_lookup(level, cube))
  {
    if(predecessor != nullptr)
    {
      cubet state = to_cube(e->s);

      if(lift_predecessor)
      {
        // Lift s with the input values of the stored transition in place
        // of those of a solver model. This is as sound as lifting a fresh
        // model: lift() returns a subcube of s only together with an
        // unsatisfiable core, which proves that all states of the subcube
        // satisfy the constraints and have, under these input values, a
        // successor in the cube. This does not depend on where s and the
        // input values come from. Otherwise lift() returns s itself, of
        // which the stored transition shows the same.
        bvt inputs;
        for(std::size_t i = 0; i < input_lits.size(); i++)
          if(e->inputs.is_known(i))
            inputs.push_back(input_lits[i] ^ !e->inputs.value(i));
        // act -> ¬cube'
        bvt target_clause;
        target_clause.reserve(cube.size());
        for(auto l : cube)
          target_clause.push_back(!to_next(l));
        lift_inputs_override = &inputs;
        *predecessor = lift(*lift_minisat, state, target_clause);
        lift_inputs_override = nullptr;
      }
      else
        *predecessor = std::move(state);
    }

    if(witness != nullptr)
    {
      // s takes the place of the model of the SAT call: every
      // completion is a state of F_level with a successor in the cube,
      // and one completion is outside the cube (Reuse.lean:
      // witness_of_hit). Other completions can be in the cube, as a
      // latch of the cube can be unknown in s.
      *witness = std::make_shared<partial_assignmentt>(e->s);
    }
    return false;
  }

  auto &S = get_solver(level);
  using namespace IctMinisat;

  bvt assumptions;
  Lit act = lit_Undef;

  if(WITH_NEGATED_CUBE)
  {
    // Activation literal for ¬cube at timeframe 0
    act = mkLit(S.newVar());
    vec<Lit> act_clause;
    act_clause.push(~act);
    for(auto l : cube)
      act_clause.push(to_minisat(!l));
    S.addClause(act_clause);
    assumptions.push_back(literalt(var(act), false));
  }

  for(auto l : cube)
  {
    literalt nl = to_next(l);
    if(!nl.is_true())
      assumptions.push_back(nl);
  }

  bool unsat = !solve_query(level, cube, {}, assumptions);

  if(!unsat)
    pool_insert(S, level);

  if(!unsat && witness != nullptr)
    *witness = std::make_shared<partial_assignmentt>(latch_values(S));

  if(unsat)
  {
    core.clear();
    for(auto l : cube)
    {
      literalt nl = to_next(l);
      if(!nl.is_true() && S.conflict.has(~to_minisat(nl)))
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
    // Release the activation literal
    S.releaseVar(~act);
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

// Lean model, in lean/ic3/IC3:
//   Algorithm.lean: Step.pushBad
//   Frames.lean: BadBlocked, when there is no property-violating state
//   Lift.lean: BadQuery
// Lean theorems:
//   Lift.lean: bad_of_query
//   Refutation.lean: Obligation.sound_bad
std::optional<cubet> ic3_solvert::solve_bad(std::size_t level)
{
  if(prop_current.is_true())
    return std::nullopt;

  auto &S = get_solver(level);

  bvt assumptions;
  if(!prop_current.is_false())
    assumptions.push_back(!prop_current);

  if(solve_query(level, {}, {prop_current}, assumptions))
  {
    // Lift against the property: act -> prop
    return lift(S, extract_state(S), {prop_current});
  }

  return std::nullopt;
}

// Lean model, in lean/ic3/IC3:
//   Frames.lean: Justified
// Lean theorems:
//   Generalize.lean: justified_of_core, Justified.mono_down
// The clause that the CTG branch adds is not modelled; that branch is
// dead with CTG_MAX = 0. See lean/ic3/AUDIT.md.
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

// Lean model, in lean/ic3/IC3:
//   Algorithm.lean: the clause of Step.block, which is arbitrary subject
//     to Justified
// Lean theorems:
//   Generalize.lean: justified_of_core, blocked_of_superset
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

// Lean theorems:
//   Reuse.lean: witness_valid_of_log, not_pushable_of_witness
bool ic3_solvert::push_witness_is_valid(
  const frame_clauset &fc,
  std::size_t level) const
{
  // Every completion of the known values of the witness has a successor
  // in the cube, and one of them, s, was a state of F_level (the solver
  // of the level asserts the clauses of all levels >= level and the
  // constraints) up to log_pos. The clause, the transition relation and
  // the constraints have not changed since; F_level has changed only by
  // the clauses that lemma_log records from log_pos onwards with a level
  // >= level (an entry with a lower level is not a clause of F_level).
  // If the known values satisfy all of those, so does s, whichever
  // completion s is, and s is still in F_level and, with its successor,
  // a model of today's push query, so a SAT call would again fail to
  // push the clause. This is triggered clause pushing (Suda, "Triggered
  // Clause Pushing for IC3", arXiv:1307.4966), with a clause log in
  // place of triggers.
  //
  // A latch without a value does not make a literal true. This happens:
  // the models of the frame solvers are partial, see prepare_query.
  PRECONDITION(fc.witness);
  for(std::size_t pos = fc.log_pos; pos < lemma_log.size(); pos++)
    if(
      lemma_log[pos].first >= level &&
      !known_values_satisfy(*fc.witness, lemma_log[pos].second))
    {
      return false;
    }
  return true;
}

// Lean model, in lean/ic3/IC3:
//   Algorithm.lean: Step.propagate
// Lean theorems:
//   Soundness.lean: F_succ_subset_of_empty_delta, safe_of_converged,
//     converged_frame_is_inductive_invariant
//   Algorithm.lean: Steps.badBlocked
//   Reuse.lean: not_pushable_of_witness, witness_valid_of_log for the
//     push witness; not_pushable_of_hit for the pool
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
      if(fc.witness && push_witness_is_valid(fc, i))
      {
        // The clause stays in the delta of F_i, as it would after a
        // satisfiable query; the fixpoint test below sees the same
        // frame. Remember how far the log has been checked, in the
        // stored clause: fc is a copy.
        auto &cls = frame_clauses[i];
        auto it = std::find(cls.begin(), cls.end(), fc);
        if(it != cls.end())
          it->log_pos = lemma_log.size();
        continue;
      }

      cubet cube = negate_cube(fc.clause);

      // A transition in the pool from a state of F_i into the cube is a
      // model of the query: the clause cannot be pushed, and the SAT call
      // is skipped.
      if(pool_lookup(i, cube) != nullptr)
        continue;

      auto &S = get_solver(i);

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

      if(trivially_unsat || !solve_query(i, cube, {}, assumptions))
      {
        // Holds at F_{i+1}: move the delta entry up. The solvers at
        // levels <= i contain the clause already; only level i+1 needs it.
        auto &cls = frame_clauses[i];
        auto it = std::find(cls.begin(), cls.end(), fc);
        if(it != cls.end())
          cls.erase(it);

        if(i + 1 < frame_solvers.size() && frame_solvers[i + 1])
          add_lemma_to_solver(i + 1, fc.clause);
        frame_clauses[i + 1].push_back(fc);
        // A witness of fc is a state of F_i; it says nothing about
        // pushing the clause from F_{i+1}.
        frame_clauses[i + 1].back().witness.reset();
        // F_{i+1} gets stronger: record that for the pool and for the
        // push witnesses.
        lemma_log.emplace_back(i + 1, fc.clause);
      }
      else
      {
        pool_insert(S, i);

        // Every completion of the latch values of the model is a state
        // of F_i with a successor that violates the clause: remember
        // them, in the stored clause (fc is a copy), to skip this query
        // for as long as the known values satisfy the clauses added to
        // F_i since.
        auto &cls = frame_clauses[i];
        auto it = std::find(cls.begin(), cls.end(), fc);
        if(it != cls.end())
        {
          it->witness = std::make_shared<partial_assignmentt>(latch_values(S));
          it->log_pos = lemma_log.size();
        }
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

// Lean model, in lean/ic3/IC3:
//   Algorithm.lean: Step.pushBad, Step.drop, Step.blockAtZero,
//     Step.pushPredecessor, Step.block
//   Refutation.lean: Obligation, Obligation.Sound
// Lean theorems:
//   Algorithm.lean: Step.preserves_valid, counterexample_of_run
//   Reuse.lean: witness_of_failed_push, witness_of_model, witness_of_hit
//     for the push witness of the new clause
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
        // The query that ends the loop is F_push_to ∧ ¬generalized ∧ T ∧
        // generalized', which asserts the new clause when
        // WITH_NEGATED_CUBE is set. Every completion of its witness is a
        // state of F_push_to with a successor that violates the new
        // clause, and one completion satisfies the new clause: all do if
        // a SAT call answered the query, one does if the pool did. This
        // is the reason why propagate cannot push the new clause from
        // F_push_to to F_{push_to+1} (Reuse.lean: witness_of_failed_push,
        // witness_of_model, witness_of_hit). The witness stays null if
        // the loop ends at k.
        std::shared_ptr<const partial_assignmentt> witness;
        while(push_to < k && relative_induction(
                               push_to,
                               generalized,
                               nullptr,
                               false,
                               WITH_NEGATED_CUBE ? &witness : nullptr))
        {
          push_to++;
        }

        add_clause(push_to, negate_cube(generalized), std::move(witness));

        if(push_to + 1 <= k)
          obligations.push({std::move(cube), push_to + 1, depth});
      }
    }
  }
}

// Lean model, in lean/ic3/IC3:
//   Algorithm.lean: Config.start, Step.newFrame, Steps
// Lean theorems:
//   Algorithm.lean: safe_of_run, safe_of_run_after_block,
//     counterexample_of_run
//   Refutation.lean: counterexample_of_bad_initial_state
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
                       << " queries, " << num_fallbacks << " fallbacks, "
                       << num_lifts << " lifts, " << total_clauses()
                       << " clauses, avg size " << average_clause_size() << ")"
                       << messaget::eom;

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
