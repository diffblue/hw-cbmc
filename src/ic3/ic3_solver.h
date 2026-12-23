/*******************************************************************\

Module: IC3 Solver

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Per-frame SAT solver infrastructure for IC3/PDR, operating on
/// the netlist (AIG) encoding of the transition system.

#ifndef CPROVER_IC3_IC3_SOLVER_H
#define CPROVER_IC3_IC3_SOLVER_H

#include <solvers/prop/literal.h>
#include <solvers/sat/satcheck.h>
#include <trans-netlist/netlist.h>

#include <cstdint>
#include <memory>
#include <optional>
#include <unordered_map>
#include <utility>
#include <vector>

/// A cube is a conjunction of literals (state variable bit assignments).
using cubet = bvt;

/// A clause is a disjunction of literals (the negation of a cube).
using clauset = bvt;

/// Negate a cube to get a clause and vice versa.
clauset negate_cube(const cubet &cube);

class cnft;
class recording_cnft;
class bmc_mapt;

namespace IctMinisat
{
class Solver;
}

struct ic3_resultt
{
  enum class outcomet
  {
    PROVED,
    REFUTED
  } outcome;

  /// When REFUTED, the number of states in the counterexample trace:
  /// the trace has states at timeframes 0, ..., length - 1, and the
  /// property-violating state is at timeframe length - 1.
  /// The trace is genuine, but not guaranteed to be a shortest
  /// counterexample: obligations are processed by frame level, not by
  /// depth, so a longer chain of predecessors may reach an initial
  /// state before a minimal-length one is explored.
  std::size_t counterexample_length = 0;

  static ic3_resultt proved()
  {
    return {outcomet::PROVED, 0};
  }

  static ic3_resultt refuted(std::size_t counterexample_length)
  {
    return {outcomet::REFUTED, counterexample_length};
  }
};

/// The IC3 solver uses per-frame SAT solvers via CNF replay.
/// The netlist is encoded once into a cnf_clause_listt, then replayed
/// into each per-frame solver. The per-frame solvers use IC3's MiniSAT,
/// whose releaseVar allows disposable activation literals without
/// unbounded solver growth, and keep their learnt clauses for the
/// whole run.
///
/// Frames are kept as deltas: a clause stored at level j holds in
/// F_i for all i <= j, and the solver for level i contains the
/// clauses of all levels >= i. F_0 additionally contains the initial
/// state constraint.
class ic3_solvert
{
public:
  ic3_solvert(
    const netlistt &,
    literalt property_literal,
    message_handlert &message_handler);

  ~ic3_solvert();

  /// Run the IC3 algorithm. Returns PROVED or REFUTED; when refuted,
  /// the result includes the length of the counterexample trace.
  ic3_resultt solve();

  /// The number of frames, which is the depth that the solver has reached
  std::size_t number_of_frames() const;

  /// Sets the number of conflicts that a frame-solver query may use before
  /// the solver branches on all variables (see solve_query). A budget of 0
  /// makes the first query that is not decided by propagation alone fall
  /// back. Meant for tests; the default is DEFAULT_FALLBACK_CONFLICT_BUDGET.
  void set_fallback_conflict_budget(int budget)
  {
    fallback_conflict_budget = budget;
  }

  /// The number of frame solvers that have switched to branching on all
  /// variables so far.
  std::size_t number_of_fallbacks() const
  {
    return num_fallbacks;
  }

private:
  message_handlert &message_handler;

  struct frame_clauset;

  static bool subsumes(const frame_clauset &a, const frame_clauset &b);

  void initialize_base_cnf(const netlistt &, const bmc_mapt &, literalt);
  void collect_latches_and_inputs(const netlistt &, const bmc_mapt &);
  void initialize_init_solver();
  void analyze_initial_state();

  bool initial_state_is_bad();
  std::optional<ic3_resultt> block_frame(std::size_t level);
  std::optional<cubet> solve_relative(std::size_t level, const cubet &);
  std::optional<cubet> solve_bad(std::size_t level);
  cubet generalize(std::size_t level, cubet cube);
  bool init_intersects(const cubet &);
  bool is_blocked(const cubet &, std::size_t level);
  /// A partial assignment to a sequence of variables, the latches or the
  /// inputs: bit i of val is the value of variable i, and is meaningful
  /// only if bit i of known is set. It stands for the set of its
  /// completions.
  struct partial_assignmentt
  {
    std::vector<uint64_t> val, known;

    static std::size_t words(std::size_t size)
    {
      return (size + 63) / 64;
    }

    static uint64_t bit(std::size_t i)
    {
      return uint64_t(1) << (i & 63);
    }

    /// Makes all \p size values unknown.
    void clear(std::size_t size)
    {
      val.assign(words(size), 0);
      known.assign(words(size), 0);
    }

    void set(std::size_t i, bool value)
    {
      known[i >> 6] |= bit(i);
      if(value)
        val[i >> 6] |= bit(i);
    }

    bool is_known(std::size_t i) const
    {
      return (known[i >> 6] & bit(i)) != 0;
    }

    bool value(std::size_t i) const
    {
      return (val[i >> 6] & bit(i)) != 0;
    }
  };

  /// Adds the clause to the delta of F_level, unless a clause of F_level
  /// subsumes it. \p witness, if any, becomes the push witness of the
  /// added clause (see frame_clauset::witness): every completion must be
  /// a state of F_level before the call, with a successor that violates
  /// the clause, and one completion must satisfy the clause.
  void add_clause(
    std::size_t level,
    const clauset &clause,
    std::shared_ptr<const partial_assignmentt> witness = nullptr);
  void new_frame();
  bool propagate();

  cubet core;

  std::size_t num_queries = 0, num_lifts = 0, num_clauses_added = 0;
  std::size_t num_fallbacks = 0;
  std::size_t total_clauses() const;
  double average_clause_size() const;

  struct latch_infot
  {
    literalt current, next;
  };

  std::vector<latch_infot> latches;
  std::unordered_map<unsigned, std::size_t> current_to_latch;

  null_message_handlert solver_message_handler;

  std::unique_ptr<recording_cnft> base_cnf;
  bvt init_units;

  // Conjunction of the invariant and the transition constraints at the
  // current frame. Asserted as a unit clause in the frame and init
  // solvers and added to every lift target, but NOT asserted in the
  // lifting solver — see initialize_base_cnf.
  literalt constraint_lit = const_literal(true);

  void replay_base_cnf(cnft &dest, bool with_init);

  std::unique_ptr<satcheck_no_simplifiert> init_solver;

  std::vector<tvt> init_values;
  bool init_is_unique_state = false;

  std::unique_ptr<IctMinisat::Solver> lift_minisat;

  bvt input_lits;

  std::vector<std::unique_ptr<IctMinisat::Solver>> frame_solvers;
  std::vector<std::size_t> frame_solver_queries;

  /// Per frame-solver bookkeeping of the decision variables; parallel to
  /// frame_solvers. The entry is reset when get_solver replaces the solver.
  /// A frame solver branches only on the latches and inputs that the
  /// current query and the clauses of the solver depend on, see
  /// prepare_query. The vectors are indexed by variable number and cover
  /// the variables of the base CNF.
  struct solver_statet
  {
    /// The solver branches on all variables, gates included, and the
    /// decision variables are no longer restricted (see solve_query).
    bool all = false;
    /// the variables the solver may branch on
    std::vector<bool> dec;
    /// the subset of dec that stays for the lifetime of the solver
    std::vector<bool> perm;
    /// the members of dec that the last query added: dec without perm
    std::vector<unsigned> temp;
  };
  std::vector<solver_statet> solver_states;

  /// Solves the query given by the literals \p assumptions with the solver
  /// of frame \p level, which must have been obtained with get_solver(level).
  /// The assumptions are the next-state literals of \p cube, the literals
  /// \p roots or their negations, and the activation literal of the clause
  /// ¬cube. The decision variables of the solver are set for this query
  /// with prepare_query(level, cube, roots) first.
  /// Counts the query in num_queries.
  ///
  /// The frame solvers branch on the leaves of the cones of the query only
  /// (see prepare_query), which makes single queries not terminate on some
  /// designs. The query is therefore first run with a budget of
  /// fallback_conflict_budget conflicts. If the budget runs out, the solver
  /// is switched to branching on all variables, for this query and for all
  /// later ones until it is recycled, and the query is solved again without
  /// a budget. Each switch is counted in num_fallbacks.
  ///
  /// This does not change any answer: the conflict budget and the set of
  /// decision variables only affect how the SAT solver searches, not the
  /// clauses or the assumptions. A result of solveLimited other than
  /// "undefined" is a regular result, with the model or the conflict
  /// clause of a regular solve. On "undefined" nothing is used and the
  /// query is repeated without budget, which terminates. Branching on the
  /// gates in addition to the latches and inputs keeps every model total,
  /// so extract_state and lift read the model as before.
  /// \return true iff the query is satisfiable
  bool solve_query(
    std::size_t level,
    const cubet &cube,
    const bvt &roots,
    const bvt &assumptions);
  // Every clause ever added to a frame, with its level, in the order of
  // addition: add_clause appends the new clause, and propagate appends a
  // clause again, with the higher level, when it moves the clause up.
  // Frames only grow, so a state that was in F_i when the log had n
  // entries is in F_i now iff it satisfies all entries from n onwards
  // that have level >= i.
  std::vector<std::pair<std::size_t, clauset>> lemma_log;

  // Pool of counterexamples to induction. A satisfiable frame-solver
  // query F_level ∧ ¬cube ∧ T ∧ cube' (relative_induction) or
  // F_level ∧ T ∧ cube' (propagate) yields a transition s -> t under some
  // input values with s in F_level. The pool keeps the most recent of
  // these transitions. A later query for (level2, cube2) is satisfiable,
  // with the same transition as model, if t is in cube2, s is not in cube2
  // and s is in F_level2; pool_lookup checks exactly this, and the SAT
  // call is skipped.
  //
  // Why s is in F_level2: s was a model of the solver for `level`, which
  // contains the clauses of all levels >= level, the constraints, and, at
  // level 0, the initial state constraint. F_i for i >= level is given by
  // a subset of these clauses, so s was in F_i for all i >= level when it
  // was found. Clauses are only ever added to frames, and every addition
  // is in lemma_log. Hence s is in F_i now if it also satisfies the
  // clauses of level >= i logged since. vlevel is the lowest level for
  // which this has been established, with respect to the first log_pos
  // entries of lemma_log.
  //
  // Value i of s and of t is the value of the VARIABLE
  // latches[i].current.var_no() (not of the literal latches[i].current)
  // in s and in t, respectively; value i of inputs is the value of the
  // literal input_lits[i].
  //
  // A frame solver only decides the latches and inputs that its query
  // depends on, so its models are partial and bits can be unknown; see
  // prepare_query, which establishes what the pool needs: every
  // completion of the known values of s and of the inputs is a model of
  // the solver that agrees with the known values of t.
  // The entry then stands for a set of transitions. The lookup treats an
  // unknown bit pessimistically where all of them have to pass: t is
  // only in a cube if the known bits say so, and a logged clause that
  // the known bits of s do not satisfy raises vlevel. For "s is not in
  // the cube" one transition is enough, so a latch of the cube that is
  // unknown in s suffices: the completion that differs from the cube on
  // that latch is a model of the query.
  struct ctit
  {
    // s and t are indexed like latches, inputs like input_lits
    partial_assignmentt s, t, inputs;
    std::size_t vlevel = 0;  // s is in F_i for all i >= vlevel
    std::size_t log_pos = 0; // with respect to lemma_log[0..log_pos)
  };

  // Ring buffer: cti_next is the entry that is overwritten next.
  std::vector<ctit> cti_pool;
  std::size_t cti_next = 0;
  // Number of entries of the ring buffer, set once the latches and
  // inputs are known: CTI_POOL_SIZE, or fewer when CTI_POOL_MAX_BYTES
  // would be exceeded.
  std::size_t pool_capacity = 0;

  // Variable number -> index into latches; latches.size() for a variable
  // that is not the current-state variable of a latch.
  std::vector<std::size_t> var_latch;

  // Scratch space of pool_lookup: the latches of the cube and the values
  // the cube requires for their variables.
  std::vector<uint64_t> q_mask, q_val;

  /// Stores the transition given by the model of \p S, which must be
  /// the frame solver for \p level and must have just returned
  /// "satisfiable". Overwrites the oldest entry when the pool is full.
  void pool_insert(const IctMinisat::Solver &S, std::size_t level);

  /// Returns a stored transition s -> t with t in \p cube, s not in
  /// \p cube and s in F_level, or nullptr if there is none.
  const ctit *pool_lookup(std::size_t level, const cubet &cube);

  // When not nullptr, lift() assumes these input literals instead of the
  // input values of the model of its query solver. Set by
  // relative_induction around the lift of a predecessor from the pool.
  const bvt *lift_inputs_override = nullptr;

  // The gates of the base CNF: fan-in, indexed by the variable number of
  // the output. A variable without fan-in is a leaf: a latch, an input,
  // or an auxiliary variable of the conversion of the property or of an
  // assumption.
  std::vector<std::pair<literalt, literalt>> fanin;
  std::vector<bool> has_fanin;
  void set_fanin(literalt o, literalt a, literalt b);

  // Cones of influence. cone_begin() starts a new cone, cone_add(l) adds
  // the variables that l is a function of. cone_leaves then holds the
  // leaves of the cone, and cone_stamp[v] == cone_counter holds exactly
  // for the variables v (gates and leaves) in the cone.
  std::vector<unsigned> cone_stamp;
  unsigned cone_counter = 0;
  std::vector<unsigned> cone_leaves, dfs_stack;
  void cone_begin();
  void cone_add(literalt l);

  // The literals that are asserted in every frame solver: the constraints.
  bvt permanent_roots;
  // The leaves of the cones of permanent_roots; decision variables of
  // every frame solver.
  std::vector<unsigned> perm_base;
  // The leaves of the cones of init_units; those that the units leave
  // open are decision variables of the solver of frame 0.
  std::vector<unsigned> perm_init;
  void compute_permanent_cones();

  /// Adds a frame clause to the solver of frame \p level, and makes the
  /// latches of the clause permanent decision variables of that solver.
  /// Frame clauses must be added to a frame solver with this function
  /// only; prepare_query relies on it.
  void add_lemma_to_solver(std::size_t level, const clauset &);

  /// Sets the decision variables of the solver of frame \p level for a
  /// query whose assumptions are the next-state literals of \p cube and
  /// the literals \p roots. Called by solve_query only.
  void prepare_query(std::size_t level, const cubet &cube, const bvt &roots);

  /// The values of the latch variables in the model of \p S, indexed like
  /// \ref latches. A value is unknown if the model does not assign the
  /// variable.
  partial_assignmentt latch_values(const IctMinisat::Solver &S) const;

  /// The literals of the latches that \p s assigns, as extract_state
  /// would return them.
  cubet to_cube(const partial_assignmentt &s) const;

  /// Whether the known values of \p s, indexed like \ref latches, make a
  /// literal of \p clause true, which then holds in every completion.
  bool known_values_satisfy(const partial_assignmentt &s, const clauset &clause)
    const;

  /// Whether the push witness of \p fc, a clause in the delta of
  /// F_level, still shows that the clause cannot be pushed: its known
  /// values satisfy the entries of lemma_log from fc.log_pos onwards
  /// that belong to F_level.
  bool push_witness_is_valid(const frame_clauset &fc, std::size_t level) const;

  std::vector<std::vector<frame_clauset>> frame_clauses;

  static constexpr std::size_t SOLVER_RECYCLE_LIMIT = 500;
  // Number of conflicts a frame-solver query may use while the solver
  // branches on latches and inputs only (see solve_query). Measured on 289
  // HWMCC'08/'17 instances with a 60 s timeout: 233 solved without a
  // budget, 237 with a budget of 100 (8 gained, 4 lost), 239 with 1000
  // (7 gained, 1 lost), 240 with 10000 (7 gained, none lost). The queries
  // that the fallback is for do not finish within the timeout otherwise,
  // so a large budget costs little there, whereas a small budget gives up
  // the restriction on instances that benefit from it.
  static constexpr int DEFAULT_FALLBACK_CONFLICT_BUDGET = 10000;
  int fallback_conflict_budget = DEFAULT_FALLBACK_CONFLICT_BUDGET;
  /// Returns a solver with the base CNF. The solver branches on all
  /// latches and inputs if \p decide_latches_and_inputs is set, and has
  /// no decision variables otherwise.
  std::unique_ptr<IctMinisat::Solver>
  new_minisat_solver(bool decide_latches_and_inputs);

  /// Returns the solver of frame \p level, creating it if necessary.
  /// After SOLVER_RECYCLE_LIMIT queries the solver is replaced by a fresh
  /// one, so the returned reference is only valid until the next call of
  /// get_solver for the same level; do not keep it across such a call.
  IctMinisat::Solver &get_solver(std::size_t level);

  literalt prop_current;

  // Max CTG (counterexample-to-generalization) attempts per generalize call
  static constexpr std::size_t CTG_MAX = 0;
  // Max join steps (intersection with predecessor) before giving up
  static constexpr std::size_t JOIN_MAX = 3;
  // Max consecutive MIC literal-drop failures before early termination.
  // On 289 HWMCC'08/'17 instances (60 s timeout) 3 solved 234 instances
  // and 2 solved 224 (run-to-run noise is about 3), with learned clauses
  // about 11% smaller for about 4% more queries.
  static constexpr std::size_t MIC_FAIL_MAX = 3;
  // Number of transitions kept in the pool of counterexamples to
  // induction. The size matters little: on 289 HWMCC'08/'17 instances
  // (60 s timeout) pools of 64, 256 and 1024 entries, used for the
  // queries that need no lifted predecessor, solved 245, 243 and 242
  // instances; without the pool 236 are solved, and two runs of the same
  // configuration differ by about 3. 256 is the middle value; a lookup
  // scans the whole pool, so a larger pool makes misses more expensive.
  static constexpr std::size_t CTI_POOL_SIZE = 256;
  // Upper bound on the memory used by the pool entries. An entry has four
  // bits per latch and two bits per input, so the bound only reduces the
  // number of entries for designs with more than about half a million
  // latches. Not tuned.
  static constexpr std::size_t CTI_POOL_MAX_BYTES = std::size_t(64) << 20;

  static constexpr bool WITH_NEGATED_CUBE = true;

  std::vector<float> lit_activity;

  literalt to_next(literalt l) const;

  cubet extract_state(const IctMinisat::Solver &);

  cubet lift(
    const IctMinisat::Solver &query_solver,
    const cubet &full_state,
    const bvt &target_clause);

  /// Whether F_level ∧ ¬cube ∧ T ∧ cube' is unsatisfiable. If it is
  /// satisfiable, \p predecessor, if not null, receives a state of
  /// F_level with a successor in the cube, lifted if \p lift_predecessor
  /// is set, and \p witness, if not null, the latch values of a model of
  /// the query (from a SAT call or a pool entry): every completion is a
  /// state of F_level with a successor in the cube, and one completion is
  /// outside the cube.
  bool relative_induction(
    std::size_t level,
    const cubet &cube,
    cubet *predecessor,
    bool lift_predecessor,
    std::shared_ptr<const partial_assignmentt> *witness = nullptr);

  void repair_init(const cubet &cube, cubet &reduced);

  bool ctg_down(std::size_t level, cubet &cand, std::size_t &ctg_budget);
};

#endif // CPROVER_IC3_IC3_SOLVER_H
