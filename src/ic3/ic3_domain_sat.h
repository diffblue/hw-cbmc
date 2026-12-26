/*******************************************************************\

Module: Domain-Restricting CDCL Solver for IC3

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// A CDCL SAT solver for the queries of IC3, modelled on the ideas of
/// GipSAT, the SAT solver of rIC3.
///
/// IC3 issues many small, incremental queries against a large circuit:
/// F_i & !c & T & c'. Most of the circuit is irrelevant to a single query.
/// A general-purpose solver decides and propagates over the whole CNF
/// until the assignment is total. This solver instead works on the
/// *domain* of each query: the cone of influence, through the gates of
/// the circuit, of
///   - the permanent non-gate clauses (frame lemmas, constraints, initial
///     state), which are maintained incrementally, and
///   - the temporary clauses and the assumptions of the query that are
///     gates.
/// Only the leaves (variables that are not gates) of the domain are
/// decision variables, and above decision level 0, propagation ignores
/// every clause that has a watched literal or a blocker outside the
/// domain. At decision level 0 propagation is complete.
///
/// Soundness. Every clause of the solver is
///   (a) one of the three clauses of a gate (see ic3_gatest),
///   (b) a permanent non-gate clause, whose variables are in the domain,
///   (c) a live temporary clause, whose variables are in the domain,
///   (d) a learnt clause, implied by the clauses (a)-(c), where a learnt
///       clause that depends on a temporary clause contains the negation
///       of its activation literal and is deleted with it.
/// The domain is closed under fan-in. Let A be an assignment of the
/// domain that satisfies the clauses inside the domain. Assign the leaves
/// outside the domain their level-0 value, or the value they are assumed
/// to have, or an arbitrary value, and evaluate the gates outside the
/// domain bottom-up. This satisfies the clauses (a) of the gates outside
/// the domain, and all other clauses (a)-(c) are inside the domain.
/// Hence "satisfiable" is sound, and so is "unsatisfiable", which is
/// derived from a subset of the clauses. A leaf assumption outside the
/// domain is in no clause inside the domain: it is never part of the
/// final conflict, and its model value is the assumed value.
///
/// Lean model, in lean/ic3/IC3:
///   DomainSat.lean: DomainSat, the state of the search on "satisfiable"
/// Lean theorems:
///   DomainSat.lean: completion_is_model, exists_model,
///     free_assumption_holds, level0_holds, unsat_of_core;
///     other_clauses_must_be_inside and domain_must_be_closed show that
///     the two conditions on the domain are needed.
///
/// Models are partial: model_value is unknown for the variables outside
/// the domain that are not fixed at level 0. Every completion of the
/// assigned leaves extends to a model as described above.

#ifndef CPROVER_IC3_IC3_DOMAIN_SAT_H
#define CPROVER_IC3_IC3_DOMAIN_SAT_H

#include "ic3_sat.h"

#include <cstdint>
#include <memory>
#include <vector>

class ic3_domain_satt : public ic3_satt
{
public:
  explicit ic3_domain_satt(std::shared_ptr<const ic3_gatest>);
  ~ic3_domain_satt() override;

  void set_no_variables(std::size_t n) override;
  void add_clause(const bvt &) override;
  void add_gate_clause(const bvt &) override;
  literalt add_temporary_clause(const bvt &) override;
  void release_temporary(literalt activation) override;

  bool computes_domain() const override
  {
    return true;
  }
  void set_decision_var(unsigned, bool) override
  {
  }
  void decide_all() override;

  resultt solve(const bvt &assumptions, int conflict_budget = -1) override;
  resultt solve_inner(const bvt &assumptions, int conflict_budget);

  tvt model_value(literalt) const override;
  bool failed(literalt assumption) const override;
  tvt fixed_value(unsigned v) const override;

  std::string statistics() const override;

private:
  using litt = uint32_t; // literalt::get(): 2 * variable + sign
  using creft = uint32_t;
  static constexpr creft CREF_NONE = 0xffffffffu;
  static constexpr creft BINARY_FLAG = 0x80000000u;
  static constexpr uint32_t PERMANENT = 0xffffffffu;

  static unsigned var(litt l)
  {
    return l >> 1;
  }

  std::shared_ptr<const ic3_gatest> gates;
  bool ok = true;
  bool full = false; // decide_all was called

  // ---- assignment, indexed by literal: 1 true, -1 false, 0 unknown
  std::vector<int8_t> val;
  int8_t value(litt l) const
  {
    return val[l];
  }

  // ---- per variable
  std::vector<int> level;
  std::vector<creft> reason;
  std::vector<double> activity;
  std::vector<char> phase; // saved polarity, 1 = true
  std::vector<char> seen;
  std::vector<char> is_act;
  // the domain: dom[v] == PERMANENT for the permanent domain,
  // dom[v] == dom_cur for the rest of the domain of the current query
  std::vector<uint32_t> dom;
  uint32_t dom_cur = 1;
  // decision variable of the permanent domain (a leaf, or any variable
  // after decide_all)
  std::vector<char> perm_dec;
  bool in_domain(unsigned v) const
  {
    return dom[v] >= dom_cur;
  }

  // ---- clause arena: [size][flags | lbd << 8][activity][literals...]
  std::vector<uint32_t> mem;
  std::size_t wasted = 0;
  enum : uint32_t
  {
    F_LEARNT = 1,
    F_DELETED = 2
  };
  uint32_t &csize(creft c)
  {
    return mem[c];
  }
  uint32_t &cflags(creft c)
  {
    return mem[c + 1];
  }
  float &cact(creft c)
  {
    return reinterpret_cast<float &>(mem[c + 2]);
  }
  litt *clits(creft c)
  {
    return &mem[c + 3];
  }
  creft alloc_clause(const std::vector<litt> &, bool learnt, unsigned lbd);
  void attach(creft);
  void delete_clause(creft);

  struct watchert
  {
    creft cref; // with BINARY_FLAG for a binary clause
    litt blocker;
  };
  // watches[l]: the clauses in which l is watched; visited when l
  // becomes false
  std::vector<std::vector<watchert>> watches;
  std::vector<litt> dirty_lits;
  std::vector<char> dirty;
  void clean_watches();

  std::vector<creft> learnts;
  std::size_t max_learnts = 0;
  std::size_t num_permanent_lits = 0;

  // ---- temporary clauses
  struct temporaryt
  {
    unsigned act = 0;
    creft cref = CREF_NONE;
    std::vector<unsigned> vars;
    std::vector<creft> learnts; // the learnt clauses with !act
    bool live = false;
  };
  std::vector<temporaryt> temporaries;
  std::vector<std::size_t> temp_of_act; // var -> index into temporaries
  std::vector<unsigned> free_acts;

  // ---- trail
  std::vector<litt> trail;
  std::vector<std::size_t> trail_lim;
  std::size_t qhead = 0;
  int decision_level() const
  {
    return (int)trail_lim.size();
  }
  void enqueue(litt p, creft from)
  {
    unsigned v = var(p);
    val[p] = 1;
    val[p ^ 1] = -1;
    level[v] = decision_level();
    reason[v] = from;
    trail.push_back(p);
  }
  creft propagate();
  void backtrack(int lvl);

  // ---- decision heuristic: two binary heaps keyed by activity, one of
  // the permanent decision variables, one of the leaves of the domain of
  // the current query that are not permanent
  struct heapt
  {
    const std::vector<double> *act = nullptr;
    std::vector<unsigned> heap;
    std::vector<int> index;
    bool contains(unsigned v) const
    {
      return v < index.size() && index[v] >= 0;
    }
    bool empty() const
    {
      return heap.empty();
    }
    unsigned top() const
    {
      return heap[0];
    }
    void grow(std::size_t n)
    {
      if(index.size() < n)
        index.resize(n, -1);
    }
    void insert(unsigned v);
    unsigned pop();
    void increase(unsigned v); // the activity of v has increased
    void clear();

  private:
    void up(std::size_t i);
    void down(std::size_t i);
  };
  heapt perm_heap, query_heap;
  std::vector<unsigned> query_leaves;
  void insert_var_order(unsigned v);

  double var_inc = 1.0;
  float cla_inc = 1.0f;
  void bump_var(unsigned v);
  void bump_clause(creft c);
  void decay()
  {
    var_inc *= 1.0 / 0.95;
    cla_inc *= 1.0f / 0.999f;
  }

  // ---- domain
  void perm_add(unsigned v);
  std::vector<unsigned> dfs_stack;
  void build_domain(const bvt &assumptions);

  // ---- current query
  std::vector<litt> assumptions;
  // leaf assumptions outside the domain: free_stamp[v] == solve_id
  std::vector<uint32_t> free_stamp;
  std::vector<char> free_value;
  uint32_t solve_id = 0;
  std::vector<uint32_t> failed_stamp; // indexed by literal
  uint32_t failed_id = 1;
  bool model_valid = false;

  // ---- conflict analysis
  std::vector<litt> learnt_clause, analyze_stack, analyze_toclear;
  void analyze(creft confl, int &backtrack_level, unsigned &lbd);
  bool lit_redundant(litt p, uint32_t abstract_levels);
  uint32_t abstract_level(unsigned v) const
  {
    return 1u << (level[v] & 31);
  }
  void analyze_final(litt p);
  std::vector<unsigned> lbd_stamp;
  unsigned lbd_cur = 0;

  // ---- maintenance at level 0
  void reduce_db();
  void collect_garbage();
  void remove_satisfied();
  std::size_t level0_at_simplify = 0;
  uint64_t props_at_simplify = 0;
  void add_permanent(const bvt &, bool is_gate);
  bool simplify_clause(const bvt &, std::vector<litt> &out);
  void grow_vars(std::size_t n);
  std::size_t nvars = 0;

  static double luby(double y, int x);

  // ---- self-check (EBMC_IC3_SAT_CHECK): every satisfiable answer is
  // completed to a total assignment as in the soundness argument above,
  // which is checked against all clauses and the assumptions
  bool check = false;
  std::vector<bvt> check_clauses;
  std::vector<std::pair<unsigned, bvt>> check_temporaries;
  void check_model(const bvt &assumptions);
  void check_unsat(const bvt &assumptions);

  // ---- statistics
  uint64_t stat_solves = 0, stat_decisions = 0, stat_propagations = 0,
           stat_conflicts = 0, stat_domain = 0, stat_free = 0;
};

#endif // CPROVER_IC3_IC3_DOMAIN_SAT_H
