/*******************************************************************\

Module: IC3 SAT Solver Interface

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// The interface between the IC3 engine and its incremental SAT solvers.
/// Two implementations exist: an adapter for IC3's MiniSAT
/// (src/old-ic3/minisat) and ic3_domain_satt (ic3_domain_sat.h), a CDCL
/// solver that restricts each query to the cone of influence of the query.

#ifndef CPROVER_IC3_IC3_SAT_H
#define CPROVER_IC3_IC3_SAT_H

#include <util/threeval.h>

#include <solvers/prop/literal.h>

#include <cstdint>
#include <list>
#include <memory>
#include <string>
#include <vector>

/// The gate structure of a CNF: the variables that are defined by the full
/// three-clause Tseitin encoding of a two-input AND gate (in any polarity),
/// and their fan-in. A gate is only recorded once its three clauses have
/// been verified, see ic3_gatest::analyze. The output of a gate has a
/// larger variable number than its inputs, hence the structure is acyclic.
struct ic3_gatest
{
  static constexpr unsigned NO_VAR = 0xffffffffu;

  /// Indexed by variable number; NO_VAR for a variable that is not a gate.
  std::vector<unsigned> fanin_a, fanin_b;

  bool is_gate(unsigned v) const
  {
    return v < fanin_a.size() && fanin_a[v] != NO_VAR;
  }

  /// Given the clauses of a CNF over \p no_variables variables and the
  /// candidate fan-in of each variable (the variables of the inputs of
  /// the AND node that the variable is meant to define), records exactly
  /// the candidates whose clauses in the CNF are the three clauses of
  /// O <=> A & B for literals O, A, B of the variable and of its inputs,
  /// and nothing else that only mentions these variables. Sets
  /// \p is_gate_clause[i] iff clause i is one of these clauses.
  void analyze(
    std::size_t no_variables,
    const std::list<bvt> &clauses,
    const std::vector<std::pair<literalt, literalt>> &candidate_fanin,
    const std::vector<bool> &has_candidate_fanin,
    std::vector<bool> &is_gate_clause);
};

/// The SAT solvers of the IC3 engine, selected with --ic3-sat-solver.
enum class ic3_sat_solver_kindt
{
  /// IC3's MiniSAT, src/old-ic3/minisat
  MINISAT,
  /// ic3_domain_satt, ic3_domain_sat.h
  DOMAIN
};

/// An incremental SAT solver for the IC3 engine. Literals are CBMC
/// literals over the variables 1, ..., no_variables() - 1.
class ic3_satt
{
public:
  enum class resultt
  {
    SAT,
    UNSAT,
    UNKNOWN
  };

  virtual ~ic3_satt() = default;

  /// Makes the variables 1, ..., n - 1 available.
  virtual void set_no_variables(std::size_t n) = 0;

  /// A permanent clause.
  virtual void add_clause(const bvt &) = 0;

  /// A permanent clause that is one of the three clauses of a gate of the
  /// ic3_gatest the solver was created with.
  virtual void add_gate_clause(const bvt &clause)
  {
    add_clause(clause);
  }

  /// Adds the clause, guarded by a fresh activation literal, which is
  /// returned; the clause is enforced by queries that assume the
  /// activation literal. The clause is deleted by release_temporary.
  virtual literalt add_temporary_clause(const bvt &) = 0;
  virtual void release_temporary(literalt activation) = 0;

  /// True iff the solver restricts each query to the cone of influence of
  /// the query itself. If false, the caller restricts the decisions with
  /// set_decision_var.
  virtual bool computes_domain() const = 0;
  virtual void set_decision_var(unsigned v, bool) = 0;

  /// The solver branches on all variables from now on.
  virtual void decide_all() = 0;

  /// Solves under the given assumptions. A negative \p conflict_budget is
  /// unlimited; UNKNOWN is returned iff the budget is exhausted.
  virtual resultt solve(const bvt &assumptions, int conflict_budget = -1) = 0;

  /// After SAT: the value of the literal in the model, which may be
  /// partial. Valid until the next modification of the solver.
  virtual tvt model_value(literalt) const = 0;

  /// After UNSAT: whether the assumption is in the final conflict.
  virtual bool failed(literalt assumption) const = 0;

  /// The value of the variable at decision level 0.
  virtual tvt fixed_value(unsigned v) const = 0;

  /// One line of statistics, or empty.
  virtual std::string statistics() const
  {
    return {};
  }
};

/// IC3's MiniSAT, behind the interface above.
std::unique_ptr<ic3_satt> new_ic3_minisat();

/// The domain-restricting CDCL solver; see ic3_domain_sat.h.
std::unique_ptr<ic3_satt> new_ic3_domain_sat(std::shared_ptr<const ic3_gatest>);

#endif // CPROVER_IC3_IC3_SAT_H
