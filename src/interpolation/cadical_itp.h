/*******************************************************************\

Module: Craig Interpolation with CaDiCaL

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// A CNF solver that partitions its clauses into A and B and, for an
/// unsatisfiable A ∧ B, computes a McMillan interpolant from the
/// LRAT-style resolution proof that CaDiCaL reports via its proof
/// tracer interface.

#ifndef CPROVER_INTERPOLATION_CADICAL_ITP_H
#define CPROVER_INTERPOLATION_CADICAL_ITP_H

#include <solvers/sat/cnf.h>

#include "itp_aig.h"

#include <memory>

namespace CaDiCaL // NOLINT(readability/namespace)
{
class Solver; // NOLINT(readability/identifiers)
}

class itp_tracert;

class cadical_itpt : public cnf_solvert
{
public:
  enum class partitiont
  {
    A,
    B
  };

  explicit cadical_itpt(message_handlert &);
  ~cadical_itpt() override;

  /// The partition of the clauses that are added subsequently.
  void set_partition(partitiont _partition)
  {
    partition = _partition;
  }

  partitiont get_partition() const
  {
    return partition;
  }

  std::string solver_text() const override;
  tvt l_get(literalt) const override;
  void lcnf(const bvt &) override;
  void set_assignment(literalt, bool) override;
  bool is_in_conflict(literalt) const override;

  /// Does \p var occur in both the A and the B clauses?
  bool is_shared(literalt::var_not var) const;

  /// After the solver has returned UNSAT, computes the McMillan
  /// interpolant I with A ⇒ I and I ∧ B unsatisfiable, over the
  /// shared variables. The leaf ids of the interpolant in \p dest
  /// are solver variable numbers.
  itp_aigt::litt interpolant(itp_aigt &dest);

protected:
  resultt do_prop_solve(const bvt &assumptions) override;

  std::unique_ptr<CaDiCaL::Solver> solver;
  std::unique_ptr<itp_tracert> tracer;
  partitiont partition = partitiont::A;

  // bit 0: occurs in A, bit 1: occurs in B
  std::vector<unsigned char> occurrence;

  static constexpr unsigned char in_A = 1, in_B = 2;
};

#endif // CPROVER_INTERPOLATION_CADICAL_ITP_H
