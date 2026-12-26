/*******************************************************************\

Module: IC3 Preprocessing

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Simplification of the netlist transition system before IC3, after
/// rIC3 (src/transys/simp.rs, scorr.rs): cone-of-influence reduction,
/// removal of latches that are constant in all reachable states
/// (ternary simulation), and merging of latches that are equal or
/// complementary in all reachable states (signal correspondence,
/// proved by simultaneous induction with SAT). The reduced system is
/// encoded into CNF with constant propagation and structural hashing.

#ifndef CPROVER_IC3_IC3_PREPROCESS_H
#define CPROVER_IC3_IC3_PREPROCESS_H

#include <solvers/prop/literal.h>

#include <vector>

class cnft;
class message_handlert;
class netlistt;

/// The CNF encoding of the (reduced) transition system. All literals
/// are in the variable space of the cnft passed to
/// ic3_preprocess_and_encode.
struct ic3_encodingt
{
  struct latcht
  {
    literalt current, next;
  };

  /// The remaining state variables; current is an unnegated variable.
  std::vector<latcht> latches;

  /// Free variables (primary inputs, nondets) the encoding depends on.
  bvt inputs;

  /// Initial state constraint, as conjunction of literals.
  bvt init;

  /// Invariant constraints (netlist.constraints) at the current frame.
  bvt constraints;

  /// Transition constraints (netlist.transition) at the current frame.
  bvt transition;

  /// The AND gates of the encoding: output = a & b, each with the
  /// three Tseitin clauses.
  struct gatet
  {
    literalt output, a, b;
  };
  std::vector<gatet> gates;

  /// The property at the current frame.
  literalt property;
};

/// Simplify the transition system given by \p netlist, the property
/// \p property (a netlist literal) and the invariant constraints, and
/// encode the result into \p dest. No constraint is asserted in
/// \p dest; the encoding returns them as literals. The reduction
/// preserves the verdict and the length of every counterexample:
/// each trace of the reduced system is the projection of a trace of
/// the original system satisfying the constraints, and vice versa.
void ic3_preprocess_and_encode(
  const netlistt &netlist,
  literalt property,
  cnft &dest,
  ic3_encodingt &,
  message_handlert &);

#endif // CPROVER_IC3_IC3_PREPROCESS_H
