/*******************************************************************\

Module: EBMC's Factory for Word-Level Solvers

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef EBMC_SOLVER_FACTORY_H
#define EBMC_SOLVER_FACTORY_H

#include <util/cmdline.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/output_file.h>

#include <solvers/decision_procedure.h>
#include <solvers/prop/prop.h>

#include <fstream>
#include <functional>
#include <memory>
#include <sstream>

class ebmc_solvert final
{
public:
  explicit ebmc_solvert(std::unique_ptr<decision_proceduret> p)
    : decision_procedure_ptr(std::move(p))
  {
  }

  ebmc_solvert(
    std::unique_ptr<propt> p1,
    std::unique_ptr<decision_proceduret> p2)
    : prop_ptr(std::move(p1)), decision_procedure_ptr(std::move(p2))
  {
  }

  ebmc_solvert(
    std::unique_ptr<output_filet> p1,
    std::unique_ptr<decision_proceduret> p2)
    : output_file_ptr(std::move(p1)), decision_procedure_ptr(std::move(p2))
  {
  }

  /// Used for --outfile together with --max-bound.
  /// The solver then writes into a string buffer, and the incremental BMC
  /// engine calls \ref write_bound_file after it has asked for the
  /// problem of a bound.
  ebmc_solvert(
    std::unique_ptr<std::ostringstream> p1,
    std::unique_ptr<decision_proceduret> p2,
    std::function<void(std::size_t bound)> _write_bound_file)
    : string_stream_ptr(std::move(p1)),
      decision_procedure_ptr(std::move(p2)),
      write_bound_file(std::move(_write_bound_file))
  {
  }

  decision_proceduret &decision_procedure() const
  {
    PRECONDITION(decision_procedure_ptr);
    return *decision_procedure_ptr;
  }

  // the objects are deleted in the opposite order they appear below
  std::unique_ptr<output_filet> output_file_ptr;
  std::unique_ptr<propt> prop_ptr;
  std::unique_ptr<std::ostringstream> string_stream_ptr;
  std::unique_ptr<decision_proceduret> decision_procedure_ptr;

  /// Writes the problem for the given bound to a file, if set.
  std::function<void(std::size_t bound)> write_bound_file;
};

using ebmc_solver_factoryt =
  std::function<ebmc_solvert(const namespacet &, message_handlert &)>;

ebmc_solver_factoryt ebmc_solver_factory(const cmdlinet &);

#endif // EBMC_SOLVER_FACTORY_H
