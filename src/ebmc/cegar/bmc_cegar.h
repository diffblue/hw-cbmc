/*******************************************************************\

Module: CEGAR for BMC

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Localization-abstraction CEGAR for bit-level safety properties.
/// The abstract model is the netlist in which the latches that are not
/// visible are turned into free inputs. The abstract model is checked
/// with BMC, using a simple-path check as completeness criterion.
/// Abstract counterexamples are checked on the concrete netlist;
/// spurious ones are eliminated by making more latches visible.

#ifndef CPROVER_EBMC_CEGAR_BMC_CEGAR_H
#define CPROVER_EBMC_CEGAR_BMC_CEGAR_H

#include <util/message.h>
#include <util/namespace.h>

#include <ebmc/property_checker.h>
#include <solvers/sat/cnf.h>
#include <trans-netlist/netlist.h>

#include <map>
#include <optional>
#include <set>

class bmc_mapt;

class bmc_cegart
{
public:
  /// the engine that checks the abstract model
  enum class abstract_checkert
  {
    BMC, // SAT-based BMC with simple-path and induction checks
    IC3,
    BDD
  };

  /// \param _assumptions netlist literals that hold in every timeframe
  /// \param _max_bound optional bound for the abstract BMC
  bmc_cegart(
    const netlistt &_netlist,
    bvt _assumptions,
    abstract_checkert _abstract_checker,
    std::optional<std::size_t> _max_bound,
    const namespacet &_ns,
    message_handlert &_message_handler);

  /// Checks the property `G p` given by the netlist literal \p p,
  /// and sets the status of \p property accordingly.
  void operator()(ebmc_propertiest::propertyt &property, literalt p);

protected:
  const netlistt &netlist;
  const bvt assumptions;
  const abstract_checkert abstract_checker;
  const std::optional<std::size_t> max_bound;
  const namespacet &ns;
  messaget message;

  struct latch_bitt
  {
    literalt current, next;
  };

  /// the latch bits, by the variable number of the current-state literal
  std::map<literalt::var_not, latch_bitt> latch_bits;

  /// variable numbers of the latch bits that are in the abstract model
  using latch_sett = std::set<literalt::var_not>;
  latch_sett visible;

  /// adds the latches in the combinational support of \p l to \p dest
  void support(literalt l, latch_sett &dest) const;

  void initial_abstraction(literalt p);

  /// Makes more latches visible.
  /// \return false if the abstraction is already precise
  bool refine();

  struct abstract_resultt
  {
    enum class statust
    {
      PROVED,         // the property holds
      BOUNDED,        // no counterexample up to the maximum bound
      COUNTEREXAMPLE, // abstract counterexample with given length
      ERROR
    } status;
    std::size_t bound;
  };

  /// checks the abstract model with the selected engine
  abstract_resultt check_abstraction(literalt p);

  /// BMC on the abstract model
  abstract_resultt verify(literalt p);

  /// IC3 on the abstract model
  abstract_resultt verify_ic3(literalt p);

  /// BDD-based backward reachability on the abstract model
  abstract_resultt verify_bdd(literalt p);

  /// The abstract model as a netlist: the next-state function of each
  /// latch that is not visible is a fresh nondeterministic input, and the
  /// assumptions are in-state constraints.
  netlistt abstract_netlist() const;

  enum class concrete_resultt
  {
    REFUTED,
    SPURIOUS,
    ERROR
  };

  /// BMC on the concrete model with the given bound
  concrete_resultt
  simulate(ebmc_propertiest::propertyt &, literalt p, std::size_t bound);

  /// unwinds timeframe \p t, joining the latches that are in \p latches
  /// with timeframe t-1
  void unwind_timeframe(
    const latch_sett &latches,
    bool add_initial_state,
    bmc_mapt &,
    cnft &,
    std::size_t t);

  bool add_simple_path_constraint(
    const bmc_mapt &,
    cnft &,
    std::size_t from,
    std::size_t t);

  /// solves, and reports errors
  propt::resultt solve(cnft &, const bvt &assumptions);
};

property_checker_resultt bmc_cegar(
  const cmdlinet &,
  transition_systemt &,
  ebmc_propertiest &,
  message_handlert &);

#endif // CPROVER_EBMC_CEGAR_BMC_CEGAR_H
