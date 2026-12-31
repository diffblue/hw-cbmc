/*******************************************************************\

Module: Word-Level RTL Netlists of the Lean Front End

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// The word-level RTL netlist produced by svsynth, the synthesis of the
/// SystemVerilog front end written in Lean (lean/systemverilog/synthesis),
/// and its translation into a transition system

#ifndef CPROVER_LEAN_FRONTEND_LEAN_NETLIST_H
#define CPROVER_LEAN_FRONTEND_LEAN_NETLIST_H

#include <util/json.h>
#include <util/mp_arith.h>

#include <map>
#include <optional>
#include <string>
#include <vector>

class message_handlert;
class transition_systemt;

/// The netlist of `svsynth --json` (lean/systemverilog/synthesis/README.md):
/// signals, combinational nodes in topological order, and drivers.
class lean_netlistt
{
public:
  enum class directiont
  {
    INPUT,
    OUTPUT,
    NONE
  };

  struct signalt
  {
    std::string name; // hierarchical, relative to the top-level module
    std::size_t width;
    directiont direction;
  };

  struct nodet
  {
    std::string op;
    std::size_t width;
    std::vector<std::size_t> args;
    mp_integer value;         // const
    std::size_t signal = 0;   // sig
    std::size_t lo = 0;       // extract
    std::size_t count = 0;    // repl
    std::size_t index = 0;    // amux
    std::size_t default_ = 0; // amux
  };

  /// an asynchronous control of a register
  struct asynct
  {
    std::size_t cond;
    bool active;
    std::size_t value;
  };

  enum class kindt
  {
    COMB,
    DFF,
    LATCH
  };

  /// A driver of the bits [lo, lo + width) of a signal
  struct drivert
  {
    std::size_t signal, lo, width;
    kindt kind;
    std::size_t node = 0;      // comb
    std::size_t clock = 0;     // dff
    bool posedge = true;       // dff
    std::size_t d = 0;         // dff, latch
    std::vector<asynct> async; // dff, in priority order
    std::size_t enable = 0;    // latch
    std::optional<mp_integer> init;
  };

  /// An assertion, assumption or cover property of the design
  /// (lean/systemverilog/bridge/README.md)
  struct propertyt
  {
    std::string name;     // relative to the top-level module
    std::string kind;     // assert, assume or cover
    bool initial = false; // checked in the initial state only
    std::string description;
    std::string file, line;
    jsont tree; // the sequence or property
  };

  std::string design; // the name of the top-level module
  std::vector<signalt> signals;
  std::vector<nodet> nodes;
  std::vector<drivert> drivers;

  /// signals without drivers that have an arbitrary value in every state
  /// (undriven bits, x and z bits)
  std::vector<std::size_t> nondet;

  /// auxiliary signals, which are not shown in traces
  std::vector<std::size_t> hidden;

  std::vector<propertyt> properties;

  /// the declared types of the signals (lean/systemverilog/bridge/README.md)
  std::vector<jsont> types;

  /// the signals with a declared type that is not that of an unsigned bit
  /// vector, with the index of the type in \ref types
  std::map<std::size_t, std::size_t> signal_types;

  /// Reads the netlist from the JSON object; throws ebmc_errort if it is
  /// malformed.
  static lean_netlistt from_json(const jsont &);

  /// Reads the properties, the auxiliary signals and the types of the
  /// signals from the result object of the Lean front end; throws
  /// ebmc_errort if they are malformed.
  void read_properties(const jsont &result);
};

struct lean_netlist_optionst
{
  bool ignore_initial = false; // --ignore-initial
  bool initial_zero = false;   // --initial-zero
};

/// Translates the netlist into a transition system in the style of the
/// Verilog front end: the symbols are named Verilog::$root.TOP.NAME, the
/// module symbol is Verilog::$root, and every transition is a clock tick of
/// every register. The properties become property symbols; those that
/// cannot be translated are reported as warnings and left out. Throws
/// ebmc_errort on a malformed netlist.
transition_systemt lean_netlist_to_transition_system(
  const lean_netlistt &,
  const lean_netlist_optionst &,
  message_handlert &);

#endif // CPROVER_LEAN_FRONTEND_LEAN_NETLIST_H
