/*******************************************************************\

Module: Verilog Simulator

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifndef CPROVER_VLSIM_VL_SIMULATOR_H
#define CPROVER_VLSIM_VL_SIMULATOR_H

#include <util/message.h>
#include <util/symbol_table.h>

#include <verilog/verilog_expr.h>
#include <vlsim/vl_simulator_state.h>

#include <condition_variable>
#include <exception>
#include <map>
#include <mutex>
#include <string>
#include <vector>

class vl_simulatort
{
public:
  vl_simulatort(
    const symbol_tablet &_symbol_table,
    message_handlert &_message_handler)
    : log(_message_handler), symbol_table(_symbol_table)
  {
    sim_state.function_call_handler = [this](const exprt &call)
    { return call_function(to_verilog_function_call(call)); };
  }

  /// Limit on the number of statements executed without simulation time
  /// advancing.  A zero-delay loop that never ends would otherwise hang
  /// the simulator; when the limit is hit, a warning is printed and the
  /// simulation stops as if $finish had been called.  Zero means no limit.
  mp_integer max_steps = 10000000;

  /// Run the simulation for the given top-level module.
  /// Returns the exit code: 0 for success, non-zero for failure.
  int simulate(const irep_idt &module_symbol);

private:
  messaget log;
  const symbol_tablet &symbol_table;
  vl_simulator_statet sim_state;

  /// How control leaves a statement.  Everything but 'normal' unwinds
  /// the statement stack until the matching construct is found.
  enum class flowt
  {
    NORMAL,
    BREAK,    // leave the innermost loop
    CONTINUE, // next iteration of the innermost loop
    RETURN,   // leave the current function or task
    DISABLE   // leave the named block 'disable_target'
  };
  flowt flow = flowt::NORMAL;
  irep_idt disable_target;
  mp_integer return_value = 0;

  /// Functions and tasks of the top module, by identifier.
  std::map<irep_idt, const verilog_function_or_task_declt *> functions;
  bool loop_exit();
  void declare(const verilog_declt &);
  mp_integer call_function(const verilog_function_callt &);

  // Each 'initial' block is a process, run on its own thread.  Exactly one
  // thread runs at any time (the scheduler hands over a baton), so the
  // simulation is deterministic.  A process gives up the baton when it
  // executes a delay, and the scheduler resumes the process with the
  // earliest wake-up time.  The simulation ends at $finish, or when no
  // process is left, i.e., when there are no further events.
  struct processt
  {
    const verilog_statementt *statement;
    mp_integer wake_time = 0;
    std::size_t sequence = 0; // tie-breaker for equal wake-up times
    bool done = false;
  };
  std::vector<processt> processes;
  std::mutex mutex;
  std::condition_variable condition;
  static constexpr std::size_t scheduler_turn = static_cast<std::size_t>(-1);
  std::size_t turn = scheduler_turn;
  mp_integer steps_in_time_step = 0;
  bool aborting = false;
  std::exception_ptr exception;
  std::size_t next_sequence = 0;
  void run_process(std::size_t index);
  void wait_for_turn(std::size_t index);
  void delay(const mp_integer &);

  void run_module(const verilog_module_exprt &);
  void run_statement(const verilog_statementt &);
  void run_system_task(const std::string &name, const exprt::operandst &args);
  std::string format_display(
    const std::string &fmt,
    const exprt::operandst &args,
    std::size_t &arg_index);
};

#endif // CPROVER_VLSIM_VL_SIMULATOR_H
