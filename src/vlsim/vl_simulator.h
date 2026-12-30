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

#include <deque>
#include <map>
#include <optional>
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
    {
      if(to_verilog_function_call(call).is_system_function_call())
        return call_system_function(to_function_call_expr(call));
      else
        return call_function(to_verilog_function_call(call));
    };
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
  /// the base name of the top-level module, for scope names
  std::string module_name;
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

  /// The value of a call of a system function.  Throws ebmc_errort if the
  /// function is not supported.
  mp_integer call_system_function(const function_call_exprt &);

  // Event scheduling follows 1800-2017 section 4.4.  Each 'initial' block
  // is a process.  A process runs until it executes a delay, and is then
  // suspended; the delay schedules an event that resumes it.  Since a
  // process cannot be suspended in the middle of a C++ call, the position
  // of a process in its statements is kept in an explicit stack of frames.
  struct framet
  {
    enum class kindt
    {
      BLOCK,    // statements of a begin-end block
      FUNCTION, // statements of the body of a function or task
      FOR,
      WHILE,
      DO_WHILE,
      REPEAT,
      FOREVER
    };

    explicit framet(kindt _kind) : kind(_kind)
    {
    }

    kindt kind;
    const verilog_statementt *statement = nullptr;
    const verilog_function_or_task_declt *function = nullptr;
    const exprt::operandst *children = nullptr;
    std::size_t index = 0;   // next child of a block, next initializer of for
    bool after_body = false; // loops: the body has just been executed
    mp_integer count = 0;    // repeat: remaining iterations
  };

  struct processt
  {
    std::size_t index = 0;
    std::vector<framet> stack;
    // the statement to execute when the process is resumed
    const verilog_statementt *resume = nullptr;
    // the blocking assignment with an intra-assignment delay to complete
    // when the process is resumed, with the value of its right-hand side
    const exprt *resume_assignment_lhs = nullptr;
    mp_integer resume_assignment_value = 0;
    bool suspended = false;
  };
  std::vector<processt> processes;

  /// An update of a variable scheduled by a nonblocking assignment
  /// (1800-2017 10.4.2).  The right-hand side and the target, including
  /// the indices of selects, are determined when the assignment is
  /// executed.
  struct nba_updatet
  {
    vl_simulator_statet::lvaluet lvalue;
    mp_integer value;
  };

  /// The regions of the time slot that is currently executed (1800-2017
  /// 4.4.2.2 to 4.4.2.4).  The values of the Active and Inactive regions
  /// are indices into 'processes'.
  std::deque<std::size_t> active_region;
  std::deque<std::size_t> inactive_region;
  std::deque<nba_updatet> nba_region;

  /// The events of a later time slot.  Only the Active and the NBA region
  /// can have events before the time slot is executed.
  struct time_slott
  {
    std::deque<std::size_t> active_region;
    std::deque<nba_updatet> nba_region;
  };
  std::map<mp_integer, time_slott> future_time_slots;

  /// Schedules the resumption of the process after the given delay.  A zero
  /// delay creates an event in the Inactive region of the current time slot.
  void schedule(std::size_t process, const mp_integer &delay);

  /// Schedules the update of a nonblocking assignment in the NBA region of
  /// the time slot after the given delay.
  void schedule(nba_updatet, const mp_integer &delay);

  /// The reference algorithm of 1800-2017 section 4.5.
  void execute_simulation();
  void execute_time_slot();

  /// The intra-assignment delay of an assignment, or nothing when there is
  /// none.  Event controls are ignored, as they are for statements.
  std::optional<mp_integer> intra_assignment_delay(const verilog_assignt &);

  /// Runs the process until it is suspended or terminates.
  void execute(processt &);

  /// Starts the execution of a statement: simple statements are executed
  /// right away, compound statements push a frame.
  void start(processt &, const verilog_statementt &);

  /// Continues with the frame on top of the stack.
  void step(processt &);

  /// Binds the arguments of a call to a user-defined function or task, and
  /// returns its declaration, or nullptr if there is none.
  const verilog_function_or_task_declt *
  enter_function(const verilog_function_callt &);

  // Functions are evaluated within an expression, and cannot be suspended.
  std::size_t synchronous = 0;
  mp_integer steps_in_time_step = 0;

  void run_module(const verilog_module_exprt &);
  void run_system_task(
    const std::string &name,
    const exprt::operandst &args,
    const source_locationt &,
    const std::string &scope);
  /// The value of a string literal or of a call of $sformatf, and nothing
  /// for other expressions.
  std::optional<std::string> string_value(const exprt &);
  std::string format_args(
    const exprt::operandst &args,
    std::size_t arg_index,
    char default_format);
  std::string scope_name(const processt &) const;
  void severity_message(
    const std::string &severity,
    const source_locationt &,
    const std::string &scope,
    const std::string &message);
  void finish(
    const std::string &name,
    const mp_integer &level,
    const source_locationt &);
  std::string format_display(
    const std::string &fmt,
    const exprt::operandst &args,
    std::size_t &arg_index);
};

#endif // CPROVER_VLSIM_VL_SIMULATOR_H
