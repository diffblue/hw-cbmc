/*******************************************************************\

Module: Verilog Simulator

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "vl_simulator.h"

#include <util/arith_tools.h>
#include <util/exit_codes.h>
#include <util/expr_iterator.h>
#include <util/std_expr.h>

#include <verilog/verilog_expr.h>
#include <verilog/verilog_typecheck_expr.h>

#include <iostream>
#include <thread>

/// Formats \p value in decimal.  Per 1800-2023 21.2.1.2, the result is
/// padded with leading spaces to the number of characters needed for the
/// largest possible value of \p type, including the sign of signed types.
static std::string format_decimal(mp_integer value, const typet &type)
{
  std::size_t width = 0;
  if(type.id() == ID_bool)
    width = 1;
  else if(can_cast_type<bitvector_typet>(type))
    width = to_bitvector_type(type).get_width();

  // the width is not known for other types
  if(width == 0)
    return integer2string(value);

  const bool is_signed =
    type.id() == ID_signedbv || type.id() == ID_verilog_signedbv;
  const mp_integer modulus = power(2, mp_integer{width});

  value %= modulus;
  if(value < 0)
    value += modulus;

  std::size_t field_width;
  if(is_signed)
  {
    if(value >= modulus / 2)
      value -= modulus;
    field_width = integer2string(modulus / 2).size() + 1;
  }
  else
    field_width = integer2string(modulus - 1).size();

  std::string digits = integer2string(value);
  if(digits.size() < field_width)
    digits.insert(0, field_width - digits.size(), ' ');

  return digits;
}

/*******************************************************************\

Function: vl_simulatort::simulate

\*******************************************************************/

int vl_simulatort::simulate(const irep_idt &module_symbol)
{
  const auto *sym = symbol_table.lookup(module_symbol);
  if(sym == nullptr)
  {
    log.error() << "module not found: " << module_symbol << messaget::eom;
    return CPROVER_EXIT_USAGE_ERROR;
  }

  if(sym->value.id() != ID_verilog_module)
  {
    log.error() << "symbol is not a module: " << module_symbol << messaget::eom;
    return CPROVER_EXIT_USAGE_ERROR;
  }

  const auto &module_expr =
    static_cast<const verilog_module_exprt &>(sym->value);

  run_module(module_expr);

  if(sim_state.assertion_failure)
    return CPROVER_EXIT_VERIFICATION_UNSAFE;

  return sim_state.finish_code.value_or(0);
}

/*******************************************************************\

Function: vl_simulatort::run_module

\*******************************************************************/

void vl_simulatort::run_module(const verilog_module_exprt &module_expr)
{
  for(const auto &item : module_expr.module_items())
  {
    if(item.id() == ID_decl)
    {
      const auto &decl = to_verilog_decl(item);
      if(decl.get_class() == ID_function || decl.get_class() == ID_task)
      {
        const auto &fd = to_verilog_function_or_task_decl(decl);
        functions[fd.declarators()[0].identifier()] = &fd;
      }
      else
        declare(decl);
    }
    else if(item.id() == ID_initial)
    {
      processt process;
      process.statement = &to_verilog_initial(item).statement();
      process.sequence = next_sequence++;
      processes.push_back(process);
    }
  }

  std::vector<std::thread> threads;
  for(std::size_t i = 0; i < processes.size(); ++i)
    threads.emplace_back([this, i]() { run_process(i); });

  // the scheduler
  {
    std::unique_lock<std::mutex> lock(mutex);
    while(!sim_state.finish_code.has_value())
    {
      std::optional<std::size_t> next;
      for(std::size_t i = 0; i < processes.size(); ++i)
      {
        if(processes[i].done)
          continue;
        if(
          !next.has_value() ||
          processes[i].wake_time < processes[*next].wake_time ||
          (processes[i].wake_time == processes[*next].wake_time &&
           processes[i].sequence < processes[*next].sequence))
          next = i;
      }

      // no events left: the simulation ends
      if(!next.has_value())
        break;

      if(processes[*next].wake_time != sim_state.current_time)
        steps_in_time_step = 0;
      sim_state.current_time = processes[*next].wake_time;
      turn = *next;
      condition.notify_all();
      condition.wait(lock, [this]() { return turn == scheduler_turn; });
    }

    // release processes that are still waiting
    aborting = true;
    condition.notify_all();
  }

  for(auto &thread : threads)
    thread.join();

  if(exception)
    std::rethrow_exception(exception);
}

/*******************************************************************\

Function: vl_simulatort::wait_for_turn

\*******************************************************************/

namespace
{
thread_local std::size_t current_process = 0;

struct simulation_abortt
{
};
} // namespace

void vl_simulatort::wait_for_turn(std::size_t index)
{
  std::unique_lock<std::mutex> lock(mutex, std::adopt_lock);
  condition.wait(lock, [this, index]() { return turn == index || aborting; });
  lock.release();
  if(aborting)
    throw simulation_abortt();
}

/*******************************************************************\

Function: vl_simulatort::run_process

\*******************************************************************/

void vl_simulatort::run_process(std::size_t index)
{
  mutex.lock();
  try
  {
    wait_for_turn(index);
    current_process = index;
    run_statement(*processes[index].statement);
  }
  catch(const simulation_abortt &)
  {
  }
  catch(...)
  {
    // pass the exception on to the main thread, and stop the simulation
    if(!exception)
      exception = std::current_exception();
    if(!sim_state.finish_code.has_value())
      sim_state.finish_code = CPROVER_EXIT_INTERNAL_ERROR;
  }
  processes[index].done = true;
  turn = scheduler_turn;
  condition.notify_all();
  mutex.unlock();
}

/*******************************************************************\

Function: vl_simulatort::delay

\*******************************************************************/

void vl_simulatort::delay(const mp_integer &amount)
{
  // called with the mutex held, from a process
  auto &process = processes[current_process];
  process.wake_time = sim_state.current_time + (amount < 0 ? 0 : amount);
  process.sequence = next_sequence++;
  std::size_t index = current_process;

  // Keep running when no other process is due earlier; this avoids a
  // thread switch.
  bool earliest = true;
  for(std::size_t i = 0; i < processes.size(); ++i)
  {
    if(i != index && !processes[i].done)
    {
      if(processes[i].wake_time <= process.wake_time)
      {
        earliest = false;
        break;
      }
    }
  }

  if(earliest)
  {
    if(process.wake_time != sim_state.current_time)
      steps_in_time_step = 0;
    sim_state.current_time = process.wake_time;
    return;
  }

  turn = scheduler_turn;
  condition.notify_all();
  wait_for_turn(index);
}

/*******************************************************************\

Function: vl_simulatort::declare

  Purpose: Make the declared names visible, and apply initializers.

\*******************************************************************/

void vl_simulatort::declare(const verilog_declt &decl)
{
  for(const auto &d : decl.declarators())
  {
    const irep_idt identifier = sim_state.declarator_identifier(d);
    sim_state.visible[d.base_name()] = identifier;
    if(d.has_value())
      sim_state.state[identifier] = sim_state.eval_expr(d.value());
  }
}

/*******************************************************************\

Function: vl_simulatort::loop_exit

  Purpose: Called after a loop body. Consumes 'break' and 'continue'.
           Returns true when the loop must be left.

\*******************************************************************/

bool vl_simulatort::loop_exit()
{
  if(sim_state.finish_code.has_value())
    return true;

  switch(flow)
  {
  case flowt::NORMAL:
    return false;
  case flowt::CONTINUE:
    flow = flowt::NORMAL;
    return false;
  case flowt::BREAK:
    flow = flowt::NORMAL;
    return true;
  case flowt::RETURN:
  case flowt::DISABLE:
    return true;
  }
  return true;
}

/*******************************************************************\

Function: vl_simulatort::call_function

\*******************************************************************/

mp_integer vl_simulatort::call_function(const verilog_function_callt &call)
{
  irep_idt key;
  if(call.function().id() == ID_symbol)
    key = to_symbol_expr(call.function()).identifier();
  else if(call.function().id() == ID_verilog_identifier)
  {
    const auto &vid = to_verilog_identifier_expr(call.function());
    // The scope of an unresolved call (in the arguments of a system task)
    // is that of the function itself, i.e., 'm.f.'; otherwise 'm.'
    std::string scope = id2string(vid.scope());
    if(!scope.empty() && scope.back() == '.')
      scope.pop_back();
    key = irep_idt{"Verilog::$root." + scope};
    if(functions.find(key) == functions.end())
      key = irep_idt{
        "Verilog::$root." + id2string(vid.scope()) +
        id2string(vid.base_name())};
  }
  else
    return 0;

  auto it = functions.find(key);
  if(it == functions.end())
    return 0;

  const auto &decl = *it->second;

  // evaluate the arguments in the caller's context, then bind them to the
  // input ports
  std::size_t arg_index = 0;
  std::vector<std::pair<irep_idt, mp_integer>> bindings;
  auto bind = [&](const verilog_declt &port)
  {
    if(port.get_class() == ID_output || port.get_class() == ID_inout)
    {
      arg_index += port.declarators().size();
      return;
    }
    for(const auto &d : port.declarators())
    {
      if(arg_index < call.arguments().size())
        bindings.emplace_back(
          sim_state.declarator_identifier(d),
          sim_state.eval_expr(call.arguments()[arg_index]));
      ++arg_index;
    }
  };
  for(const auto &port : decl.ports())
    bind(port);
  for(const auto &declaration : decl.declarations())
    if(declaration.get_class() == ID_input)
      bind(declaration);
  for(const auto &[name, value] : bindings)
    sim_state.state[name] = value;
  for(const auto &port : decl.ports())
    for(const auto &d : port.declarators())
      sim_state.visible[d.base_name()] = sim_state.declarator_identifier(d);

  return_value = 0;
  for(const auto &s : decl.body().statements())
  {
    run_statement(s);
    if(sim_state.finish_code.has_value() || flow != flowt::NORMAL)
      break;
  }

  // 'return' and 'disable' of the function itself end here
  if(flow == flowt::RETURN)
    flow = flowt::NORMAL;
  else if(flow == flowt::DISABLE && disable_target == decl.base_name())
    flow = flowt::NORMAL;

  return return_value;
}

/*******************************************************************\

Function: vl_simulatort::run_statement

\*******************************************************************/

void vl_simulatort::run_statement(const verilog_statementt &statement)
{
  if(sim_state.finish_code.has_value())
    return;

  if(max_steps != 0 && ++steps_in_time_step > max_steps)
  {
    log.warning() << "stopping simulation at time " << sim_state.current_time
                  << ": more than " << max_steps
                  << " statements executed without time advancing"
                  << messaget::eom;
    sim_state.finish_code = 0;
    return;
  }

  const irep_idt &id = statement.id();

  if(id == ID_block)
  {
    for(const auto &s : statement.operands())
    {
      run_statement(to_verilog_statement(s));
      if(sim_state.finish_code.has_value() || flow != flowt::NORMAL)
        break;
    }

    // 'disable' of this named block ends it
    if(
      flow == flowt::DISABLE && !statement.get(ID_base_name).empty() &&
      statement.get(ID_base_name) == disable_target)
      flow = flowt::NORMAL;
  }
  else if(id == ID_break)
    flow = flowt::BREAK;
  else if(id == ID_continue)
    flow = flowt::CONTINUE;
  else if(id == ID_return)
  {
    const auto &ret = to_verilog_return(statement);
    if(ret.has_value())
      return_value = sim_state.eval_expr(ret.value());
    flow = flowt::RETURN;
  }
  else if(id == ID_disable)
  {
    const auto &target = statement.operands().front();
    if(target.id() == ID_verilog_identifier)
      disable_target = to_verilog_identifier_expr(target).base_name();
    flow = flowt::DISABLE;
  }
  else if(
    id == ID_postincrement || id == ID_postdecrement || id == ID_preincrement ||
    id == ID_predecrement)
  {
    sim_state.eval_expr(statement);
  }
  else if(id == ID_decl)
    declare(to_verilog_decl(statement));
  else if(id == ID_verilog_blocking_assign)
  {
    const auto &assign = to_verilog_blocking_assign(statement);
    mp_integer value = sim_state.eval_expr(assign.rhs());
    sim_state.assign(assign.lhs(), value);
  }
  else if(id == ID_if)
  {
    const auto &if_stmt = to_verilog_if(statement);
    mp_integer cond = sim_state.eval_expr(if_stmt.cond());
    if(cond != 0)
      run_statement(if_stmt.then_case());
    else if(if_stmt.has_else_case())
      run_statement(if_stmt.else_case());
  }
  else if(id == ID_for)
  {
    const auto &for_stmt = to_verilog_for(statement);
    for(const auto &init : for_stmt.initialization())
      run_statement(init);
    while(!sim_state.finish_code.has_value())
    {
      mp_integer cond = sim_state.eval_expr(for_stmt.condition());
      if(cond == 0)
        break;
      run_statement(for_stmt.body());
      if(loop_exit())
        break;
      run_statement(for_stmt.inc_statement());
    }
  }
  else if(id == ID_while)
  {
    const auto &while_stmt = to_verilog_while(statement);
    while(!sim_state.finish_code.has_value())
    {
      mp_integer cond = sim_state.eval_expr(while_stmt.condition());
      if(cond == 0)
        break;
      run_statement(while_stmt.body());
      if(loop_exit())
        break;
    }
  }
  else if(id == ID_dowhile)
  {
    const auto &do_while_stmt = to_verilog_do_while(statement);
    while(!sim_state.finish_code.has_value())
    {
      run_statement(do_while_stmt.body());
      if(loop_exit())
        break;
      mp_integer cond = sim_state.eval_expr(do_while_stmt.condition());
      if(cond == 0)
        break;
    }
  }
  else if(id == ID_repeat)
  {
    const auto &repeat_stmt = to_verilog_repeat(statement);
    mp_integer count = sim_state.eval_expr(repeat_stmt.condition());
    for(mp_integer i = 0; i < count && !sim_state.finish_code.has_value(); ++i)
    {
      run_statement(repeat_stmt.body());
      if(loop_exit())
        break;
    }
  }
  else if(id == ID_forever)
  {
    const auto &forever_stmt = to_verilog_forever(statement);
    while(!sim_state.finish_code.has_value())
    {
      run_statement(forever_stmt.body());
      if(loop_exit())
        break;
    }
  }
  else if(id == ID_delay)
  {
    const auto &delay_stmt = to_verilog_delay(statement);
    mp_integer amount = sim_state.eval_expr(delay_stmt.delay_value());
    delay(amount);
    run_statement(delay_stmt.body());
  }
  else if(id == ID_event_guard)
  {
    const auto &guard = to_verilog_event_guard(statement);
    run_statement(guard.body());
  }
  else if(id == ID_function_call)
  {
    const auto &call = to_verilog_function_call(statement);
    if(call.is_system_function_call())
    {
      const auto base_name =
        id2string(to_verilog_identifier_expr(call.function()).base_name());
      run_system_task(base_name, call.arguments());
    }
    else
      call_function(call);
  }
  else if(
    id == ID_verilog_immediate_assert || id == ID_verilog_assert_property ||
    id == ID_verilog_smv_assert)
  {
    if(!statement.operands().empty())
    {
      mp_integer cond = sim_state.eval_expr(statement.operands()[0]);
      if(cond == 0)
      {
        log.error().source_location = statement.source_location();
        log.error() << "assertion violation" << messaget::eom;
        sim_state.assertion_failure = true;
      }
    }
  }
  else if(id == ID_skip)
  {
    // nothing
  }
  else if(
    id == ID_verilog_non_blocking_assign ||
    id == ID_procedural_continuous_assign ||
    id == ID_verilog_blocking_assign_plus ||
    id == ID_verilog_blocking_assign_minus ||
    id == ID_verilog_blocking_assign_mult ||
    id == ID_verilog_blocking_assign_div ||
    id == ID_verilog_blocking_assign_mod ||
    id == ID_verilog_blocking_assign_bitand ||
    id == ID_verilog_blocking_assign_bitor ||
    id == ID_verilog_blocking_assign_bitxor ||
    id == ID_verilog_blocking_assign_lshr ||
    id == ID_verilog_blocking_assign_lshl ||
    id == ID_verilog_blocking_assign_ashr ||
    id == ID_verilog_blocking_assign_ashl)
  {
    const auto &assign = to_verilog_assign(statement);
    mp_integer rhs_val = sim_state.eval_expr(assign.rhs());
    mp_integer lhs_val = sim_state.eval_expr(assign.lhs());

    mp_integer new_val;
    if(id == ID_verilog_non_blocking_assign)
      new_val = rhs_val;
    else if(id == ID_verilog_blocking_assign_plus)
      new_val = lhs_val + rhs_val;
    else if(id == ID_verilog_blocking_assign_minus)
      new_val = lhs_val - rhs_val;
    else if(id == ID_verilog_blocking_assign_mult)
      new_val = lhs_val * rhs_val;
    else if(id == ID_verilog_blocking_assign_div && rhs_val != 0)
      new_val = lhs_val / rhs_val;
    else
      new_val = rhs_val;

    sim_state.assign(assign.lhs(), new_val);
  }
  // silently ignore statements we don't handle
}

/// The self-determined type of an argument of a display task, or nil when
/// it is not known.  The arguments of system tasks are not type checked,
/// and hence, the variables are resolved here, and the type checker is run
/// on a copy of the argument.
static typet argument_type(
  exprt expr,
  const symbol_tablet &symbol_table,
  const vl_simulator_statet &sim_state)
{
  if(expr.type().id() == ID_bool || can_cast_type<bitvector_typet>(expr.type()))
  {
    return expr.type();
  }

  for(auto it = expr.depth_begin(); it != expr.depth_end(); ++it)
  {
    if(
      it->id() == ID_function_call &&
      it->operands()[0].id() == ID_verilog_identifier)
    {
      // A call of a user-defined function has its return type.  The scope
      // of an unresolved call is that of the function itself, i.e., 'm.f.'.
      std::string scope =
        id2string(to_verilog_identifier_expr(it->operands()[0]).scope());
      if(!scope.empty() && scope.back() == '.')
        scope.pop_back();
      const irep_idt key{"Verilog::$root." + scope};
      const symbolt *symbol = symbol_table.lookup(key);
      if(symbol != nullptr && symbol->type.id() == ID_code)
      {
        it.mutate() =
          symbol_exprt{key, to_code_type(symbol->type).return_type()};
      }
    }
    else if(it->id() == ID_verilog_identifier)
    {
      const irep_idt key = sim_state.lookup_key(*it);
      const symbolt *symbol = symbol_table.lookup(key);
      if(symbol != nullptr && symbol->type.id() != ID_code)
        it.mutate() = symbol_exprt{key, symbol->type};
    }
  }

  null_message_handlert null_message_handler;
  const namespacet ns{symbol_table};
  if(verilog_typecheck(
       expr,
       irep_idt{},
       irep_idt{},
       verilog_standardt::SV2017,
       null_message_handler,
       ns))
  {
    return typet{ID_nil};
  }

  return expr.type();
}

/*******************************************************************\

Function: vl_simulatort::run_system_task

\*******************************************************************/

void vl_simulatort::run_system_task(
  const std::string &name,
  const exprt::operandst &args)
{
  if(
    name == "$display" || name == "$displayb" || name == "$displayh" ||
    name == "$displayo" || name == "$write" || name == "$writeb" ||
    name == "$writeh" || name == "$writeo")
  {
    char default_format = 'd';
    if(name.back() == 'b' || name.back() == 'h' || name.back() == 'o')
      default_format = name.back();

    // The string literal arguments are format strings.  The other
    // arguments that have no corresponding format specification are
    // displayed in the default format of the task (1800-2023 21.2.1.1).
    std::string output;
    std::size_t arg_index = 0;
    while(arg_index < args.size())
    {
      const auto &arg = args[arg_index];
      if(arg.id() == ID_constant && arg.type().id() == ID_string)
      {
        ++arg_index;
        output += format_display(
          id2string(to_constant_expr(arg).get_value()), args, arg_index);
      }
      else
        output += format_display({'%', default_format}, args, arg_index);
    }

    std::cout << output;
    if(name.compare(0, 8, "$display") == 0)
      std::cout << '\n';
  }
  else if(name == "$finish")
  {
    int code = 0;
    if(!args.empty())
    {
      mp_integer n = sim_state.eval_expr(args[0]);
      code = numeric_cast_v<int>(n);
    }
    sim_state.finish_code = code;
  }
  else if(name == "$fatal")
  {
    if(!args.empty() && args.size() >= 2 && args[1].type().id() == ID_string)
    {
      std::size_t arg_index = 2;
      std::cerr << "FATAL: "
                << format_display(
                     id2string(to_constant_expr(args[1]).get_value()),
                     args,
                     arg_index)
                << '\n';
    }
    else if(!args.empty() && args[0].type().id() == ID_string)
    {
      std::size_t arg_index = 1;
      std::cerr << "FATAL: "
                << format_display(
                     id2string(to_constant_expr(args[0]).get_value()),
                     args,
                     arg_index)
                << '\n';
    }
    else
    {
      std::cerr << "FATAL\n";
    }
    sim_state.finish_code = 1;
  }
  else if(name == "$error")
  {
    if(!args.empty() && args[0].type().id() == ID_string)
    {
      std::size_t arg_index = 1;
      std::cerr << "ERROR: "
                << format_display(
                     id2string(to_constant_expr(args[0]).get_value()),
                     args,
                     arg_index)
                << '\n';
    }
    else
    {
      std::cerr << "ERROR\n";
    }
  }
  else if(name == "$warning")
  {
    if(!args.empty() && args[0].type().id() == ID_string)
    {
      std::size_t arg_index = 1;
      std::cout << "WARNING: "
                << format_display(
                     id2string(to_constant_expr(args[0]).get_value()),
                     args,
                     arg_index)
                << '\n';
    }
  }
  else if(name == "$info")
  {
    if(!args.empty() && args[0].type().id() == ID_string)
    {
      std::size_t arg_index = 1;
      std::cout << "INFO: "
                << format_display(
                     id2string(to_constant_expr(args[0]).get_value()),
                     args,
                     arg_index)
                << '\n';
    }
  }
  else if(name == "$stop")
  {
    sim_state.finish_code = 0;
  }
  else if(name == "$time" || name == "$realtime" || name == "$stime")
  {
    // These are functions, not tasks; ignore as tasks
  }
  // silently ignore other system tasks
}

/// Formats \p value in binary, octal or hexadecimal, given the number of
/// bits per digit.  Per 1800-2023 21.2.1.2, the result has the number of
/// digits needed for the width of \p type, including leading zeros.
static std::string
format_radix(mp_integer value, const typet &type, std::size_t bits_per_digit)
{
  std::size_t width = 0;
  if(type.id() == ID_bool)
    width = 1;
  else if(can_cast_type<bitvector_typet>(type))
    width = to_bitvector_type(type).get_width();

  // two's complement representation of negative values
  if(width != 0)
  {
    value %= power(2, mp_integer{width});
    if(value < 0)
      value += power(2, mp_integer{width});
  }

  // the width is not known for other types
  std::string sign;
  if(value < 0)
  {
    sign = "-";
    value = -value;
  }

  const mp_integer base = power(2, mp_integer{bits_per_digit});
  std::string digits;
  do
  {
    digits.insert(
      digits.begin(), "0123456789abcdef"[numeric_cast_v<int>(value % base)]);
    value /= base;
  } while(value > 0);

  const std::size_t number_of_digits =
    (width + bits_per_digit - 1) / bits_per_digit;
  if(digits.size() < number_of_digits)
    digits.insert(0, number_of_digits - digits.size(), '0');

  return sign + digits;
}

/*******************************************************************\

Function: vl_simulatort::format_display

\*******************************************************************/

std::string vl_simulatort::format_display(
  const std::string &fmt,
  const exprt::operandst &args,
  std::size_t &arg_index)
{
  std::string result;

  for(std::size_t i = 0; i < fmt.size(); ++i)
  {
    if(fmt[i] == '%' && i + 1 < fmt.size())
    {
      const std::size_t percent = i;
      ++i;

      // optional field width, 1800-2023 21.2.1.2
      bool has_field_width = false;
      std::size_t field_width = 0;
      while(i + 1 < fmt.size() && fmt[i] >= '0' && fmt[i] <= '9')
      {
        has_field_width = true;
        field_width = field_width * 10 + (fmt[i] - '0');
        ++i;
      }

      char spec = fmt[i];
      const std::size_t start = result.size();
      if(spec == '%')
      {
        result += '%';
      }
      else if(spec == 'd' || spec == 'D')
      {
        if(arg_index < args.size())
        {
          const auto &arg = args[arg_index++];
          result += format_decimal(
            sim_state.eval_expr(arg),
            argument_type(arg, symbol_table, sim_state));
        }
      }
      else if(spec == 'b' || spec == 'B')
      {
        if(arg_index < args.size())
        {
          const auto &arg = args[arg_index++];
          result += format_radix(
            sim_state.eval_expr(arg),
            argument_type(arg, symbol_table, sim_state),
            1);
        }
      }
      else if(spec == 'h' || spec == 'H' || spec == 'x' || spec == 'X')
      {
        if(arg_index < args.size())
        {
          const auto &arg = args[arg_index++];
          result += format_radix(
            sim_state.eval_expr(arg),
            argument_type(arg, symbol_table, sim_state),
            4);
        }
      }
      else if(spec == 'o' || spec == 'O')
      {
        if(arg_index < args.size())
        {
          const auto &arg = args[arg_index++];
          result += format_radix(
            sim_state.eval_expr(arg),
            argument_type(arg, symbol_table, sim_state),
            3);
        }
      }
      else if(spec == 's' || spec == 'S')
      {
        if(arg_index < args.size())
        {
          const auto &arg = args[arg_index++];
          if(arg.type().id() == ID_string)
            result += id2string(to_constant_expr(arg).get_value());
          else
          {
            // 8-bit ASCII codes, without leading zeros (1800-2023 21.2.1.7)
            mp_integer value = sim_state.eval_expr(arg);
            std::string characters;
            while(value > 0)
            {
              characters.insert(
                characters.begin(),
                static_cast<char>(numeric_cast_v<int>(value % 256)));
              value /= 256;
            }
            result += characters;
          }
        }
      }
      else if(spec == 'c' || spec == 'C')
      {
        // the ASCII character given by the least significant 8 bits
        if(arg_index < args.size())
        {
          mp_integer value = sim_state.eval_expr(args[arg_index++]) % 256;
          if(value < 0)
            value += 256;
          result += static_cast<char>(numeric_cast_v<int>(value));
        }
      }
      else if(spec == 't' || spec == 'T')
      {
        // The system functions are not evaluated; $time, $stime and
        // $realtime give the current simulation time.
        mp_integer time = sim_state.current_time;
        if(arg_index < args.size())
        {
          const auto &arg = args[arg_index++];
          irep_idt name;
          if(arg.id() == ID_function_call)
          {
            const auto &function = to_verilog_function_call(arg).function();
            if(function.id() == ID_verilog_identifier)
              name = to_verilog_identifier_expr(function).base_name();
          }
          if(name != "$time" && name != "$stime" && name != "$realtime")
            time = sim_state.eval_expr(arg);
        }

        // The default time format has a minimum field width of 20
        // characters (1800-2023 20.4.3).
        std::string digits = integer2string(time);
        if(digits.size() < 20)
          digits.insert(0, 20 - digits.size(), ' ');
        result += digits;
      }
      else if(spec == 'm' || spec == 'M')
      {
        result += "<module>";
      }
      else
      {
        result += fmt.substr(percent, i + 1 - percent);
      }

      // An explicit field width replaces the automatic size, and the value
      // is padded to the field width.  Decimal, string and time values are
      // padded with spaces, hexadecimal, octal and binary values with zeros.
      const std::string space_specs = "dDtTsScC";
      const std::string zero_specs = "hHxXoObB";
      const bool zeros = zero_specs.find(spec) != std::string::npos;
      if(
        has_field_width && result.size() > start &&
        (zeros || space_specs.find(spec) != std::string::npos))
      {
        const char pad = zeros ? '0' : ' ';
        std::string field = result.substr(start);
        result.resize(start);

        // remove the automatic padding of numbers, but keep at least one
        // character
        if(spec != 's' && spec != 'S' && spec != 'c' && spec != 'C')
        {
          field.erase(
            0, std::min(field.find_first_not_of(pad), field.size() - 1));
        }

        if(field.size() < field_width)
          field.insert(0, field_width - field.size(), pad);

        result += field;
      }
    }
    else
    {
      result += fmt[i];
    }
  }

  return result;
}
