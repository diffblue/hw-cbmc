/*******************************************************************\

Module: Verilog Simulator

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include "vl_simulator.h"

#include <util/arith_tools.h>
#include <util/exit_codes.h>
#include <util/expr_iterator.h>
#include <util/memory_info.h>
#include <util/prefix.h>
#include <util/std_expr.h>

#include <verilog/verilog_expr.h>
#include <verilog/verilog_typecheck_base.h>
#include <verilog/verilog_typecheck_expr.h>

#include <algorithm>
#include <ctime>
#include <iostream>
#include <set>
#include <sstream>

/// The digit for \p width bits of which at least one is x or z
/// (1800-2023 21.2.1.3).
static char unknown_digit(const vl_valuet &value, std::size_t width)
{
  std::size_t x = 0, z = 0;
  for(auto bit : value.bits(width))
  {
    x += bit == vl_logict::X;
    z += bit == vl_logict::Z;
  }
  return x == width ? 'x' : z == width ? 'z' : x != 0 ? 'X' : 'Z';
}

/// Formats \p value in decimal.  Per 1800-2023 21.2.1.2, the result is
/// padded with leading spaces to the number of characters needed for the
/// largest possible value of \p type, including the sign of signed types.
/// A value with x or z bits is a single character, in upper case if only
/// some of the bits are x or z (1800-2023 21.2.1.3).
static std::string
format_decimal(const vl_valuet &four_valued, const typet &type)
{
  std::size_t width = 0;
  if(type.id() == ID_bool)
    width = 1;
  else if(can_cast_type<bitvector_typet>(type))
    width = to_bitvector_type(type).get_width();

  mp_integer value = four_valued.number();

  // the width is not known for other types
  if(width == 0 && four_valued.is_known())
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

  std::string digits = four_valued.is_known()
                         ? integer2string(value)
                         : std::string(1, unknown_digit(four_valued, width));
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

  // The parameters of the module have the values given by the type
  // checker, which includes the overrides of --parameter.
  const std::string prefix =
    "Verilog::$root." + id2string(strip_verilog_prefix(module_symbol)) + '.';

  for(const auto &[identifier, symbol] : symbol_table.symbols)
    if(
      symbol.is_macro && symbol.value.is_not_nil() &&
      has_prefix(id2string(identifier), prefix))
    {
      sim_state.state[identifier] = sim_state.eval(symbol.value);
    }

  run_module(*sym);

  if(sim_state.assertion_failure)
    return CPROVER_EXIT_VERIFICATION_UNSAFE;

  return sim_state.finish_code.value_or(0);
}

/*******************************************************************\

Function: vl_simulatort::run_module

\*******************************************************************/

void vl_simulatort::run_module(const symbolt &module_symbol)
{
  const std::string name = id2string(module_symbol.base_name);
  scopes.push_back({name, {{name + '.', name + '.'}}});
  add_module(module_symbol, &scopes.back());

  // The values of the nets before the drivers are evaluated.
  for(const auto &identifier : nets.identifiers())
    sim_state.state[identifier] = nets.value(identifier);

  // variable initializers are done before any process starts (6.8)
  for(const auto &[decl, scope] : initializers)
  {
    enter_scope(scope);
    declare(*decl);
  }

  for(auto &assignment : continuous_assignments)
    add_targets(assignment);

  // Schedule the initialization events into the time zero slot.  The
  // continuous assignments are evaluated at time zero as well (10.3.2).
  for(std::size_t i = 0; i < continuous_assignments.size(); i++)
    schedule_continuous_assignment(i);

  for(const auto &process : processes)
    active_region.push_back({eventt::kindt::PROCESS, process.index});

  execute_simulation();
}

/*******************************************************************\

Function: vl_simulatort::enter_scope

\*******************************************************************/

void vl_simulatort::enter_scope(const scopet *scope)
{
  current_scope = scope;
  sim_state.scope_map = scope == nullptr ? nullptr : &scope->map;
}

/// Values of these types are supported as the values of nets
static bool is_vector_type(const typet &type)
{
  return type.id() == ID_bool || can_cast_type<bitvector_typet>(type);
}

/*******************************************************************\

Function: vl_simulatort::add_module

\*******************************************************************/

void vl_simulatort::add_module(
  const symbolt &module_symbol,
  const scopet *scope)
{
  for(const auto &port : to_module_type(module_symbol.type).ports())
  {
    const symbolt *symbol = symbol_table.lookup(port.identifier());
    if(symbol != nullptr && !symbol->is_lvalue)
      add_net(port.identifier(), ID_wire);
  }

  for(const auto &item :
      static_cast<const verilog_module_exprt &>(module_symbol.value)
        .module_items())
  {
    add_module_item(item, scope);
  }
}

/*******************************************************************\

Function: vl_simulatort::add_module_item

\*******************************************************************/

void vl_simulatort::add_module_item(const exprt &item, const scopet *scope)
{
  if(item.id() == ID_decl)
    add_declaration(to_verilog_decl(item), scope);
  else if(item.id() == ID_initial)
  {
    processt process;
    process.index = processes.size();
    process.scope = scope;
    process.resume = &to_verilog_initial(item).statement();
    processes.push_back(std::move(process));
  }
  else if(item.id() == ID_continuous_assign)
  {
    for(const auto &assignment : item.operands())
    {
      const auto &equal_expr = to_equal_expr(assignment);
      continuous_assignments.push_back(
        {equal_expr.lhs(), equal_expr.rhs(), scope, {}, false});
    }
  }
  else if(item.id() == ID_generate_block)
  {
    const auto &generate_block = to_verilog_generate_block(item);
    const scopet *block_scope = scope;

    if(generate_block.is_named())
    {
      // the innermost scope of the source text is that of the last entry
      const std::string base_name = id2string(generate_block.base_name());
      const std::string source_scope = scope->map.back().first;
      scopet new_scope{scope->name + '.' + base_name, scope->map};
      // Unnamed blocks are not part of the scopes of the source text.
      new_scope.map.emplace_back(source_scope, new_scope.name + '.');
      new_scope.map.emplace_back(
        source_scope + base_name.substr(0, base_name.find('[')) + '.',
        new_scope.name + '.');
      scopes.push_back(std::move(new_scope));
      block_scope = &scopes.back();
    }

    for(const auto &block_item : generate_block.module_items())
      add_module_item(block_item, block_scope);
  }
  else if(item.id() == ID_inst)
    add_instances(to_verilog_inst_baset(item), scope);
  else if(item.id() == ID_inst_builtin)
  {
    log.warning().source_location = item.source_location();
    log.warning() << "gates and switches are not simulated" << messaget::eom;
  }
}

/*******************************************************************\

Function: vl_simulatort::add_declaration

\*******************************************************************/

void vl_simulatort::add_declaration(
  const verilog_declt &decl,
  const scopet *scope)
{
  const irep_idt &decl_class = decl.get_class();

  if(decl_class == ID_function || decl_class == ID_task)
  {
    const auto &fd = to_verilog_function_or_task_decl(decl);
    functions[fd.declarators()[0].identifier()] = &fd;
    return;
  }

  if(decl_class == ID_typedef)
    return;

  bool has_initializer = false;

  for(const auto &declarator : decl.declarators())
  {
    const irep_idt identifier = sim_state.declarator_identifier(declarator);
    const symbolt *symbol = symbol_table.lookup(identifier);

    if(symbol == nullptr || symbol->is_lvalue)
    {
      // a variable
      sim_state.state.emplace(identifier, vl_valuet{});
      has_initializer = has_initializer || declarator.has_value();
      continue;
    }

    const bool is_port = decl_class == ID_input || decl_class == ID_output ||
                         decl_class == ID_inout;
    add_net(identifier, is_port ? irep_idt{ID_wire} : decl_class);

    // a net declaration assignment is a continuous assignment (10.3.1)
    if(declarator.has_value() && !is_port)
    {
      continuous_assignments.push_back(
        {symbol->symbol_expr(), declarator.value(), scope, {}, false});
      continuous_assignments.back().lhs.add_source_location() =
        declarator.source_location();
    }
  }

  // This also makes the names visible.
  if(has_initializer)
    initializers.emplace_back(&decl, scope);
  else
    for(const auto &declarator : decl.declarators())
      sim_state.visible[declarator.base_name()] =
        sim_state.declarator_identifier(declarator);
}

/*******************************************************************\

Function: vl_simulatort::add_instances

\*******************************************************************/

void vl_simulatort::add_instances(
  const verilog_inst_baset &item,
  const scopet *scope)
{
  for(const auto &instance : item.instances())
  {
    const symbolt *module_symbol =
      symbol_table.lookup(instance.module_identifier());

    // interfaces, programs, etc. are not simulated
    if(
      module_symbol == nullptr || module_symbol->type.id() != ID_module ||
      module_symbol->value.id() != ID_verilog_module)
    {
      continue;
    }

    // the scopes in the source text start with the name of the module
    scopet new_scope{scope->name + '.' + id2string(instance.base_name()), {}};
    new_scope.map.emplace_back(
      id2string(item.module_base_name()) + '.', new_scope.name + '.');
    scopes.push_back(std::move(new_scope));
    add_module(*module_symbol, &scopes.back());

    const auto &ports = to_module_type(module_symbol->type).ports();
    const auto &location = instance.source_location();

    if(instance.positional_port_connections())
    {
      auto port_it = ports.begin();
      for(const auto &connection : instance.connections())
      {
        if(port_it == ports.end())
          break;
        if(connection.is_not_nil())
          connect_port(*port_it, connection, location, scope);
        ++port_it;
      }
      continue;
    }

    std::map<irep_idt, exprt> connections;
    for(const auto &connection : instance.connections())
    {
      if(connection.id() == ID_verilog_named_port_connection)
      {
        const auto &named = to_verilog_named_port_connection(connection);
        connections[to_symbol_expr(named.port()).identifier()] = named.value();
      }
    }

    for(const auto &port : ports)
    {
      auto it = connections.find(port.identifier());
      if(it != connections.end())
      {
        if(it->second.is_not_nil())
          connect_port(port, it->second, location, scope);
      }
      else if(port.input() && !port.output())
      {
        // the default value of the port (23.2.2.4)
        const symbolt *symbol = symbol_table.lookup(port.identifier());
        if(symbol != nullptr && symbol->value.is_not_nil())
          connect_port(port, symbol->value, location, scope);
      }
    }
  }
}

/*******************************************************************\

Function: vl_simulatort::connect_port

  Purpose: A port connection is a continuous assignment, unless both
           sides are nets that the instance may drive: these become a
           single net (1800-2017 23.3.3).

\*******************************************************************/

void vl_simulatort::connect_port(
  const module_typet::portt &port,
  const exprt &value,
  const source_locationt &source_location,
  const scopet *scope)
{
  if(!is_vector_type(port.type()) || !is_vector_type(value.type()))
  {
    log.warning().source_location = source_location;
    log.warning() << "the connection of port " << port.base_name()
                  << " is not simulated" << messaget::eom;
    return;
  }

  symbol_exprt port_expr{port.identifier(), port.type()};
  port_expr.add_source_location() = source_location;
  const std::size_t port_width = vl_type_width(port.type());

  if(port.output() && is_net(port.identifier()))
  {
    const auto slices = net_slices(value);

    // The excess bits of a wider expression are driven with the extension
    // of the port, as by an assignment.
    if(
      slices.has_value() &&
      (port.input() || vl_type_width(value.type()) <= port_width))
    {
      std::size_t offset = 0;
      for(auto slice : *slices)
      {
        if(offset >= port_width)
          break;
        slice.width = std::min(slice.width, port_width - offset);
        nets.collapse(slice, {port.identifier(), offset, slice.width});
        offset += slice.width;
      }
      return;
    }
  }

  if(port.output())
  {
    continuous_assignments.push_back(
      {value,
       typecast_exprt::conditional_cast(port_expr, value.type()),
       scope,
       {},
       false});
  }
  else
  {
    continuous_assignments.push_back(
      {port_expr,
       typecast_exprt::conditional_cast(value, port.type()),
       scope,
       {},
       false});
  }
}

/*******************************************************************\

Function: vl_simulatort::add_net

\*******************************************************************/

void vl_simulatort::add_net(const irep_idt &identifier, const irep_idt &kind)
{
  const typet &type = symbol_table.lookup_ref(identifier).type;
  if(is_vector_type(type))
    nets.add(identifier, vl_type_width(type), kind);
}

/*******************************************************************\

Function: vl_simulatort::is_net

\*******************************************************************/

bool vl_simulatort::is_net(const irep_idt &identifier)
{
  if(nets.contains(identifier))
    return true;

  // implicit nets do not have a declaration (6.10)
  const symbolt *symbol = symbol_table.lookup(identifier);
  if(
    symbol == nullptr || symbol->is_lvalue || symbol->is_macro ||
    symbol->is_type || !is_vector_type(symbol->type))
  {
    return false;
  }

  add_net(identifier, ID_wire);
  sim_state.state[identifier] = nets.value(identifier);
  return true;
}

/*******************************************************************\

Function: vl_simulatort::net_slices

\*******************************************************************/

std::optional<std::vector<vl_netst::slicet>>
vl_simulatort::net_slices(const exprt &lhs)
{
  std::vector<vl_netst::slicet> result;
  std::size_t width = 0;

  for(const auto &part : sim_state.lvalue_parts(lhs))
  {
    if(!is_net(part.lvalue.identifier))
      return {};

    const std::size_t net_width =
      vl_type_width(symbol_table.lookup_ref(part.lvalue.identifier).type);
    std::size_t bottom = 0;

    if(part.lvalue.is_select)
    {
      if(
        part.lvalue.bottom < 0 ||
        part.lvalue.bottom + part.lvalue.width > net_width)
      {
        return {};
      }
      bottom = numeric_cast_v<std::size_t>(part.lvalue.bottom);
    }

    result.push_back({part.lvalue.identifier, bottom, part.width});
    width += part.width;
  }

  // some part is not supported
  if(width != vl_type_width(lhs.type()))
    return {};

  return result;
}

/*******************************************************************\

Function: vl_simulatort::add_targets

\*******************************************************************/

void vl_simulatort::add_targets(continuous_assignmentt &assignment)
{
  const std::size_t index = &assignment - continuous_assignments.data();
  std::size_t width = 0;

  if(is_vector_type(assignment.lhs.type()))
  {
    for(const auto &part : sim_state.lvalue_parts(assignment.lhs))
    {
      const auto &lvalue = part.lvalue;
      width += part.width;

      if(!is_net(lvalue.identifier))
      {
        assignment.targets.push_back({part.offset, part.width, {}, lvalue});
        continue;
      }

      // the selected bits that are within the net
      const mp_integer net_width =
        vl_type_width(symbol_table.lookup_ref(lvalue.identifier).type);
      const mp_integer bottom =
        lvalue.is_select ? lvalue.bottom : mp_integer{0};
      const mp_integer lo = std::max(bottom, mp_integer{0});
      const mp_integer hi = std::min(bottom + part.width, net_width);
      if(lo >= hi)
        continue;

      const auto driven_width = numeric_cast_v<std::size_t>(hi - lo);
      const auto driver = nets.add_driver(
        {lvalue.identifier, numeric_cast_v<std::size_t>(lo), driven_width});
      assignment.targets.push_back(
        {part.offset + numeric_cast_v<std::size_t>(lo - bottom),
         driven_width,
         driver,
         {}});
    }
  }

  if(width == 0 || width != vl_type_width(assignment.lhs.type()))
  {
    log.warning().source_location = assignment.lhs.source_location();
    log.warning() << "a continuous assignment to this target is not simulated"
                  << messaget::eom;
  }

  std::set<irep_idt> identifiers;
  for(auto it = assignment.rhs.depth_begin(); it != assignment.rhs.depth_end();
      ++it)
  {
    if(it->id() == ID_symbol)
      identifiers.insert(to_symbol_expr(*it).identifier());
  }

  for(const auto &identifier : identifiers)
    readers[identifier].push_back(index);
}

/*******************************************************************\

Function: vl_simulatort::value_changed

\*******************************************************************/

void vl_simulatort::value_changed(const irep_idt &identifier)
{
  auto it = readers.find(identifier);
  if(it != readers.end())
    for(auto index : it->second)
      schedule_continuous_assignment(index);
}

/*******************************************************************\

Function: vl_simulatort::schedule_continuous_assignment

\*******************************************************************/

void vl_simulatort::schedule_continuous_assignment(std::size_t index)
{
  auto &assignment = continuous_assignments[index];
  if(!assignment.scheduled)
  {
    assignment.scheduled = true;
    active_region.push_back({eventt::kindt::CONTINUOUS_ASSIGNMENT, index});
  }
}

/*******************************************************************\

Function: vl_simulatort::execute

\*******************************************************************/

void vl_simulatort::execute(continuous_assignmentt &assignment)
{
  assignment.scheduled = false;

  if(step_limit_exceeded())
    return;

  enter_scope(assignment.scope);

  const auto bits = vl_resize(
                      sim_state.eval(assignment.rhs),
                      assignment.rhs.type(),
                      vl_type_width(assignment.lhs.type()))
                      .bits(vl_type_width(assignment.lhs.type()));

  for(const auto &target : assignment.targets)
  {
    const auto value = vl_valuet::from_bits(
      {bits.begin() + target.offset,
       bits.begin() + target.offset + target.width});

    if(target.driver.has_value())
    {
      for(const auto &net : nets.drive(*target.driver, value))
      {
        sim_state.set(
          net,
          vl_normalize(nets.value(net), symbol_table.lookup_ref(net).type));
      }
    }
    else if(target.variable.is_select)
      sim_state.assign(target.variable, value);
    else
      sim_state.assign(
        target.variable, vl_normalize(value, *target.variable.type));
  }
}

/*******************************************************************\

Function: vl_simulatort::step_limit_exceeded

\*******************************************************************/

bool vl_simulatort::step_limit_exceeded()
{
  if(max_steps == 0 || ++steps_in_time_step <= max_steps)
    return false;

  log.warning() << "stopping simulation at time " << sim_state.current_time
                << ": more than " << max_steps
                << " statements executed without time advancing"
                << messaget::eom;
  sim_state.finish_code = 0;
  return true;
}

/*******************************************************************\

Function: vl_simulatort::execute_simulation

  Purpose: execute_simulation of 1800-2017 section 4.5.  The simulation
           ends at $finish, or when no time slot is left, i.e., when there
           are no further events.

\*******************************************************************/

void vl_simulatort::execute_simulation()
{
  sim_state.current_time = 0;

  while(!sim_state.finish_code.has_value())
  {
    execute_time_slot();

    // move to the first nonempty time slot
    if(future_time_slots.empty())
      break;

    auto first = future_time_slots.begin();
    sim_state.current_time = first->first;
    active_region = std::move(first->second.active_region);
    nba_region = std::move(first->second.nba_region);
    future_time_slots.erase(first);
    steps_in_time_step = 0;
  }
}

/*******************************************************************\

Function: vl_simulatort::execute_time_slot

  Purpose: execute_time_slot of 1800-2017 section 4.5, for the Active,
           Inactive and NBA regions.  Events are executed in the order in
           which they were scheduled, which is one of the orders permitted
           by 4.4.2.2.

\*******************************************************************/

void vl_simulatort::execute_time_slot()
{
  while(!sim_state.finish_code.has_value())
  {
    if(active_region.empty())
    {
      if(!inactive_region.empty())
      {
        // move the events of the Inactive region to the Active region
        active_region = std::move(inactive_region);
        inactive_region.clear();
      }
      else if(!nba_region.empty())
      {
        // Move the events of the NBA region to the Active region, and
        // execute them.  The updates are done in the order in which the
        // assignments were executed (10.4.2).  They may schedule
        // continuous assignments in the Active region.  These do not write
        // the variables of the remaining updates, and hence, all updates
        // can be done right away.
        std::deque<nba_updatet> updates = std::move(nba_region);
        nba_region.clear();
        for(const auto &update : updates)
        {
          const auto bits = update.value.bits(update.width);
          for(const auto &part : update.parts)
          {
            // the value of a whole variable may be negative
            if(part.width == update.width)
              sim_state.assign(part.lvalue, update.value);
            else
            {
              sim_state.assign(
                part.lvalue,
                vl_valuet::from_bits(
                  {bits.begin() + part.offset,
                   bits.begin() + part.offset + part.width}));
            }
          }
        }
        continue;
      }
      else
        break;
    }

    const eventt event = active_region.front();
    active_region.pop_front();
    if(event.kind == eventt::kindt::PROCESS)
      execute(processes[event.index]);
    else
      execute(continuous_assignments[event.index]);
  }
}

/*******************************************************************\

Function: vl_simulatort::schedule

\*******************************************************************/

void vl_simulatort::schedule(std::size_t process, const mp_integer &delay)
{
  const eventt event{eventt::kindt::PROCESS, process};
  if(delay <= 0)
    inactive_region.push_back(event);
  else
    future_time_slots[sim_state.current_time + delay].active_region.push_back(
      event);
}

/*******************************************************************\

Function: vl_simulatort::schedule

\*******************************************************************/

void vl_simulatort::schedule(nba_updatet update, const mp_integer &delay)
{
  if(delay <= 0)
    nba_region.push_back(std::move(update));
  else
  {
    future_time_slots[sim_state.current_time + delay].nba_region.push_back(
      std::move(update));
  }
}

/*******************************************************************\

Function: vl_simulatort::intra_assignment_delay

\*******************************************************************/

std::optional<mp_integer>
vl_simulatort::intra_assignment_delay(const verilog_assignt &assign)
{
  if(assign.has_timing_control() && assign.timing_control().id() == ID_delay)
    return sim_state.eval_expr(to_unary_expr(assign.timing_control()).op());
  else
    return {};
}

/*******************************************************************\

Function: vl_simulatort::execute

\*******************************************************************/

void vl_simulatort::execute(processt &process)
{
  process.suspended = false;
  enter_scope(process.scope);

  if(process.resume_assignment_lhs != nullptr)
  {
    // complete a blocking assignment with an intra-assignment delay; the
    // left-hand side is evaluated now (1800-2017 9.4.5)
    sim_state.assign(
      *process.resume_assignment_lhs, process.resume_assignment_value);
    process.resume_assignment_lhs = nullptr;
  }

  if(process.resume != nullptr)
  {
    const verilog_statementt &statement = *process.resume;
    process.resume = nullptr;
    start(process, statement);
  }

  while(!process.stack.empty() && !process.suspended)
  {
    if(sim_state.finish_code.has_value())
    {
      process.stack.clear();
      return;
    }

    step(process);
  }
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
    {
      sim_state.set(
        identifier,
        vl_convert_to_variable(sim_state.eval(d.value()), d.type()));
    }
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

Function: vl_simulatort::enter_function

\*******************************************************************/

const verilog_function_or_task_declt *
vl_simulatort::enter_function(const verilog_function_callt &call)
{
  irep_idt key;
  if(call.function().id() == ID_symbol)
    key = to_symbol_expr(call.function()).identifier();
  else if(call.function().id() == ID_verilog_identifier)
  {
    const auto &vid = to_verilog_identifier_expr(call.function());
    // The scope of an unresolved call (in the arguments of a system task)
    // is that of the function itself, i.e., 'm.f.'; otherwise 'm.'
    const std::string full_scope =
      sim_state.instance_scope(id2string(vid.scope()));
    std::string scope = full_scope;
    if(!scope.empty() && scope.back() == '.')
      scope.pop_back();
    key = irep_idt{"Verilog::$root." + scope};
    if(functions.find(key) == functions.end())
      key =
        irep_idt{"Verilog::$root." + full_scope + id2string(vid.base_name())};
  }
  else
    return nullptr;

  auto it = functions.find(key);
  if(it == functions.end())
    return nullptr;

  const auto &decl = *it->second;

  // evaluate the arguments in the caller's context, then bind them to the
  // input ports
  std::size_t arg_index = 0;
  std::vector<std::pair<irep_idt, vl_valuet>> bindings;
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
          vl_convert_to_variable(
            sim_state.eval(call.arguments()[arg_index]), d.type()));
      ++arg_index;
    }
  };
  for(const auto &port : decl.ports())
    bind(port);
  for(const auto &declaration : decl.declarations())
    if(declaration.get_class() == ID_input)
      bind(declaration);
  for(const auto &[name, value] : bindings)
    sim_state.set(name, value);
  for(const auto &port : decl.ports())
    for(const auto &d : port.declarators())
      sim_state.visible[d.base_name()] = sim_state.declarator_identifier(d);

  return &decl;
}

/*******************************************************************\

Function: vl_simulatort::call_function

\*******************************************************************/

vl_valuet vl_simulatort::call_function(const verilog_function_callt &call)
{
  const auto *decl = enter_function(call);
  if(decl == nullptr)
    return mp_integer{0};

  // A function is evaluated within an expression, and runs to completion.
  // It has its own stack, and cannot be suspended.
  return_value = mp_integer{0};
  processt process;
  process.scope = current_scope;
  framet frame{framet::kindt::FUNCTION};
  frame.function = decl;
  frame.children = &decl->body().operands();
  process.stack.push_back(frame);

  ++synchronous;
  execute(process);
  --synchronous;

  return return_value;
}

/*******************************************************************\

Function: vl_simulatort::start

\*******************************************************************/

void vl_simulatort::start(
  processt &process,
  const verilog_statementt &statement)
{
  if(sim_state.finish_code.has_value())
    return;

  if(step_limit_exceeded())
    return;

  const irep_idt &id = statement.id();

  if(id == ID_block)
  {
    framet frame{framet::kindt::BLOCK};
    frame.statement = &statement;
    frame.children = &statement.operands();
    process.stack.push_back(frame);
  }
  else if(id == ID_break)
    flow = flowt::BREAK;
  else if(id == ID_continue)
    flow = flowt::CONTINUE;
  else if(id == ID_return)
  {
    const auto &ret = to_verilog_return(statement);
    if(ret.has_value())
      return_value = sim_state.eval(ret.value());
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
    vl_valuet value = sim_state.eval(assign.rhs());
    const auto delay = intra_assignment_delay(assign);

    if(delay.has_value() && synchronous == 0)
    {
      // Evaluate the right-hand side now, suspend the process, and do the
      // assignment when it is resumed (1800-2017 9.4.5).  A zero delay
      // resumes the process in the Inactive region.
      process.resume_assignment_lhs = &assign.lhs();
      process.resume_assignment_value = std::move(value);
      process.suspended = true;
      schedule(process.index, *delay);
    }
    else
      sim_state.assign(assign.lhs(), value);
  }
  else if(id == ID_if)
  {
    const auto &if_stmt = to_verilog_if(statement);
    mp_integer cond = sim_state.eval_expr(if_stmt.cond());
    if(cond != 0)
      start(process, if_stmt.then_case());
    else if(if_stmt.has_else_case())
      start(process, if_stmt.else_case());
  }
  else if(id == ID_for)
  {
    framet frame{framet::kindt::FOR};
    frame.statement = &statement;
    process.stack.push_back(frame);
  }
  else if(id == ID_while)
  {
    framet frame{framet::kindt::WHILE};
    frame.statement = &statement;
    process.stack.push_back(frame);
  }
  else if(id == ID_dowhile)
  {
    framet frame{framet::kindt::DO_WHILE};
    frame.statement = &statement;
    process.stack.push_back(frame);
  }
  else if(id == ID_repeat)
  {
    framet frame{framet::kindt::REPEAT};
    frame.statement = &statement;
    frame.count = sim_state.eval_expr(to_verilog_repeat(statement).condition());
    process.stack.push_back(frame);
  }
  else if(id == ID_forever)
  {
    framet frame{framet::kindt::FOREVER};
    frame.statement = &statement;
    process.stack.push_back(frame);
  }
  else if(id == ID_delay)
  {
    const auto &delay_stmt = to_verilog_delay(statement);
    mp_integer amount = sim_state.eval_expr(delay_stmt.delay_value());

    if(synchronous != 0)
    {
      // cannot suspend within an expression
      start(process, delay_stmt.body());
    }
    else
    {
      // suspend the process, and resume it with the body of the delay
      process.resume = &delay_stmt.body();
      process.suspended = true;
      schedule(process.index, amount);
    }
  }
  else if(id == ID_event_guard)
  {
    const auto &guard = to_verilog_event_guard(statement);
    start(process, guard.body());
  }
  else if(id == ID_function_call)
  {
    const auto &call = to_verilog_function_call(statement);
    if(call.is_system_function_call())
    {
      const auto base_name =
        id2string(to_verilog_identifier_expr(call.function()).base_name());
      run_system_task(
        base_name,
        call.arguments(),
        statement.source_location(),
        scope_name(process));
    }
    else if(const auto *decl = enter_function(call))
    {
      framet frame{framet::kindt::FUNCTION};
      frame.function = decl;
      frame.children = &decl->body().operands();
      return_value = mp_integer{0};
      process.stack.push_back(frame);
    }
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
        // the default action is a call of $error (1800-2017 16.3)
        severity_message(
          "ERROR",
          statement.source_location(),
          scope_name(process),
          "assertion violation");
        sim_state.assertion_failure = true;
      }
    }
  }
  else if(id == ID_skip)
  {
    // nothing
  }
  else if(id == ID_verilog_non_blocking_assign)
  {
    // Evaluate the right-hand side now, and schedule the update of the
    // variable in the NBA region of the current time slot, or of the time
    // slot given by an intra-assignment delay (9.4.5, 10.4.2).  The
    // process is not suspended.
    const auto &assign = to_verilog_non_blocking_assign(statement);
    vl_valuet value = sim_state.eval(assign.rhs());
    const auto delay = intra_assignment_delay(assign);
    schedule(
      nba_updatet{
        sim_state.lvalue_parts(assign.lhs()),
        vl_type_width(assign.lhs().type()),
        std::move(value)},
      delay.value_or(0));
  }
  else if(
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
    const vl_valuet rhs = sim_state.eval(assign.rhs());
    const vl_valuet lhs = sim_state.eval(assign.lhs());
    const mp_integer rhs_val = rhs.number(), lhs_val = lhs.number();

    vl_valuet new_val;
    if(
      (!rhs.is_known() || !lhs.is_known()) &&
      (id == ID_verilog_blocking_assign_plus ||
       id == ID_verilog_blocking_assign_minus ||
       id == ID_verilog_blocking_assign_mult ||
       id == ID_verilog_blocking_assign_div))
      new_val = vl_valuet::all_x(vl_type_width(assign.lhs().type()));
    else if(id == ID_verilog_blocking_assign_plus)
      new_val = lhs_val + rhs_val;
    else if(id == ID_verilog_blocking_assign_minus)
      new_val = lhs_val - rhs_val;
    else if(id == ID_verilog_blocking_assign_mult)
      new_val = lhs_val * rhs_val;
    else if(id == ID_verilog_blocking_assign_div && rhs_val != 0)
      new_val = lhs_val / rhs_val;
    else
      new_val = rhs;

    sim_state.assign(assign.lhs(), new_val);
  }
  // silently ignore statements we don't handle
}

/*******************************************************************\

Function: vl_simulatort::step

\*******************************************************************/

void vl_simulatort::step(processt &process)
{
  // 'frame' is invalidated by 'start', and must not be used after it
  framet &frame = process.stack.back();

  switch(frame.kind)
  {
  case framet::kindt::BLOCK:
  case framet::kindt::FUNCTION:
    if(
      frame.index < frame.children->size() &&
      !sim_state.finish_code.has_value() && flow == flowt::NORMAL)
    {
      const auto &child = (*frame.children)[frame.index++];
      start(process, to_verilog_statement(child));
      break;
    }

    if(frame.kind == framet::kindt::BLOCK)
    {
      // 'disable' of this named block ends it
      if(
        flow == flowt::DISABLE && !frame.statement->get(ID_base_name).empty() &&
        frame.statement->get(ID_base_name) == disable_target)
        flow = flowt::NORMAL;
    }
    else
    {
      // 'return' and 'disable' of the function itself end here
      if(flow == flowt::RETURN)
        flow = flowt::NORMAL;
      else if(
        flow == flowt::DISABLE && disable_target == frame.function->base_name())
        flow = flowt::NORMAL;
    }
    process.stack.pop_back();
    break;

  case framet::kindt::FOR:
  {
    const auto &for_stmt = to_verilog_for(*frame.statement);

    if(frame.after_body)
    {
      frame.after_body = false;
      if(loop_exit())
        process.stack.pop_back();
      else
        start(process, for_stmt.inc_statement());
    }
    else if(frame.index < for_stmt.initialization().size())
      start(process, for_stmt.initialization()[frame.index++]);
    else if(sim_state.eval_expr(for_stmt.condition()) == 0)
      process.stack.pop_back();
    else
    {
      frame.after_body = true;
      start(process, for_stmt.body());
    }
    break;
  }

  case framet::kindt::WHILE:
  {
    const auto &while_stmt = to_verilog_while(*frame.statement);

    if(frame.after_body)
    {
      frame.after_body = false;
      if(loop_exit())
        process.stack.pop_back();
    }
    else if(sim_state.eval_expr(while_stmt.condition()) == 0)
      process.stack.pop_back();
    else
    {
      frame.after_body = true;
      start(process, while_stmt.body());
    }
    break;
  }

  case framet::kindt::DO_WHILE:
  {
    const auto &do_while_stmt = to_verilog_do_while(*frame.statement);

    if(frame.after_body)
    {
      frame.after_body = false;
      if(loop_exit() || sim_state.eval_expr(do_while_stmt.condition()) == 0)
        process.stack.pop_back();
    }
    else
    {
      frame.after_body = true;
      start(process, do_while_stmt.body());
    }
    break;
  }

  case framet::kindt::REPEAT:
  {
    const auto &repeat_stmt = to_verilog_repeat(*frame.statement);

    if(frame.after_body)
    {
      frame.after_body = false;
      if(loop_exit())
        process.stack.pop_back();
    }
    else if(frame.count <= 0)
      process.stack.pop_back();
    else
    {
      --frame.count;
      frame.after_body = true;
      start(process, repeat_stmt.body());
    }
    break;
  }

  case framet::kindt::FOREVER:
  {
    const auto &forever_stmt = to_verilog_forever(*frame.statement);

    if(frame.after_body)
    {
      frame.after_body = false;
      if(loop_exit())
        process.stack.pop_back();
    }
    else
    {
      frame.after_body = true;
      start(process, forever_stmt.body());
    }
    break;
  }
  }
}

struct typed_argumentt
{
  exprt expr;
  typet type;
};

/// The argument of a display task with its self-determined type, which is
/// nil when it is not known.  The arguments of system tasks are not type checked,
/// and hence, the variables are resolved here, and the type checker is run
/// on a copy of the argument.
static typed_argumentt type_argument(
  const exprt &argument,
  const symbol_tablet &symbol_table,
  const vl_simulator_statet &sim_state)
{
  if(
    argument.type().id() == ID_bool ||
    can_cast_type<bitvector_typet>(argument.type()))
  {
    return {argument, argument.type()};
  }

  exprt expr = argument;
  bool has_user_defined_call = false;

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
      const irep_idt key{"Verilog::$root." + sim_state.instance_scope(scope)};
      const symbolt *symbol = symbol_table.lookup(key);
      if(symbol != nullptr && symbol->type.id() == ID_code)
      {
        // the call itself is not type checked
        has_user_defined_call = true;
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
    return {argument, typet{ID_nil}};
  }

  const typet type = expr.type();
  return {has_user_defined_call ? argument : std::move(expr), type};
}

/// The value of a string literal or of a concatenation of string literals,
/// and nothing for other expressions.
static std::optional<std::string> string_literal_value(const exprt &expr)
{
  if(expr.id() == ID_constant && expr.type().id() == ID_string)
    return id2string(to_constant_expr(expr).get_value());

  if(expr.id() == ID_concatenation && !expr.operands().empty())
  {
    std::string result;
    for(auto &op : expr.operands())
    {
      auto op_value = string_literal_value(op);
      if(!op_value.has_value())
        return {};
      result += op_value.value();
    }
    return result;
  }

  return {};
}

static bool is_sformatf_call(const exprt &expr)
{
  if(expr.id() != ID_function_call)
    return false;

  const auto &call = to_verilog_function_call(expr);
  return call.is_system_function_call() &&
         to_verilog_identifier_expr(call.function()).base_name() == "$sformatf";
}

/*******************************************************************\

Function: vl_simulatort::string_value

\*******************************************************************/

std::optional<std::string> vl_simulatort::string_value(const exprt &expr)
{
  if(expr.id() == ID_constant && expr.type().id() == ID_string)
    return id2string(to_constant_expr(expr).get_value());

  if(is_sformatf_call(expr))
    return format_args(to_verilog_function_call(expr).arguments(), 0, 'd');

  return {};
}

/*******************************************************************\

Function: vl_simulatort::run_system_task

\*******************************************************************/

void vl_simulatort::run_system_task(
  const std::string &name,
  const exprt::operandst &args,
  const source_locationt &source_location,
  const std::string &scope)
{
  if(
    name == "$display" || name == "$displayb" || name == "$displayh" ||
    name == "$displayo" || name == "$write" || name == "$writeb" ||
    name == "$writeh" || name == "$writeo")
  {
    char default_format = 'd';
    if(name.back() == 'b' || name.back() == 'h' || name.back() == 'o')
      default_format = name.back();

    std::cout << format_args(args, 0, default_format);
    if(name.compare(0, 8, "$display") == 0)
      std::cout << '\n';
  }
  else if(name == "$finish" || name == "$stop")
  {
    // The optional argument selects the diagnostic messages; it does not
    // set the exit code (1800-2017 20.2).  $stop suspends the simulation;
    // as there is no interactive mode, it ends it.
    mp_integer level = 1;
    if(!args.empty())
      level = sim_state.eval_expr(args[0]);
    finish(name, level, source_location);
  }
  else if(
    name == "$fatal" || name == "$error" || name == "$warning" ||
    name == "$info")
  {
    // The first argument of $fatal, unless it is a string that starts the
    // message, is the finish number, which is passed to the implicit call
    // of $finish (1800-2017 20.10).
    std::size_t first = 0;
    mp_integer level = 1;
    exprt::operandst message_args = args;
    if(name == "$fatal" && !args.empty())
    {
      if(auto literal = string_literal_value(args[0]))
        message_args[0] = constant_exprt{literal.value(), typet{ID_string}};
      else if(!is_sformatf_call(args[0]))
      {
        level = sim_state.eval_expr(args[0]);
        first = 1;
      }
    }

    const std::string severity = name == "$fatal"     ? "FATAL"
                                 : name == "$error"   ? "ERROR"
                                 : name == "$warning" ? "WARNING"
                                                      : "INFO";
    severity_message(
      severity, source_location, scope, format_args(message_args, first, 'd'));

    if(name == "$fatal")
    {
      finish(name, level, source_location);
      sim_state.finish_code = 1;
    }
  }
  else if(name == "$time" || name == "$realtime" || name == "$stime")
  {
    // These are functions, not tasks; ignore as tasks
  }
  // silently ignore other system tasks
}

/*******************************************************************\

Function: vl_simulatort::format_args

\*******************************************************************/

std::string vl_simulatort::format_args(
  const exprt::operandst &args,
  std::size_t arg_index,
  char default_format)
{
  // The string literal arguments are format strings.  The other
  // arguments that have no corresponding format specification are
  // displayed in the default format of the task (1800-2023 21.2.1.1).
  std::string output;
  while(arg_index < args.size())
  {
    const auto &arg = args[arg_index];
    if(arg.id() == ID_constant && arg.type().id() == ID_string)
    {
      ++arg_index;
      output += format_display(
        id2string(to_constant_expr(arg).get_value()), args, arg_index);
    }
    else if(auto string = string_value(arg))
    {
      // a string that is not a literal is not a format string
      ++arg_index;
      output += string.value();
    }
    else
      output += format_display({'%', default_format}, args, arg_index);
  }
  return output;
}

/*******************************************************************\

Function: vl_simulatort::scope_name

\*******************************************************************/

std::string vl_simulatort::scope_name(const processt &process) const
{
  // The hierarchical name of the scope of the statement that is
  // executed: the module, then the task or function, then the named
  // blocks.  A function call has a stack of its own.
  const std::string instance = process.scope->name;
  std::string result = instance;
  for(const auto &frame : process.stack)
  {
    if(frame.kind == framet::kindt::FUNCTION)
      result = instance + '.' + id2string(frame.function->base_name());
    else if(
      frame.kind == framet::kindt::BLOCK &&
      !frame.statement->get(ID_base_name).empty())
    {
      result += '.' + id2string(frame.statement->get(ID_base_name));
    }
  }
  return result;
}

/*******************************************************************\

Function: vl_simulatort::severity_message

\*******************************************************************/

void vl_simulatort::severity_message(
  const std::string &severity,
  const source_locationt &source_location,
  const std::string &scope,
  const std::string &message)
{
  // The message has the file name and line number of the call, the
  // hierarchical name of its scope, and the simulation time
  // (1800-2017 20.10).
  std::cout << "file " << source_location.get_file() << " line "
            << source_location.get_line() << ": " << severity << " at time "
            << sim_state.current_time << " in " << scope;
  if(!message.empty())
    std::cout << ": " << message;
  std::cout << std::endl;
}

/*******************************************************************\

Function: vl_simulatort::finish

\*******************************************************************/

void vl_simulatort::finish(
  const std::string &name,
  const mp_integer &level,
  const source_locationt &source_location)
{
  // The diagnostic messages of $finish (1800-2017 20.2, Table 20-2):
  // 0 prints nothing, 1 prints the simulation time and location,
  // 2 also prints statistics about memory and CPU time.  Other values
  // count as 1.
  if(level != 0)
  {
    log.status().source_location = source_location;
    log.status() << name << " called at time " << sim_state.current_time
                 << messaget::eom;
  }

  if(level == 2)
  {
    log.status() << "CPU time: "
                 << static_cast<double>(std::clock()) / CLOCKS_PER_SEC << "s"
                 << messaget::eom;
    std::ostringstream memory;
    memory_info(memory);
    std::string text = memory.str();
    if(!text.empty() && text.back() == '\n')
      text.pop_back();
    log.status() << "Memory:\n" << text << messaget::eom;
  }

  sim_state.finish_code = 0;
}

/// Formats \p value in binary, octal or hexadecimal, given the number of
/// bits per digit.  Per 1800-2023 21.2.1.2, the result has the number of
/// digits needed for the width of \p type, including leading zeros.
static std::string format_radix(
  const vl_valuet &four_valued,
  const typet &type,
  std::size_t bits_per_digit)
{
  std::size_t width = 0;
  if(type.id() == ID_bool)
    width = 1;
  else if(can_cast_type<bitvector_typet>(type))
    width = to_bitvector_type(type).get_width();

  if(!four_valued.is_known())
  {
    // the width of the pattern, if that of the type is not known
    if(width == 0)
      width = address_bits(four_valued.aval + four_valued.bval + 1);

    std::string digits;
    const auto bits = four_valued.bits(width);
    for(std::size_t i = 0; i < width; i += bits_per_digit)
    {
      const std::vector<vl_logict> digit_bits(
        bits.begin() + i, bits.begin() + std::min(i + bits_per_digit, width));
      const auto digit = vl_valuet::from_bits(digit_bits);
      digits.insert(
        digits.begin(),
        digit.is_known() ? "0123456789abcdef"[numeric_cast_v<int>(digit.aval)]
                         : unknown_digit(digit, digit_bits.size()));
    }
    return digits;
  }

  mp_integer value = four_valued.aval;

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
          const auto typed = type_argument(arg, symbol_table, sim_state);
          result += format_decimal(sim_state.eval(typed.expr), typed.type);
        }
      }
      else if(spec == 'b' || spec == 'B')
      {
        if(arg_index < args.size())
        {
          const auto &arg = args[arg_index++];
          const auto typed = type_argument(arg, symbol_table, sim_state);
          result += format_radix(sim_state.eval(typed.expr), typed.type, 1);
        }
      }
      else if(spec == 'h' || spec == 'H' || spec == 'x' || spec == 'X')
      {
        if(arg_index < args.size())
        {
          const auto &arg = args[arg_index++];
          const auto typed = type_argument(arg, symbol_table, sim_state);
          result += format_radix(sim_state.eval(typed.expr), typed.type, 4);
        }
      }
      else if(spec == 'o' || spec == 'O')
      {
        if(arg_index < args.size())
        {
          const auto &arg = args[arg_index++];
          const auto typed = type_argument(arg, symbol_table, sim_state);
          result += format_radix(sim_state.eval(typed.expr), typed.type, 3);
        }
      }
      else if(spec == 's' || spec == 'S')
      {
        if(arg_index < args.size())
        {
          const auto &arg = args[arg_index++];
          if(auto string = string_value(arg))
            result += string.value();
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
