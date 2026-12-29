/*******************************************************************\

Module: Verilog Type Checker

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "verilog_typecheck.h"

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/ebmc_util.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/mathematical_types.h>
#include <util/prefix.h>
#include <util/replace_symbol.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/suffix.h>

#include <ebmc/ebmc_error.h>

#include "expr2verilog.h"
#include "verilog_bind.h"
#include "verilog_expr.h"
#include "verilog_types.h"

#include <algorithm>
#include <cassert>
#include <functional>
#include <map>
#include <set>

/*******************************************************************\

Function: verilog_typecheckt::typecheck_interface_array_port_connection

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::typecheck_interface_array_port_connection(
  exprt &op,
  const typet &port_type)
{
  auto &array_type = to_verilog_array_type(port_type);
  auto size = array_type.size_int();

  // The actual may be another array of interfaces, given by its name,
  // e.g., when a module passes on an array of interface ports that it has
  // itself been given.
  if(op.id() != ID_verilog_assignment_pattern)
  {
    convert_expr(op);

    if(!is_interface_array_type(op.type()))
    {
      throw errort().with_location(op.source_location())
        << "an array of interface ports must be connected to an array of "
           "interface instances";
    }

    auto &actual_type = to_verilog_array_type(op.type());

    if(actual_type.size_int() != size)
    {
      throw errort().with_location(op.source_location())
        << "expected an array of " << size
        << " interface instances for this array of interface ports, but got an"
           " array of "
        << actual_type.size_int();
    }

    return;
  }

  // 1800-2017 10.9.1, e.g., '{ 2 { a } }
  expand_assignment_pattern_replication(op);

  if(op.operands().size() != size)
  {
    throw errort().with_location(op.source_location())
      << "expected " << size
      << " interface instances for this array of interface ports, but got "
      << op.operands().size();
  }

  auto &element_type = array_type.element_type();

  for(auto &element : op.operands())
  {
    if(is_interface_array_type(element_type))
    {
      // recursive call, for further dimensions
      typecheck_interface_array_port_connection(element, element_type);
    }
    else
    {
      convert_expr(element);

      if(element.type().id() != ID_verilog_module_instance)
      {
        throw errort().with_location(element.source_location())
          << "expected an interface instance, but got `"
          << to_string(element.type()) << '\'';
      }
    }
  }

  op.type() = port_type;
}

/*******************************************************************\

Function: verilog_typecheckt::typecheck_port_connection

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::typecheck_port_connection(
  exprt &op,
  const module_typet::portt &port)
{
  const symbolt &symbol = ns.lookup(port.identifier());

  if(port.direction() != ID_verilog_ref)
  {
    if(!symbol.is_input && !symbol.is_output)
    {
      throw errort().with_location(op.source_location())
        << "port `" << symbol.name << "' is neither input nor output";
    }
  }

  if(is_interface_array_type(port.type()))
  {
    // An array of interface ports, 1800-2017 25.4. This is not connected
    // by an assignment: the actual gives one interface instance per array
    // element, and each of those is bound to the corresponding element of
    // the port.
    if(op.is_not_nil())
      typecheck_interface_array_port_connection(op, port.type());
  }
  else if(op.is_nil())
  {
    // *not* connected
  }
  else
  {
    // IEEE 1800 2017 6.10 allows implicit declarations of nets when
    // used in a port connection.
    if(op.id() == ID_verilog_identifier)
    {
      // The type of the implicit net is _not_ the type of the port,
      // but an "implicit scalar net of default net type".
      op = convert_verilog_identifier(
        to_verilog_identifier_expr(op), elaborate_type(typet{ID_wire}));
    }
    else
    {
      convert_expr(op);
    }

    // 1800-2017 6.5: "Variables cannot be connected to either side of an
    // inout port." The actual connected to an inout port must be a net.
    if(port.direction() == ID_inout)
      check_inout_connection(op, port);

    if(symbol.is_output)
    {
      check_lhs(op, A_CONTINUOUS);

      // The port drives the actual, much like a continuous assignment of
      // the port to the actual. Vectors are converted as in such an
      // assignment; unpacked arrays must be assignment compatible
      // (1800-2017 7.6).
      auto is_unpacked_array = [](const typet &type)
      {
        return type.id() == ID_array &&
               type.get(ID_C_verilog_type) == ID_verilog_unpacked_array;
      };

      if(
        (is_unpacked_array(port.type()) || is_unpacked_array(op.type())) &&
        !unpacked_array_assignment_compatible(op.type(), port.type()))
      {
        throw errort().with_location(op.source_location())
          << "failed to connect output port of type `" << to_string(port.type())
          << "' to `" << to_string(op.type()) << "'";
      }
    }
    else if(port.direction() == ID_verilog_ref)
    {
      // A ref port and its actual denote the same variable (1800-2017
      // 23.2.2.3); the actual is not converted.
    }
    else
    {
      // This is an assignment to the input
      assignment_conversion(op, port.type());
    }
  }
}

/*******************************************************************\

Function: verilog_typecheckt::typecheck_port_connections

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::typecheck_port_connections(
  verilog_inst_baset::instancet &inst,
  const symbolt &symbol)
{
  const exprt &range_expr = static_cast<const exprt &>(inst.find(ID_range));

  ranget range;

  if(range_expr.is_nil() || range_expr.id() == irep_idt())
    range.msb = range.lsb = 0;
  else
    range = convert_range(range_expr);

  const auto ports = to_module_type(symbol.type).declared_ports();

  // no connection is one connection that is nil
  if(inst.connections().size() == 1 && inst.connections().front().is_nil())
  {
    inst.connections().clear();
  }

  // named port connection?
  if(inst.named_port_connections())
  {
    // We don't require that all ports are connected.

    std::set<irep_idt> assigned_ports;
    bool wildcard = false;
    source_locationt wildcard_location;

    for(auto &connection : inst.connections())
    {
      if(connection.id() == ID_verilog_wildcard_port_connection)
      {
        // .*
        if(wildcard)
        {
          // .* can only be given once
          throw errort{}.with_location(connection.source_location())
            << "wildcard connection given more than once";
        }
        else
        {
          wildcard = true;
          wildcard_location = connection.source_location();
          continue;
        }
      }

      if(connection.id() != ID_verilog_named_port_connection)
      {
        throw errort().with_location(inst.source_location())
          << "expected a named port connection";
      }

      auto &named_port_connection =
        to_verilog_named_port_connection(connection);

      if(named_port_connection.get_bool(ID_verilog_implicit_port_connection))
      {
        require_system_verilog(
          "implicit named port connection", connection.source_location());
      }

      exprt &value = named_port_connection.value();
      const irep_idt &base_name =
        to_verilog_identifier_expr(named_port_connection.port()).base_name();

      bool found=false;

      irep_idt full_identifier =
        id2string(inst.identifier()) + '.' + id2string(base_name);

      named_port_connection.port() =
        symbol_exprt{full_identifier, typet{}}.with_source_location(
          named_port_connection.port());

      if(assigned_ports.find(base_name) != assigned_ports.end())
      {
        throw errort().with_location(connection.source_location())
          << "port name " << base_name << " assigned twice";
      }

      for(auto &port : ports)
      {
        if(port.identifier() == full_identifier)
        {
          found=true;
          typecheck_port_connection(value, port);
          named_port_connection.port().type() = port.type();
          break;
        }
      }

      if(!found)
      {
        throw errort().with_location(connection.source_location())
          << "port name " << base_name << " not found";
      }

      assigned_ports.insert(base_name);
    }

    if(wildcard)
    {
      // Replace the wildcard by named connections, one for each port
      // that is not connected explicitly.
      auto &connections = inst.connections();

      connections.erase(
        std::remove_if(
          connections.begin(),
          connections.end(),
          [](const exprt &connection)
          { return connection.id() == ID_verilog_wildcard_port_connection; }),
        connections.end());

      for(auto &port : ports)
      {
        const irep_idt &base_name = port.base_name();

        if(assigned_ports.find(base_name) != assigned_ports.end())
          continue;

        // 1800-2017 23.3.2.4: the port is connected to the net or
        // variable of the same name in the instantiating scope. If there
        // is none, the port is left unconnected.
        const symbolt *actual = resolve(base_name);

        if(actual == nullptr)
          continue;

        // Only nets and variables qualify, and interface instances
        // for interface ports.
        const bool interface_port =
          port.type().id() == ID_verilog_module_instance ||
          is_interface_array_type(port.type());

        if(
          actual->is_type || actual->is_macro || actual->type.id() == ID_code ||
          ((actual->type.id() == ID_verilog_module_instance ||
            actual->type.id() == ID_primitive_module_instance) &&
           !interface_port))
        {
          continue;
        }

        exprt value = verilog_identifier_exprt{base_name};
        value.add_source_location() = wildcard_location;
        typecheck_port_connection(value, port);

        connections.push_back(verilog_inst_baset::named_port_connectiont{
          symbol_exprt{port.identifier(), port.type()}.with_source_location(
            wildcard_location),
          std::move(value)});
      }
    }
  }
  else // Positional connections, i.e., just a list without port names
  {
    if(inst.connections().size() != ports.size())
    {
      throw errort().with_location(inst.source_location())
        << "wrong number of port connections: expected " << ports.size()
        << " but got " << inst.connections().size();
    }

    auto p_it = ports.begin();

    for(auto &connection : inst.connections())
    {
      typecheck_port_connection(connection, *p_it);
      p_it++;
    }
  }
}

/*******************************************************************\

Function: verilog_typecheckt::typecheck_builtin_port_connections

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::typecheck_builtin_port_connections(
  verilog_inst_baset::instancet &inst)
{
  // An array of primitive gates (1800-2017 28.3.6) is turned into a
  // single gate over bit-vectors.
  if(!inst.has_instance_array())
    inst.type() = bool_typet{};
  else
  {
    auto dims =
      instance_array_dimensions(inst.instance_array(), inst.source_location());

    if(dims.size() != 1)
    {
      throw errort().with_location(inst.source_location())
        << "no support for multi-dimensional arrays of primitive gates";
    }

    auto width = dims[0].size();

    if(width == 1)
      inst.type() = bool_typet{};
    else
      inst.type() = unsignedbv_typet{numeric_cast_v<std::size_t>(width)};
  }

  const typet &type = inst.type();

  for(auto &connection : inst.connections())
  {
    // IEEE 1800 2017 6.10 allows implicit declarations of nets when
    // used in a port connection.
    if(connection.id() == ID_verilog_identifier)
    {
      // The type of the implicit net is _not_ the type of the port,
      // but an "implicit scalar net of default net type".
      connection = convert_verilog_identifier(
        to_verilog_identifier_expr(connection), bool_typet{});
    }
    else
    {
      convert_expr(connection);
    }

    // like an assignment
    assignment_conversion(connection, type);
  }
}

/*******************************************************************\

Function: verilog_typecheckt::convert_function_or_task

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_function_or_task(
  verilog_function_or_task_declt &decl)
{
  // 1800-2017 8.24: an out-of-block method declaration is in the
  // scope of its class.
  const auto old_class_identifier = current_class_identifier;
  const auto &class_scope = decl.declarators()[0].find(ID_verilog_class_scope);
  if(class_scope.is_not_nil())
    current_class_identifier = class_identifier(class_scope.get(ID_base_name));

  const auto identifier = hierarchical_identifier(decl.base_name());

  auto result=symbol_table.get_writeable(identifier);

  if(result==nullptr)
  {
    throw errort().with_location(decl.source_location())
      << "expected to find " << decl.id() << " symbol `" << identifier
      << "' in symbol_table";
  }

  symbolt &symbol=*result;

  decl.set_identifier(symbol.name);

  function_or_task_name = symbol.name;

  for(auto &inner_decl : decl.declarations())
    convert_decl(inner_decl);

  for(auto &statement : decl.body().statements())
    convert_statement(statement);

  function_or_task_name="";

  symbol.value=decl.body();

  current_class_identifier = old_class_identifier;
}

/*******************************************************************\

Function: verilog_typecheckt::check_randc_operands

  Inputs:

 Outputs:

 Purpose: randc variables must not be used in soft constraints,
          distributions or solve-before (1800-2017 18.5.4, 18.5.10,
          18.5.14).

\*******************************************************************/

void verilog_typecheckt::check_randc_operands(
  const verilog_classt &class_decl,
  const verilog_module_itemt &constraint)
{
  std::set<irep_idt> randc_variables;

  for(auto &item : class_decl.module_items())
  {
    if(item.id() == ID_decl && item.get_bool(ID_verilog_randc))
    {
      for(auto &declarator : to_verilog_decl(item).declarators())
        randc_variables.insert(declarator.base_name());
    }
  }

  if(randc_variables.empty())
    return;

  for(auto &op : constraint.find(ID_verilog_no_randc_operands).get_sub())
  {
    for(auto it = static_cast<const exprt &>(op).depth_cbegin();
        it != static_cast<const exprt &>(op).depth_cend();
        ++it)
    {
      if(
        it->id() == ID_verilog_identifier &&
        randc_variables.count(it->get(ID_base_name)) != 0)
      {
        throw errort().with_location(it->source_location())
          << "randc variable " << it->get(ID_base_name)
          << " must not be used in soft constraints, distributions or "
             "solve-before";
      }
    }
  }
}

/*******************************************************************\

Function: verilog_typecheckt::convert_class

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_class(verilog_classt &class_decl)
{
  const auto old_class_identifier = current_class_identifier;
  current_class_identifier = class_identifier(class_decl.base_name());

  for(auto &item : class_decl.module_items())
  {
    if(item.id() == ID_decl)
    {
      auto &decl = to_verilog_decl(item);

      // 1800-2017 8.21: pure virtual methods are only permitted in
      // abstract classes
      if(
        decl.get_bool(ID_verilog_pure_virtual) &&
        !class_decl.get_bool(ID_virtual) && !class_decl.get_bool(ID_interface))
      {
        throw errort().with_location(decl.source_location())
          << "pure virtual method in a class that is not virtual";
      }

      if(decl.get_class() == ID_function || decl.get_class() == ID_task)
      {
        auto &tf_decl = to_verilog_function_or_task_decl(item);

        // 1800-2017 18.6.3, 18.8, 18.9: these built-in methods
        // cannot be overridden
        auto base_name = tf_decl.base_name();
        if(
          base_name == "randomize" || base_name == "rand_mode" ||
          base_name == "constraint_mode")
        {
          throw errort().with_location(decl.source_location())
            << "the built-in method " << base_name << " cannot be overridden";
        }

        convert_function_or_task(tf_decl);
      }
      else
        convert_decl(decl);
    }
    else if(
      item.id() == ID_parameter_decl || item.id() == ID_local_parameter_decl)
    {
      // already elaborated
    }
    else if(item.id() == ID_verilog_class)
    {
      convert_class(to_verilog_class(item));
    }
    else if(item.id() == ID_verilog_constraint)
    {
      // Not semantically processed yet, except for the check that
      // randc variables are not used in soft constraints, distributions
      // or solve-before (1800-2017 18.5.4, 18.5.10, 18.5.14).
      check_randc_operands(class_decl, item);
    }
    else if(
      item.id() == ID_verilog_covergroup || item.id() == ID_verilog_empty_item)
    {
      // accepted by the parser, but not semantically processed yet
    }
    else
    {
      throw errort().with_location(item.source_location())
        << "unexpected class item: " << item.id();
    }
  }

  current_class_identifier = old_class_identifier;
}

/*******************************************************************\

Function: verilog_typecheckt::elaborate_constant_function_call

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt verilog_typecheckt::elaborate_constant_function_call(
  const function_call_exprt &function_call)
{
  const function_call_exprt::argumentst &arguments=
    function_call.arguments();

  // find the function
  if(function_call.function().id()!=ID_symbol)
  {
    throw errort().with_location(function_call.source_location())
      << "expected function symbol, but got `"
      << to_string(function_call.function()) << '\'';
  }

  const symbolt &function_symbol=
    ns.lookup(to_symbol_expr(function_call.function()));

  verilog_function_or_task_declt::bodyt function_body;

  // If the function is in a package, it is already type checked.
  if(function_symbol.value.id() == ID_verilog_tf_source)
  {
    // typecheck it
    auto decl = to_verilog_tf_source(function_symbol.value).decl();

    function_or_task_name = function_symbol.name;

    for(auto &inner_decl : decl.declarations())
      convert_decl(inner_decl);

    for(auto &statement : decl.body().statements())
      convert_statement(statement);

    function_body = decl.body();
  }
  else
  {
    function_body = static_cast<const verilog_function_or_task_declt::bodyt &>(
      function_symbol.value);
  }

  const code_typet &code_type=
    to_code_type(function_symbol.type);

  const code_typet::parameterst &parameters=
    code_type.parameters();

  if(parameters.size()!=arguments.size())
  {
    throw errort().with_location(function_call.source_location())
      << "function call has wrong number of arguments";
  }

  // elaborate the arguments of the call and assign to parameter

  varst old_vars;

  for(std::size_t i=0; i<arguments.size(); i++)
  {
    exprt value = elaborate_constant_expression(arguments[i]);

    if(!value.is_constant())
    {
      throw errort().with_location(arguments[i].source_location())
        << "constant function argument is not constant";
    }

    irep_idt p_identifier=parameters[i].get_identifier();

    old_vars[p_identifier]=var_value(p_identifier);
    vars[p_identifier]=value;

#if 0
    status() << "ASSIGN " << p_identifier << " <- " << to_string(value) << eom;
#endif
  }

  // The return variable (and any local variables) start out with their
  // default value, i.e., 0 (IEEE 1800-2017 13.4.3). We initialise the
  // return variable here so that a function body that reads its own,
  // not-yet-assigned return value sees a constant.
  irep_idt return_identifier = id2string(function_symbol.name) + "." +
                               id2string(function_symbol.base_name);
  vars[return_identifier] = verilog_from_integer(0, code_type.return_type());

  // interpret it
  auto old_return_identifier = constant_function_return_identifier;
  constant_function_return_identifier = return_identifier;
  constant_function_returned = false;

  for(auto &statement : function_body.statements())
  {
    verilog_interpreter(statement);
    if(constant_function_returned)
      break;
  }

  constant_function_return_identifier = old_return_identifier;
  constant_function_returned = false;

  function_or_task_name="";

  // get return value

  exprt return_value = var_value(return_identifier);

  return return_value;
}

/*******************************************************************\

Function: verilog_typecheckt::convert_decl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_decl(verilog_declt &decl)
{
  PRECONDITION(decl.get_class() != ID_function);
  PRECONDITION(decl.get_class() != ID_task);

  for(auto &declarator : decl.declarators())
  {
    DATA_INVARIANT(declarator.id() == ID_declarator, "must have declarator");

    irep_idt full_identifier = hierarchical_identifier(declarator.base_name());
    symbolt &symbol = symbol_table_lookup(full_identifier);

    // fix the type and identifier
    declarator.type() = symbol.type;
    declarator.identifier(full_identifier);

    if(declarator.has_value())
    {
      auto &rhs = declarator.value();
      convert_expr(rhs);
      assignment_conversion(rhs, symbol.type);
    }
  }
}

/*******************************************************************\

Function: verilog_typecheckt::convert_always_base

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_always_base(verilog_always_baset &module_item)
{
  convert_statement(module_item.statement());
}

/*******************************************************************\

Function: verilog_typecheckt::convert_initial

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_initial(
  verilog_initialt &module_item)
{
  if(module_item.operands().size()!=1)
  {
    throw errort().with_location(module_item.source_location())
      << "initial statement expected to have one operand";
  }

  convert_statement(module_item.statement());
}

/*******************************************************************\

Function: verilog_typecheckt::convert_block

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_block(verilog_blockt &statement)
{
  enter_named_block(statement.block_id());

  for(auto &block_statement : statement.statements())
    convert_statement(block_statement);

  named_blocks.pop_back();
}

/*******************************************************************\

Function: verilog_typecheckt::is_instance_constant_init

  Inputs:

 Outputs:

 Purpose: 1800-2017 8.19: instance constants, i.e., const class
          properties without initializer, are assigned a value in
          the constructor of the class.

\*******************************************************************/

bool verilog_typecheckt::is_instance_constant_init(const symbolt &symbol) const
{
  if(function_or_task_name.empty())
    return false;

  const auto &name = id2string(symbol.name);
  const auto &base_name = id2string(symbol.base_name);

  if(
    name.size() <= base_name.size() + 2 ||
    name.compare(
      name.size() - base_name.size(), std::string::npos, base_name) != 0)
  {
    return false;
  }

  // the scope of the class property
  auto scope = name.substr(0, name.size() - base_name.size());

  // the scope must be a class, and we must be in its constructor
  if(!has_suffix(scope, "::"))
    return false;

  auto class_symbol =
    ns.get_symbol_table().lookup(scope.substr(0, scope.size() - 2));

  return class_symbol != nullptr &&
         class_symbol->type.id() == ID_verilog_class_type &&
         id2string(function_or_task_name) == scope + "new";
}

/*******************************************************************\

Function: verilog_typecheckt::check_lhs

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::check_lhs(
  const exprt &lhs,
  vassignt vassign,
  bool whole)
{
  if(lhs.id() == ID_verilog_bit_select)
  {
    check_lhs(to_verilog_bit_select_expr(lhs).src(), vassign, false);
  }
  else if(lhs.id() == ID_verilog_non_indexed_part_select)
  {
    auto &part_select = to_verilog_non_indexed_part_select_expr(lhs);
    check_lhs(part_select.src(), vassign, false);
  }
  else if(
    lhs.id() == ID_verilog_indexed_part_select_plus ||
    lhs.id() == ID_verilog_indexed_part_select_minus)
  {
    auto &part_select = to_verilog_indexed_part_select_plus_or_minus_expr(lhs);
    check_lhs(part_select.src(), vassign, false);
  }
  else if(lhs.id()==ID_concatenation)
  {
    forall_operands(it, lhs)
      check_lhs(*it, vassign);

    return;
  }
  else if(lhs.id()==ID_symbol)
  {
    const symbolt &symbol=ns.lookup(to_symbol_expr(lhs));

    // check for 'const'
    if(symbol.type.get_bool(ID_C_const) && !is_instance_constant_init(symbol))
    {
      throw errort().with_location(lhs.source_location())
        << "assignment to const";
    }

    if(symbol.is_lvalue)
    {
      const bool continuous = vassign == A_CONTINUOUS;
      const bool procedural =
        vassign == A_BLOCKING || vassign == A_NON_BLOCKING;

      // Variables declared with 'integer' are idiomatically used as
      // scratch variables; the RTL construction exempts them as well.
      if(
        (continuous || procedural) &&
        symbol.type.get(ID_C_verilog_type) != ID_integer)
      {
        const bool mixed =
          continuous ? variable_procedural_drivers.count(symbol.name) != 0
                     : variable_continuous_drivers.count(symbol.name) != 0;

        if(mixed)
        {
          throw errort().with_location(lhs.source_location())
            << "variable " << symbol.display_name()
            << " has both continuous and procedural assignments";
        }

        if(continuous && whole)
        {
          if(!variable_continuous_drivers.insert(symbol.name).second)
          {
            throw errort().with_location(lhs.source_location())
              << "variable " << symbol.display_name()
              << " has multiple continuous assignments";
          }
        }
        else if(procedural)
          variable_procedural_drivers.insert(symbol.name);
      }
    }

    switch(vassign)
    {
    case A_CONTINUOUS:
      if(symbol.is_lvalue)
      {
        // The left-hand side is a variable. Continuous assignments to
        // variables are only permitted in SystemVerilog (1800-2017 10.3.2).
        // In Verilog (1364-2005 6.1), continuous assignment targets must be
        // nets.
        if(standard < verilog_standardt::SV2005)
        {
          throw errort().with_location(lhs.source_location())
            << "continuous assignment to variable " << symbol.display_name()
            << " is not allowed in Verilog; the target must be a net";
        }
      }
      else if(symbol.is_input && !symbol.is_output)
      {
        throw errort().with_location(lhs.source_location())
          << "continuous assignment to input";
      }
      break;

    case A_BLOCKING:
    case A_NON_BLOCKING:
      if(!symbol.is_lvalue)
      {
        throw errort().with_location(lhs.source_location())
          << "procedural assignment to a net\n"
          << "Identifier " << symbol.display_name() << " is declared as "
          << to_string(symbol.type) << " on line " << symbol.location.get_line()
          << '.';
      }
      break;

    case A_PROCEDURAL_CONTINUOUS:
      if(!symbol.is_lvalue)
      {
        throw errort().with_location(lhs.source_location())
          << "procedural continuous assignment to a net\n"
          << "Identifier " << symbol.display_name() << " is declared as "
          << to_string(symbol.type) << " on line " << symbol.location.get_line()
          << '.';
      }
      break;
    }
  }
  else if(lhs.id() == ID_member)
  {
    check_lhs(to_member_expr(lhs).struct_op(), vassign, false);
  }
  else if(lhs.id() == ID_verilog_assignment_pattern)
  {
    throw errort().with_location(lhs.source_location())
      << "no support for assignment patterns on LHS of an assignment";
  }
  else if(lhs.id() == ID_typecast)
  {
    check_lhs(to_typecast_expr(lhs).op(), vassign, false);
  }
  else
  {
    throw errort() << "typechecking: failed to get identifier on LHS "
                   << lhs.pretty();
  }
}

/*******************************************************************\

Function: verilog_typecheckt::check_inout_connection

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::check_inout_connection(
  const exprt &op,
  const module_typet::portt &port)
{
  // IEEE 1800-2017 6.5: "Variables cannot be connected to either side of
  // an inout port." Descend through the connection expression to the
  // referenced net(s)/variable(s); a variable (reg/logic/var) is an lvalue,
  // whereas a net is not.
  if(op.id() == ID_verilog_bit_select)
  {
    check_inout_connection(to_verilog_bit_select_expr(op).src(), port);
  }
  else if(op.id() == ID_verilog_non_indexed_part_select)
  {
    check_inout_connection(
      to_verilog_non_indexed_part_select_expr(op).src(), port);
  }
  else if(
    op.id() == ID_verilog_indexed_part_select_plus ||
    op.id() == ID_verilog_indexed_part_select_minus)
  {
    check_inout_connection(
      to_verilog_indexed_part_select_plus_or_minus_expr(op).src(), port);
  }
  else if(op.id() == ID_concatenation)
  {
    for(auto &operand : op.operands())
      check_inout_connection(operand, port);
  }
  else if(op.id() == ID_symbol)
  {
    const symbolt &symbol = ns.lookup(to_symbol_expr(op));

    if(symbol.is_lvalue)
    {
      throw errort().with_location(op.source_location())
        << "variable " << symbol.display_name()
        << " cannot be connected to inout port `" << port.base_name() << '\'';
    }
  }
}

/*******************************************************************\

Function: verilog_typecheckt::convert_procedural_continuous_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_procedural_continuous_assign(
  verilog_procedural_continuous_assignt &statement)
{
  // On path to deprecation.
  for(auto &assignment : statement.operands())
  {
    if(assignment.id() != ID_equal || assignment.operands().size() != 2)
    {
      throw errort().with_location(assignment.source_location())
        << "malformed procedural continuous assignment";
    }

    assignment.type() = bool_typet();

    exprt &lhs = to_binary_expr(assignment).lhs();
    exprt &rhs = to_binary_expr(assignment).rhs();

    convert_expr(lhs);
    convert_expr(rhs);

    assignment_conversion(rhs, lhs.type());

    check_lhs(lhs, A_PROCEDURAL_CONTINUOUS);
  }
}

/*******************************************************************\

Function: verilog_typecheckt::convert_continuous_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_continuous_assign(
  verilog_continuous_assignt &module_item)
{
  Forall_operands(it, module_item)
  {
    if(it->id()!=ID_equal || it->operands().size()!=2)
    {
      throw errort().with_location(it->source_location())
        << "malformed continuous assignment";
    }

    it->type()=bool_typet();

    exprt &lhs = to_binary_expr(*it).lhs();
    exprt &rhs = to_binary_expr(*it).rhs();

    // IEEE 1800 2017 6.10 allows implicit declarations of nets when
    // used as the LHS of a continuous assignment. The type is _not_
    // derived from the RHS, but instead a "scalar net of default net type".
    if(lhs.id() == ID_verilog_identifier)
    {
      lhs = convert_verilog_identifier(
        to_verilog_identifier_expr(lhs), unsignedbv_typet{1});
    }
    else if(lhs.id() == ID_concatenation)
    {
      // The implicit net rule also applies to undeclared identifiers that
      // appear as members of a concatenation on the LHS, e.g.
      //   assign {carry, sum} = a + b;   // carry is undeclared
      // Concatenations may be nested, e.g. {{carry}, sum}, so we descend
      // recursively. Declare each undeclared bare-identifier member as a
      // scalar net of the default net type, then convert the concatenation
      // as usual.
      std::function<void(exprt &)> declare_implicit_nets =
        [&](exprt &concatenation)
      {
        for(auto &op : concatenation.operands())
        {
          if(op.id() == ID_verilog_identifier)
            op = convert_verilog_identifier(
              to_verilog_identifier_expr(op), unsignedbv_typet{1});
          else if(op.id() == ID_concatenation)
            declare_implicit_nets(op);
        }
      };

      declare_implicit_nets(lhs);

      convert_expr(lhs);
    }
    else
      convert_expr(lhs);

    convert_expr(rhs);

    assignment_conversion(rhs, lhs.type());

    check_lhs(lhs, A_CONTINUOUS);
  }
}

/*******************************************************************\

Function: verilog_typecheckt::convert_function_call_or_task_enable

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_function_call_or_task_enable(
  verilog_function_callt &statement)
{
  if(statement.is_system_function_call())
  {
    // we ignore all of these
  }
  else
  {
    irep_idt base_name;
    const symbolt *symbol;

    if(statement.function().id() == ID_verilog_package_scope)
    {
      // package-scoped task call, e.g., moo::foo()
      auto &package_scope = to_verilog_package_scope_expr(statement.function());

      if(package_scope.identifier().id() != ID_verilog_identifier)
      {
        throw errort().with_location(statement.function().source_location())
          << "expected identifier as task";
      }

      auto package_base = package_scope.package_base_name();
      base_name =
        to_verilog_identifier_expr(package_scope.identifier()).base_name();

      irep_idt full_identifier =
        verilog_package_identifier(package_base, base_name);

      if(ns.lookup(full_identifier, symbol))
      {
        throw errort().with_location(statement.function().source_location())
          << "task `" << base_name << "' not known in package `" << package_base
          << '\'';
      }
    }
    else if(statement.function().id() != ID_verilog_identifier)
    {
      // e.g., a method call, such as q.push_back(1), or a hierarchical
      // task call
      throw errort().with_location(statement.function().source_location())
        << "expected identifier as task";
    }
    else
    {
      base_name = to_verilog_identifier_expr(statement.function()).base_name();

      // look it up
      irep_idt full_identifier =
        id2string(module_instance) + "." + id2string(base_name);

      // Was it made visible by a wildcard import?
      const auto import =
        to_verilog_identifier_expr(statement.function()).import();

      if(import != irep_idt{})
        full_identifier = "Verilog::" + id2string(import);

      if(ns.lookup(full_identifier, symbol))
      {
        // not there? Try compilation-unit scope.
        full_identifier = verilog_unit_scope_identifier(base_name);

        if(ns.lookup(full_identifier, symbol))
        {
          throw errort().with_location(statement.function().source_location())
            << "unknown function or task `" << base_name << "'";
        }
      }
    }

    if(symbol->type.id() != ID_code)
    {
      throw errort().with_location(statement.source_location())
        << "expected task or function name";
    }

    const code_typet &code_type = to_code_type(symbol->type);

    // Reorder ordered and named arguments (1800-2017 13.5.4) into
    // positional order, fill in defaults, and convert them.
    convert_arguments(
      statement.arguments(),
      code_type.parameters(),
      statement.source_location());

    statement.function() =
      symbol->symbol_expr().with_source_location(statement.function());
  }
}

/*******************************************************************\

Function: verilog_typecheckt::convert_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_force(verilog_forcet &statement)
{
  exprt &lhs=statement.lhs();
  exprt &rhs=statement.rhs();

  convert_expr(lhs);
  convert_expr(rhs);

  assignment_conversion(rhs, lhs.type());
  //check_lhs(lhs, blocking?A_BLOCKING:A_NON_BLOCKING);
}

/*******************************************************************\

Function: verilog_typecheckt::convert_assign

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_assign(
  verilog_assignt &statement,
  bool blocking)
{
  // An assignment may have an intra-assignment timing control as second
  // operand (1800-2017 9.4.5).  As for delay statements, the timing
  // control is not converted.
  if(statement.operands().size() != 2 && !statement.has_timing_control())
  {
    throw errort().with_location(statement.source_location())
      << "assign statement expected to have two operands";
  }

  exprt &lhs = statement.lhs();
  exprt &rhs = statement.rhs();

  // Compound assignments "a op= b" are defined as "a = a op (b)"
  // (1800-2017 11.4.1).  The expression "a op b" must be sized by the
  // ordinary expression-sizing rules (1800-2017 11.6.1/11.8.2): the operands
  // and the assignment target jointly determine the width of a context-
  // determined operation, whereas the right operand of a shift is self-
  // determined and keeps its own width.  We therefore lower the compound
  // assignment into the equivalent binary expression and let the regular
  // expression type-checker do the sizing, rather than truncating the right
  // operand to the type of the left-hand side.
  auto compound_id = compound_operator_id(statement.id());

  if(compound_id.has_value())
  {
    // Build "a op b" from the (not-yet-converted) operands and type-check it
    // as an ordinary binary expression.  The left-hand side appears both as
    // the first operand of the operation and as the assignment target.
    binary_exprt binary{lhs, *compound_id, rhs};
    binary.add_source_location() = statement.source_location();
    convert_expr(binary);
    rhs = std::move(binary);

    // The compound assignment has been reduced to a plain assignment.
    statement.id(
      blocking ? ID_verilog_blocking_assign : ID_verilog_non_blocking_assign);
  }
  else
    convert_expr(rhs);

  convert_expr(lhs);
  check_lhs(lhs, blocking?A_BLOCKING:A_NON_BLOCKING);
  assignment_conversion(rhs, lhs.type());
}

/*******************************************************************\

Function: verilog_typecheckt::compound_operator_id

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<irep_idt>
verilog_typecheckt::compound_operator_id(const irep_idt &statement_id)
{
  // Maps a compound-assignment statement id to the id of the corresponding
  // binary operator, using the source-level shift ids expected by the
  // expression type-checker (1800-2017 11.4.1).
  if(statement_id == ID_verilog_blocking_assign_plus)
    return ID_plus;
  else if(statement_id == ID_verilog_blocking_assign_minus)
    return ID_minus;
  else if(statement_id == ID_verilog_blocking_assign_mult)
    return ID_mult;
  else if(statement_id == ID_verilog_blocking_assign_div)
    return ID_div;
  else if(statement_id == ID_verilog_blocking_assign_mod)
    return ID_mod;
  else if(statement_id == ID_verilog_blocking_assign_bitand)
    return ID_bitand;
  else if(statement_id == ID_verilog_blocking_assign_bitor)
    return ID_bitor;
  else if(statement_id == ID_verilog_blocking_assign_bitxor)
    return ID_bitxor;
  else if(statement_id == ID_verilog_blocking_assign_lshr)
    return ID_verilog_lshr; // >>=
  else if(statement_id == ID_verilog_blocking_assign_lshl)
    return ID_verilog_lshl; // <<=
  else if(statement_id == ID_verilog_blocking_assign_ashr)
    return ID_verilog_ashr; // >>>=
  else if(statement_id == ID_verilog_blocking_assign_ashl)
    return ID_verilog_ashl; // <<<=
  else
    return {};
}

/*******************************************************************\

Function: verilog_typecheckt::convert_assert_assume_cover

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_assert_assume_cover(
  verilog_assert_assume_cover_module_itemt &module_item)
{
  exprt &cond = module_item.condition();

  convert_sva(cond);

  if(module_item.id() == ID_verilog_cover_sequence)
    require_sva_sequence(cond);
  else
    require_sva_property(cond);

  // We create a symbol for the property.
  // The 'value' of the symbol is set by synthesis.
  irep_idt base_name = module_item.base_name();

  // The label is optional.
  if(base_name == irep_idt{})
  {
    std::string kind = module_item.id() == ID_verilog_assert_property ? "assert"
                       : module_item.id() == ID_verilog_assume_property
                         ? "assume"
                       : module_item.id() == ID_verilog_cover_property ? "cover"
                       : module_item.id() == ID_verilog_cover_sequence ? "cover"
                                                                       : "";

    assertion_counter++;
    base_name = kind + '.' + std::to_string(assertion_counter);
  }

  // The assert/assume/cover module items use the module name space
  auto full_identifier = hierarchical_identifier(base_name);

  if(symbol_table.symbols.find(full_identifier) != symbol_table.symbols.end())
  {
    throw errort().with_location(module_item.source_location())
      << "identifier `" << base_name << "' already used";
  }

  module_item.identifier(full_identifier);

  symbolt symbol{full_identifier, bool_typet{}, mode};

  symbol.module = verilog_root_module_identifier();
  symbol.value = nil_exprt{}; // set by synthesis
  symbol.base_name = base_name;
  symbol.is_property = true;
  symbol.location = module_item.find_source_location();
  symbol.pretty_name = strip_verilog_root_prefix(full_identifier);

  symbol_table.insert(std::move(symbol));
}

/*******************************************************************\

Function: verilog_typecheckt::convert_assert_assume_cover

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_assert_assume_cover(
  verilog_assert_assume_cover_statementt &statement)
{
  exprt &cond = statement.condition();

  convert_sva(cond);

  if(statement.id() == ID_verilog_cover_sequence)
    require_sva_sequence(cond);
  else
    require_sva_property(cond);

  // We create a symbol for the property.
  // The 'value' is set by synthesis.
  irep_idt base_name = statement.base_name();

  if(base_name == irep_idt{})
  {
    std::string kind = statement.id() == ID_verilog_immediate_assert  ? "assert"
                       : statement.id() == ID_verilog_assert_property ? "assert"
                       : statement.id() == ID_verilog_smv_assert      ? "assert"
                       : statement.id() == ID_verilog_immediate_cover ? "cover"
                       : statement.id() == ID_verilog_cover_property  ? "cover"
                       : statement.id() == ID_verilog_cover_sequence  ? "cover"
                       : statement.id() == ID_verilog_immediate_assume
                         ? "assume"
                       : statement.id() == ID_verilog_assume_property ? "assume"
                       : statement.id() == ID_verilog_smv_assume      ? "assume"
                                                                      : "";

    assertion_counter++;
    base_name = kind + '.' + std::to_string(assertion_counter);
  }

  // We produce a full hierarchical identifier for the SystemVerilog immediate
  // and concurrent assertion statements.
  // We produce a separate name space for the SMV assertions/assumptions.
  auto full_identifier =
    statement.id() == ID_verilog_smv_assert ||
        statement.id() == ID_verilog_smv_assume
      ? id2string(module_instance) + ".property." + id2string(base_name)
      : hierarchical_identifier(base_name);

  if(symbol_table.symbols.find(full_identifier) != symbol_table.symbols.end())
  {
    throw errort().with_location(statement.source_location())
      << "property identifier `" << base_name << "' already used";
  }

  statement.identifier(full_identifier);

  symbolt symbol{full_identifier, bool_typet{}, mode};

  symbol.module = verilog_root_module_identifier();
  symbol.value = nil_exprt{}; // set by synthesis
  symbol.base_name = base_name;
  symbol.is_property = true;
  symbol.location = statement.find_source_location();
  symbol.pretty_name = strip_verilog_root_prefix(full_identifier);

  symbolt *new_symbol;
  symbol_table.move(symbol, new_symbol);
}

/*******************************************************************\

Function: verilog_typecheckt::convert_assume

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_assume(verilog_assume_statementt &statement)
{
  exprt &cond = statement.condition();

  convert_expr(cond);
  make_boolean(cond);
}

/*******************************************************************\

Function: verilog_typecheckt::convert_case

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_case(verilog_case_statement_baset &statement)
{
  if(statement.operands().size() < 1)
  {
    throw errort().with_location(statement.source_location())
      << "case statement expected to have at least one operand";
  }

  exprt &case_operand = statement.case_operand();

  convert_expr(case_operand);

  // Per 1800-2017 12.5, the bit length of all expressions in
  // a case statement shall be the maximum of all of them.
  // First pass: typecheck all case item values and find the
  // maximum type.
  typet max_t = case_operand.type();

  for(auto op_it = std::next(statement.operands().begin());
      op_it != statement.operands().end();
      ++op_it)
  {
    verilog_case_itemt &e = to_verilog_case_item(*op_it);

    auto &values = e.case_value();
    if(values.id() != ID_default)
    {
      for(auto &op : values.operands())
      {
        convert_expr(op);
        max_t = max_type(max_t, op.type());
      }
    }

    convert_statement(e.case_statement());
  }

  // Second pass: propagate the maximum type to the case operand
  // and all case item values.
  downwards_type_propagation(case_operand, max_t);

  for(auto op_it = std::next(statement.operands().begin());
      op_it != statement.operands().end();
      ++op_it)
  {
    verilog_case_itemt &e = to_verilog_case_item(*op_it);

    auto &values = e.case_value();
    if(values.id() != ID_default)
    {
      for(auto &op : values.operands())
        downwards_type_propagation(op, max_t);
    }
  }
}

/*******************************************************************\

Function: verilog_typecheckt::convert_if

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_if(verilog_ift &statement)
{
  exprt &condition = statement.cond();

  convert_expr(condition);
  make_boolean(condition);

  convert_statement(statement.then_case());

  if(statement.has_else_case())
    convert_statement(statement.else_case());
}

/*******************************************************************\

Function: verilog_typecheckt::convert_event_guard

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_event_guard(
  verilog_event_guardt &statement)
{
  if(statement.operands().size()!=2)
  {
    throw errort().with_location(statement.source_location())
      << "event_guard expected to have two operands";
  }

  exprt &guard=statement.guard();

  convert_expr(guard);
  make_boolean(guard);

  convert_statement(statement.body());
}

/*******************************************************************\

Function: verilog_typecheckt::convert_delay

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_delay(verilog_delayt &statement)
{
  if(statement.operands().size()!=2)
  {
    throw errort().with_location(statement.source_location())
      << "delay expected to have two operands";
  }

  convert_statement(statement.body());
}

/*******************************************************************\

Function: verilog_typecheckt::convert_for

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_for(verilog_fort &statement)
{
  if(statement.operands().size()!=4)
  {
    throw errort().with_location(statement.source_location())
      << "for expected to have four operands";
  }

  if(statement.has_scope())
    enter_named_block(statement.block_id());

  for(auto &init : statement.initialization())
    convert_statement(init);

  exprt &condition=statement.condition();
  convert_expr(condition);
  make_boolean(condition);

  convert_statement(statement.inc_statement());
  convert_statement(statement.body());

  if(statement.has_scope())
    named_blocks.pop_back();
}

/*******************************************************************\

Function: verilog_typecheckt::convert_return

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_return(verilog_returnt &return_statement)
{
  if(function_or_task_name.empty())
  {
    throw errort().with_location(return_statement.source_location())
      << "return statement outside of function or task";
  }

  // look up the task/function symbol
  auto &tf_symbol = ns.lookup(function_or_task_name);
  auto &return_type = to_code_type(tf_symbol.type).return_type();

  // ID_empty is used for tasks
  if(return_type.id() == ID_verilog_void || return_type.id() == ID_empty)
  {
    if(return_statement.has_value())
    {
      throw errort().with_location(return_statement.source_location())
        << "must not return value";
    }
  }
  else
  {
    if(!return_statement.has_value())
    {
      throw errort().with_location(return_statement.source_location())
        << "must return value";
    }

    convert_expr(return_statement.value());

    // returns are an "assignment-like context" (1800-2017 10.8)
    assignment_conversion(return_statement.value(), return_type);
  }
}

/*******************************************************************\

Function: verilog_typecheckt::convert_prepostincdec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_prepostincdec(verilog_statementt &statement)
{
  if(statement.operands().size()!=1)
  {
    throw errort().with_location(statement.source_location())
      << statement.id() << " expected to have one operand";
  }

  convert_expr(to_unary_expr(statement).op());
}

/*******************************************************************\

Function: verilog_typecheckt::convert_while

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_while(
  verilog_whilet &statement)
{
  if(statement.operands().size()!=2)
  {
    throw errort().with_location(statement.source_location())
      << "while expected to have two operands";
  }

  exprt &condition=statement.condition();
  convert_expr(condition);
  make_boolean(condition);

  convert_statement(statement.body());
}

/*******************************************************************\

Function: verilog_typecheckt::convert_do_while

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_do_while(verilog_do_whilet &statement)
{
  exprt &condition = statement.condition();
  convert_expr(condition);
  make_boolean(condition);

  convert_statement(statement.body());
}

/*******************************************************************\

Function: verilog_typecheckt::convert_repeat

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_repeat(
  verilog_repeatt &statement)
{
  if(statement.operands().size()!=2)
  {
    throw errort().with_location(statement.source_location())
      << "repeat expected to have two operands";
  }

  exprt &condition=statement.condition();
  convert_expr(condition);
  make_boolean(condition);

  convert_statement(statement.body());
}

/*******************************************************************\

Function: verilog_typecheckt::convert_forever

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_forever(
  verilog_forevert &statement)
{
  if(statement.operands().size()!=1)
  {
    throw errort().with_location(statement.source_location())
      << "forever expected to have one operand";
  }

  convert_statement(statement.body());
}

/*******************************************************************\

Function: verilog_typecheckt::convert_statement

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_statement(
  verilog_statementt &statement)
{
  if(statement.id()==ID_block)
    convert_block(to_verilog_block(statement));
  else if(
    statement.id() == ID_verilog_case || statement.id() == ID_verilog_casex ||
    statement.id() == ID_verilog_casez)
  {
    convert_case(to_verilog_case_statement_base(statement));
  }
  else if(
    statement.id() == ID_verilog_blocking_assign ||
    statement.id() == ID_verilog_blocking_assign_plus ||
    statement.id() == ID_verilog_blocking_assign_minus ||
    statement.id() == ID_verilog_blocking_assign_mult ||
    statement.id() == ID_verilog_blocking_assign_div ||
    statement.id() == ID_verilog_blocking_assign_mod ||
    statement.id() == ID_verilog_blocking_assign_bitand ||
    statement.id() == ID_verilog_blocking_assign_bitor ||
    statement.id() == ID_verilog_blocking_assign_bitxor ||
    statement.id() == ID_verilog_blocking_assign_lshr ||
    statement.id() == ID_verilog_blocking_assign_lshl ||
    statement.id() == ID_verilog_blocking_assign_ashr ||
    statement.id() == ID_verilog_blocking_assign_ashl)
  {
    convert_assign(to_verilog_assign(statement), true);
  }
  else if(statement.id() == ID_procedural_continuous_assign)
    convert_procedural_continuous_assign(
      to_verilog_procedural_continuous_assign(statement));
  else if(
    statement.id() == ID_verilog_immediate_assert ||
    statement.id() == ID_verilog_assert_property ||
    statement.id() == ID_verilog_smv_assert ||
    statement.id() == ID_verilog_immediate_cover ||
    statement.id() == ID_verilog_cover_property ||
    statement.id() == ID_verilog_cover_sequence)
  {
    convert_assert_assume_cover(
      to_verilog_assert_assume_cover_statement(statement));
  }
  else if(statement.id() == ID_verilog_expect_property)
  {
  }
  else if(
    statement.id() == ID_verilog_immediate_assume ||
    statement.id() == ID_verilog_assume_property ||
    statement.id() == ID_verilog_restrict_property ||
    statement.id() == ID_verilog_smv_assume)
  {
    convert_assert_assume_cover(to_verilog_assume_statement(statement));
  }
  else if(statement.id() == ID_verilog_non_blocking_assign)
    convert_assign(to_verilog_assign(statement), false);
  else if(statement.id()==ID_if)
    convert_if(to_verilog_if(statement));
  else if(statement.id()==ID_event_guard)
    convert_event_guard(to_verilog_event_guard(statement));
  else if(statement.id()==ID_delay)
    convert_delay(to_verilog_delay(statement));
  else if(statement.id()==ID_for)
    convert_for(to_verilog_for(statement));
  else if(statement.id()==ID_while)
    convert_while(to_verilog_while(statement));
  else if(statement.id() == ID_dowhile)
    convert_do_while(to_verilog_do_while(statement));
  else if(statement.id()==ID_repeat)
    convert_repeat(to_verilog_repeat(statement));
  else if(statement.id()==ID_forever)
    convert_forever(to_verilog_forever(statement));
  else if(statement.id()==ID_skip)
  {
    // do nothing
  }
  else if(statement.id()==ID_preincrement ||
          statement.id()==ID_predecrement ||
          statement.id()==ID_postincrement ||
          statement.id()==ID_postdecrement)
    convert_prepostincdec(statement);
  else if(statement.id()==ID_function_call)
    convert_function_call_or_task_enable(to_verilog_function_call(statement));
  else if(statement.id()==ID_decl)
  {
    auto decl_class = to_verilog_decl(statement).get_class();
    if(decl_class == ID_function || decl_class == ID_task)
    {
    }
    else
      convert_decl(to_verilog_decl(statement));
  }
  else if(statement.id()==ID_force)
    convert_force(to_verilog_force(statement));
  else if(statement.id() == ID_verilog_label_statement)
  {
    // We stick the label on any assert/assume/conver statement
    auto &label_statement = to_verilog_label_statement(statement);
    auto &sub_statement = label_statement.statement();

    if(
      sub_statement.id() == ID_verilog_assert_property ||
      sub_statement.id() == ID_verilog_assume_property ||
      sub_statement.id() == ID_verilog_restrict_property ||
      sub_statement.id() == ID_verilog_cover_sequence ||
      sub_statement.id() == ID_verilog_cover_property)
    {
      sub_statement.set(ID_base_name, label_statement.label());
    }

    convert_statement(sub_statement);
  }
  else if(statement.id() == ID_break)
  {
  }
  else if(statement.id() == ID_continue)
  {
  }
  else if(statement.id() == ID_return)
  {
    convert_return(to_verilog_return(statement));
  }
  else if(statement.id() == ID_wait)
  {
  }
  else if(
    statement.id() == ID_verilog_event_trigger ||
    statement.id() == ID_verilog_nonblocking_event_trigger)
  {
    convert_expr(to_unary_expr(statement).op());
  }
  else if(
    statement.id() == ID_parameter_decl ||
    statement.id() == ID_local_parameter_decl)
  {
    // These have been elaborated already; nothing remains to be done.
    auto source_location = statement.source_location();
    statement = verilog_statementt{ID_skip};
    statement.add_source_location() = std::move(source_location);
  }
  else if(
    statement.id() == ID_deassign || statement.id() == ID_release ||
    statement.id() == ID_disable)
  {
    // no type-checking needed for these statements
  }
  else
  {
    throw errort().with_location(statement.source_location())
      << "unexpected statement: " << statement.id();
  }
}

/*******************************************************************\

Function: verilog_typecheckt::convert_module_item

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_module_item(
  verilog_module_itemt &module_item)
{
  if(module_item.id()==ID_specify)
  {
  }
  else if(module_item.id()==ID_decl)
  {
    auto decl_class = to_verilog_decl(module_item).get_class();

    if(decl_class == ID_function || decl_class == ID_task)
    {
      convert_function_or_task(to_verilog_function_or_task_decl(module_item));
    }
    else
      convert_decl(to_verilog_decl(module_item));
  }
  else if(module_item.id() == ID_verilog_genvar_decl)
  {
  }
  else if(module_item.id()==ID_parameter_decl ||
          module_item.id()==ID_local_parameter_decl)
  {
  }
  else if(module_item.id() == ID_parameter_override)
  {
    // done already
  }
  else if(
    module_item.id() == ID_verilog_always ||
    module_item.id() == ID_verilog_always_comb ||
    module_item.id() == ID_verilog_always_ff ||
    module_item.id() == ID_verilog_always_latch)
  {
    convert_always_base(to_verilog_always_base(module_item));
  }
  else if(
    module_item.id() == ID_verilog_assert_property ||
    module_item.id() == ID_verilog_assume_property ||
    module_item.id() == ID_verilog_restrict_property ||
    module_item.id() == ID_verilog_cover_property ||
    module_item.id() == ID_verilog_cover_sequence)
  {
    convert_assert_assume_cover(
      to_verilog_assert_assume_cover_module_item(module_item));
  }
  else if(module_item.id() == ID_verilog_assertion_item)
  {
    // an assertion statement that's at the item level
    convert_assert_assume_cover(
      to_verilog_assertion_item(module_item).statement());
  }
  else if(module_item.id()==ID_initial)
    convert_initial(to_verilog_initial(module_item));
  else if(module_item.id()==ID_continuous_assign)
    convert_continuous_assign(to_verilog_continuous_assign(module_item));
  else if(module_item.id()==ID_inst)
  {
  }
  else if(module_item.id()==ID_inst_builtin)
  {
  }
  else if(module_item.id()==ID_generate_block)
  {
    // these introduce a scope, much like a named block
    auto &generate_block = to_verilog_generate_block(module_item);
    bool is_named = generate_block.is_named();

    if(is_named)
      enter_named_block(generate_block.base_name());

    for(auto &sub_module_item : generate_block.module_items())
      convert_module_item(sub_module_item);

    if(is_named)
      named_blocks.pop_back();
  }
  else if(module_item.id() == ID_set_genvars)
  {
    auto &set_genvars = to_verilog_set_genvars(module_item);
    genvars = set_genvars.build_map();

    exprt tmp;
    tmp.swap(to_unary_expr(module_item).op());
    module_item.swap(tmp);
    convert_module_item(module_item);
  }
  else if(module_item.id() == ID_verilog_final)
  {
  }
  else if(module_item.id() == ID_verilog_let)
  {
    // done already
  }
  else if(module_item.id() == ID_verilog_empty_item)
  {
  }
  else if(module_item.id() == ID_verilog_class)
  {
    convert_class(to_verilog_class(module_item));
  }
  else if(module_item.id() == ID_verilog_smv_using)
  {
  }
  else if(module_item.id() == ID_verilog_smv_assume)
  {
  }
  else if(module_item.id() == ID_verilog_package_import)
  {
  }
  else if(module_item.id() == ID_verilog_clocking)
  {
  }
  else if(module_item.id() == ID_verilog_covergroup)
  {
  }
  else if(module_item.id() == ID_verilog_default_clocking)
  {
    exprt &cond = to_unary_expr(module_item).op();
    convert_expr(cond);
  }
  else if(module_item.id() == ID_verilog_default_disable)
  {
    exprt &cond = to_verilog_default_disable(module_item).cond();
    convert_expr(cond);
    make_boolean(cond);
  }
  else if(module_item.id() == ID_verilog_property_declaration)
  {
    convert_property_declaration(to_verilog_property_declaration(module_item));
  }
  else if(module_item.id() == ID_verilog_sequence_declaration)
  {
    convert_sequence_declaration(to_verilog_sequence_declaration(module_item));
  }
  else if(module_item.id() == ID_function_call)
  {
  }
  else if(module_item.id() == ID_verilog_timeunit)
  {
  }
  else if(module_item.id() == ID_verilog_timeprecision)
  {
  }
  else if(module_item.id() == ID_verilog_specparam_decl)
  {
  }
  else if(module_item.id() == ID_verilog_modport_declaration)
  {
  }
  else if(module_item.id() == ID_verilog_interface)
  {
    // nested interface, 1800-2017 25.3
  }
  else if(module_item.id() == ID_verilog_checker)
  {
    // A checker declared inside a module (1800-2017 17.3) is
    // typechecked separately as its own module source.
  }
  else
  {
    throw errort().with_location(module_item.source_location())
      << "unexpected module item: " << module_item.id();
  }
}

/*******************************************************************\

Function: verilog_typecheckt::preresolve_identifiers

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::preresolve_identifiers(exprt &expr)
{
  if(expr.id() == ID_verilog_identifier)
  {
    auto &identifier_expr = to_verilog_identifier_expr(expr);
    auto base_name = identifier_expr.base_name();
    auto symbol_ptr = resolve(base_name);
    if(symbol_ptr != nullptr)
    {
      identifier_expr.preresolved(symbol_ptr->name);
    }
    else
    {
      throw errort().with_location(expr.source_location())
        << "unknown identifier " << base_name;
    }
  }
  else if(expr.id() == ID_hierarchical_identifier)
  {
    // The identifier on the rhs of the '.' is a member or an
    // identifier in the scope given by the lhs; it is resolved
    // once the type of the lhs is known.
    preresolve_identifiers(to_hierarchical_identifier_expr(expr).lhs());
  }
  else if(
    expr.id() == ID_function_call &&
    to_function_call_expr(expr).is_system_function_call())
  {
    // The name of a system function, e.g., $rose, is not an
    // identifier in scope; only its arguments are.
    for(auto &argument : to_function_call_expr(expr).arguments())
      preresolve_identifiers(argument);
  }
  else
  {
    for(auto &op : expr.operands())
      preresolve_identifiers(op);
  }
}

/*******************************************************************\

Function: verilog_typecheckt::convert_property_declaration

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_property_declaration(
  verilog_property_declarationt &declaration)
{
  auto base_name = declaration.base_name();
  auto full_identifier = hierarchical_identifier(base_name);

  // 1800-2017 F.4.1
  // Typechecking of the property expression has to be delayed
  // until the instance is known, owing to untyped ports.
  declaration.type() = verilog_sva_named_property_typet{};

  // We'll annotate the scope of the identifiers.
  // Set function_or_task_name so that resolve() finds the port symbols.
  function_or_task_name = full_identifier;
  preresolve_identifiers(declaration.cond());
  function_or_task_name = "";

  // Update the symbol (already created by collect_symbols)
  symbolt &symbol = symbol_table_lookup(full_identifier);
  symbol.value = declaration;
}

/*******************************************************************\

Function: verilog_typecheckt::convert_sequence_declaration

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_sequence_declaration(
  verilog_sequence_declarationt &declaration)
{
  auto base_name = declaration.base_name();
  auto full_identifier = hierarchical_identifier(base_name);

  // 1800-2017 F.4.1
  // Typechecking of the sequence expression has to be delayed
  // until the instance is known, owing to untyped ports.
  declaration.type() = verilog_sva_named_sequence_typet{};

  // We'll annotate the scope of the identifiers.
  // Set function_or_task_name so that resolve() finds the port symbols.
  function_or_task_name = full_identifier;
  preresolve_identifiers(declaration.cond());
  function_or_task_name = "";

  // Update the symbol (already created by collect_symbols)
  symbolt &symbol = symbol_table_lookup(full_identifier);
  symbol.value = declaration;
}

/*******************************************************************\

Function: verilog_typecheckt::convert_statements

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::convert_statements(
  verilog_module_exprt &verilog_module_expr)
{
  // typecheck the new module items
  for(auto &item : verilog_module_expr.module_items())
    convert_module_item(item);
}

/*******************************************************************\

Function: verilog_typecheckt::implicit_wire

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_typecheckt::implicit_wire(
  const irep_idt &identifier,
  const symbolt *&symbol_ptr,
  const typet &net_type)
{
  std::string full_identifier =
    id2string(module_instance) + '.' + id2string(identifier);

  symbolt symbol;

  symbol.mode=mode;
  symbol.module = verilog_root_module_identifier();
  symbol.value.make_nil();
  symbol.base_name=identifier;
  symbol.name=full_identifier;
  symbol.type = net_type;
  symbol.pretty_name = strip_verilog_root_prefix(full_identifier);

  symbolt *new_symbol;
  symbol_table.move(symbol, new_symbol);
  symbol_ptr=new_symbol;

  return false;
}

/*******************************************************************\

Function: verilog_typecheckt::typecheck_design_element

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::typecheck_design_element(
  const verilog_module_sourcet &module_source,
  symbolt &symbol,
  irep_idt new_module_instance)
{
  module_identifier = symbol.name;
  module_instance = new_module_instance;

  // Elaborate the named constants (parameters, enums),
  // generate constructs, and add the symbols to the symbol table.
  // This instantiates the interfaces under the interface ports.
  auto verilog_module_expr = elaborate(module_source);

  // instantiate and parameterize submodules, interfaces, etc.
  process_design_element_instantiations(verilog_module_expr);

  // Create symbols for the functions, tasks, registers/variables and wires.
  for(auto &module_item : verilog_module_expr.module_items())
    interface_module_item(module_item);

  // Check the module interface
  check_module_ports(module_source);

  // Now typecheck the generated statements.
  convert_statements(verilog_module_expr);

  // store the module expression in symbol.value
  symbol.value = std::move(verilog_module_expr);

  module_identifier = irep_idt{};
}

/*******************************************************************\

Function: verilog_typecheckt::typecheck_decl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::typecheck_decl(const verilog_declt &decl)
{
  auto decl_class = decl.get_class();

  if(decl_class == ID_function || decl_class == ID_task)
  {
    auto &tf_decl = to_verilog_function_or_task_decl(decl);
    collect_symbols(tf_decl);

    // copy
    auto tf_decl_copy = tf_decl;
    convert_function_or_task(tf_decl_copy);
  }
  else
  {
    // Typedefs, nets, and variables (including compilation-unit scoped
    // ones). collect_symbols creates the symbols; elaborate_symbol_rec
    // elaborates any types/values that are still pending.
    collect_symbols(decl);

    for(auto identifier : symbols_added)
      elaborate_symbol_rec(identifier);
  }
}

/*******************************************************************\

Function: verilog_typecheckt::typecheck_parameter_decl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::typecheck_parameter_decl(
  const verilog_module_itemt &parameter_decl)
{
  PRECONDITION(
    parameter_decl.id() == ID_parameter_decl ||
    parameter_decl.id() == ID_local_parameter_decl);

  collect_symbols(parameter_decl);

  for(auto identifier : symbols_added)
    elaborate_symbol_rec(identifier);
}

/*******************************************************************\

Function: verilog_typecheckt::typecheck_property_declaration

  Inputs:

 Outputs:

 Purpose: Elaborate a property declared at compilation-unit ($unit)
          scope (1800-2017 3.12.1), so that it can be instantiated
          from modules just like a $unit-scoped function or task.

\*******************************************************************/

void verilog_typecheckt::typecheck_property_declaration(
  const verilog_property_declarationt &declaration)
{
  // collect_symbols creates the named-property symbol (and its port
  // symbols) in the current -- here, compilation-unit -- scope.
  collect_symbols(declaration);

  // convert_property_declaration pre-resolves the identifiers in the
  // property body and stores the declaration as the symbol value.
  auto declaration_copy = declaration;
  convert_property_declaration(declaration_copy);
}

/*******************************************************************\

Function: verilog_typecheckt::typecheck_class

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::typecheck_class(const verilog_classt &class_decl)
{
  auto class_copy = class_decl;

  collect_symbols(class_copy);

  for(auto identifier : symbols_added)
    elaborate_symbol_rec(identifier);

  convert_class(class_copy);
}

/*******************************************************************\

Function: copy_module_source

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

symbolt &copy_module_source(
  const verilog_parse_treet::itemt module_item,
  const irep_idt &module_identifier,
  symbol_table_baset &symbol_table)
{
  auto &verilog_module_source = to_verilog_module_source(module_item);

  // create the symbol
  irep_idt base_name = verilog_module_source.base_name();

  symbolt symbol{
    id2string(module_identifier) + "$source",
    typet{ID_module_source},
    ID_Verilog};

  symbol.base_name = base_name;
  symbol.pretty_name = base_name;
  symbol.module=symbol.name;
  symbol.location = verilog_module_source.source_location();

  symbol.type.add(ID_module_source) = verilog_module_source;

  // put symbol in symbol_table

  symbolt *new_symbol;

  if(symbol_table.move(symbol, new_symbol))
  {
    throw ebmc_errort{}
        .with_location(verilog_module_source.source_location())
        .with_exit_code(2)
      << "duplicate definition of "
      << (module_item.id() == ID_verilog_interface ? "interface" : "module")
      << " " << symbol.base_name;
  }

  return *new_symbol;
}

/*******************************************************************\

Function: verilog_typecheck

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_typecheck(
  symbol_table_baset &symbol_table,
  const irep_idt &module_identifier,
  verilog_standardt standard,
  bool warn_implicit_nets,
  message_handlert &message_handler)
{
  // find module source symbol
  symbol_tablet::symbolst::const_iterator it =
    symbol_table.symbols.find(id2string(module_identifier) + "$source");

  PRECONDITION(it != symbol_table.symbols.end());

  const symbolt &source_symbol = it->second;

  PRECONDITION(
    symbol_table.symbols.find(module_identifier) == symbol_table.symbols.end());

  const auto &module_source =
    to_verilog_module_source(source_symbol.type.find(ID_module_source));

  // copy the symbol
  symbolt symbol{source_symbol};

  symbol.name = module_identifier;
  symbol.module = module_identifier;
  symbol.type = typet{ID_module};

  // put symbol in symbol_table
  symbolt *new_symbol;

  bool move_result = symbol_table.move(symbol, new_symbol);
  CHECK_RETURN(!move_result);

  const auto instance_identifier =
    "Verilog::$root." + id2string(source_symbol.base_name);

  // Copy the module source and apply any bind directives
  // (1800-2017 23.11). Packages have a separate name space
  // and cannot be bind targets.
  auto module_source_copy = module_source;

  if(!has_prefix(id2string(module_identifier), "Verilog::package::"))
  {
    apply_bind_directives(
      module_source_copy,
      source_symbol.base_name,
      instance_identifier,
      symbol_table);
  }

  verilog_typecheckt verilog_typecheck(
    standard, warn_implicit_nets, symbol_table, message_handler);

  try
  {
    verilog_typecheck.typecheck_design_element(
      module_source_copy, *new_symbol, instance_identifier);
  }

  catch(const typecheckt::errort &e)
  {
    if(!e.what().empty())
    {
      verilog_typecheck.error().source_location = e.source_location();
      verilog_typecheck.error() << e.what() << messaget::eom;
    }

    return true;
  }

  return false;
}
