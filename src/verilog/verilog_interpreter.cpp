/*******************************************************************\

Module: Verilog Synthesis

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <util/ebmc_util.h>

#include "verilog_expr.h"
#include "verilog_typecheck.h"

/*******************************************************************\

Function: verilog_typecheckt::verilog_interpreter

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_typecheckt::verilog_interpreter(
  const verilog_statementt &statement)
{
  if(statement.id() == ID_verilog_blocking_assign)
  {
    const verilog_blocking_assignt &assign=
      to_verilog_blocking_assign(statement);

    exprt rhs = elaborate_constant_expression(assign.rhs());
    if(!rhs.is_constant())
    {
      throw errort().with_location(assign.rhs().source_location())
        << "right-hand side of assignment is not constant";
    }

    if(assign.lhs().id()==ID_symbol)
    {
      const irep_idt &identifier = to_symbol_expr(assign.lhs()).identifier();
      vars[identifier]=rhs;

#if 0
      status() << "ASSIGN " << identifier << " <- " << to_string(rhs) << eom;
#endif
    }
  }
  else if(statement.id()==ID_block)
  {
    for(const auto & s : statement.operands())
    {
      verilog_interpreter(to_verilog_statement(s));
      if(constant_function_returned)
        break;
    }
  }
  else if(statement.id()==ID_for)
  {
    const verilog_fort &verilog_for=to_verilog_for(statement);

    for(auto &init : verilog_for.initialization())
      verilog_interpreter(init);

    while(true)
    {
      exprt cond = elaborate_constant_expression(verilog_for.condition());

      if(cond == false)
        break;
      else if(cond == true)
      {
      }
      else
      {
        mp_integer cond_i;

        if(to_integer_non_constant(cond, cond_i))
        {
          throw errort().with_location(verilog_for.source_location())
            << "for condition is not constant: " << cond.pretty();
        }

        if(cond_i==0) break;
      }

      verilog_interpreter(verilog_for.body());
      if(constant_function_returned)
        break;
      verilog_interpreter(verilog_for.inc_statement());
    }
  }
  else if(statement.id() == ID_if)
  {
    const verilog_ift &verilog_if = to_verilog_if(statement);

    exprt cond = elaborate_constant_expression(verilog_if.cond());

    bool taken;

    if(cond == true)
      taken = true;
    else if(cond == false)
      taken = false;
    else
    {
      mp_integer cond_i;

      if(to_integer_non_constant(cond, cond_i))
      {
        throw errort().with_location(verilog_if.source_location())
          << "if condition is not constant: " << cond.pretty();
      }

      taken = (cond_i != 0);
    }

    if(taken)
      verilog_interpreter(verilog_if.then_case());
    else if(verilog_if.has_else_case())
      verilog_interpreter(verilog_if.else_case());
  }
  else if(statement.id() == ID_skip)
  {
    // null statement
  }
  else if(statement.id() == ID_decl)
  {
    // local variables, e.g., the loop variable of a for loop
    for(auto &declarator : to_verilog_decl(statement).declarators())
    {
      if(declarator.has_value())
      {
        exprt value = elaborate_constant_expression(declarator.value());
        if(!value.is_constant())
        {
          throw errort().with_location(declarator.source_location())
            << "initial value is not constant";
        }
        vars[declarator.identifier()] = value;
      }
      else
        vars[declarator.identifier()] =
          verilog_from_integer(0, declarator.type());
    }
  }
  else if(statement.id() == ID_return)
  {
    // 1800-2017 13.4.1: a return statement with a value
    // sets the return value, and ends the function.
    auto &return_statement = to_verilog_return(statement);

    if(return_statement.has_value())
    {
      exprt value = elaborate_constant_expression(return_statement.value());
      if(!value.is_constant())
      {
        throw errort().with_location(return_statement.source_location())
          << "return value is not constant";
      }
      vars[constant_function_return_identifier] = value;
    }

    constant_function_returned = true;
  }
  else
  {
    throw errort().with_location(statement.source_location())
      << "Don't know how to interpret statement `" << statement.id() << '\'';
  }
}
