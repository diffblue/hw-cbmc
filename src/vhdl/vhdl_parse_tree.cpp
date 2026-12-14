/*******************************************************************\

Module: VHDL Parser

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "vhdl_parse_tree.h"

#include <util/std_expr.h>

#include "vhdl_expr.h"

#include <algorithm>
#include <ostream>

/*******************************************************************\

Function: show_declarations

  Inputs:

 Outputs:

 Purpose: Show an outline of a list of declarations: the kind of the
          declaration and the names declared.

\*******************************************************************/

static void show_declarations(
  const irept::subt &declarations,
  const std::string &indent,
  std::ostream &out)
{
  for(auto &declaration : declarations)
  {
    out << indent;

    if(declaration.id() == ID_signal)
      out << "SIGNAL";
    else if(declaration.id() == ID_constant)
      out << "CONSTANT";
    else if(declaration.id() == ID_vhdl_variable)
      out << "VARIABLE";
    else if(declaration.id() == ID_vhdl_type_decl)
      out << "TYPE";
    else if(declaration.id() == ID_vhdl_subtype_decl)
      out << "SUBTYPE";
    else if(declaration.id() == ID_component)
      out << "COMPONENT";
    else if(declaration.id() == ID_vhdl_function)
      out << "FUNCTION";
    else if(declaration.id() == ID_vhdl_procedure)
      out << "PROCEDURE";
    else if(declaration.id() == ID_alias)
      out << "ALIAS";
    else
      out << declaration.id();

    // the names of objects are in the declarators, others in ID_name
    if(
      declaration.id() == ID_signal || declaration.id() == ID_constant ||
      declaration.id() == ID_vhdl_variable)
    {
      bool first = true;
      for(auto &declarator :
          to_vhdl_object_declaration(declaration).declarators())
      {
        out << (first ? " " : ", ")
            << vhdl_parse_treet::itemt::pretty_name(declarator);
        first = false;
      }
    }
    else if(declaration.find(ID_name).is_not_nil())
      out << ' '
          << vhdl_parse_treet::itemt::pretty_name(declaration.find(ID_name));

    out << '\n';
  }
}

static void show_statements(
  const exprt::operandst &,
  const std::string &indent,
  std::ostream &out);

/*******************************************************************\

Function: show_generate_body

  Inputs:

 Outputs:

 Purpose: Show the declarations and the statements of the body of a
          generate statement

\*******************************************************************/

static void show_generate_body(
  const vhdl_generate_bodyt &body,
  const std::string &indent,
  std::ostream &out)
{
  show_declarations(body.declarations().get_sub(), indent, out);
  show_statements(body.statements(), indent, out);
}

/*******************************************************************\

Function: show_statements

  Inputs:

 Outputs:

 Purpose: Show an outline of a list of concurrent statements: the label,
          the kind of the statement, and the bodies of generate
          statements

\*******************************************************************/

static void show_statements(
  const exprt::operandst &statements,
  const std::string &indent,
  std::ostream &out)
{
  for(auto &statement_expr : statements)
  {
    auto &statement = to_vhdl_statement(statement_expr);
    out << indent;

    if(statement.has_label())
      out << statement.label() << ": ";

    if(statement.id() == ID_process)
      out << "PROCESS\n";
    else if(statement.id() == ID_assert)
      out << "ASSERT\n";
    else if(statement.id() == ID_vhdl_signal_assign)
    {
      out << "ASSIGN";
      auto &target = to_vhdl_signal_assign(statement).target();
      if(target.id() == ID_symbol)
        out << ' ' << vhdl_parse_treet::itemt::pretty_name(target);
      out << '\n';
    }
    else if(statement.id() == ID_vhdl_selected_assign)
      out << "SELECTED ASSIGN\n";
    else if(statement.id() == ID_inst)
      out << "INSTANCE\n";
    else if(statement.id() == ID_function_call)
      out << "PROCEDURE CALL\n";
    else if(statement.id() == ID_vhdl_generate_for)
    {
      auto &for_generate = to_vhdl_for_generate(statement);
      out << "FOR " << for_generate.loop_variable().get_identifier()
          << " GENERATE\n";
      show_generate_body(for_generate.body(), indent + "  ", out);
    }
    else if(statement.id() == ID_vhdl_generate_if)
    {
      out << "IF GENERATE\n";
      bool first = true;
      for(auto &alternative_expr :
          to_vhdl_if_generate(statement).alternatives())
      {
        auto &alternative = to_vhdl_generate_alternative(alternative_expr);
        out << indent << "  ";
        if(alternative.has_label())
          out << alternative.label() << ": ";
        out << (first                         ? "IF"
                : alternative.has_condition() ? "ELSIF"
                                              : "ELSE")
            << '\n';
        first = false;
        show_generate_body(alternative.body(), indent + "    ", out);
      }
    }
    else if(statement.id() == ID_vhdl_generate_case)
    {
      out << "CASE GENERATE\n";
      for(auto &alternative_irep :
          to_vhdl_case_generate(statement).alternatives())
      {
        auto &alternative = to_vhdl_generate_alternative(alternative_irep);
        out << indent << "  ";
        if(alternative.has_label())
          out << alternative.label() << ": ";
        out << "WHEN\n";
        show_generate_body(alternative.body(), indent + "    ", out);
      }
    }
    else
      out << statement.id() << '\n';
  }
}

/*******************************************************************\

Function: vhdl_parse_treet::show

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void vhdl_parse_treet::show(std::ostream &out) const
{
  for(itemst::const_iterator it = items.begin(); it != items.end(); it++)
    it->show(out);
}

/*******************************************************************\

Function: vhdl_parse_treet::itemt::show

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void vhdl_parse_treet::itemt::show(std::ostream &out) const
{
  irep_idt type = get_item_type();

  if(type == "architecture")
  {
    out << "ARCHITECTURE " << pretty_name(get_name()) << " OF "
        << pretty_name(find(ID_entity));
    out << '\n';
    show_declarations(find(ID_decl).get_sub(), "  ", out);
    show_statements(
      static_cast<const exprt &>(find(ID_body)).operands(), "  ", out);
  }
  else if(type == "entity")
  {
    out << "ENTITY " << pretty_name(get_name());
    out << '\n';
  }
  else if(type == "use")
  {
    out << "USE ";
    out << '\n';
  }
  else if(type == "library")
  {
    out << "LIBRARY ";
    out << '\n';
  }
  else if(type == "package")
  {
    out << "PACKAGE " << pretty_name(get_name());
    out << '\n';
  }
  else if(type == "package_body")
  {
    out << "PACKAGE BODY " << pretty_name(get_name());
    out << '\n';
  }
  else
    DATA_INVARIANT(false, "unknown item type");
}

/*******************************************************************\

Function: vhdl_parse_treet::itemt::pretty_name

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string vhdl_parse_treet::itemt::pretty_name(const irept &name)
{
  if(name.id() == ID_symbol)
    return name.get_string(ID_identifier);
  else
    return "?";
}

/*******************************************************************\

Function: vhdl_parse_treet::itemt::to_lower

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

irep_idt vhdl_parse_treet::itemt::to_lower(const irep_idt &src)
{
  std::string data = id2string(src);

  // extended identifiers, \...\, are case sensitive (IEEE 1076-2008 15.4.3)
  if(!data.empty() && data[0] == '\\')
    return src;

  std::transform(data.begin(), data.end(), data.begin(), ::tolower);
  return data;
}
