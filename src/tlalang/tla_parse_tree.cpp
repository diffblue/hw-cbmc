/*******************************************************************\

Module: TLA+ Parse Tree

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Parse Tree

#include "tla_parse_tree.h"

#include <ostream>

static const char *kind_name(tla_nodet::kindt kind)
{
  using kindt = tla_nodet::kindt;
  switch(kind)
  {
  case kindt::IDENT:
    return "ident";
  case kindt::NUMBER:
    return "number";
  case kindt::STRING:
    return "string";
  case kindt::AT:
    return "at";
  case kindt::INFIX:
    return "infix";
  case kindt::PREFIX:
    return "prefix";
  case kindt::POSTFIX:
    return "postfix";
  case kindt::BULLETS:
    return "bullets";
  case kindt::SET_ENUM:
    return "set-enum";
  case kindt::SET_FILTER:
    return "set-filter";
  case kindt::SET_MAP:
    return "set-map";
  case kindt::BOUND:
    return "bound";
  case kindt::FUN_CONSTR:
    return "function";
  case kindt::FUN_SET:
    return "function-set";
  case kindt::RECORD:
    return "record";
  case kindt::RECORD_SET:
    return "record-set";
  case kindt::FIELD:
    return "field";
  case kindt::EXCEPT:
    return "except";
  case kindt::EXCEPT_UPDATE:
    return "update";
  case kindt::EXCEPT_INDEX:
    return "index";
  case kindt::EXCEPT_FIELD:
    return "dot";
  case kindt::ACTION_BOX:
    return "action-box";
  case kindt::ACTION_ANGLE:
    return "action-angle";
  case kindt::TUPLE:
    return "tuple";
  case kindt::IF:
    return "if";
  case kindt::CASE:
    return "case";
  case kindt::CASE_ARM:
    return "arm";
  case kindt::CASE_OTHER:
    return "other";
  case kindt::LET:
    return "let";
  case kindt::QUANT:
    return "quant";
  case kindt::CHOOSE:
    return "choose";
  case kindt::FUN_APPLY:
    return "apply";
  case kindt::FIELD_ACCESS:
    return "field-access";
  case kindt::FAIRNESS:
    return "fairness";
  case kindt::INSTANCE_REF:
    return "instance-ref";
  case kindt::LAMBDA:
    return "lambda";
  }

  return "?";
}

static void output_string(std::ostream &out, const std::string &s)
{
  out << '"';
  for(char ch : s)
  {
    if(ch == '"' || ch == '\\')
      out << '\\' << ch;
    else if(ch == '\n')
      out << "\\n";
    else if(ch == '\t')
      out << "\\t";
    else
      out << ch;
  }
  out << '"';
}

void tla_nodet::output(std::ostream &out) const
{
  if(kind == kindt::IDENT && operands.empty())
  {
    out << text;
    return;
  }

  if(kind == kindt::NUMBER)
  {
    out << text;
    return;
  }

  if(kind == kindt::STRING)
  {
    output_string(out, text);
    return;
  }

  out << '(' << kind_name(kind);

  if(!text.empty())
    out << ' ' << text;

  for(const auto &d : definitions)
  {
    out << ' ';
    d.output(out);
  }

  for(const auto &op : operands)
  {
    out << ' ';
    op.output(out);
  }

  out << ')';
}

void tla_definitiont::output(std::ostream &out) const
{
  out << "(def " << name;

  if(is_local)
    out << " local";

  if(!parameters.empty())
  {
    out << " (";
    bool first = true;
    for(const auto &p : parameters)
    {
      if(!first)
        out << ' ';
      first = false;
      out << p;
    }
    out << ')';
  }

  for(const auto &b : bounds)
  {
    out << ' ';
    b.output(out);
  }

  out << ' ';
  body_expr().output(out);
  out << ')';
}

void tla_modulet::output(std::ostream &out) const
{
  out << "MODULE " << name << '\n';

  for(const auto &e : extends)
    out << "  EXTENDS " << e << '\n';

  auto output_substitutions =
    [&out](const std::vector<std::pair<std::string, tla_nodet>> &substitutions)
  {
    for(const auto &s : substitutions)
    {
      out << " (" << s.first << " <- ";
      s.second.output(out);
      out << ')';
    }
  };

  for(const auto &i : instances)
  {
    out << "  INSTANCE " << i.module << (i.is_local ? " (local)" : "");
    output_substitutions(i.substitutions);
    out << '\n';
  }

  for(const auto &i : named_instances)
  {
    out << "  " << i.name << " == INSTANCE " << i.instance_module;
    output_substitutions(i.instance_substitutions);
    out << '\n';
  }

  for(const auto &c : constants)
    out << "  CONSTANT " << c.name << '\n';

  for(const auto &v : variables)
  {
    out << "  VARIABLE " << v.name;
    if(!v.type_annotation.empty())
      out << " @type: " << v.type_annotation;
    out << '\n';
  }

  for(const auto &a : assumptions)
  {
    out << "  ASSUME ";
    if(!a.name.empty())
      out << a.name << " == ";
    a.expr.front().output(out);
    out << '\n';
  }

  for(const auto &d : definitions)
  {
    out << "  ";
    d.output(out);
    out << '\n';
  }
}

void tla_parse_treet::output(std::ostream &out) const
{
  for(const auto &m : modules)
    m.output(out);
}

source_locationt
tla_location(const std::string &file, unsigned line, unsigned column)
{
  source_locationt location;
  location.set_file(file);
  location.set_line(line);
  location.set_column(column);
  return location;
}
