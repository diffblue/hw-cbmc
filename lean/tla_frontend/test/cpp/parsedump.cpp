// Dumps the parse tree of the C++ TLA+ parser WITH locations, for comparison
// with the Lean parser (tlafe --show-parse-locations).  Like --show-parse,
// but every node is printed as  (kind@L:C[p] text defs... operands...)  --
// also identifiers, numbers and strings -- where [p] is "p" if the node was
// parenthesized; definitions as (def@L:C name ...), declarations, assumptions
// and instances with @L:C after the keyword.
#include <ebmc/ebmc_error.h>
#include <tlalang/tla_parse_tree.h>
#include <tlalang/tla_parser.h>

#include <fstream>
#include <iostream>
#include <sstream>

static std::string esc(const std::string &s)
{
  std::string r = "\"";
  for(char c : s)
    if(c == '"' || c == '\\')
    {
      r += '\\';
      r += c;
    }
    else if(c == '\n')
      r += "\\n";
    else if(c == '\t')
      r += "\\t";
    else
      r += c;
  return r + "\"";
}

static std::string kind_name(tla_nodet::kindt k)
{
  static const char *n[] = {
    "ident",      "number",     "string",       "at",           "infix",
    "prefix",     "postfix",    "bullets",      "set-enum",     "set-filter",
    "set-map",    "bound",      "function",     "function-set", "record",
    "record-set", "field",      "except",       "update",       "index",
    "dot",        "action-box", "action-angle", "tuple",        "if",
    "case",       "arm",        "other",        "let",          "quant",
    "choose",     "apply",      "field-access", "fairness",     "instance-ref",
    "lambda"};
  return n[int(k)];
}

static void out_def(std::ostream &o, const tla_definitiont &d);

static void out_node(std::ostream &o, const tla_nodet &n)
{
  o << '(' << kind_name(n.kind) << '@' << n.line << ':' << n.column
    << (n.parenthesized ? "p" : "");
  if(!n.text.empty())
    o << ' ' << (n.kind == tla_nodet::kindt::STRING ? esc(n.text) : n.text);
  for(const auto &d : n.definitions)
  {
    o << ' ';
    out_def(o, d);
  }
  for(const auto &x : n.operands)
  {
    o << ' ';
    out_node(o, x);
  }
  o << ')';
}

static void out_subst(
  std::ostream &o,
  const std::vector<std::pair<std::string, tla_nodet>> &s)
{
  for(const auto &x : s)
  {
    o << " (" << x.first << " <- ";
    out_node(o, x.second);
    o << ')';
  }
}

static void out_def(std::ostream &o, const tla_definitiont &d)
{
  o << "(def@" << d.line << ':' << d.column << ' ' << int(d.kind) << ' '
    << d.name;
  if(d.is_local)
    o << " local";
  o << " (";
  for(std::size_t i = 0; i < d.parameters.size(); i++)
    o << (i ? " " : "") << d.parameters[i];
  o << ')';
  for(const auto &b : d.bounds)
  {
    o << ' ';
    out_node(o, b);
  }
  for(const auto &b : d.body)
  {
    o << ' ';
    out_node(o, b);
  }
  if(d.kind == tla_definitiont::kindt::INSTANCE)
  {
    o << " INSTANCE " << d.instance_module;
    out_subst(o, d.instance_substitutions);
  }
  o << ')';
}

int main(int argc, char **argv)
{
  std::ifstream in(argv[1], std::ios::binary);
  std::stringstream b;
  b << in.rdbuf();
  try
  {
    auto m = tla_parse(b.str(), argv[1]);
    auto &o = std::cout;
    o << "MODULE@" << m.line << ' ' << m.name << '\n';
    for(const auto &e : m.extends)
      o << "  EXTENDS " << e << '\n';
    for(const auto &i : m.instances)
    {
      o << "  INSTANCE@" << i.line << ':' << i.column << ' ' << i.module
        << (i.is_local ? " (local)" : "");
      out_subst(o, i.substitutions);
      o << '\n';
    }
    for(const auto &d : m.named_instances)
    {
      o << "  ";
      out_def(o, d);
      o << '\n';
    }
    for(const auto &c : m.constants)
      o << "  CONSTANT@" << c.line << ':' << c.column << ' ' << c.name << '\n';
    for(const auto &v : m.variables)
      o << "  VARIABLE@" << v.line << ':' << v.column << ' ' << v.name << ' '
        << esc(v.type_annotation) << '\n';
    for(const auto &a : m.assumptions)
    {
      o << "  ASSUME@" << a.line << ':' << a.column << ' ' << a.name << " == ";
      out_node(o, a.expr.front());
      o << '\n';
    }
    for(const auto &d : m.definitions)
    {
      o << "  ";
      out_def(o, d);
      o << '\n';
    }
  }
  catch(const ebmc_errort &e)
  {
    std::cout << "ERROR\t" << e.location().get_line() << '\t'
              << e.location().get_column() << '\t' << e.exit_code().value_or(0)
              << '\t' << e.what() << '\n';
  }
  return 0;
}
