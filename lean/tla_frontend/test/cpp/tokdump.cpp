// Dumps the tokens of the C++ TLA+ scanner, for comparison with the Lean
// scanner (tlafe --tokens).  One line per token:
//   KIND<TAB>line<TAB>column<TAB>text<TAB>annotation
// with \ \t \n escaped; errors as "ERROR<TAB>line<TAB>column<TAB>exit<TAB>message".
#include <ebmc/ebmc_error.h>
#include <tlalang/tla_scanner.h>

#include <fstream>
#include <iostream>
#include <sstream>

static std::string esc(const std::string &s)
{
  std::string r;
  for(char c : s)
    if(c == '\\')
      r += "\\\\";
    else if(c == '\t')
      r += "\\t";
    else if(c == '\n')
      r += "\\n";
    else
      r += c;
  return r;
}

static const char *kind(tla_tokent::kindt k)
{
  using K = tla_tokent::kindt;
  switch(k)
  {
  case K::IDENT:
    return "IDENT";
  case K::KEYWORD:
    return "KEYWORD";
  case K::NUMBER:
    return "NUMBER";
  case K::STRING:
    return "STRING";
  case K::OP:
    return "OP";
  case K::DASHES:
    return "DASHES";
  case K::MODULE_END:
    return "MODULE_END";
  case K::PROOF_STEP:
    return "PROOF_STEP";
  case K::END_OF_FILE:
    return "END_OF_FILE";
  }
  return "?";
}

int main(int argc, char **argv)
{
  bool expr = argc > 2 && std::string(argv[1]) == "--expression";
  const char *file = argv[expr ? 2 : 1];
  std::ifstream in(file, std::ios::binary);
  std::stringstream b;
  b << in.rdbuf();
  try
  {
    auto toks =
      expr ? tla_scan_expression(b.str(), file, 1, 1) : tla_scan(b.str(), file);
    for(const auto &t : toks)
      std::cout << kind(t.kind) << '\t' << t.line << '\t' << t.column << '\t'
                << esc(t.text) << '\t' << esc(t.annotation) << '\n';
  }
  catch(const ebmc_errort &e)
  {
    std::cout << "ERROR\t" << e.location().get_line() << '\t'
              << e.location().get_column() << '\t' << e.exit_code().value_or(0)
              << '\t' << esc(e.what()) << '\n';
  }
  return 0;
}
