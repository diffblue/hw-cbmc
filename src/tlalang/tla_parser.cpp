/*******************************************************************\

Module: TLA+ Parser

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Parser
///
/// A recursive-descent parser with precedence climbing.  Operator
/// precedences are ranges, as in Table 6 of "Specifying Systems";
/// expressions that mix operators with overlapping ranges are rejected,
/// as by SANY.  Bulleted conjunction and disjunction lists are
/// indentation sensitive: a token at or to the left of the column of
/// the bullet ends the current item.

#include "tla_parser.h"

#include <ebmc/ebmc_error.h>

#include "tla_scanner.h"

#include <map>

namespace
{
struct precedencet
{
  int low, high;
  bool associative;
};

const std::map<std::string, precedencet> &infix_operators()
{
  static const std::map<std::string, precedencet> table = {
    {"=>", {1, 1, false}},
    {"<=>", {2, 2, false}},
    {"~>", {2, 2, false}},
    {"-+->", {2, 2, false}},
    {"/\\", {3, 3, true}},
    {"\\/", {3, 3, true}},
    {"=", {5, 5, false}},
    {"#", {5, 5, false}},
    {"<", {5, 5, false}},
    {">", {5, 5, false}},
    {"<=", {5, 5, false}},
    {">=", {5, 5, false}},
    {"\\in", {5, 5, false}},
    {"\\notin", {5, 5, false}},
    {"\\subseteq", {5, 5, false}},
    {"\\subset", {5, 5, false}},
    {"\\supseteq", {5, 5, false}},
    {"\\supset", {5, 5, false}},
    {"\\prec", {5, 5, false}},
    {"\\preceq", {5, 5, false}},
    {"\\succ", {5, 5, false}},
    {"\\succeq", {5, 5, false}},
    {"\\sim", {5, 5, false}},
    {"\\simeq", {5, 5, false}},
    {"\\approx", {5, 5, false}},
    {"\\cong", {5, 5, false}},
    {"\\doteq", {5, 5, false}},
    {"\\ll", {5, 5, false}},
    {"\\gg", {5, 5, false}},
    {"\\sqsubset", {5, 5, false}},
    {"\\sqsubseteq", {5, 5, false}},
    {"\\sqsupset", {5, 5, false}},
    {"\\sqsupseteq", {5, 5, false}},
    {"\\propto", {5, 5, false}},
    {"\\asymp", {5, 5, false}},
    {"\\wr", {9, 14, false}},
    {"|-", {5, 5, false}},
    {"-|", {5, 5, false}},
    {"|=", {5, 5, false}},
    {"=|", {5, 5, false}},
    {":=", {5, 5, false}},
    {"::=", {5, 5, false}},
    {"\\cdot", {5, 14, true}},
    {"@@", {6, 6, true}},
    {":>", {7, 7, false}},
    {"<:", {7, 7, false}},
    {"\\", {8, 8, false}},
    {"\\cap", {8, 8, true}},
    {"\\cup", {8, 8, true}},
    {"\\sqcap", {9, 13, true}},
    {"\\sqcup", {9, 13, true}},
    {"\\uplus", {9, 13, true}},
    {"..", {9, 9, false}},
    {"...", {9, 9, false}},
    {"$", {9, 13, true}},
    {"$$", {9, 13, true}},
    {"??", {9, 13, true}},
    {"!!", {9, 13, false}},
    {"##", {9, 13, true}},
    {"+", {10, 10, true}},
    {"++", {10, 10, true}},
    {"(+)", {10, 10, true}},
    {"\\oplus", {10, 10, true}},
    {"%", {10, 11, false}},
    {"%%", {10, 11, true}},
    {"|", {10, 11, true}},
    {"||", {10, 11, true}},
    {"\\X", {10, 13, true}},
    {"-", {11, 11, true}},
    {"--", {11, 11, true}},
    {"(-)", {11, 11, true}},
    {"\\ominus", {11, 11, true}},
    {"*", {13, 13, true}},
    {"/", {13, 13, false}},
    {"//", {13, 13, false}},
    {"\\div", {13, 13, false}},
    {"\\circ", {13, 13, true}},
    {"(.)", {13, 13, true}},
    {"\\odot", {13, 13, true}},
    {"(/)", {13, 13, false}},
    {"\\oslash", {13, 13, false}},
    {"(\\X)", {13, 13, true}},
    {"\\otimes", {13, 13, true}},
    {"\\bigcirc", {13, 13, true}},
    {"\\bullet", {13, 13, true}},
    {"\\star", {13, 13, true}},
    {"&", {13, 13, true}},
    {"&&", {13, 13, true}},
    {"**", {13, 13, true}},
    {"^", {14, 14, false}},
    {"^^", {14, 14, false}},
  };
  return table;
}

/// operators whose chains are flattened into one n-ary node
bool is_flattened(const std::string &op)
{
  return op == "/\\" || op == "\\/" || op == "\\X";
}

class parsert
{
public:
  parsert(std::vector<tla_tokent> _tokens, const std::string &_file)
    : tokens(std::move(_tokens)), file(_file)
  {
  }

  tla_modulet parse_module();
  tla_nodet parse_standalone_expression();

protected:
  std::vector<tla_tokent> tokens;
  const std::string &file;
  std::size_t index = 0;

  /// columns of the enclosing bullets; a token at or left of the
  /// innermost column ends the current item
  std::vector<unsigned> limits;

  unsigned depth = 0;
  static constexpr unsigned max_depth = 400;

  struct depth_guardt
  {
    explicit depth_guardt(parsert &_parser) : parser(_parser)
    {
      if(++parser.depth > max_depth)
        parser.error(parser.peek(), "expression nested too deeply");
    }
    ~depth_guardt()
    {
      parser.depth--;
    }
    parsert &parser;
  };

  /// the result of parsing an expression, with the precedence range of
  /// its outermost operator, for detecting precedence conflicts
  struct resultt
  {
    tla_nodet node;
    bool has_range = false;
    int low = 0, high = 0;
    std::string op;
  };

  const tla_tokent &raw_peek(std::size_t offset = 0) const
  {
    auto i = index + offset;
    return i < tokens.size() ? tokens[i] : tokens.back();
  }

  /// the next token, or end-of-item when the column rule applies
  const tla_tokent &peek(std::size_t offset = 0) const
  {
    const auto &t = raw_peek(offset);
    if(
      !limits.empty() && t.column <= limits.back() &&
      t.kind != tla_tokent::kindt::END_OF_FILE)
    {
      static const tla_tokent end_of_item{
        tla_tokent::kindt::END_OF_FILE, "end of bulleted item", 0, 0};
      // keep the location of the real token for messages
      end_of_item_token = end_of_item;
      end_of_item_token.line = t.line;
      end_of_item_token.column = t.column;
      return end_of_item_token;
    }
    return t;
  }

  mutable tla_tokent end_of_item_token{
    tla_tokent::kindt::END_OF_FILE,
    "end of bulleted item",
    0,
    0};

  const tla_tokent &next()
  {
    const auto &t = peek();
    if(t.kind != tla_tokent::kindt::END_OF_FILE)
      index++;
    return t;
  }

  [[noreturn]] void error(const tla_tokent &t, const std::string &message)
  {
    throw ebmc_errort{}
        .with_location(tla_location(file, t.line, t.column))
        .with_exit_code(1)
      << message;
  }

  [[noreturn]] void unsupported(const tla_tokent &t, const std::string &what)
  {
    throw ebmc_errort{}
        .with_location(tla_location(file, t.line, t.column))
        .with_exit_code(2)
      << "unsupported: " << what;
  }

  [[noreturn]] void unexpected(const tla_tokent &t)
  {
    if(t.kind == tla_tokent::kindt::END_OF_FILE)
      error(t, "syntax error, unexpected " + t.text);
    error(t, "syntax error, unexpected `" + t.text + "'");
  }

  void expect_op(const char *op)
  {
    const auto &t = peek();
    if(!t.is_op(op))
    {
      if(t.kind == tla_tokent::kindt::END_OF_FILE)
        error(
          t, std::string("syntax error, expected `") + op + "', got " + t.text);
      error(
        t,
        std::string("syntax error, expected `") + op + "', got `" + t.text +
          "'");
    }
    next();
  }

  void expect_keyword(const char *kw)
  {
    const auto &t = peek();
    if(!t.is_keyword(kw))
      error(t, std::string("syntax error, expected ") + kw);
    next();
  }

  std::string expect_ident()
  {
    const auto &t = peek();
    if(t.kind != tla_tokent::kindt::IDENT)
      unexpected(t);
    next();
    return t.text;
  }

  tla_nodet node(tla_nodet::kindt kind, const tla_tokent &t, std::string text)
  {
    return tla_nodet{kind, std::move(text), t.line, t.column};
  }

  bool at_proof_step() const
  {
    // <1>, <2>3. etc.
    return raw_peek().kind == tla_tokent::kindt::PROOF_STEP;
  }

  bool at_proof_keyword() const
  {
    const auto &t = raw_peek();
    return t.is_keyword("PROOF") || t.is_keyword("BY") ||
           t.is_keyword("OBVIOUS") || t.is_keyword("OMITTED") ||
           t.is_keyword("QED") || at_proof_step();
  }

  // units
  void parse_unit(tla_modulet &);
  void parse_declarations(std::vector<tla_modulet::declarationt> &, bool);
  tla_definitiont parse_definition(bool is_local);
  static void add_definition(tla_modulet &module, tla_definitiont def)
  {
    if(def.kind == tla_definitiont::kindt::INSTANCE)
      module.named_instances.push_back(std::move(def));
    else
      module.definitions.push_back(std::move(def));
  }
  void parse_theorem();
  void parse_instance(tla_modulet &, bool is_local);
  std::vector<std::pair<std::string, tla_nodet>> parse_substitutions();

  // expressions
  tla_nodet parse_expr(int min_prec = 0)
  {
    return parse_expr_result(min_prec).node;
  }
  resultt parse_expr_result(int min_prec);
  resultt parse_prefix(int min_prec);
  tla_nodet parse_postfix(tla_nodet);
  tla_nodet parse_primary();
  tla_nodet parse_bullets();
  tla_nodet parse_braces();
  tla_nodet parse_brackets();
  tla_nodet parse_angle();
  tla_nodet parse_case();
  tla_nodet parse_let();
  tla_nodet parse_quantifier();
  tla_nodet parse_choose();
  tla_nodet parse_fairness();
  tla_nodet parse_subscript();
  std::string parse_instance_suffix();
  bool at_subscript() const;
  tla_nodet parse_action_subscript();
  tla_nodet parse_pattern();
  std::vector<tla_nodet> parse_bounds(bool allow_unbounded);
  std::vector<tla_nodet> parse_arguments();
  tla_nodet bounds_from_expressions(std::vector<tla_nodet> &, std::size_t);
};

tla_modulet parsert::parse_module()
{
  tla_modulet module;
  module.file = file;

  // ---- MODULE Name ----
  const auto &header = next();
  if(header.kind != tla_tokent::kindt::DASHES)
    unexpected(header);
  module.line = header.line;
  expect_keyword("MODULE");
  module.name = expect_ident();
  if(peek().kind != tla_tokent::kindt::DASHES)
    unexpected(peek());
  next();

  while(true)
  {
    const auto &t = peek();
    if(t.kind == tla_tokent::kindt::MODULE_END)
      break;
    if(t.kind == tla_tokent::kindt::END_OF_FILE)
      error(t, "syntax error, missing `===='");
    parse_unit(module);
  }

  return module;
}

tla_nodet parsert::parse_standalone_expression()
{
  auto result = parse_expr();
  if(peek().kind != tla_tokent::kindt::END_OF_FILE)
    unexpected(peek());
  return result;
}

void parsert::parse_unit(tla_modulet &module)
{
  const auto &t = peek();

  if(t.kind == tla_tokent::kindt::DASHES)
  {
    next();
    if(peek().is_keyword("MODULE"))
      unsupported(t, "nested modules");
    return;
  }

  if(t.kind == tla_tokent::kindt::IDENT)
  {
    add_definition(module, parse_definition(false));
    return;
  }

  if(t.kind != tla_tokent::kindt::KEYWORD)
  {
    if(t.kind == tla_tokent::kindt::OP && (t.is_op("-") || t.is_op("~")))
      unsupported(t, "prefix operator definitions");
    if(at_proof_step())
      unsupported(t, "proofs");
    unexpected(t);
  }

  const std::string &kw = t.text;

  if(kw == "EXTENDS")
  {
    next();
    module.extends.push_back(expect_ident());
    while(peek().is_op(","))
    {
      next();
      module.extends.push_back(expect_ident());
    }
  }
  else if(kw == "CONSTANT" || kw == "CONSTANTS")
  {
    next();
    parse_declarations(module.constants, true);
  }
  else if(kw == "VARIABLE" || kw == "VARIABLES")
  {
    next();
    parse_declarations(module.variables, false);
  }
  else if(kw == "ASSUME" || kw == "ASSUMPTION" || kw == "AXIOM")
  {
    next();
    tla_modulet::assumptiont a;
    a.line = t.line;
    a.column = t.column;
    a.axiom = kw == "AXIOM";
    if(raw_peek().kind == tla_tokent::kindt::IDENT && raw_peek(1).is_op("=="))
    {
      a.name = expect_ident();
      next();
    }
    a.expr.push_back(parse_expr());
    module.assumptions.push_back(std::move(a));
  }
  else if(
    kw == "THEOREM" || kw == "LEMMA" || kw == "PROPOSITION" ||
    kw == "COROLLARY")
  {
    parse_theorem();
  }
  else if(kw == "LOCAL")
  {
    next();
    if(peek().is_keyword("INSTANCE"))
      parse_instance(module, true);
    else if(peek().kind == tla_tokent::kindt::IDENT)
      add_definition(module, parse_definition(true));
    else
      unexpected(peek());
  }
  else if(kw == "INSTANCE")
    parse_instance(module, false);
  else if(kw == "RECURSIVE")
    unsupported(t, "RECURSIVE");
  else if(
    kw == "USE" || kw == "HIDE" || kw == "PROOF" || kw == "BY" ||
    kw == "OBVIOUS" || kw == "OMITTED" || kw == "QED")
  {
    unsupported(t, "proofs");
  }
  else if(kw == "MODULE")
    unsupported(t, "nested modules");
  else
    unexpected(t);
}

void parsert::parse_declarations(
  std::vector<tla_modulet::declarationt> &dest,
  bool is_constant)
{
  while(true)
  {
    const auto &t = peek();
    if(t.kind != tla_tokent::kindt::IDENT)
    {
      if(is_constant && t.kind == tla_tokent::kindt::OP && t.is_op("_"))
        unsupported(t, "operator constants");
      unexpected(t);
    }
    next();
    if(is_constant && peek().is_op("("))
      unsupported(t, "operator constants");
    if(is_constant && infix_operators().count(peek().text) != 0)
      unsupported(t, "operator constants");
    dest.push_back({t.text, t.line, t.column, t.annotation});
    if(!peek().is_op(","))
      break;
    next();
  }
}

void parsert::parse_theorem()
{
  next(); // THEOREM etc.
  if(raw_peek().kind == tla_tokent::kindt::IDENT && raw_peek(1).is_op("=="))
  {
    next();
    next();
  }
  if(peek().is_keyword("ASSUME"))
  {
    // ASSUME ... PROVE e, possibly nested; the assumptions (NEW x \in S,
    // ...) are skipped, as the statement is ignored, as by TLC
    const tla_tokent start = next();
    std::size_t depth = 1;
    while(depth != 0)
    {
      const auto &t = raw_peek();
      if(t.kind == tla_tokent::kindt::END_OF_FILE)
        error(start, "syntax error, ASSUME without PROVE");
      if(t.is_keyword("ASSUME"))
        depth++;
      else if(t.is_keyword("PROVE"))
        depth--;
      index++;
    }
  }
  // the statement is parsed, but ignored, as by TLC
  parse_expr();
  if(at_proof_keyword())
    unsupported(raw_peek(), "proofs");
}

/// Parses `WITH a <- e, b <- e` if present.  `<-` is not a token of its
/// own, since `a<-1` is `a < -1`; it is `<` and `-` next to each other.
std::vector<std::pair<std::string, tla_nodet>> parsert::parse_substitutions()
{
  std::vector<std::pair<std::string, tla_nodet>> result;
  if(!peek().is_keyword("WITH"))
    return result;
  next();
  while(true)
  {
    auto name = expect_ident();
    const auto lt = peek();
    if(!lt.is_op("<"))
      unexpected(lt);
    const auto &minus = raw_peek(1);
    if(
      !minus.is_op("-") || minus.line != lt.line ||
      minus.column != lt.column + 1)
      unexpected(lt);
    next();
    next();
    result.emplace_back(name, parse_expr());
    if(!peek().is_op(","))
      break;
    next();
  }
  return result;
}

void parsert::parse_instance(tla_modulet &module, bool is_local)
{
  const auto &t = next(); // INSTANCE
  auto name = expect_ident();
  auto substitutions = parse_substitutions();
  module.instances.push_back(
    {name, is_local, t.line, t.column, std::move(substitutions)});
}

tla_definitiont parsert::parse_definition(bool is_local)
{
  tla_definitiont def;
  def.is_local = is_local;
  const auto &name_token = peek();
  def.line = name_token.line;
  def.column = name_token.column;
  def.name = expect_ident();

  const auto &t = peek();

  if(t.is_op("=="))
  {
    // plain definition
  }
  else if(t.is_op("("))
  {
    next();
    while(true)
    {
      const auto &p = peek();
      if(p.is_op("_"))
        unsupported(p, "operator parameters");
      def.parameters.push_back(expect_ident());
      if(peek().is_op("("))
        unsupported(peek(), "operator parameters");
      if(infix_operators().count(peek().text) != 0 && peek().text != ",")
        unsupported(peek(), "operator parameters");
      if(peek().is_op(","))
      {
        next();
        continue;
      }
      expect_op(")");
      break;
    }
  }
  else if(t.is_op("["))
  {
    next();
    def.kind = tla_definitiont::kindt::FUNCTION;
    def.bounds = parse_bounds(false);
    expect_op("]");
  }
  else if(
    t.kind == tla_tokent::kindt::OP && infix_operators().count(t.text) != 0 &&
    raw_peek(1).kind == tla_tokent::kindt::IDENT && raw_peek(2).is_op("=="))
  {
    // a infix b == ...
    def.parameters.push_back(def.name);
    def.name = t.text;
    next();
    def.parameters.push_back(expect_ident());
  }
  else if(
    t.kind == tla_tokent::kindt::OP &&
    (t.is_op("^+") || t.is_op("^*") || t.is_op("^#")))
  {
    unsupported(t, "postfix operator definitions");
  }
  else
    unexpected(t);

  expect_op("==");

  if(peek().is_keyword("INSTANCE"))
  {
    if(!def.parameters.empty())
      unsupported(peek(), "INSTANCE with parameters");
    if(def.kind != tla_definitiont::kindt::OPERATOR)
      unexpected(peek());
    next();
    def.kind = tla_definitiont::kindt::INSTANCE;
    def.instance_module = expect_ident();
    def.instance_substitutions = parse_substitutions();
    return def;
  }

  def.body.push_back(parse_expr());
  return def;
}

parsert::resultt parsert::parse_expr_result(int min_prec)
{
  depth_guardt guard(*this);

  auto left = parse_prefix(min_prec);

  while(true)
  {
    const auto &t = peek();

    if(t.kind != tla_tokent::kindt::OP)
      break;

    auto it = infix_operators().find(t.text);
    if(it == infix_operators().end())
      break;

    const auto &prec = it->second;

    if(prec.low < min_prec)
      break;

    if(left.has_range && prec.low <= left.high && left.low <= prec.high)
    {
      bool same_associative = left.op == t.text && prec.associative;
      if(!same_associative)
      {
        if(
          (left.op == "/\\" || left.op == "\\/") &&
          (t.text == "/\\" || t.text == "\\/"))
        {
          error(t, "ambiguous mix of /\\ and \\/; use parentheses or bullets");
        }
        error(
          t,
          "precedence conflict between `" + left.op + "' and `" + t.text + "'");
      }
    }

    const tla_tokent op_token = t;
    next();

    auto right = parse_expr_result(prec.high + 1);

    if(
      is_flattened(op_token.text) && left.has_range &&
      left.op == op_token.text && !left.node.parenthesized &&
      left.node.kind == tla_nodet::kindt::INFIX)
    {
      left.node.operands.push_back(std::move(right.node));
    }
    else
    {
      tla_nodet n{
        tla_nodet::kindt::INFIX,
        op_token.text,
        left.node.line,
        left.node.column};
      n.operands.push_back(std::move(left.node));
      n.operands.push_back(std::move(right.node));
      left.node = std::move(n);
    }

    left.has_range = true;
    left.low = prec.low;
    left.high = prec.high;
    left.op = op_token.text;
  }

  return left;
}

parsert::resultt parsert::parse_prefix(int min_prec)
{
  depth_guardt guard(*this);

  const auto &t = peek();

  struct prefixt
  {
    const char *text;
    bool keyword;
    int low, high;
    const char *canonical;
  };

  static const prefixt prefix_ops[] = {
    {"~", false, 4, 4, "~"},
    {"-", false, 12, 12, "-."},
    {"[]", false, 4, 15, "[]"},
    {"<>", false, 4, 15, "<>"},
    {"ENABLED", true, 4, 15, "ENABLED"},
    {"UNCHANGED", true, 4, 15, "UNCHANGED"},
    {"SUBSET", true, 8, 8, "SUBSET"},
    {"UNION", true, 8, 8, "UNION"},
    {"DOMAIN", true, 9, 9, "DOMAIN"},
  };

  if(t.is_op("/\\") || t.is_op("\\/"))
    return resultt{parse_bullets()};

  for(const auto &p : prefix_ops)
  {
    if(p.keyword ? t.is_keyword(p.text) : t.is_op(p.text))
    {
      const tla_tokent op_token = t;
      next();
      auto operand = parse_expr_result(p.high + 1);
      tla_nodet n = node(tla_nodet::kindt::PREFIX, op_token, p.canonical);
      n.operands.push_back(std::move(operand.node));
      resultt result{std::move(n)};
      result.has_range = true;
      result.low = p.low;
      result.high = p.high;
      result.op = p.canonical;
      return result;
    }
  }

  if(t.kind == tla_tokent::kindt::IDENT && peek(1).is_op("::"))
  {
    // A label, which has no meaning for model checking.  The labelled
    // expression extends as far as possible.  As by SANY, removing the
    // label must not change the parse: the outermost operator of the
    // expression must bind tighter than the operator before the label,
    // i.e., the expression must also be an operand at min_prec.  SANY
    // does not check an expression whose outermost operator is \X
    // (a \X l :: b \X c is a \X (b \X c)) or that is itself labelled
    // (a * l :: m :: b + c is a * (b + c)); the label then acts as
    // parentheses.
    const tla_tokent label = t;
    next();
    next();
    const bool nested =
      peek().kind == tla_tokent::kindt::IDENT && peek(1).is_op("::");
    auto body = parse_expr_result(0);
    if(
      body.has_range && body.node.kind == tla_nodet::kindt::INFIX &&
      body.low < min_prec)
    {
      if(body.op != "\\X" && !nested)
      {
        error(
          label,
          "syntax error, removing label `" + label.text +
            "' would change the parse; use parentheses");
      }
      body.node.parenthesized = true;
      body.has_range = false;
    }
    return body;
  }

  return resultt{parse_postfix(parse_primary())};
}

tla_nodet parsert::parse_postfix(tla_nodet n)
{
  while(true)
  {
    const auto &t = peek();

    if(t.is_op("'") || t.is_op("^+") || t.is_op("^*") || t.is_op("^#"))
    {
      tla_nodet p = node(tla_nodet::kindt::POSTFIX, t, t.text);
      next();
      p.operands.push_back(std::move(n));
      n = std::move(p);
    }
    else if(t.is_op("["))
    {
      tla_nodet a = node(tla_nodet::kindt::FUN_APPLY, t, "");
      next();
      a.operands.push_back(std::move(n));
      while(true)
      {
        a.operands.push_back(parse_expr());
        if(peek().is_op(","))
        {
          next();
          continue;
        }
        expect_op("]");
        break;
      }
      n = std::move(a);
    }
    else if(t.is_op(".") && peek(1).kind == tla_tokent::kindt::IDENT)
    {
      next();
      const auto &f = next();
      tla_nodet a = node(tla_nodet::kindt::FIELD_ACCESS, f, f.text);
      a.operands.push_back(std::move(n));
      n = std::move(a);
    }
    else
      return n;
  }
}

std::vector<tla_nodet> parsert::parse_arguments()
{
  // at '('
  next();
  std::vector<tla_nodet> args;
  while(true)
  {
    if(peek().is_op("_"))
      unsupported(peek(), "operator arguments");
    if(
      peek().kind == tla_tokent::kindt::OP &&
      infix_operators().count(peek().text) != 0 &&
      (raw_peek(1).is_op(",") || raw_peek(1).is_op(")")))
    {
      unsupported(peek(), "operator arguments");
    }
    args.push_back(parse_expr());
    if(peek().is_op(","))
    {
      next();
      continue;
    }
    expect_op(")");
    break;
  }
  return args;
}

tla_nodet parsert::parse_primary()
{
  depth_guardt guard(*this);

  const tla_tokent t = peek();

  switch(t.kind)
  {
  case tla_tokent::kindt::IDENT:
  {
    next();
    tla_nodet n = node(tla_nodet::kindt::IDENT, t, t.text);
    if(peek().is_op("("))
      n.operands = parse_arguments();
    if(peek().is_op("!"))
    {
      // M!Op or M!Op(args): an identifier that names a definition of
      // an instance
      std::string name = t.text;
      while(peek().is_op("!"))
      {
        next();
        const auto &s = peek();
        if(s.kind != tla_tokent::kindt::IDENT)
          unsupported(s, "positional subexpression references");
        next();
        name += "!" + s.text;
      }
      if(!n.operands.empty())
        unsupported(t, "parameterized instance references");
      tla_nodet r = node(tla_nodet::kindt::IDENT, t, name);
      if(peek().is_op("("))
        r.operands = parse_arguments();
      return r;
    }
    return n;
  }

  case tla_tokent::kindt::NUMBER:
    next();
    if(t.text.find('.') != std::string::npos)
      unsupported(t, "real numbers");
    return node(tla_nodet::kindt::NUMBER, t, t.text);

  case tla_tokent::kindt::STRING:
    next();
    return node(tla_nodet::kindt::STRING, t, t.text);

  case tla_tokent::kindt::KEYWORD:
    if(
      t.text == "TRUE" || t.text == "FALSE" || t.text == "BOOLEAN" ||
      t.text == "STRING")
    {
      next();
      return node(tla_nodet::kindt::IDENT, t, t.text);
    }
    else if(t.text == "IF")
    {
      next();
      tla_nodet n = node(tla_nodet::kindt::IF, t, "");
      n.operands.push_back(parse_expr());
      expect_keyword("THEN");
      n.operands.push_back(parse_expr());
      expect_keyword("ELSE");
      n.operands.push_back(parse_expr());
      return n;
    }
    else if(t.text == "CASE")
      return parse_case();
    else if(t.text == "LET")
      return parse_let();
    else if(t.text == "CHOOSE")
      return parse_choose();
    else if(t.text == "WF_" || t.text == "SF_")
      return parse_fairness();
    else if(t.text == "LAMBDA")
      unsupported(t, "LAMBDA");
    else if(t.text == "INSTANCE")
      unsupported(t, "INSTANCE in expressions");
    else if(t.text == "ASSUME")
      unsupported(t, "proofs (ASSUME/PROVE)");
    unexpected(t);

  case tla_tokent::kindt::OP:
    if(t.is_op("("))
    {
      next();
      auto n = parse_expr();
      expect_op(")");
      n.parenthesized = true;
      return n;
    }
    else if(t.is_op("{"))
      return parse_braces();
    else if(t.is_op("["))
      return parse_brackets();
    else if(t.is_op("<<"))
      return parse_angle();
    else if(t.is_op("@"))
    {
      next();
      return node(tla_nodet::kindt::AT, t, "@");
    }
    else if(
      t.is_op("\\E") || t.is_op("\\A") || t.is_op("\\EE") || t.is_op("\\AA"))
    {
      return parse_quantifier();
    }
    unexpected(t);

  case tla_tokent::kindt::PROOF_STEP:
    unsupported(t, "proofs");

  case tla_tokent::kindt::DASHES:
  case tla_tokent::kindt::MODULE_END:
  case tla_tokent::kindt::END_OF_FILE:
    unexpected(t);
  }

  unexpected(t);
}

tla_nodet parsert::parse_bullets()
{
  const tla_tokent first = peek();
  tla_nodet n = node(tla_nodet::kindt::BULLETS, first, first.text);

  while(true)
  {
    next(); // the bullet
    limits.push_back(first.column);
    n.operands.push_back(parse_expr());
    limits.pop_back();
    const auto &t = peek();
    if(t.is_op(first.text.c_str()) && t.column == first.column)
      continue;
    break;
  }

  return n;
}

tla_nodet parsert::parse_pattern()
{
  const auto &t = peek();
  if(t.kind == tla_tokent::kindt::IDENT)
  {
    next();
    return node(tla_nodet::kindt::IDENT, t, t.text);
  }
  if(t.is_op("<<"))
  {
    tla_nodet tuple = node(tla_nodet::kindt::TUPLE, t, "");
    next();
    while(true)
    {
      const auto &v = peek();
      if(v.kind != tla_tokent::kindt::IDENT)
        unexpected(v);
      next();
      tuple.operands.push_back(node(tla_nodet::kindt::IDENT, v, v.text));
      if(peek().is_op(","))
      {
        next();
        continue;
      }
      expect_op(">>");
      break;
    }
    return tuple;
  }
  unexpected(t);
}

std::vector<tla_nodet> parsert::parse_bounds(bool allow_unbounded)
{
  // x \in S, y, z \in T, <<a, b>> \in U
  std::vector<tla_nodet> bounds;
  std::size_t pending = 0; // bounds waiting for their set

  while(true)
  {
    const auto start = peek();
    tla_nodet b = node(tla_nodet::kindt::BOUND, start, "");
    b.operands.push_back(parse_pattern());
    bounds.push_back(std::move(b));
    pending++;

    if(peek().is_op("\\in"))
    {
      next();
      auto set = parse_expr();
      for(std::size_t i = bounds.size() - pending; i < bounds.size(); i++)
        bounds[i].operands.push_back(set);
      pending = 0;
    }
    else if(
      bounds.back().operands.front().kind == tla_nodet::kindt::TUPLE &&
      !allow_unbounded)
    {
      error(peek(), "syntax error, expected \\in");
    }

    if(peek().is_op(","))
    {
      next();
      continue;
    }

    break;
  }

  if(pending != 0 && !allow_unbounded)
    error(peek(), "syntax error, expected \\in");

  return bounds;
}

tla_nodet parsert::parse_quantifier()
{
  const tla_tokent t = next();
  tla_nodet n = node(tla_nodet::kindt::QUANT, t, t.text);
  n.operands = parse_bounds(true);
  expect_op(":");
  n.operands.push_back(parse_expr());
  return n;
}

tla_nodet parsert::parse_choose()
{
  const tla_tokent t = next();
  tla_nodet n = node(tla_nodet::kindt::CHOOSE, t, "");
  const auto start = peek();
  tla_nodet b = node(tla_nodet::kindt::BOUND, start, "");
  b.operands.push_back(parse_pattern());
  if(peek().is_op("\\in"))
  {
    next();
    b.operands.push_back(parse_expr());
  }
  n.operands.push_back(std::move(b));
  expect_op(":");
  n.operands.push_back(parse_expr());
  return n;
}

tla_nodet parsert::parse_case()
{
  const tla_tokent t = next();
  tla_nodet n = node(tla_nodet::kindt::CASE, t, "");

  while(true)
  {
    if(peek().is_keyword("OTHER"))
    {
      const tla_tokent o = next();
      expect_op("->");
      tla_nodet other = node(tla_nodet::kindt::CASE_OTHER, o, "");
      other.operands.push_back(parse_expr());
      n.operands.push_back(std::move(other));
      break;
    }

    tla_nodet arm = node(tla_nodet::kindt::CASE_ARM, peek(), "");
    arm.operands.push_back(parse_expr());
    expect_op("->");
    arm.operands.push_back(parse_expr());
    n.operands.push_back(std::move(arm));

    if(peek().is_op("[]"))
    {
      next();
      continue;
    }
    break;
  }

  return n;
}

tla_nodet parsert::parse_let()
{
  const tla_tokent t = next();
  tla_nodet n = node(tla_nodet::kindt::LET, t, "");

  while(!peek().is_keyword("IN"))
  {
    const auto &d = peek();
    if(d.is_keyword("RECURSIVE"))
      unsupported(d, "RECURSIVE");
    if(d.kind != tla_tokent::kindt::IDENT)
      unexpected(d);
    {
      auto d = parse_definition(false);
      if(d.kind == tla_definitiont::kindt::INSTANCE)
        unsupported(peek(), "INSTANCE in LET");
      n.definitions.push_back(std::move(d));
    }
  }

  if(n.definitions.empty())
    error(peek(), "syntax error, LET without definitions");

  next(); // IN
  n.operands.push_back(parse_expr());
  return n;
}

tla_nodet parsert::parse_subscript()
{
  // parse_angle -> parse_action_subscript -> parse_subscript -> parse_angle
  // is a recursion that does not pass the other guards
  depth_guardt guard(*this);

  const auto &t = peek();
  if(t.kind == tla_tokent::kindt::IDENT)
  {
    next();
    tla_nodet n = node(tla_nodet::kindt::IDENT, t, t.text);
    n.text += parse_instance_suffix();
    return n;
  }
  if(t.is_op("<<"))
    return parse_angle();
  if(t.is_op("("))
  {
    next();
    auto n = parse_expr();
    expect_op(")");
    n.parenthesized = true;
    return n;
  }
  unexpected(t);
}

std::string parsert::parse_instance_suffix()
{
  // !Op!Op... after the name of an instance, in a subscript
  std::string result;
  while(peek().is_op("!"))
  {
    next();
    const auto &s = peek();
    if(s.kind != tla_tokent::kindt::IDENT)
      unsupported(s, "positional subexpression references");
    next();
    result += "!" + s.text;
  }
  return result;
}

bool parsert::at_subscript() const
{
  const auto &t = peek();
  return t.is_op("_") || (t.kind == tla_tokent::kindt::IDENT &&
                          t.text.size() >= 2 && t.text[0] == '_');
}

tla_nodet parsert::parse_action_subscript()
{
  const auto &t = peek();
  if(t.kind == tla_tokent::kindt::IDENT)
  {
    // _vars is lexed as one identifier
    next();
    tla_nodet n{
      tla_nodet::kindt::IDENT, t.text.substr(1), t.line, t.column + 1};
    // _M!vars
    n.text += parse_instance_suffix();
    return n;
  }
  next(); // _
  return parse_subscript();
}

tla_nodet parsert::parse_fairness()
{
  const tla_tokent t = next(); // WF_ or SF_
  tla_nodet n =
    node(tla_nodet::kindt::FAIRNESS, t, t.text == "WF_" ? "WF" : "SF");
  n.operands.push_back(parse_subscript());
  expect_op("(");
  n.operands.push_back(parse_expr());
  expect_op(")");
  return n;
}

tla_nodet parsert::parse_braces()
{
  const tla_tokent t = next(); // {
  if(peek().is_op("}"))
  {
    next();
    return node(tla_nodet::kindt::SET_ENUM, t, "");
  }

  auto first = parse_expr();

  if(peek().is_op(":"))
  {
    next();
    // {x \in S : P} or {e : x \in S}
    bool is_filter = first.kind == tla_nodet::kindt::INFIX &&
                     first.text == "\\in" && !first.parenthesized &&
                     (first.operands[0].kind == tla_nodet::kindt::IDENT
                        ? first.operands[0].operands.empty()
                        : (first.operands[0].kind == tla_nodet::kindt::TUPLE &&
                           !first.operands[0].parenthesized));

    if(is_filter && first.operands[0].kind == tla_nodet::kindt::TUPLE)
    {
      for(const auto &v : first.operands[0].operands)
        if(v.kind != tla_nodet::kindt::IDENT || !v.operands.empty())
          is_filter = false;
    }

    if(is_filter)
    {
      tla_nodet n = node(tla_nodet::kindt::SET_FILTER, t, "");
      tla_nodet b{tla_nodet::kindt::BOUND, "", first.line, first.column};
      b.operands.push_back(std::move(first.operands[0]));
      b.operands.push_back(std::move(first.operands[1]));
      n.operands.push_back(std::move(b));
      n.operands.push_back(parse_expr());
      expect_op("}");
      return n;
    }

    tla_nodet n = node(tla_nodet::kindt::SET_MAP, t, "");
    n.operands.push_back(std::move(first));
    for(auto &b : parse_bounds(false))
      n.operands.push_back(std::move(b));
    expect_op("}");
    return n;
  }

  tla_nodet n = node(tla_nodet::kindt::SET_ENUM, t, "");
  n.operands.push_back(std::move(first));
  while(peek().is_op(","))
  {
    next();
    n.operands.push_back(parse_expr());
  }
  expect_op("}");
  return n;
}

tla_nodet
parsert::bounds_from_expressions(std::vector<tla_nodet> &items, std::size_t)
{
  // turns [x \in S, y, z \in T |-> e] items into BOUND nodes
  tla_nodet result{tla_nodet::kindt::FUN_CONSTR, "", 0, 0};
  std::size_t pending_begin = 0;
  std::vector<tla_nodet> bounds;

  for(auto &item : items)
  {
    if(
      item.kind == tla_nodet::kindt::INFIX && item.text == "\\in" &&
      !item.parenthesized)
    {
      auto &pattern = item.operands[0];
      bool ok =
        (pattern.kind == tla_nodet::kindt::IDENT && pattern.operands.empty()) ||
        pattern.kind == tla_nodet::kindt::TUPLE;
      if(pattern.kind == tla_nodet::kindt::TUPLE)
        for(const auto &v : pattern.operands)
          if(v.kind != tla_nodet::kindt::IDENT || !v.operands.empty())
            ok = false;
      if(!ok)
      {
        throw ebmc_errort{}
            .with_location(tla_location(file, item.line, item.column))
            .with_exit_code(1)
          << "syntax error, expected a bound variable";
      }
      tla_nodet b{tla_nodet::kindt::BOUND, "", item.line, item.column};
      b.operands.push_back(std::move(item.operands[0]));
      bounds.push_back(std::move(b));
      for(std::size_t i = pending_begin; i < bounds.size(); i++)
        bounds[i].operands.push_back(item.operands[1]);
      pending_begin = bounds.size();
    }
    else if(item.kind == tla_nodet::kindt::IDENT && item.operands.empty())
    {
      tla_nodet b{tla_nodet::kindt::BOUND, "", item.line, item.column};
      b.operands.push_back(std::move(item));
      bounds.push_back(std::move(b));
    }
    else
    {
      throw ebmc_errort{}
          .with_location(tla_location(file, item.line, item.column))
          .with_exit_code(1)
        << "syntax error, expected a bound variable";
    }
  }

  if(pending_begin != bounds.size())
  {
    const auto &b = bounds.back();
    throw ebmc_errort{}
        .with_location(tla_location(file, b.line, b.column))
        .with_exit_code(1)
      << "syntax error, expected \\in";
  }

  result.operands = std::move(bounds);
  return result;
}

tla_nodet parsert::parse_brackets()
{
  const tla_tokent t = next(); // [

  // record [a |-> e] or record set [a : S]
  if(
    raw_peek().kind == tla_tokent::kindt::IDENT &&
    (raw_peek(1).is_op("|->") || raw_peek(1).is_op(":")))
  {
    bool is_set = raw_peek(1).is_op(":");
    tla_nodet n = node(
      is_set ? tla_nodet::kindt::RECORD_SET : tla_nodet::kindt::RECORD, t, "");
    while(true)
    {
      const auto &f = peek();
      if(f.kind != tla_tokent::kindt::IDENT)
        unexpected(f);
      next();
      expect_op(is_set ? ":" : "|->");
      tla_nodet field = node(tla_nodet::kindt::FIELD, f, f.text);
      field.operands.push_back(parse_expr());
      n.operands.push_back(std::move(field));
      if(peek().is_op(","))
      {
        next();
        continue;
      }
      expect_op("]");
      break;
    }
    return n;
  }

  std::vector<tla_nodet> items;
  items.push_back(parse_expr());

  const auto &u = peek();

  if(u.is_op("->"))
  {
    next();
    tla_nodet n = node(tla_nodet::kindt::FUN_SET, t, "");
    n.operands.push_back(std::move(items.front()));
    n.operands.push_back(parse_expr());
    expect_op("]");
    return n;
  }

  if(u.is_keyword("EXCEPT"))
  {
    next();
    tla_nodet n = node(tla_nodet::kindt::EXCEPT, t, "");
    n.operands.push_back(std::move(items.front()));
    while(true)
    {
      const auto &bang = peek();
      expect_op("!");
      tla_nodet update = node(tla_nodet::kindt::EXCEPT_UPDATE, bang, "");
      while(true)
      {
        const auto &p = peek();
        if(p.is_op("["))
        {
          next();
          tla_nodet index = node(tla_nodet::kindt::EXCEPT_INDEX, p, "");
          while(true)
          {
            index.operands.push_back(parse_expr());
            if(peek().is_op(","))
            {
              next();
              continue;
            }
            expect_op("]");
            break;
          }
          update.operands.push_back(std::move(index));
        }
        else if(p.is_op("."))
        {
          next();
          const auto &f = peek();
          if(f.kind != tla_tokent::kindt::IDENT)
            unexpected(f);
          next();
          update.operands.push_back(
            node(tla_nodet::kindt::EXCEPT_FIELD, f, f.text));
        }
        else
          break;
      }
      if(update.operands.empty())
        unexpected(peek());
      expect_op("=");
      update.operands.push_back(parse_expr());
      n.operands.push_back(std::move(update));
      if(peek().is_op(","))
      {
        next();
        continue;
      }
      expect_op("]");
      break;
    }
    return n;
  }

  if(u.is_op("]"))
  {
    next();
    // [A]_v
    if(!at_subscript())
      error(peek(), "syntax error, expected subscript after [A]");
    tla_nodet n = node(tla_nodet::kindt::ACTION_BOX, t, "");
    n.operands.push_back(std::move(items.front()));
    n.operands.push_back(parse_action_subscript());
    return n;
  }

  // function constructor
  while(peek().is_op(","))
  {
    next();
    items.push_back(parse_expr());
  }

  if(!peek().is_op("|->"))
    unexpected(peek());
  next();

  auto n = bounds_from_expressions(items, 0);
  n.line = t.line;
  n.column = t.column;
  auto body = parse_expr();
  n.operands.insert(n.operands.begin(), std::move(body));
  expect_op("]");
  return n;
}

tla_nodet parsert::parse_angle()
{
  const tla_tokent t = next(); // <<
  tla_nodet n = node(tla_nodet::kindt::TUPLE, t, "");

  if(peek().is_op(">>"))
    next();
  else
  {
    while(true)
    {
      n.operands.push_back(parse_expr());
      if(peek().is_op(","))
      {
        next();
        continue;
      }
      expect_op(">>");
      break;
    }
  }

  // <<A>>_v
  if(at_subscript())
  {
    if(n.operands.size() != 1)
      error(peek(), "syntax error, <<A>>_v takes one action");
    tla_nodet a = node(tla_nodet::kindt::ACTION_ANGLE, t, "");
    a.operands.push_back(std::move(n.operands.front()));
    a.operands.push_back(parse_action_subscript());
    return a;
  }

  return n;
}

} // namespace

tla_modulet tla_parse(const std::string &text, const std::string &file)
{
  return parsert{tla_scan(text, file), file}.parse_module();
}

tla_nodet tla_parse_expression(
  const std::string &text,
  const std::string &file,
  unsigned line,
  unsigned column)
{
  return parsert{tla_scan_expression(text, file, line, column), file}
    .parse_standalone_expression();
}
