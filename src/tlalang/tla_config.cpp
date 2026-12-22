/*******************************************************************\

Module: TLC Model Configuration Files

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLC Model Configuration Files (.cfg)

#include "tla_config.h"

#include <ebmc/ebmc_error.h>

#include "tla_parse_tree.h"
#include "tla_scanner.h"

#include <set>

namespace
{
class config_parsert
{
public:
  config_parsert(std::vector<tla_tokent> _tokens, const std::string &_file)
    : tokens(std::move(_tokens)), file(_file)
  {
  }

  tla_configt parse();

protected:
  std::vector<tla_tokent> tokens;
  const std::string &file;
  std::size_t index = 0;
  unsigned depth = 0;

  const tla_tokent &peek(std::size_t offset = 0) const
  {
    auto i = index + offset;
    return i < tokens.size() ? tokens[i] : tokens.back();
  }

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

  static bool is_section(const tla_tokent &t)
  {
    static const std::set<std::string> sections = {
      "CONSTANT",
      "CONSTANTS",
      "INIT",
      "NEXT",
      "SPECIFICATION",
      "INVARIANT",
      "INVARIANTS",
      "PROPERTY",
      "PROPERTIES",
      "CONSTRAINT",
      "CONSTRAINTS",
      "ACTION_CONSTRAINT",
      "ACTION_CONSTRAINTS",
      "SYMMETRY",
      "VIEW",
      "ALIAS",
      "POSTCONDITION",
      "CHECK_DEADLOCK"};
    return (t.kind == tla_tokent::kindt::IDENT ||
            t.kind == tla_tokent::kindt::KEYWORD) &&
           sections.count(t.text) != 0;
  }

  std::string ident()
  {
    const auto &t = peek();
    if(t.kind != tla_tokent::kindt::IDENT || is_section(t))
      error(t, "syntax error in configuration, expected identifier");
    next();
    return t.text;
  }

  std::vector<std::string> names()
  {
    std::vector<std::string> result;
    while(peek().kind == tla_tokent::kindt::IDENT && !is_section(peek()))
      result.push_back(next().text);
    return result;
  }

  tla_config_valuet value();
};

tla_config_valuet config_parsert::value()
{
  if(++depth > 100)
    error(peek(), "configuration value nested too deeply");

  const auto t = peek();
  tla_config_valuet v;

  if(t.is_op("-") && peek(1).kind == tla_tokent::kindt::NUMBER)
  {
    next();
    v.kind = tla_config_valuet::kindt::INT;
    v.text = "-" + next().text;
  }
  else if(t.kind == tla_tokent::kindt::NUMBER)
  {
    next();
    if(t.text.find('.') != std::string::npos)
    {
      throw ebmc_errort{}
          .with_location(tla_location(file, t.line, t.column))
          .with_exit_code(2)
        << "unsupported: real numbers";
    }
    v.kind = tla_config_valuet::kindt::INT;
    v.text = t.text;
  }
  else if(t.kind == tla_tokent::kindt::STRING)
  {
    next();
    v.kind = tla_config_valuet::kindt::STRING;
    v.text = t.text;
  }
  else if(t.is_keyword("TRUE") || t.is_keyword("FALSE"))
  {
    next();
    v.kind = tla_config_valuet::kindt::BOOL;
    v.text = t.text;
  }
  else if(t.kind == tla_tokent::kindt::IDENT && !is_section(t))
  {
    next();
    v.kind = tla_config_valuet::kindt::MODEL_VALUE;
    v.text = t.text;
  }
  else if(t.is_op("{"))
  {
    next();
    v.kind = tla_config_valuet::kindt::SET;
    if(!peek().is_op("}"))
    {
      while(true)
      {
        v.elements.push_back(value());
        if(peek().is_op(","))
        {
          next();
          continue;
        }
        break;
      }
    }
    if(!peek().is_op("}"))
      error(peek(), "syntax error in configuration, expected `}'");
    next();
  }
  else
    error(t, "syntax error in configuration, expected a value");

  depth--;
  return v;
}

tla_configt config_parsert::parse()
{
  tla_configt config;
  config.file = file;

  while(peek().kind != tla_tokent::kindt::END_OF_FILE)
  {
    const auto t = peek();

    if(!is_section(t))
      error(t, "syntax error in configuration, unexpected `" + t.text + "'");

    next();

    const std::string &s = t.text;

    if(s == "CONSTANT" || s == "CONSTANTS")
    {
      while(peek().kind == tla_tokent::kindt::IDENT && !is_section(peek()))
      {
        tla_configt::constantt c;
        c.line = peek().line;
        c.name = next().text;
        if(peek().is_op("="))
        {
          next();
          c.value = value();
        }
        else if(peek().is_op("<") && peek(1).is_op("-"))
        {
          next();
          next();
          if(peek().is_op("["))
          {
            throw ebmc_errort{}
                .with_location(tla_location(file, peek().line, peek().column))
                .with_exit_code(2)
              << "unsupported: module-qualified substitution in "
                 "configuration";
          }
          c.substitution = ident();
        }
        else
          error(peek(), "syntax error in configuration, expected = or <-");
        config.constants.push_back(std::move(c));
      }
    }
    else if(s == "INIT")
    {
      if(!config.init.empty())
        error(t, "INIT given twice in the configuration");
      config.init = ident();
    }
    else if(s == "NEXT")
    {
      if(!config.next.empty())
        error(t, "NEXT given twice in the configuration");
      config.next = ident();
    }
    else if(s == "SPECIFICATION")
    {
      if(!config.specification.empty())
        error(t, "SPECIFICATION given twice in the configuration");
      config.specification = ident();
    }
    else if(s == "INVARIANT" || s == "INVARIANTS")
    {
      for(auto &n : names())
        config.invariants.push_back(n);
    }
    else if(s == "PROPERTY" || s == "PROPERTIES")
    {
      for(auto &n : names())
        config.properties.push_back(n);
    }
    else if(s == "CONSTRAINT" || s == "CONSTRAINTS")
    {
      for(auto &n : names())
        config.constraints.push_back(n);
    }
    else if(s == "ACTION_CONSTRAINT" || s == "ACTION_CONSTRAINTS")
    {
      for(auto &n : names())
        config.action_constraints.push_back(n);
    }
    else if(s == "SYMMETRY")
    {
      for(auto &n : names())
        config.symmetry.push_back(n);
    }
    else if(s == "VIEW")
    {
      for(auto &n : names())
        config.view.push_back(n);
    }
    else if(s == "ALIAS")
    {
      for(auto &n : names())
        config.alias.push_back(n);
    }
    else if(s == "POSTCONDITION")
    {
      for(auto &n : names())
        config.postconditions.push_back(n);
    }
    else if(s == "CHECK_DEADLOCK")
    {
      const auto &b = peek();
      if(b.is_keyword("TRUE"))
        config.check_deadlock = true;
      else if(b.is_keyword("FALSE"))
        config.check_deadlock = false;
      else
        error(b, "syntax error in configuration, expected TRUE or FALSE");
      next();
    }
  }

  return config;
}

} // namespace

tla_configt tla_parse_config(const std::string &text, const std::string &file)
{
  return config_parsert{tla_scan_expression(text, file, 1, 1), file}.parse();
}
