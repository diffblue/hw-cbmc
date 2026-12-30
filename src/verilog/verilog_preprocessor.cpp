/*******************************************************************\

Module: Verilog Preprocessing

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "verilog_preprocessor.h"

#include <util/invariant.h>
#include <util/unicode.h>

#include "expr2verilog.h"
#include "verilog_preprocessor_error.h"

#include <algorithm>
#include <cctype>
#include <filesystem>
#include <fstream>
#include <functional>
#include <optional>
#include <set>

/*******************************************************************\

Function: verilog_preprocessort::contextt::filename_as_string

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string verilog_preprocessort::contextt::filename_as_string() const
{
  if(line_directive_file.has_value())
    return *line_directive_file;

#ifdef _WIN32
  return narrow(path.native());
#else
  return path.string();
#endif
}

/*******************************************************************\

Function: verilog_preprocessort::contextt::make_source_location

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

source_locationt verilog_preprocessort::contextt::make_source_location() const
{
  source_locationt result;

  result.set_file(filename_as_string());
  result.set_line(tokenizer->line_no());

  return result;
}

/*******************************************************************\

Function: verilog_preprocessort::as_string

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string verilog_preprocessort::as_string(const std::vector<tokent> &tokens)
{
  std::string result;

  for(auto &t : tokens)
    result.append(t.text);

  return result;
}

/*******************************************************************\

Function: verilog_preprocessort::vector_token_sourcet::get_token_from_stream

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_preprocessort::vector_token_sourcet::get_token_from_stream()
{
  if(pos == tokens.end())
  {
    token.text.clear();
    token.kind = tokent::END_OF_FILE;
  }
  else
  {
    token = *pos;
    pos++;
  }
}

/*******************************************************************\

Function: verilog_preprocessort::vector_token_sourcet::peek_double_backtick

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool verilog_preprocessort::vector_token_sourcet::peek_double_backtick()
{
  // peek() advances pos beyond the token that it returns
  return peek() == '`' && pos != tokens.end() && *pos == '`';
}

/*******************************************************************\

Function: verilog_preprocessort::include

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::filesystem::path verilog_preprocessort::find_include_file(
  const std::filesystem::path &including_file,
  const std::string &given_filename,
  bool include_paths_only)
{
  if(!include_paths_only)
  {
    // First try given filename relative to the path of the
    // including file.
    auto path = including_file; // copy
    path.replace_filename(given_filename);
    if(std::filesystem::directory_entry(path).exists())
      return path; // done
  }

  // Then try include paths in given order.
  for(const auto &include_path : include_paths)
  {
    auto full_name = std::filesystem::path{include_path}.append(given_filename);
    if(std::filesystem::directory_entry(full_name).exists())
      return full_name; // done
  }

  throw verilog_preprocessor_errort()
    << "include file `" << given_filename << "' not found";
}

/*******************************************************************\

Function: verilog_preprocessort::require_standard

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_preprocessort::require_standard(
  verilog_standardt minimum,
  const std::string &feature) const
{
  if(standard < minimum)
    throw verilog_preprocessor_errort()
      << feature << " requires " << ::as_string(minimum)
      << " or later (the standard is " << ::as_string(standard) << ')';
}

/*******************************************************************\

Function: verilog_preprocessort::emit_line_directive

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_preprocessort::emit_line_directive(unsigned level)
{
  // An `include directive may be the result of expanding a macro, in
  // which case the enclosing context is a macro expansion (not a file).
  // The line directive must refer to the nearest enclosing file.
  contextt &file_context = topmost_file_context();

  out << "`line " << file_context.tokenizer->line_no() << " \""
      << file_context.filename_as_string() << "\" " << level << '\n';

  parser_line_no = file_context.tokenizer->line_no();
}

/*******************************************************************\

Function: verilog_preprocessort::directive_arguments

  Inputs:

 Outputs: The arguments of the directive, as one token each

 Purpose: Reads the remainder of the line of a directive,
          excluding the newline, and splits it at white space.
          String literals are single tokens.

\*******************************************************************/

std::vector<verilog_preprocessort::tokent>
verilog_preprocessort::directive_arguments()
{
  std::vector<tokent> tokens;

  while(!tokenizer().eof() && tokenizer().peek() != '\n')
    tokens.push_back(tokenizer().next_token());

  return split_arguments(tokens);
}

/*******************************************************************\

Function: verilog_preprocessort::split_arguments

  Inputs: tokens

 Outputs: The arguments of a directive, as one token each

 Purpose: Splits the tokens at white space. String literals are
          single tokens.

\*******************************************************************/

std::vector<verilog_preprocessort::tokent>
verilog_preprocessort::split_arguments(const std::vector<tokent> &tokens)
{
  std::vector<tokent> arguments;
  bool in_word = false;

  for(auto &token : tokens)
  {
    if(token.is_ws())
      in_word = false;
    else if(
      in_word && !token.is_string_literal() &&
      !arguments.back().is_string_literal())
    {
      arguments.back().text += token.text;
    }
    else
    {
      arguments.push_back(token);
      in_word = true;
    }
  }

  return arguments;
}

/*******************************************************************\

Function: verilog_preprocessort::preprocessor

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_preprocessort::preprocessor()
{
  bool error_found = false;

  try
  {
    // set up the initial defines
    for(auto &define : initial_defines)
    {
      std::size_t equal_pos = define.find('=');
      if(equal_pos == std::string::npos)
      {
        defines.insert(std::pair<std::string, definet>(define, definet{}));
      }
      else
      {
        std::string key = define.substr(0, equal_pos);
        std::string value = define.substr(equal_pos + 1, std::string::npos);
        auto tokens = verilog_preprocessor_tokenize(value);
        defines.insert(
          std::pair<std::string, definet>(key, definet{std::move(tokens)}));
      }
    }

    // the first context is the input file
    context_stack.emplace_back(false, &in, widen_if_needed(filename));

    // tell the parser the file name
    emit_line_directive(0); // 'neither'

    while(!context_stack.empty())
    {
      while(!tokenizer().eof())
      {
        // Read a token.
        auto token = tokenizer().next_token();
        if(token == '`')
        {
          try
          {
            directive();
          }
          catch(const verilog_preprocessor_errort &e)
          {
            error().source_location =
              topmost_file_context().make_source_location();
            error() << e.what() << eom;
            error_found = true;
          }
        }
        else if(condition)
        {
          auto a_it = context().define_arguments.find(token.text);
          if(a_it == context().define_arguments.end())
          {
            // Not an argument, just emit
            out << token;

            // track parser line number
            if(token.is_string_literal())
            {
              // string literals may span lines, using a line continuation
              parser_line_no +=
                std::count(token.text.begin(), token.text.end(), '\n');
            }
            else if(token == '\n')
            {
              parser_line_no++;

              // Emit line directive to get parser line count
              // back in sync with preprocessor line count.
              if(context().is_file() && parser_line_no != tokenizer().line_no())
              {
                emit_line_directive(0); // 'neither'
              }
            }
          }
          else
          {
            // Create a new context for the define argument.
            // We then continue in that context.
            context_stack.emplace_back(
              a_it->second.tokens, a_it->second.expanding);
          }
        }
      }

      const bool is_file = context().is_file();
      context_stack.pop_back();

      // print the line directive when we exit an include file
      if(!context_stack.empty() && is_file)
        emit_line_directive(2); // 'exit'
    }
  }
  catch(const verilog_preprocessor_errort &e)
  {
    if(!context_stack.empty())
      error().source_location = topmost_file_context().make_source_location();
    error() << e.what() << eom;
    error_found = true;
  }

  if(error_found)
    throw 0;
}

/*******************************************************************\

Function: verilog_preprocessort::parse_ifdef_condition

  Inputs:

 Outputs: The value of the condition

 Purpose: Parses and evaluates the condition of `ifdef, `ifndef and
          `elsif. This is an identifier, which is true when a macro
          of that name is defined. 1800-2023 22.6 also allows Boolean
          expressions over such identifiers, with the operators
          !, &&, ||, -> and <->, and parentheses. Precedence, from
          high to low: !, &&, ||, then -> and <-> (right-associative).

\*******************************************************************/

bool verilog_preprocessort::parse_ifdef_condition(const std::string &directive)
{
  auto &t = tokenizer();

  // consumes the next non-whitespace token if it has the given kind
  auto accept = [&t](int kind)
  {
    t.skip_ws();
    if(static_cast<int>(t.peek().kind) == kind)
    {
      t.next_token();
      return true;
    }
    return false;
  };

  std::function<bool()> parse_implication;

  std::function<bool()> parse_primary = [&]() -> bool
  {
    if(accept('!'))
      return !parse_primary();

    if(accept('('))
    {
      bool value = parse_implication();
      if(!accept(')'))
      {
        throw verilog_preprocessor_errort()
          << "expected ')' in `" << directive << " expression";
      }
      return value;
    }

    if(!t.peek().is_identifier())
    {
      throw verilog_preprocessor_errort()
        << "expected macro name, '!' or '(' in `" << directive << " expression";
    }

    const std::string identifier = t.next_token().text;
    return defines.find(identifier) != defines.end();
  };

  std::function<bool()> parse_and = [&]() -> bool
  {
    bool value = parse_primary();
    while(accept(tokent::AMPERSAND_AMPERSAND))
    {
      const bool rhs = parse_primary();
      value = value && rhs;
    }
    return value;
  };

  std::function<bool()> parse_or = [&]() -> bool
  {
    bool value = parse_and();
    while(accept(tokent::VERTICAL_BAR_VERTICAL_BAR))
    {
      const bool rhs = parse_and();
      value = value || rhs;
    }
    return value;
  };

  parse_implication = [&]() -> bool
  {
    const bool lhs = parse_or();

    if(accept(tokent::MINUS_GREATER))
    {
      const bool rhs = parse_implication();
      return !lhs || rhs;
    }
    else if(accept(tokent::LESS_MINUS_GREATER))
    {
      const bool rhs = parse_implication();
      return lhs == rhs;
    }
    else
      return lhs;
  };

  t.skip_ws();

  // A plain identifier, or an expression in parentheses.
  if(t.peek() == '(')
  {
    require_standard(
      verilog_standardt::SV2023, "a Boolean expression in `" + directive);

    return parse_primary();
  }
  else if(t.peek().is_identifier())
    return defines.find(t.next_token().text) != defines.end();
  else
  {
    throw verilog_preprocessor_errort()
      << "expected macro name or '(' after conditional directive";
  }
}

/*******************************************************************\

Function: verilog_preprocessort::parse_define_parameters

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

auto verilog_preprocessort::parse_define_parameters() -> definet::parameterst
{
  tokenizer().next_token(); // eat (

  definet::parameterst result;

  // An empty list of formal arguments, as in `define M() text.
  // The grammar in 1800-2023 22.5.1 requires at least one formal
  // argument, but empty lists are commonly accepted by other tools.
  tokenizer().skip_ws();
  if(tokenizer().peek() == ')')
  {
    tokenizer().next_token(); // eat )
    return result;
  }

  while(true)
  {
    tokenizer().skip_ws();

    auto parameter = tokenizer().next_token();
    if(!parameter.is_identifier())
      throw verilog_preprocessor_errort() << "expecting a define parameter";

    definet::parametert define_parameter;
    define_parameter.name = parameter.text;

    tokenizer().skip_ws();

    auto token = tokenizer().next_token();

    if(token == '=') // SystemVerilog 2009: a default argument value
    {
      // 1800-2017 22.5.1: a formal argument may be followed by "= value",
      // giving a default value that is used when the actual argument is
      // omitted or empty. The default text runs up to the next comma or
      // the closing parenthesis at nesting depth zero; commas nested
      // inside (), [] or {} are part of the default text.
      tokenizer().skip_ws();

      std::vector<tokent> default_value;
      std::size_t nesting = 0;

      while(true)
      {
        if(tokenizer().eof())
          throw verilog_preprocessor_errort()
            << "eof inside a define parameter list";

        if(
          nesting == 0 &&
          (tokenizer().peek() == ',' || tokenizer().peek() == ')'))
        {
          break;
        }

        auto value_token = tokenizer().next_token();

        if(value_token == '(' || value_token == '[' || value_token == '{')
          nesting++;
        else if(value_token == ')' || value_token == ']' || value_token == '}')
          nesting--;

        default_value.push_back(std::move(value_token));
      }

      // trim trailing whitespace off the default text
      while(!default_value.empty() && default_value.back().is_ws_not_nl())
      {
        default_value.pop_back();
      }

      define_parameter.default_value = std::move(default_value);

      result.push_back(std::move(define_parameter));

      token = tokenizer().next_token(); // the ',' or ')'
    }
    else
    {
      result.push_back(std::move(define_parameter));
    }

    if(token == ')')
      break; // done
    else if(token == ',')
      continue; // keep going
    else
      throw verilog_preprocessor_errort() << "expecting a define parameter";
  }

  return result;
}

/*******************************************************************\

Function: verilog_preprocessort::parse_define_arguments

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

auto verilog_preprocessort::parse_define_arguments(
  const std::string &name,
  const definet &define) -> define_argumentst
{
  if(!define.has_parameter_list)
    return {};

  // skip whitespace
  tokenizer().skip_ws();

  if(tokenizer().next_token() != '(')
    throw verilog_preprocessor_errort()
      << "macro `" << name << " requires an argument list";

  // We start with a vector of size 1,
  // which contains one empty vector of argument tokens.
  std::vector<std::vector<tokent>> arguments = {{}};

  // For each actual argument, the macros whose expansion is in progress
  // where the macro uses in the argument text came from. This includes
  // the set of the calling context when the argument contains a macro
  // use that is not part of a forwarded argument of an enclosing macro.
  struct argument_expandingt
  {
    expandingt expanding;
    bool has_own_macro_use = false;
  };
  std::vector<argument_expandingt> arguments_expanding = {{}};

  // 1800-2017 22.5.1: an actual argument that contains a comma must be
  // enclosed within parentheses, brackets or braces. Commas and the
  // closing ')' are therefore only significant at nesting depth zero.
  std::size_t nesting = 0;

  while(true)
  {
    if(tokenizer().eof())
      throw verilog_preprocessor_errort()
        << "eof inside a define argument list";

    auto token = tokenizer().next_token();
    if(token == ',' && nesting == 0)
    {
      arguments.push_back({}); // next argument
      arguments_expanding.push_back({});
      tokenizer().skip_ws();
    }
    else if(token == ')' && nesting == 0)
      break; // done
    else
    {
      if(token == '(' || token == '[' || token == '{')
        nesting++;
      else if(token == ')' || token == ']' || token == '}')
        nesting--;

      // When this macro call is itself inside a macro expansion, an
      // actual argument may be a formal parameter of the enclosing
      // macro. Substitute it so that forwarded arguments resolve
      // (e.g. `define DO(FN) `include FN / `define INC(F) `DO(F)).
      auto a_it = context().define_arguments.find(token.text);
      if(token.is_identifier() && a_it != context().define_arguments.end())
      {
        for(const auto &t : a_it->second.tokens)
          arguments.back().push_back(t);
        arguments_expanding.back().expanding.insert(
          a_it->second.expanding.begin(), a_it->second.expanding.end());
      }
      else
      {
        // a backtick, or the name of a macro after a backtick
        if(
          token == '`' || (token.is_identifier() && !arguments.back().empty() &&
                           arguments.back().back() == '`'))
        {
          arguments_expanding.back().has_own_macro_use = true;
        }
        arguments.back().push_back(std::move(token));
      }
    }
  }

  // 1800-2017 22.5.1: leading and trailing white space in an actual
  // argument is ignored.
  auto trim = [](std::vector<tokent> &tokens)
  {
    while(!tokens.empty() && tokens.front().is_ws())
      tokens.erase(tokens.begin());
    while(!tokens.empty() && tokens.back().is_ws())
      tokens.pop_back();
  };

  for(auto &argument : arguments)
    trim(argument);

  // For a macro with an empty list of formal arguments, M() has no
  // actual arguments, as opposed to one empty actual argument.
  if(
    define.parameters.empty() && arguments.size() == 1 &&
    arguments.front().empty())
  {
    arguments.clear();
  }

  // An actual argument that is empty or whitespace only is treated as
  // omitted (1800-2017 22.5.1).
  auto is_empty = [](const std::vector<tokent> &tokens)
  {
    for(auto &token : tokens)
      if(!token.is_ws())
        return false;
    return true;
  };

  // The number of actual arguments may be smaller than the number of
  // formal arguments when the trailing formal arguments have default
  // values. It may never exceed the number of formal arguments.
  if(arguments.size() > define.parameters.size())
    throw verilog_preprocessor_errort()
      << "too many arguments for macro `" << name << " (" << arguments.size()
      << " given, " << define.parameters.size() << " expected)";

  for(auto &argument_expanding : arguments_expanding)
  {
    if(argument_expanding.has_own_macro_use)
      argument_expanding.expanding.insert(
        context().expanding.begin(), context().expanding.end());
  }

  // A default value is part of the text of the macro.
  expandingt default_expanding = context().expanding;
  default_expanding.insert(name);

  // sort into the map
  define_argumentst result;

  for(std::size_t i = 0; i < define.parameters.size(); i++)
  {
    const auto &parameter = define.parameters[i];
    const bool have_argument = i < arguments.size();

    if(have_argument && !is_empty(arguments[i]))
    {
      // an actual argument was given
      result[parameter.name] = {
        std::move(arguments[i]), std::move(arguments_expanding[i].expanding)};
    }
    else if(parameter.default_value.has_value())
    {
      // omitted or empty, but a default value is available
      result[parameter.name] = {*parameter.default_value, default_expanding};
    }
    else if(have_argument)
    {
      // omitted argument without default: empty substitution
      result[parameter.name] = {std::move(arguments[i]), {}};
    }
    else
    {
      throw verilog_preprocessor_errort()
        << "missing argument '" << parameter.name << "' for macro `" << name;
    }
  }

  return result;
}

/*******************************************************************\

Function: verilog_preprocessort::stringified_end

  Inputs: text that begins with the " of `"

 Outputs: the position of the closing `", or npos

 Purpose:

\*******************************************************************/

std::size_t verilog_preprocessort::stringified_end(const std::string &text)
{
  for(std::size_t i = 1; i + 1 < text.size(); i++)
  {
    if(text.compare(i, 4, "`\\`\"") == 0)
      i += 3; // `\`"
    else if(text[i] == '`' && text[i + 1] == '"')
      return i;
  }

  return std::string::npos;
}

/*******************************************************************\

Function: verilog_preprocessort::read_stringified

  Inputs:

 Outputs: the text of `"...`", without the first backtick

 Purpose: The tokenizer reads `"S`" as a backtick, followed by the
          string literal "S`". A `\`" ends the string literal early;
          hence, the text of the following tokens is collected until
          the closing `".

\*******************************************************************/

std::string verilog_preprocessort::read_stringified()
{
  std::string text = tokenizer().next_token().text;

  while(true)
  {
    auto end = stringified_end(text);

    if(end != std::string::npos)
    {
      if(end + 2 != text.size())
        throw verilog_preprocessor_errort() << "unexpected text after `\\\"";
      return text;
    }

    if(tokenizer().eof() || tokenizer().peek() == '\n')
      throw verilog_preprocessor_errort() << "unterminated `\\\"";

    text += tokenizer().next_token().text;
  }
}

/*******************************************************************\

Function: verilog_preprocessort::tokenize_stringified

  Inputs: the text of `"...`", without the first backtick

 Outputs: the tokens of the macro text

 Purpose: 1800-2017 22.5.1: "A `" overrides the usual lexical meaning
          of " and indicates that the expansion shall include the
          quotation mark, substitution of actual arguments, and
          expansions of embedded macros." A `\`" indicates a quotation
          mark escaped with a backslash in the expansion.

\*******************************************************************/

auto verilog_preprocessort::tokenize_stringified(const std::string &text)
  -> std::vector<tokent>
{
  PRECONDITION(stringified_end(text) + 2 == text.size());

  std::vector<tokent> result;

  auto add = [&result](int kind, std::string token_text)
  {
    tokent token;
    token.kind = static_cast<tokent::kindt>(kind);
    token.text = std::move(token_text);
    result.push_back(std::move(token));
  };

  auto is_identifier_start = [](char ch)
  { return isalpha(static_cast<unsigned char>(ch)) || ch == '_'; };

  auto is_identifier_char = [](char ch)
  { return isalnum(static_cast<unsigned char>(ch)) || ch == '_' || ch == '$'; };

  add('"', "\"");

  // the text between `" and `"
  const std::size_t end = text.size() - 2;

  for(std::size_t i = 1; i < end;)
  {
    const char ch = text[i];

    if(text.compare(i, 4, "`\\`\"") == 0 && i + 4 <= end)
    {
      add('\\', "\\\"");
      i += 4;
    }
    else if(is_identifier_start(ch))
    {
      std::size_t j = i + 1;
      while(j < end && is_identifier_char(text[j]))
        j++;
      add(tokent::IDENTIFIER, text.substr(i, j - i));
      i = j;
    }
    else
    {
      add(static_cast<unsigned char>(ch), std::string(1, ch));
      i++;
    }
  }

  add('"', "\"");

  return result;
}

/// 1800-2017 22.7: the arguments of `timescale are
/// time_unit / time_precision, each given as 1, 10 or 100 followed by
/// one of s, ms, us, ns, ps or fs. The precision must not be coarser
/// than the unit.
void verilog_preprocessort::check_timescale(const std::string &arguments)
{
  // Leave arguments that use macros alone.
  if(arguments.find('`') != std::string::npos)
    return;

  // strip a trailing comment
  std::string args = arguments;
  for(const char *comment : {"//", "/*"})
  {
    auto pos = args.find(comment);
    if(pos != std::string::npos)
      args.resize(pos);
  }

  // returns the exponent to base 10 of the given time value
  auto parse_time = [](const std::string &src) -> std::optional<int>
  {
    std::size_t digits = 0;
    while(digits < src.size() && isdigit(src[digits]))
      digits++;

    const std::string number = src.substr(0, digits);
    const std::string unit = src.substr(digits);

    int exponent;
    if(number == "1")
      exponent = 0;
    else if(number == "10")
      exponent = 1;
    else if(number == "100")
      exponent = 2;
    else
      return {};

    if(unit == "s")
      return exponent;
    else if(unit == "ms")
      return exponent - 3;
    else if(unit == "us")
      return exponent - 6;
    else if(unit == "ns")
      return exponent - 9;
    else if(unit == "ps")
      return exponent - 12;
    else if(unit == "fs")
      return exponent - 15;
    else
      return {};
  };

  auto slash = args.find('/');
  if(slash == std::string::npos)
    throw verilog_preprocessor_errort()
      << "`timescale: expected time_unit / time_precision (22.7)";

  auto unit = parse_time(args.substr(0, slash));
  auto precision = parse_time(args.substr(slash + 1));

  if(!unit.has_value() || !precision.has_value())
    throw verilog_preprocessor_errort()
      << "`timescale: expected 1, 10 or 100 and a unit s, ms, us, ns, ps or "
         "fs (22.7)";

  if(precision.value() > unit.value())
    throw verilog_preprocessor_errort()
      << "`timescale: the time precision cannot be longer than the time unit "
         "(22.7)";
}

// the names of the compiler directives
static const std::set<std::string> compiler_directives = {
  "__FILE__",        "__LINE__",      "begin_keywords", "celldefine",
  "default_nettype", "define",        "else",           "elsif",
  "end_keywords",    "endcelldefine", "endif",          "ifdef",
  "ifndef",          "include",       "line",           "nounconnected_drive",
  "pragma",          "resetall",      "timescale",      "unconnected_drive",
  "undef",           "undefineall"};

/*******************************************************************\

Function: verilog_preprocessort::directive_name

  Inputs: the token after the backtick

 Outputs: the name of the directive or macro

 Purpose: 1800-2017 22.5.1: the actual arguments are substituted in the
          macro text, and `` delimits tokens without white space, which
          allows building identifiers from arguments. Both apply
          to the name of a macro that is used in the macro text.

\*******************************************************************/

std::string verilog_preprocessort::directive_name(const tokent &first)
{
  auto substitute = [this](const tokent &token)
  {
    auto a_it = context().define_arguments.find(token.text);
    if(a_it == context().define_arguments.end())
      return token.text;

    // the argument may use `` as well
    auto text = as_string(a_it->second.tokens);
    for(std::size_t pos; (pos = text.find("``")) != std::string::npos;)
      text.erase(pos, 2);
    return text;
  };

  auto is_digit = [](const tokent &token)
  { return token.text.size() == 1 && isdigit(token.text[0]); };

  std::string name = substitute(first);

  // Does the next token continue the name? Digits are separate tokens.
  bool continues = false;

  while(true)
  {
    if(tokenizer().peek_double_backtick())
    {
      require_standard(verilog_standardt::SV2005, "``");
      tokenizer().next_token();
      tokenizer().next_token();
      continues = true;
    }
    else if(
      continues &&
      (tokenizer().peek().is_identifier() || is_digit(tokenizer().peek())))
    {
      const auto token = tokenizer().next_token();
      name += substitute(token);
      continues = is_digit(token);
    }
    else
      return name;
  }
}

/*******************************************************************\

Function: verilog_preprocessort::drain_contexts

  Inputs: the size of the context stack to return to

 Outputs: the text of the contexts above that size

 Purpose: Expands the topmost contexts into a string, as opposed to
          the output.

\*******************************************************************/

std::string verilog_preprocessort::drain_contexts(std::size_t depth)
{
  std::string result;

  while(context_stack.size() > depth)
  {
    if(tokenizer().eof())
    {
      context_stack.pop_back();
      continue;
    }

    const auto token = tokenizer().next_token();
    result += expand_token(token);
  }

  return result;
}

/*******************************************************************\

Function: verilog_preprocessort::expand_token

  Inputs: a token that has been read from the topmost context

 Outputs: the text of the token, with macros and macro arguments
          expanded

 Purpose:

\*******************************************************************/

std::string verilog_preprocessort::expand_token(const tokent &token)
{
  if(token == '`')
  {
    // Double backticks only separate tokens.
    if(tokenizer().peek() == '`')
    {
      directive();
      return {};
    }
    else
      return expand_macro_use();
  }

  auto a_it = context().define_arguments.find(token.text);
  if(a_it == context().define_arguments.end())
    return token.text;
  else
    return expand_argument(a_it->second);
}

/*******************************************************************\

Function: verilog_preprocessort::expand_argument

  Inputs: a macro argument

 Outputs: the text of the argument, with any macros expanded

 Purpose:

\*******************************************************************/

std::string
verilog_preprocessort::expand_argument(const define_argumentt &argument)
{
  const auto depth = context_stack.size();
  context_stack.emplace_back(argument.tokens, argument.expanding);
  return drain_contexts(depth);
}

/*******************************************************************\

Function: verilog_preprocessort::file_or_line_macro

  Inputs: __FILE__ or __LINE__

 Outputs: the expansion

 Purpose: 1800-2017 22.13: `__FILE__ is a string literal, and
          `__LINE__ is a decimal number. In the text of a macro,
          these are the file and line of the macro use.

\*******************************************************************/

std::string verilog_preprocessort::file_or_line_macro(const std::string &name)
{
  require_standard(verilog_standardt::SV2009, "`" + name);

  auto &file_context = topmost_file_context();

  if(name == "__FILE__")
    return verilog_string_literal(file_context.filename_as_string());
  else
    return std::to_string(file_context.tokenizer->line_no());
}

/*******************************************************************\

Function: verilog_preprocessort::expand_macro_use

  Inputs:

 Outputs: the text of the expansion

 Purpose: Expands the use of a macro in the arguments of a
          directive. The backtick has been read already.

\*******************************************************************/

std::string verilog_preprocessort::expand_macro_use()
{
  const auto name_token = tokenizer().next_token();

  if(!name_token.is_identifier())
    throw verilog_preprocessor_errort()
      << "expecting an identifier after backtick";

  const auto name = directive_name(name_token);

  if(name == "__FILE__" || name == "__LINE__")
    return file_or_line_macro(name);

  if(compiler_directives.count(name) != 0)
    throw verilog_preprocessor_errort()
      << "preprocessor directive inside the arguments of a directive: `"
      << name;

  const auto depth = context_stack.size();
  macro_use(name);
  return drain_contexts(depth);
}

/*******************************************************************\

Function: verilog_preprocessort::line_directive

  Inputs:

 Outputs:

 Purpose: 1800-2017 22.12: `line number "filename" level
          sets the line number and file name of the following line.

\*******************************************************************/

void verilog_preprocessort::line_directive()
{
  if(!condition)
  {
    tokenizer().skip_until_eol();
    return;
  }

  // expand any macros in the arguments
  std::string text;

  while(!tokenizer().eof() && tokenizer().peek() != '\n')
  {
    const auto token = tokenizer().next_token();
    text += expand_token(token);
  }

  const auto arguments = split_arguments(verilog_preprocessor_tokenize(text));

  if(arguments.size() != 3)
    throw verilog_preprocessor_errort()
      << "`line: expected number \"filename\" level";

  const auto &number = arguments[0].text;

  // the parser reads the number as int
  if(
    number.size() > 9 ||
    number.find_first_not_of("0123456789") != std::string::npos)
  {
    throw verilog_preprocessor_errort() << "`line: expected a line number";
  }

  const std::size_t line_no = std::stoul(number);

  if(line_no == 0)
    throw verilog_preprocessor_errort()
      << "`line: the line number shall be a positive integer (22.12)";

  const auto &level = arguments[2].text;

  if(level != "0" && level != "1" && level != "2")
    throw verilog_preprocessor_errort()
      << "`line: the level shall be 0, 1 or 2 (22.12)";

  if(!arguments[1].is_string_literal())
    throw verilog_preprocessor_errort() << "`line: expected a quoted file name";

  // The text of a macro has no lines of its own.
  if(!context().is_file())
    return;

  if(tokenizer().peek() == '\n')
    tokenizer().next_token(); // eat

  context().line_directive_file = arguments[1].string_literal_value();
  tokenizer().set_line_no(line_no);

  // pass on to the parser
  emit_line_directive(level[0] - '0');
}

/*******************************************************************\

Function: verilog_preprocessort::macro_use

  Inputs: the name of the macro

 Outputs:

 Purpose: Reads the arguments of the use of a macro, if any, and
          creates a new context for its text.

\*******************************************************************/

void verilog_preprocessort::macro_use(const std::string &name)
{
  definest::const_iterator it = defines.find(name);

  if(it == defines.end())
  {
    throw verilog_preprocessor_errort()
      << "macro `" << name << " is not defined";
  }

  // 1800-2023 22.5.1: the text of a macro must not contain a use
  // of the same macro, directly or indirectly.
  if(context().expanding.find(name) != context().expanding.end())
  {
    throw verilog_preprocessor_errort() << "recursive use of macro `" << name;
  }

  // Found it!
  // Parse the arguments, if any.
  auto arguments = parse_define_arguments(name, it->second);

  // Create a new context. We then continue in that context.
  expandingt expanding = context().expanding;
  expanding.insert(name);
  context_stack.emplace_back(it->second.tokens, std::move(expanding));
  context().define_arguments = std::move(arguments);
}

/*******************************************************************\

Function: verilog_preprocessort::directive

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

void verilog_preprocessort::directive()
{
  // After the backtick we expect:
  // 1) an identifier
  // 2) another backtick (double backtick)
  const auto directive_token = tokenizer().next_token();

  // Double backtick?
  if(directive_token == '`')
  {
    // 1800-2005 23.2
    require_standard(verilog_standardt::SV2005, "``");
    // these simply separate tokens -- do not emit anything
    return;
  }

  if(!directive_token.is_identifier())
    throw verilog_preprocessor_errort()
      << "expecting an identifier after backtick";

  const std::string text = directive_name(directive_token);

  if(text=="define")
  {
    if(!condition)
    {
      // Ignore, including any lines that continue the macro text.
      tokenizer().in_macro_text = true;
      while(!tokenizer().eof() && tokenizer().peek() != '\n')
      {
        auto token = tokenizer().next_token();
        if(token == '\\' && tokenizer().peek() == '\n')
          tokenizer().next_token();
      }
      tokenizer().in_macro_text = false;
      return;
    }

    // skip whitespace
    tokenizer().skip_ws();

    // we expect an identifier after `define
    const auto identifier_token = tokenizer().next_token();

    if(!identifier_token.is_identifier())
      throw verilog_preprocessor_errort()
        << "expecting an identifier after `define";

    auto &identifier = identifier_token.text;

    // 1800-2017 22.5.1: "All compiler directives shall be considered
    // predefined macro names; it shall be illegal to redefine a compiler
    // directive as a macro name."
    if(compiler_directives.count(identifier) != 0)
      throw verilog_preprocessor_errort()
        << "compiler directive `" << identifier
        << " cannot be redefined as a macro";

    auto &define = defines[identifier];

    // A repeated `define replaces any previous definition (1800-2017
    // 22.5.1: "the most recent definition ... is used"). Reset the entry
    // so parameters and tokens are not appended to a stale definition.
    define = definet{};

    // Is there a parameter list?
    // These have been introduced in Verilog 2001.
    // 1800-2017: "The left parenthesis shall follow the text macro name
    // immediately, with no space in between."
    if(tokenizer().peek() == '(')
    {
      define.has_parameter_list = true;
      define.parameters = parse_define_parameters();
    }

    // skip whitespace
    tokenizer().skip_ws();

    // Read any tokens until end of line,
    // but note that \n can be escaped with a backslash.
    // Note that any defines in this sequence
    // are not expanded at this point.
    // One-line comments ending in a backslash also continue
    // the macro text on the next line (1800-2017 22.5.1).
    tokenizer().in_macro_text = true;

    while(!tokenizer().eof() && tokenizer().peek() != '\n')
    {
      auto token = tokenizer().next_token();
      if(token == '`' && tokenizer().peek().is_string_literal())
      {
        // `"...`" (1800-2017 22.5.1)
        require_standard(verilog_standardt::SV2005, "`\"");
        auto stringified = tokenize_stringified(read_stringified());
        define.tokens.insert(
          define.tokens.end(),
          std::make_move_iterator(stringified.begin()),
          std::make_move_iterator(stringified.end()));
      }
      else if(token == '"')
      {
        // an unterminated string literal
        throw verilog_preprocessor_errort()
          << "macro text shall not be split across string literals";
      }
      else if(token == '\\' && tokenizer().peek() == '\n')
      {
        // 1800-2017 22.5.1: "The newline character preceded by a
        // backslash shall be replaced in the expanded macro with a
        // newline character (but without the preceding backslash
        // character)."
        define.tokens.push_back(tokenizer().next_token());
      }
      else
        define.tokens.push_back(std::move(token));
    }

    tokenizer().in_macro_text = false;

#ifdef DEBUG
    std::cout << "DEFINE: >" << identifier << "< = >";
    for(auto &t : define.tokens)
      std::cout << t;
    std::cout << '<' << std::endl;
#endif
  }
  else if(text=="undef")
  {
    if(!condition)
    {
      // ignore
      tokenizer().skip_until_eol();
      return;
    }

    // skip whitespace
    tokenizer().skip_ws();

    // we expect an identifier after `undef
    const auto identifier_token = tokenizer().next_token();

    if(!identifier_token.is_identifier())
      throw verilog_preprocessor_errort()
        << "expecting an identifier after `undef";

    auto &identifier = identifier_token.text;

    tokenizer().skip_until_eol();

    definest::iterator it=defines.find(identifier);

    if(it!=defines.end())
    {
      // found it! remove it!
      defines.erase(it);
    }
  }
  else if(text == "undefineall")
  {
    if(!condition)
      return;

    // 1800-2009 22.5.3
    require_standard(verilog_standardt::SV2009, "`undefineall");

    defines.clear();
  }
  else if(text=="ifdef" || text=="ifndef")
  {
    bool ifdef = text == "ifdef";

    const bool defined = parse_ifdef_condition("ifdef");

    // Only skip trailing whitespace, not the rest of the line: any further
    // tokens (in particular a nested `ifdef/`endif on the same line) must
    // still be processed. Skipping to end of line here would discard inline
    // directives and, inside a FALSE region, silently swallow the remainder
    // of the file.
    tokenizer().skip_ws();

    conditionalt conditional;

    if(ifdef)
      conditional.condition = defined;
    else
      conditional.condition = !defined;

    conditional.previous_condition=condition;
    conditionals.push_back(conditional);
    condition=conditional.get_cond();
  }
  else if(text=="else")
  {
    if(conditionals.empty())
      throw verilog_preprocessor_errort() << "`else without `ifdef/`ifndef";

    // Only skip trailing whitespace; inline directives on the same line
    // must still be processed.
    tokenizer().skip_ws();

    conditionalt &conditional=conditionals.back();

    if(conditional.else_part)
    {
      throw verilog_preprocessor_errort() << "`else without `ifdef/`ifndef";
    }

    conditional.into_next_branch();
    conditional.else_part=true;
    condition=conditional.get_cond();
  }
  else if(text == "elsif")
  {
    if(conditionals.empty())
      throw verilog_preprocessor_errort() << "`elsif without `ifdef/`ifndef";

    const bool defined = parse_ifdef_condition("`elsif");

    // Only skip trailing whitespace; inline directives on the same line
    // must still be processed.
    tokenizer().skip_ws();

    conditionalt &conditional = conditionals.back();

    if(conditional.else_part)
    {
      throw verilog_preprocessor_errort() << "`elsif after `else";
    }

    conditional.into_next_branch();
    conditional.condition = defined;
    condition = conditional.get_cond();
  }
  else if(text=="endif")
  {
    if(conditionals.empty())
    {
      throw verilog_preprocessor_errort() << "`endif without `ifdef/`ifndef";
    }

    // Only skip trailing whitespace; inline directives on the same line
    // must still be processed.
    tokenizer().skip_ws();

    conditionals.pop_back();

    if(conditionals.empty())
      condition=true;
    else
      condition=conditionals.back().get_cond();
  }
  else if(text=="include")
  {
    if(!condition)
    {
      // ignore the rest of the line, if any
      if(context().is_file())
        tokenizer().skip_until_eol();
      return;
    }

    // skip whitespace
    tokenizer().skip_ws();

    // only white space may follow the file name in the text of a macro
    auto check_rest = [](const std::string &text, std::size_t pos)
    {
      if(text.find_first_not_of(" \t\v\f\r\n", pos) != std::string::npos)
        throw verilog_preprocessor_errort()
          << "`include: only white space or a comment may follow the file name";
    };

    if(tokenizer().eof() || tokenizer().peek() == '\n')
      throw verilog_preprocessor_errort()
        << "expecting a file name after `include";

    // We expect the file name to be one of:
    // <filename> -- include paths only
    // "filename" -- relative path, then include paths.
    std::string given_filename;
    bool include_paths_only;

    // The "filename" form is a single string-literal token (possibly
    // supplied via a macro argument); the <filename> form may span
    // several tokens, up to the closing '>'.
    auto first_token = tokenizer().next_token();

    // Macros are expanded (1800-2017 22.5.1), and a macro argument is
    // substituted when the `include was produced by expanding a macro
    // whose argument is (part of) the file name (1800-2017 22.4).
    std::string first = expand_token(first_token);

    // the expansion of a macro may begin with white space
    first.erase(0, first.find_first_not_of(" \t\v\f\r\n"));

    if(!first.empty() && first[0] == '"')
    {
      include_paths_only = false;
      auto quote_pos = first.find('"', 1);
      if(quote_pos == std::string::npos)
        throw verilog_preprocessor_errort()
          << "expected closing \" in include directive";
      given_filename = std::string(first, 1, quote_pos - 1);
      check_rest(first, quote_pos + 1);
    }
    else if(!first.empty() && first[0] == '<')
    {
      include_paths_only = true;
      std::string argument = first;
      while(argument.find('>', 1) == std::string::npos && !tokenizer().eof() &&
            tokenizer().peek() != '\n')
      {
        auto token = tokenizer().next_token();
        argument += expand_token(token);
      }
      auto gt_pos = argument.find('>', 1);
      if(gt_pos == std::string::npos)
        throw verilog_preprocessor_errort()
          << "expected closing > in include directive";
      given_filename = std::string(argument, 1, gt_pos - 1);
      check_rest(argument, gt_pos + 1);
    }
    else
    {
      throw verilog_preprocessor_errort()
        << "expecting either \" or < after `include";
    }

    // Resolve the file relative to the innermost enclosing file, not the
    // macro-expansion context (whose path is empty).
    auto full_path = find_include_file(
      topmost_file_context().path, given_filename, include_paths_only);

    auto in = new std::ifstream(full_path);

    if(!*in)
      throw verilog_preprocessor_errort() << "failed to open an include file";

    // 1800-2017 22.4: only white space or a comment may follow the file
    // name on the line. When the directive was read straight from a
    // file, consume the rest of the line and the newline. When it is the
    // result of a macro expansion, any following tokens belong to the
    // macro text and are processed normally once the include has been
    // read.
    if(context().is_file())
    {
      tokenizer().skip_until_eol();
      tokenizer().next_token(); // eat the \n
    }

    // An `include produced by a macro expansion is part of the
    // expansion of that macro.
    expandingt expanding = context().expanding;
    context_stack.emplace_back(true, in, full_path);
    context().expanding = std::move(expanding);
    emit_line_directive(1); // 'enter'
    // we now continue in the new context
  }
  else if(text == "line")
  {
    line_directive();
  }
  else if(text=="resetall")
  {
    // Passed on to the parser, which checks that the directive
    // is not given within a design element (1800-2017 22.3).
    tokenizer().skip_until_eol();
    if(condition)
      out << "`resetall";
  }
  else if(text=="timescale")
  {
    // The time unit and precision are ignored, but checked.
    std::string arguments;
    while(true)
    {
      auto &token = tokenizer().peek();
      if(token == '\n' || token.is_eof())
        break;
      if(!token.is_ws())
        arguments += token.text;
      tokenizer().next_token(); // eat
    }

    if(condition)
      check_timescale(arguments);
  }
  else if(text=="celldefine")
  {
    // ignored
    tokenizer().skip_until_eol();
  }
  else if(text=="endcelldefine")
  {
    // ignored
    tokenizer().skip_until_eol();
  }
  else if(text == "pragma")
  {
    // 1800-2017 22.11: the pragma name is required
    tokenizer().skip_ws();
    if(condition && !tokenizer().peek().is_identifier())
      throw verilog_preprocessor_errort()
        << "`pragma: expected a pragma name (22.11)";

    // otherwise ignored
    tokenizer().skip_until_eol();
  }
  else if(text == "unconnected_drive")
  {
    // 1800-2017 22.9: the argument is pull1 or pull0
    auto arguments = directive_arguments();

    if(!condition)
      return;

    if(
      arguments.size() != 1 ||
      (arguments[0].text != "pull0" && arguments[0].text != "pull1"))
    {
      throw verilog_preprocessor_errort()
        << "`unconnected_drive: expected pull0 or pull1 (22.9)";
    }

    // otherwise ignored
  }
  else if(text == "nounconnected_drive")
  {
    // 1800-2017 22.9
    auto arguments = directive_arguments();

    if(!condition)
      return;

    if(!arguments.empty())
      throw verilog_preprocessor_errort()
        << "`nounconnected_drive does not take arguments";

    // otherwise ignored
  }
  else if(text == "begin_keywords")
  {
    // 1800-2017 22.14: `begin_keywords "version_specifier"
    auto arguments = directive_arguments();

    if(!condition)
      return;

    if(
      arguments.size() != 1 || !arguments[0].is_string_literal() ||
      !verilog_standard_from_string(arguments[0].string_literal_value())
         .has_value())
    {
      throw verilog_preprocessor_errort()
        << "`begin_keywords expects a version specifier";
    }

    // passed on to the scanner, which selects the set of keywords
    out << "`begin_keywords " << arguments[0].text << '\n';

    if(tokenizer().peek() == '\n')
      tokenizer().next_token(); // eat
    parser_line_no = tokenizer().line_no();
  }
  else if(text == "end_keywords")
  {
    // 1800-2017 22.14
    if(condition)
      out << "`end_keywords ";
  }
  else if(text == "default_nettype")
  {
    if(!condition)
    {
      tokenizer().skip_until_eol();
      return;
    }

    // pass through
    out << '`' << text;
    while(true)
    {
      auto token = tokenizer().peek();
      if(token.is_eof())
        break;
      out << token.text;
      tokenizer().next_token(); // eat
      if(token == '\n')
        break;
    }
  }
  else if(text == "__FILE__" || text == "__LINE__")
  {
    if(condition)
      out << file_or_line_macro(text);
  }
  else
  {
    // check defines
    if(!condition)
      return; // ignore

    macro_use(text);
  }
}
