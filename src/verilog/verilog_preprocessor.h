#ifndef VERILOG_PREPROCESSOR_H
#define VERILOG_PREPROCESSOR_H

#include <util/invariant.h>
#include <util/irep.h>
#include <util/preprocessor.h>
#include <util/string_hash.h>

#include "verilog_preprocessor_tokenizer.h"
#include "verilog_standard.h"

#include <filesystem>
#include <list>
#include <map>
#include <optional>
#include <set>

class verilog_preprocessort:public preprocessort
{
public:
  virtual void preprocessor();

  verilog_preprocessort(
    std::istream &_in,
    std::ostream &_out,
    message_handlert &_message_handler,
    const std::string &_filename,
    const std::list<std::string> &_include_paths,
    const std::list<std::string> &_initial_defines,
    verilog_standardt _standard)
    : preprocessort(_in, _out, _message_handler, _filename),
      include_paths(_include_paths),
      initial_defines(_initial_defines),
      standard(_standard)
  {
    condition=true;
  }

  virtual ~verilog_preprocessort() { }

protected:
  // from the command line
  const std::list<std::string> &include_paths;
  const std::list<std::string> &initial_defines;

  // the Verilog standard of the input file
  verilog_standardt standard;

  // throws an error when the standard is older than the given one
  void require_standard(verilog_standardt, const std::string &feature) const;

  using tokent = verilog_preprocessor_token_sourcet::tokent;

  struct definet
  {
    // A macro formal argument, with an optional default value
    // (1800-2017 22.5.1).
    struct parametert
    {
      std::string name;
      std::optional<std::vector<tokent>> default_value;
    };
    using parameterst = std::vector<parametert>;
    // Whether the definition has a formal argument list, which may be
    // empty, as in `define M() text.
    bool has_parameter_list = false;
    parameterst parameters;
    std::vector<tokent> tokens;
    definet() = default;
    explicit definet(std::vector<tokent> _tokens) : tokens(std::move(_tokens))
    {
    }
  };

  static std::string as_string(const std::vector<tokent> &);

  using definest = std::unordered_map<std::string, definet, string_hash>;
  definest defines;

  void directive();
  void line_directive();
  void macro_use(const std::string &name);

  // The name after a backtick, given its first token: substitutes macro
  // arguments, and joins the parts that are separated by ``.
  std::string directive_name(const tokent &);

  std::vector<tokent> directive_arguments();
  static std::vector<tokent> split_arguments(const std::vector<tokent> &);
  void check_timescale(const std::string &arguments);

  // The condition of `ifdef, `ifndef and `elsif: an identifier, or a
  // Boolean expression over identifiers (1800-2023 22.6).
  bool parse_ifdef_condition(const std::string &directive);
  std::filesystem::path find_include_file(
    const std::filesystem::path &including_file,
    const std::string &given_filename,
    bool include_paths_only);
  definet::parameterst parse_define_parameters();

  // `"...`" in macro text
  std::string read_stringified();
  static std::size_t stringified_end(const std::string &);
  static std::vector<tokent> tokenize_stringified(const std::string &);

  // The names of the macros whose expansion is in progress. A macro
  // must not be used in the text of its own expansion (1800-2023 22.5.1),
  // as this would yield an infinite expansion.
  using expandingt = std::set<std::string>;

  // An actual argument of a macro use, with the set of macros whose
  // expansion was in progress where the argument text came from.
  // An actual argument may contain a use of the same macro, e.g.,
  // `F(`F(x)), since the argument is not part of the macro's text.
  struct define_argumentt
  {
    std::vector<tokent> tokens;
    expandingt expanding;
  };

  using define_argumentst = std::map<std::string, define_argumentt>;
  define_argumentst
  parse_define_arguments(const std::string &name, const definet &);

  // the expansion of `__FILE__ or `__LINE__
  std::string file_or_line_macro(const std::string &name);

  // The text of an expansion inside the arguments of a directive
  std::string expand_token(const tokent &);
  std::string expand_macro_use();
  std::string expand_argument(const define_argumentt &);
  std::string drain_contexts(std::size_t depth);

  // for ifdef, else, endif
  
  bool condition;
  
  class conditionalt
  {
  public:
    // The current branch's own condition, i.e. whether the identifier
    // named by the most recent `ifdef/`ifndef/`elsif is defined.
    bool condition;
    // The condition of the enclosing scope, evaluated when the `ifdef/
    // `ifndef was seen.
    bool previous_condition;
    // Set once the trailing `else branch has been entered.
    bool else_part;
    // Set once any earlier branch in this `ifdef/`elsif/`else chain has
    // matched. A branch (and the trailing `else) may only be active if no
    // earlier branch has already matched.
    bool matched;

    conditionalt() : else_part(false), matched(false)
    {
    }

    // Fold the current branch's condition into the "already matched" flag.
    // Called before moving on to an `elsif or `else branch.
    void into_next_branch()
    {
      matched = matched || condition;
    }

    bool get_cond()
    {
      if(else_part)
        return previous_condition && !matched;
      else
        return previous_condition && !matched && condition;
    }
  };

  std::list<conditionalt> conditionals;

  class vector_token_sourcet : public verilog_preprocessor_token_sourcet
  {
  public:
    vector_token_sourcet(const std::vector<tokent> &_tokens)
      : tokens(_tokens), pos(tokens.begin())
    {
    }

    bool peek_double_backtick() override;

  protected:
    const std::vector<tokent> &tokens;
    std::vector<tokent>::const_iterator pos;
    void get_token_from_stream() override;
  };

  // To synchronize the parser's line number
  std::size_t parser_line_no = 0;
  void emit_line_directive(unsigned level);

  // for include and for `define
  class contextt
  {
  protected:
    bool deallocate_in;
    std::istream *in;

  public:
    std::filesystem::path path;
    verilog_preprocessor_token_sourcet *tokenizer;

    // the file name given by a `line directive, if any
    std::optional<std::string> line_directive_file;

    // the name of the file for messages, `__FILE__ and the parser
    std::string filename_as_string() const;

    // for `define with parameters
    define_argumentst define_arguments;

    // the macros whose expansion is in progress in this context
    expandingt expanding;

    contextt(
      bool _deallocate_in,
      std::istream *_in,
      std::filesystem::path _path)
      : deallocate_in(_deallocate_in),
        in(_in),
        path(std::move(_path)),
        tokenizer(new verilog_preprocessor_tokenizert(*in))
    {
    }

    contextt(const std::vector<tokent> &tokens, expandingt _expanding)
      : deallocate_in(false),
        in(nullptr),
        path(),
        tokenizer(new vector_token_sourcet(tokens)),
        expanding(std::move(_expanding))
    {
    }

    ~contextt()
    {
      delete tokenizer;
      if(deallocate_in)
        delete in;
    }

    source_locationt make_source_location() const;

    bool is_file() const
    {
      return !path.empty();
    }
  };

  std::list<contextt> context_stack;

  // the topmost context
  contextt &context()
  {
    PRECONDITION(!context_stack.empty());
    return context_stack.back();
  }

  // the topmost tokenizer
  verilog_preprocessor_token_sourcet &tokenizer()
  {
    return *(context().tokenizer);
  }

  // The topmost context that is a file, i.e. the innermost `include'd
  // file currently being processed, skipping over any macro expansion
  // contexts. The bottom of the stack is always the input file, so this
  // never fails once preprocessing has started.
  contextt &topmost_file_context()
  {
    for(auto it = context_stack.rbegin(); it != context_stack.rend(); ++it)
    {
      if(it->is_file())
        return *it;
    }
    UNREACHABLE;
  }
};

#endif
