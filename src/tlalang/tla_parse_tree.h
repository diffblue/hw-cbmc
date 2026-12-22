/*******************************************************************\

Module: TLA+ Parse Tree

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ Parse Tree

#ifndef CPROVER_TLALANG_TLA_PARSE_TREE_H
#define CPROVER_TLALANG_TLA_PARSE_TREE_H

#include <util/irep.h>
#include <util/source_location.h>

#include <iosfwd>
#include <memory>
#include <string>
#include <utility>
#include <vector>

/// A node of a TLA+ expression.
class tla_nodet
{
public:
  enum class kindt
  {
    IDENT,         // text = name; operands = arguments of Op(args)
    NUMBER,        // text = decimal digits
    STRING,        // text = value (unescaped)
    AT,            // @ in EXCEPT
    INFIX,         // text = canonical operator; n >= 2 operands
    PREFIX,        // text = operator; one operand
    POSTFIX,       // text = operator (', ^+, ^*, ^#); one operand
    BULLETS,       // text = /\ or \/; bulleted list, operands = items
    SET_ENUM,      // {a, b, c}
    SET_FILTER,    // {x \in S : P}; operands = bound, P
    SET_MAP,       // {e : x \in S, ...}; operands = e, bounds...
    BOUND,         // operands = pattern (IDENT or TUPLE of IDENTs), [set]
    FUN_CONSTR,    // [x \in S |-> e]; operands = e, bounds...
    FUN_SET,       // [S -> T]
    RECORD,        // [a |-> e, ...]; operands = FIELD nodes
    RECORD_SET,    // [a : S, ...]; operands = FIELD nodes
    FIELD,         // text = field name; one operand
    EXCEPT,        // [f EXCEPT ...]; operands = f, EXCEPT_UPDATEs
    EXCEPT_UPDATE, // operands = path elements..., value
    EXCEPT_INDEX,  // ![a] or ![a, b]; operands = index expressions
    EXCEPT_FIELD,  // !.a; text = field name
    ACTION_BOX,    // [A]_v; operands = A, v
    ACTION_ANGLE,  // <<A>>_v; operands = A, v
    TUPLE,         // <<a, b>>
    IF,            // operands = cond, then, else
    CASE,          // operands = CASE_ARMs, optionally CASE_OTHER last
    CASE_ARM,      // operands = guard, value
    CASE_OTHER,    // operands = value
    LET,           // operands = body; definitions in `definitions`
    QUANT,         // text = \E, \A, \EE, \AA; operands = bounds..., body
    CHOOSE,        // operands = bound, body
    FUN_APPLY,     // f[a, b]; operands = f, args...
    FIELD_ACCESS,  // r.a; text = field name; one operand
    FAIRNESS,      // text = WF or SF; operands = subscript, action
    INSTANCE_REF,  // no longer produced: M!Op(args) is an IDENT "M!Op"
    LAMBDA,        // LAMBDA x, y : e; unsupported
  };

  tla_nodet(kindt _kind, std::string _text, unsigned _line, unsigned _column)
    : kind(_kind), text(std::move(_text)), line(_line), column(_column)
  {
  }

  kindt kind;
  std::string text;
  std::vector<tla_nodet> operands;
  unsigned line, column;

  /// true if the expression was written in parentheses
  bool parenthesized = false;

  /// set by INSTANCE for a construct that the lowering rejects as
  /// unsupported when it evaluates it
  std::string unsupported;

  // Set by INSTANCE for ENABLED of an instantiated module, whose primed
  // variables ENABLED binds (Specifying Systems, section 17.8).

  /// The node is the substitution for a variable of the instantiated
  /// module inside ENABLED.  Unprimed, it is the substitution; primed,
  /// it is the variable with this name that ENABLED binds.
  std::string bound_by_enabled;

  /// On ENABLED and WF/SF: the prefix of the instance whose variables
  /// are bound.  On an enabled_twin: the prefix of its instance.
  std::string enabled_instance;

  /// On an argument of an operator, or the body of a LET definition, of
  /// an instantiated module: the version for inside ENABLED of that
  /// instance.
  std::shared_ptr<const tla_nodet> enabled_twin;

  /// LET definitions; only used for kindt::LET
  std::vector<class tla_definitiont> definitions;

  void output(std::ostream &) const;
};

/// An operator or function definition.
class tla_definitiont
{
public:
  enum class kindt
  {
    OPERATOR, // Op(p, q) == body or a infix b == body
    FUNCTION, // f[x \in S] == body; bounds in `bounds`
    INSTANCE, // M == INSTANCE N WITH ...; no body
  };

  kindt kind = kindt::OPERATOR;
  std::string name;
  std::vector<std::string> parameters;
  std::vector<tla_nodet> bounds; // FUNCTION only
  std::vector<tla_nodet> body;   // exactly one element
  bool is_local = false;
  unsigned line = 0, column = 0;

  /// INSTANCE only: the instantiated module
  std::string instance_module;

  /// INSTANCE only: the substitutions of WITH, in the scope of the
  /// instantiating module
  std::vector<std::pair<std::string, tla_nodet>> instance_substitutions;

  const tla_nodet &body_expr() const
  {
    return body.front();
  }

  void output(std::ostream &) const;
};

class tla_modulet
{
public:
  std::string name;
  std::string file;
  unsigned line = 0;
  std::vector<std::string> extends;

  struct declarationt
  {
    std::string name;
    unsigned line, column;
    std::string type_annotation; // from \* @type: ...
  };

  std::vector<declarationt> constants;
  std::vector<declarationt> variables;
  std::vector<tla_definitiont> definitions;

  struct assumptiont
  {
    std::string name;
    std::vector<tla_nodet> expr; // exactly one element
    unsigned line, column;
    /// AXIOM rather than ASSUME or ASSUMPTION
    bool axiom = false;
  };

  std::vector<assumptiont> assumptions;

  /// unnamed INSTANCE M
  struct instancet
  {
    std::string module;
    bool is_local;
    unsigned line, column;
    /// the substitutions of WITH
    std::vector<std::pair<std::string, tla_nodet>> substitutions;
  };

  std::vector<instancet> instances;

  /// named instances, N == INSTANCE M WITH ...; kind INSTANCE
  std::vector<tla_definitiont> named_instances;

  void output(std::ostream &) const;
};

class tla_parse_treet
{
public:
  std::vector<tla_modulet> modules;

  void output(std::ostream &) const;
};

/// Builds a source location for a node of the given file.
source_locationt
tla_location(const std::string &file, unsigned line, unsigned column);

#endif // CPROVER_TLALANG_TLA_PARSE_TREE_H
