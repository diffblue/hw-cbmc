/*******************************************************************\

Module: Symbolic TLA+ Values

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// Symbolic TLA+ Values
///
/// A TLA+ value is represented symbolically, i.e., its scalar parts are
/// expressions over the state variables.  Sets are lists of guarded
/// elements; a list may contain the same value more than once.
/// Functions (including records and tuples) have a constant domain,
/// given as a list of constant keys.  Large or infinite sets are kept
/// lazy (e.g., Nat, a..b, [S -> T], SUBSET S) until they are enumerated.

#ifndef CPROVER_TLALANG_TLA_VALUE_H
#define CPROVER_TLALANG_TLA_VALUE_H

#include <util/expr.h>
#include <util/mp_arith.h>

#include <memory>
#include <optional>
#include <string>
#include <vector>

class tla_valuet;
using tla_value_ptrt = std::shared_ptr<const tla_valuet>;

class tla_valuet
{
public:
  enum class kindt
  {
    BOOL,
    INT,
    ATOM, // strings and model values
    SET,
    FUN,
    LAZY_SET
  };

  enum class lazyt
  {
    NAT,
    INT,
    STRING,
    RANGE,   // args: lo, hi (INT values)
    FUNSET,  // args: domain set, range set
    RECSET,  // keys: field names (ATOMs); args: field sets
    SUBSET,  // args: the base set
    PRODUCT, // args: component sets
    DIFF,    // args: a, b; a \ b where a is infinite
    FILTER,  // args: base; {x \in base : P}, P in closure_node
  };

  explicit tla_valuet(kindt _kind) : kind(_kind)
  {
  }

  kindt kind;

  // BOOL, INT, ATOM
  exprt expr;

  // ATOM: the atom numbers that a non-constant value can have, sorted;
  // empty if not known
  std::vector<std::size_t> atoms;

  // INT: the possible values are within [lo, hi]
  mp_integer lo, hi;

  // SET: guarded elements
  std::vector<std::pair<exprt, tla_value_ptrt>> elements;

  // FUN: constant keys and the corresponding values; RECSET: field names
  std::vector<tla_value_ptrt> keys;
  std::vector<tla_value_ptrt> values;

  // LAZY_SET
  lazyt lazy = lazyt::NAT;
  std::vector<tla_value_ptrt> args;

  // FILTER: the SET_FILTER node, its environment and file
  const void *closure_node = nullptr;
  std::shared_ptr<const void> closure_env;
  std::string closure_file;

  // the type of a constant value, computed on demand (see
  // tla_loweringt::type_signature); empty for non-constant values
  mutable std::optional<std::string> signature;
  // all values of the same signature as this one can be compared with it
  mutable bool homogeneous = false;

  bool is_bool() const
  {
    return kind == kindt::BOOL;
  }

  bool is_int() const
  {
    return kind == kindt::INT;
  }

  bool is_atom() const
  {
    return kind == kindt::ATOM;
  }

  bool is_set() const
  {
    return kind == kindt::SET || kind == kindt::LAZY_SET;
  }

  bool is_fun() const
  {
    return kind == kindt::FUN;
  }
};

/// The finite representation of a state variable's values.
class tla_reprt
{
public:
  enum class kindt
  {
    BOOL,
    INT,
    ATOM,
    SET,
    FUN
  };

  kindt kind = kindt::BOOL;

  // INT
  mp_integer lo, hi;

  // ATOM: the allowed atom numbers
  std::vector<std::size_t> atoms;

  // SET: the universe, constant values
  std::vector<tla_value_ptrt> universe;

  // FUN
  std::vector<tla_value_ptrt> keys;
  std::vector<tla_reprt> ranges;
};

#endif // CPROVER_TLALANG_TLA_VALUE_H
