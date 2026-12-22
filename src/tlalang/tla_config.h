/*******************************************************************\

Module: TLC Model Configuration Files

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLC Model Configuration Files (.cfg)

#ifndef CPROVER_TLALANG_TLA_CONFIG_H
#define CPROVER_TLALANG_TLA_CONFIG_H

#include <optional>
#include <string>
#include <vector>

/// A constant value in a configuration file
class tla_config_valuet
{
public:
  enum class kindt
  {
    INT,
    STRING,
    BOOL,
    MODEL_VALUE,
    SET
  };

  kindt kind = kindt::INT;
  std::string text; // digits (with sign), string, TRUE/FALSE, name
  std::vector<tla_config_valuet> elements;
};

class tla_configt
{
public:
  std::string file;

  struct constantt
  {
    std::string name;
    unsigned line;
    // either a value, or a substitution `name <- operator'
    std::optional<tla_config_valuet> value;
    std::string substitution;
  };

  std::vector<constantt> constants;

  std::string init, next, specification;
  std::vector<std::string> invariants, properties, constraints;
  bool check_deadlock = true;

  // accepted and ignored
  std::vector<std::string> symmetry, view, alias;

  // rejected as unsupported
  std::vector<std::string> action_constraints, postconditions;

  struct entryt
  {
    std::string name;
    unsigned line;
  };

  /// line numbers, for messages
  std::vector<entryt> locations;
};

/// Parses a .cfg file; throws ebmc_errort.
tla_configt tla_parse_config(const std::string &text, const std::string &file);

#endif // CPROVER_TLALANG_TLA_CONFIG_H
