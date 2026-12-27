/*******************************************************************\

Module: TLA+ to Transition System

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// TLA+ to Transition System, internal interface

#ifndef CPROVER_TLALANG_TLA_LOWERING_CLASS_H
#define CPROVER_TLALANG_TLA_LOWERING_CLASS_H

#include <util/message.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include "tla_instance.h"
#include "tla_lowering.h"
#include "tla_value.h"

#include <list>
#include <map>
#include <memory>
#include <optional>
#include <set>

class tla_loweringt
{
public:
  tla_loweringt(
    const std::vector<tla_modulet> &_modules,
    const tla_configt &_config,
    const tla_lowering_optionst &_options,
    message_handlert &_message_handler)
    : modules(_modules),
      config(_config),
      options(_options),
      message(_message_handler)
  {
  }

  transition_systemt operator()();

protected:
  transition_systemt empty_system();

protected:
  const std::vector<tla_modulet> &modules;
  const tla_configt &config;
  const tla_lowering_optionst options;
  messaget message;

  // ---------------------------------------------------------------
  // errors

  /// the file of the expression that is currently evaluated
  std::vector<std::string> file_stack;

  const std::string &current_file() const
  {
    return file_stack.back();
  }

  source_locationt location(const tla_nodet &) const;

  [[noreturn]] void unsupported(const tla_nodet &, const std::string &what);
  [[noreturn]] void error(const tla_nodet &, const std::string &message);
  [[noreturn]] void config_error(const std::string &message);

  /// thrown when an expression that must be constant is not
  struct not_constantt
  {
  };

  // ---------------------------------------------------------------
  // the environment

  struct envt;
  using env_ptrt = std::shared_ptr<const envt>;

  struct bindingt
  {
    enum class kindt
    {
      VALUE,
      THUNK,
      DEF
    };
    kindt kind = kindt::VALUE;
    tla_value_ptrt value;                 // VALUE
    const tla_nodet *node = nullptr;      // THUNK
    const tla_definitiont *def = nullptr; // DEF
    env_ptrt env;                         // THUNK, DEF
    std::string file;                     // THUNK, DEF
  };

  struct envt
  {
    std::string name;
    bindingt binding;
    env_ptrt parent;
  };

  static env_ptrt bind(env_ptrt parent, std::string name, bindingt binding)
  {
    auto e = std::make_shared<envt>();
    e->name = std::move(name);
    e->binding = std::move(binding);
    e->parent = std::move(parent);
    return e;
  }

  static env_ptrt
  bind_value(env_ptrt parent, std::string name, tla_value_ptrt value)
  {
    bindingt b;
    b.kind = bindingt::kindt::VALUE;
    b.value = std::move(value);
    return bind(std::move(parent), std::move(name), std::move(b));
  }

  static const bindingt *lookup(const env_ptrt &env, const std::string &name)
  {
    for(const envt *e = env.get(); e != nullptr; e = e->parent.get())
      if(e->name == name)
        return &e->binding;
    return nullptr;
  }

  // ---------------------------------------------------------------
  // global names

  struct global_deft
  {
    const tla_definitiont *def;
    std::string file;
  };

  std::map<std::string, global_deft> definitions;
  // definitions made for named assumptions
  std::list<tla_definitiont> assumption_definitions;
  std::map<std::string, tla_value_ptrt> constants;
  std::map<std::string, std::string> substitutions; // name <- definition
  std::vector<std::string> variables;
  std::set<std::string> variable_set;
  std::map<std::string, std::string> variable_annotations;
  std::map<std::string, std::string> annotation_files;
  std::map<std::string, std::pair<unsigned, unsigned>> annotation_locations;
  std::list<tla_nodet> annotation_nodes;
  std::set<std::string> extended_modules;
  // the modules whose declarations are global, and the definitions
  // that instances of the other modules make
  std::set<std::string> merged_modules;
  // integers that were converted from atoms, kept alive for references
  std::list<tla_value_ptrt> converted_values;
  std::list<tla_instance_definitiont> instance_definitions;

  // cache for constant-level definitions without parameters
  std::map<std::string, tla_value_ptrt> constant_cache;
  std::map<const tla_definitiont *, bool> constant_level_cache;
  std::set<std::string> definitions_in_progress;

  bool is_constant_level(const tla_nodet &, const env_ptrt &, unsigned depth);
  bool is_constant_level(const tla_definitiont &, unsigned depth);

  // ---------------------------------------------------------------
  // atoms (strings and model values)

  std::vector<std::string> atom_names; // strings are quoted
  std::map<std::string, std::size_t> atom_numbers;
  std::size_t atom_width = 1;

  void collect_atoms(const tla_nodet &);
  void collect_atoms(const tla_definitiont &);
  std::size_t atom_number(const std::string &name) const;
  std::string atom_text(std::size_t) const;
  /// the value of an atom that stands for an integer (options.int_atoms)
  std::optional<mp_integer> int_atom_value(std::size_t) const;
  /// the atom that stands for an integer
  exprt int_to_atom(const tla_valuet &, const tla_nodet &);
  /// the integer that an atom stands for; the atom itself if there is none
  tla_value_ptrt atom_to_int(const tla_value_ptrt &, const tla_nodet &);
  /// a string or model value, and an integer
  bool mixed_atom_int(const tla_valuet &a, const tla_valuet &b) const
  {
    return options.int_atoms &&
           ((a.is_atom() && b.is_int()) || (a.is_int() && b.is_atom()));
  }
  bool is_string_atom(std::size_t n) const
  {
    return !atom_names[n].empty() && atom_names[n][0] == '"';
  }

  // ---------------------------------------------------------------
  // expressions

  typet int_type() const;
  typet atom_type() const;
  mp_integer int_min() const;
  mp_integer int_max() const;

  static bool is_true(const exprt &);
  static bool is_false(const exprt &);
  static exprt mk_and(exprt, exprt);
  static exprt mk_or(exprt, exprt);
  static exprt mk_not(exprt);
  static exprt mk_implies(exprt, exprt);
  static exprt mk_conjunction(const std::vector<exprt> &);
  static exprt mk_disjunction(const std::vector<exprt> &);
  static exprt mk_if(exprt, exprt, exprt);
  static exprt mk_equal(exprt, exprt);

  // ---------------------------------------------------------------
  // values

  tla_value_ptrt make_bool(exprt) const;
  tla_value_ptrt make_bool(bool) const;
  tla_value_ptrt make_int(const mp_integer &, const tla_nodet &);
  tla_value_ptrt make_int(exprt, mp_integer lo, mp_integer hi) const;
  tla_value_ptrt make_atom(std::size_t) const;
  tla_value_ptrt make_atom(exprt) const;
  tla_value_ptrt make_atom(exprt, std::vector<std::size_t> atoms) const;
  std::vector<std::size_t> possible_atoms(const tla_valuet &) const;
  std::vector<std::size_t> int_atoms(const tla_valuet &, const tla_nodet &);
  tla_value_ptrt make_string(const std::string &) const;
  tla_value_ptrt
  make_set(std::vector<std::pair<exprt, tla_value_ptrt>> elements) const;
  tla_value_ptrt make_fun(
    std::vector<tla_value_ptrt> keys,
    std::vector<tla_value_ptrt> values) const;
  tla_value_ptrt make_tuple(std::vector<tla_value_ptrt>) const;
  tla_value_ptrt make_lazy(
    tla_valuet::lazyt,
    std::vector<tla_value_ptrt> args,
    std::vector<tla_value_ptrt> keys = {}) const;

  static std::optional<mp_integer> int_constant(const tla_valuet &);
  static std::optional<std::size_t> atom_constant(const tla_valuet &);
  static bool is_constant(const tla_valuet &);
  int compare(const tla_valuet &, const tla_valuet &) const;
  std::string to_string(const tla_valuet &) const;
  std::string kind_name(const tla_valuet &) const;

  // TLC reports an error when it compares values of different types,
  // e.g., an integer with a string, also when it builds a set (which it
  // sorts) or compares two sets or functions
  exprt is_string_value(const tla_valuet &) const;
  /// the condition under which TLC cannot compare the two values
  exprt incomparable(const tla_valuet &, const tla_valuet &) const;
  /// lower and upper bound on the number of elements of a SET value
  std::pair<std::size_t, std::size_t> set_size_bounds(const tla_valuet &) const;
  /// two SET values that have different numbers of elements
  bool set_sizes_differ(const tla_valuet &, const tla_valuet &) const;
  exprt incomparable_elements(
    const std::vector<std::pair<exprt, tla_value_ptrt>> &,
    const std::vector<std::pair<exprt, tla_value_ptrt>> &) const;
  /// records an error if a set or domain would mix incomparable values
  void check_comparable(
    const std::vector<std::pair<exprt, tla_value_ptrt>> &,
    const tla_nodet &);
  std::string type_signature(const tla_valuet &) const;

  // operations, which may record evaluation errors
  exprt
  equal(const tla_value_ptrt &, const tla_value_ptrt &, const tla_nodet &);
  exprt
  member(const tla_value_ptrt &, const tla_value_ptrt &, const tla_nodet &);
  exprt
  subseteq(const tla_value_ptrt &, const tla_value_ptrt &, const tla_nodet &);
  tla_value_ptrt enumerate(const tla_value_ptrt &, const tla_nodet &);
  tla_value_ptrt ite(
    const exprt &,
    const tla_value_ptrt &,
    const tla_value_ptrt &,
    const tla_nodet &);
  tla_value_ptrt
  apply(const tla_value_ptrt &, const tla_value_ptrt &, const tla_nodet &);
  tla_value_ptrt cardinality(const tla_value_ptrt &, const tla_nodet &);
  tla_value_ptrt
  set_union(const tla_value_ptrt &, const tla_value_ptrt &, const tla_nodet &);
  tla_value_ptrt set_intersection(
    const tla_value_ptrt &,
    const tla_value_ptrt &,
    const tla_nodet &);
  tla_value_ptrt set_difference(
    const tla_value_ptrt &,
    const tla_value_ptrt &,
    const tla_nodet &);
  tla_value_ptrt arith(
    const std::string &op,
    const tla_value_ptrt &,
    const tla_value_ptrt &,
    const tla_nodet &);
  exprt domain_equal(
    const std::vector<tla_value_ptrt> &keys,
    const tla_value_ptrt &set,
    const tla_nodet &);
  tla_value_ptrt normalize(const tla_value_ptrt &) const;
  std::optional<std::size_t>
  find_key(const std::vector<tla_value_ptrt> &, const tla_valuet &) const;

  tla_value_ptrt expect_bool(const tla_value_ptrt &, const tla_nodet &);
  const tla_valuet &
  expect_int(const tla_value_ptrt &, const tla_nodet &, const char *what);
  void expect_set(const tla_value_ptrt &, const tla_nodet &, const char *what);

  // ---------------------------------------------------------------
  // evaluation

  enum class modet
  {
    CONSTANT,   // no state variables
    STATE,      // state predicate
    ACTION,     // TLC-style evaluation of an action into branches
    RELATIONAL, // x' is the next-state value
    INIT,       // TLC-style evaluation of Init into branches
    SHAPE       // like INIT, to infer the shapes of the variables
  };

  struct brancht
  {
    exprt guard = true_exprt();
    std::map<std::string, tla_value_ptrt> bindings;
    // Init: the bound value is in the domain of the variable
    std::map<std::string, exprt> in_domain;
    // variables that are bound to their own state symbols (Init)
    std::set<std::string> self_bound;
  };

  modet mode = modet::CONSTANT;
  unsigned prime_depth = 0;
  brancht *current_branch = nullptr;
  std::vector<exprt> path;
  unsigned eval_depth = 0;

  struct contextt
  {
    modet mode;
    unsigned prime_depth;
    brancht *branch;
    std::vector<exprt> path;
    std::size_t file_depth;
    unsigned eval_depth;
  };

  contextt save_context() const
  {
    return contextt{
      mode, prime_depth, current_branch, path, file_stack.size(), eval_depth};
  }

  void restore_context(contextt c)
  {
    mode = c.mode;
    prime_depth = c.prime_depth;
    current_branch = c.branch;
    path = std::move(c.path);
    file_stack.resize(c.file_depth);
    eval_depth = c.eval_depth;
  }

  // Evaluation errors: state predicates (over the current state).  An
  // error is either one that TLC reports, or a limit of the translation
  // (a value outside a domain that is not given by a configured
  // invariant, a choice of TLC that is not known, an integer outside
  // the bit width when it is not TLC's).  The two are reported by the
  // properties well_defined and within_limits.
  std::vector<exprt> wd_errors;
  std::vector<bool> wd_limits; // parallel to wd_errors
  // errors in Init, as conditions over the choices of the branch
  std::vector<exprt> init_errors;
  std::vector<bool> init_limits;
  // errors in action properties, over current and next state
  std::vector<exprt> relational_errors;
  std::vector<bool> relational_limits;
  std::set<std::string> error_messages;

  /// records an error that TLC reports
  void add_error(exprt condition, const tla_nodet &, const std::string &);
  /// records a condition beyond the limits of the translation
  void add_limit(exprt condition, const tla_nodet &, const std::string &);
  void add_condition(
    exprt condition,
    const tla_nodet &,
    const std::string &,
    bool limit);
  void push_wd(exprt condition, bool limit)
  {
    wd_errors.push_back(std::move(condition));
    wd_limits.push_back(limit);
  }

  tla_value_ptrt eval(const tla_nodet &, const env_ptrt &);
  exprt eval_bool(const tla_nodet &, const env_ptrt &);
  tla_value_ptrt eval_ident(const tla_nodet &, const env_ptrt &);
  tla_value_ptrt eval_infix(const tla_nodet &, const env_ptrt &);
  tla_value_ptrt eval_prefix(const tla_nodet &, const env_ptrt &);
  tla_value_ptrt
  eval_junction(bool is_and, const std::vector<tla_nodet> &, const env_ptrt &);
  tla_value_ptrt eval_quantifier(const tla_nodet &, const env_ptrt &);
  tla_value_ptrt eval_except(const tla_nodet &, const env_ptrt &);
  tla_value_ptrt except_update(
    const tla_value_ptrt &,
    const tla_nodet &update,
    std::size_t index,
    const env_ptrt &);
  tla_value_ptrt eval_case(const tla_nodet &, const env_ptrt &);
  tla_value_ptrt eval_case_strict(const tla_nodet &, const env_ptrt &);
  tla_value_ptrt eval_choose(const tla_nodet &, const env_ptrt &);
  tla_value_ptrt eval_choose_symbolic(const tla_nodet &, const env_ptrt &);

  // --tla-strict: CHOOSE is a choice function (Specifying Systems,
  // section 16.1.2), and a property is valid only if it holds for every
  // choice function.  The choice is represented by one frozen state
  // component per set of candidates, which all CHOOSE and CASE
  // expressions with that set share, as CHOOSE x : P equals
  // CHOOSE x : Q when P and Q are equivalent.
  struct choicet
  {
    exprt index;
    std::vector<tla_value_ptrt> candidates;
  };
  std::map<std::string, choicet> choices;
  /// the choice among constant candidates
  tla_value_ptrt choose_among(std::vector<tla_value_ptrt>, const tla_nodet &);
  /// the choice among constant values, each with the condition under
  /// which it is a candidate; nullptr if there are too many candidates
  tla_value_ptrt choose_strict(
    const std::vector<std::pair<exprt, tla_value_ptrt>> &,
    const tla_nodet &);
  static constexpr std::size_t max_strict_candidates = 8;
  tla_value_ptrt eval_builtin(
    const std::string &,
    const tla_nodet &,
    const env_ptrt &,
    bool &found);
  tla_value_ptrt apply_definition(
    const tla_definitiont &,
    const std::string &file,
    const env_ptrt &closure,
    const tla_nodet &call,
    const std::vector<tla_nodet> &args,
    const env_ptrt &caller);
  tla_value_ptrt variable_value(const std::string &, const tla_nodet &);

  // ENABLED of an instantiated module binds the primed variables of that
  // module (Specifying Systems, section 17.8); tla_instance.h makes the
  // copies for inside such an ENABLED.

  /// the prefixes of the instances whose ENABLED is being evaluated
  std::vector<std::string> enabled_instances;
  struct enabled_instancet
  {
    std::vector<std::string> &stack;
    enabled_instancet(std::vector<std::string> &_stack, const std::string &p)
      : stack(_stack)
    {
      stack.push_back(p);
    }
    ~enabled_instancet()
    {
      stack.pop_back();
    }
  };
  /// the version of an argument or LET body for the current context
  const tla_nodet &for_context(const tla_nodet &) const;
  /// the variables that ENABLED of an instance binds, with their
  /// substitutions
  std::map<std::string, const tla_nodet *> enabled_variables;
  static bool is_enabled_variable(const std::string &name)
  {
    return name.find('$') != std::string::npos;
  }
  /// the value of a primed variable that ENABLED binds
  tla_value_ptrt enabled_variable_value(const tla_nodet &);
  /// the value of a state variable, or of a variable that ENABLED binds,
  /// in the current state
  tla_value_ptrt current_value(const std::string &);
  env_ptrt let_env(const tla_nodet &, const env_ptrt &);

  /// all combinations of the bound variables; returns guard and env
  std::vector<std::pair<exprt, env_ptrt>>
  expand_bounds(const std::vector<const tla_nodet *> &, const env_ptrt &);
  env_ptrt bind_pattern(
    const tla_nodet &pattern,
    const tla_value_ptrt &,
    const env_ptrt &,
    const tla_nodet &where);

  // definitions referenced by name: resolves through LET and parameters
  struct resolvedt
  {
    const tla_nodet *node = nullptr;
    env_ptrt env;
    std::string file;
  };

  struct infot
  {
    bool action = false;             // primes, UNCHANGED, [A]_v, <<A>>_v
    bool temporal = false;           // [], <>, ~>, WF, SF
    std::set<std::string> variables; // unprimed state variables
  };

  std::map<const tla_definitiont *, infot> info_cache;
  infot info(const tla_nodet &, const env_ptrt &, unsigned depth = 0);
  infot info(const tla_definitiont &, unsigned depth);
  bool is_action(const tla_nodet &n, const env_ptrt &e)
  {
    return info(n, e).action;
  }
  bool is_temporal(const tla_nodet &n, const env_ptrt &e)
  {
    return info(n, e).temporal;
  }
  std::optional<std::string>
  primed_variable(const tla_nodet &, const env_ptrt &, unsigned depth = 0);
  std::optional<std::string>
  unprimed_variable(const tla_nodet &, const env_ptrt &, unsigned depth = 0);
  /// follows identifiers without arguments to their definitions
  std::optional<resolvedt>
  resolve_definition(const tla_nodet &, const env_ptrt &);

  // action evaluation into branches
  std::vector<brancht>
  eval_action(const tla_nodet &, const env_ptrt &, const brancht &);
  std::vector<brancht> assign(
    const std::string &var,
    const tla_value_ptrt &,
    const tla_nodet &,
    const brancht &);
  std::vector<brancht>
  unchanged(const tla_nodet &, const env_ptrt &, const brancht &);
  std::vector<brancht> guard_branch(exprt, const brancht &);
  std::vector<brancht>
  eval_action_case_strict(const tla_nodet &, const env_ptrt &, const brancht &);
  exprt enabled(const tla_nodet &, const env_ptrt &);
  exprt enabled_angle(
    const tla_nodet &action,
    const tla_nodet &subscript,
    const env_ptrt &);
  void subscript_variables(
    const tla_nodet &,
    const env_ptrt &,
    std::vector<std::string> &vars,
    std::vector<std::pair<const tla_nodet *, env_ptrt>> &other,
    unsigned depth);
  std::vector<brancht>
  eval_action_predicate(const tla_nodet &, const env_ptrt &, const brancht &);
  bool needs_split(const tla_nodet &, const env_ptrt &, const brancht &);

  // ---------------------------------------------------------------
  // state variables

  std::map<std::string, tla_reprt> reprs;
  // the set of values of a variable that come from a type invariant
  std::map<std::string, tla_value_ptrt> domains;
  // the configured invariant that gives the domain, if any
  std::map<std::string, std::string> domain_sources;
  std::map<std::string, std::string> sources;
  // steps that leave such a domain, by variable
  std::map<std::string, std::vector<exprt>> domain_errors;
  // the step taken leaves such a domain (over state and input)
  exprt domain_exit_step = false_exprt{};
  static double repr_bits(const tla_reprt &);
  /// the variables whose domains were widened without a type invariant
  std::set<std::string> widened_variables;
  /// why a conjunct x \in S of a type invariant could not give a domain
  std::map<std::string, std::string> domain_failures;
  /// a hint for messages about sets that are too large
  std::string widening_hint() const;
  bool is_empty_domain(const tla_value_ptrt &, const tla_nodet &);
  bool cache_enabled = true;
  bool repr_size_at_most(const tla_value_ptrt &, std::size_t);
  std::map<std::string, tla_value_ptrt> state_values, next_values;

  struct componentt
  {
    std::string suffix;
    typet type;
  };

  void components(
    const tla_reprt &,
    const std::string &suffix,
    std::vector<componentt> &) const;
  /// the value of a state variable; with assume_range, integers are
  /// known to be in the range of the representation, which holds in
  /// all reachable states
  tla_value_ptrt make_state_value(
    const tla_reprt &,
    const std::string &identifier,
    bool next,
    bool assume_range = true) const;
  std::string var_identifier(const std::string &) const;
  std::string key_text(const tla_valuet &) const;
  std::size_t int_bits(const mp_integer &lo, const mp_integer &hi) const;

  std::optional<tla_reprt>
  repr_of_set(const tla_value_ptrt &, const tla_nodet &);
  std::optional<tla_reprt> repr_of_value(const tla_valuet &);
  std::optional<tla_reprt> join(const tla_reprt &, const tla_reprt &);
  void widen(tla_reprt &) const;
  exprt
  in_domain(const std::string &var, const tla_value_ptrt &, const tla_nodet &);
  exprt in_repr(const tla_reprt &, const tla_value_ptrt &, const tla_nodet &);
  exprt state_equal(
    const tla_reprt &,
    const tla_value_ptrt &state,
    const tla_value_ptrt &,
    const tla_nodet &);
  std::string repr_text(const tla_reprt &) const;

  void type_invariants();
  void collect_type_conjuncts(
    const tla_nodet &,
    const env_ptrt &,
    unsigned depth,
    std::map<std::string, std::vector<const tla_nodet *>> &,
    std::map<std::string, std::string> &files);
  void infer_shapes(const tla_nodet &init, const env_ptrt &);
  void refine_with_next();
  std::optional<std::vector<tla_value_ptrt>>
  enumerate_repr(const tla_reprt &, std::size_t limit);
  exprt filter_predicate(
    const tla_valuet &filter,
    const tla_value_ptrt &,
    const tla_nodet &);
  std::set<std::string> refinable;
  bool repr_equal(const tla_reprt &, const tla_reprt &) const;
  bool has_large_int(const tla_reprt &) const;

  // ---------------------------------------------------------------
  // the transition system

  symbol_tablet symbol_table;
  std::string module_identifier;
  std::vector<symbol_exprt> aux_vars;
  std::vector<exprt> aux_init, aux_trans;
  unsigned aux_counter = 0;
  exprt is_initial;

  void add_state_symbol(
    const std::string &identifier,
    const std::string &pretty,
    const typet &);
  void setup_globals();
  void check_instance_levels();
  void setup_constants();
  void check_assumptions();
  void add_property(
    const std::string &name,
    exprt,
    const std::string &text,
    const std::vector<std::string> &required = {});

  struct spect
  {
    const tla_nodet *init = nullptr;
    env_ptrt init_env;
    std::string init_file;
    const tla_nodet *next = nullptr;
    env_ptrt next_env;
    std::string next_file;
    const tla_nodet *next_subscript = nullptr;
    std::vector<std::pair<const tla_nodet *, env_ptrt>> fairness;
    std::vector<std::string> fairness_files;
  };

  spect spec;
  void find_spec();
  void split_spec(const tla_nodet &, const env_ptrt &, unsigned depth);
  const tla_definitiont &
  config_definition(const std::string &name, const char *what);

  exprt init_formula();
  exprt trans_formula(exprt &enabled_next);
  void encode_components(
    const tla_reprt &,
    const tla_value_ptrt &,
    const tla_nodet &,
    std::vector<exprt> &);

  // temporal formulas
  exprt temporal(const tla_nodet &, const env_ptrt &, unsigned depth = 0);
  exprt action_aux(const tla_nodet &action, const env_ptrt &, bool initial);
  exprt fairness_formula(const tla_nodet &, const env_ptrt &);
  exprt relational(const tla_nodet &, const env_ptrt &);
};

#endif // CPROVER_TLALANG_TLA_LOWERING_CLASS_H
