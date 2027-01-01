/*******************************************************************\

Module: SAT Sweeping

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

/// \file
/// SAT sweeping, following Kuehlmann et al., "Robust Boolean reasoning for
/// equivalence checking and functional property verification", TCAD 2002,
/// and Mishchenko et al., "FRAIGs: A unifying representation for logic
/// synthesis and verification", 2005.

#include "sat_sweeping.h"

#include <util/message.h>

#include <old-ic3/minisat/minisat/core/Solver.h>

#include <algorithm>
#include <memory>
#include <random>
#include <unordered_map>
#include <unordered_set>

namespace
{
/// Decides whether two literals of an AIG are equivalent. Only the cones of
/// the literals are given to the SAT solver.
class equivalence_checkert
{
public:
  equivalence_checkert(const aigt &_aig, std::int64_t _conflict_limit)
    : aig(_aig), conflict_limit(_conflict_limit)
  {
    reset();
  }

  enum class resultt
  {
    EQUIVALENT,
    DIFFERENT,
    UNKNOWN
  };

  resultt operator()(literalt a, literalt b)
  {
    // The solver assigns all of its variables in every query. Hence, start
    // over when many of them are from earlier queries.
    if(solver->nVars() > 5000)
      reset();

    const auto solver_a = encode(a), solver_b = encode(b);

    const auto first = query(solver_a, ~solver_b);
    if(first != resultt::EQUIVALENT)
      return first;

    return query(~solver_a, solver_b);
  }

  /// A deterministic measure of the effort of all queries
  std::uint64_t propagations() const
  {
    return propagations_before + solver->propagations;
  }

  /// After DIFFERENT, the value of the given leaf in the model, or nothing
  /// if the result does not depend on it
  std::optional<bool> value(literalt::var_not leaf) const
  {
    if(leaf >= variables.size() || variables[leaf] == IctMinisat::var_Undef)
      return {};
    return solver->modelValue(variables[leaf]) == IctMinisat::l_True;
  }

protected:
  const aigt &aig;
  const std::int64_t conflict_limit;
  std::uint64_t propagations_before = 0;
  std::unique_ptr<IctMinisat::Solver> solver;

  /// the variable of each node, by node number
  std::vector<IctMinisat::Var> variables;

  /// the nodes that have a variable
  std::vector<literalt::var_not> encoded;

  void reset()
  {
    if(solver != nullptr)
      propagations_before += solver->propagations;
    solver = std::make_unique<IctMinisat::Solver>();
    for(auto n : encoded)
      variables[n] = IctMinisat::var_Undef;
    encoded.clear();
  }

  IctMinisat::Lit translate(literalt l) const
  {
    return IctMinisat::mkLit(variables[l.var_no()], l.sign());
  }

  IctMinisat::Lit encode(literalt l)
  {
    // the AIG grows
    variables.resize(aig.number_of_nodes(), IctMinisat::var_Undef);

    if(l.is_constant())
    {
      const auto result = IctMinisat::mkLit(solver->newVar(), false);
      solver->addClause(l.is_true() ? result : ~result);
      return result;
    }

    std::vector<literalt::var_not> stack;

    auto add = [this, &stack](literalt::var_not n)
    {
      if(variables[n] == IctMinisat::var_Undef)
      {
        variables[n] = solver->newVar();
        encoded.push_back(n);
        stack.push_back(n);
      }
    };

    add(l.var_no());

    while(!stack.empty())
    {
      const auto n = stack.back();
      stack.pop_back();

      const auto &node = aig.nodes[n];
      if(!node.is_and())
        continue;

      add(node.a.var_no());
      add(node.b.var_no());

      const auto o = IctMinisat::mkLit(variables[n], false);
      const auto a = translate(node.a), b = translate(node.b);
      solver->addClause(~o, a);
      solver->addClause(~o, b);
      solver->addClause(o, ~a, ~b);
    }

    return translate(l);
  }

  /// Is a & b unsatisfiable?
  resultt query(IctMinisat::Lit a, IctMinisat::Lit b)
  {
    IctMinisat::vec<IctMinisat::Lit> assumptions;
    assumptions.push(a);
    assumptions.push(b);
    solver->setConfBudget(conflict_limit);
    const auto result = solver->solveLimited(assumptions);
    if(result == IctMinisat::l_True)
      return resultt::DIFFERENT;
    else if(result == IctMinisat::l_False)
      return resultt::EQUIVALENT;
    else
      return resultt::UNKNOWN;
  }
};

/// The candidates for equivalent nodes: the nodes that have the same values,
/// up to negation, for all patterns that were simulated
class candidate_classest
{
public:
  candidate_classest(const aigt &_aig, std::size_t rounds)
    : aig(_aig),
      generator(0),
      values(_aig.number_of_nodes()),
      phase(_aig.number_of_nodes()),
      class_of(_aig.number_of_nodes())
  {
    PRECONDITION(rounds != 0); // the first round gives the phases

    // Hash the values. A collision merely yields a candidate that is refuted.
    std::vector<std::uint64_t> hash(aig.number_of_nodes(), 0);
    std::uint64_t all_false_hash = 0;

    for(std::size_t round = 0; round < rounds; round++)
    {
      simulate([this](literalt::var_not) { return generator(); });

      if(round == 0)
        for(std::size_t n = 0; n < aig.number_of_nodes(); n++)
          phase[n] = values[n] & 1;

      for(std::size_t n = 0; n < aig.number_of_nodes(); n++)
        hash[n] = combine(hash[n], normalized(n));

      all_false_hash = combine(all_false_hash, 0);
    }

    // The first class has the nodes that are constant.
    classes.emplace_back();
    std::unordered_map<std::uint64_t, std::size_t> class_for_hash;
    class_for_hash.emplace(all_false_hash, 0);

    for(std::size_t n = 0; n < aig.number_of_nodes(); n++)
    {
      const auto entry = class_for_hash.emplace(hash[n], classes.size());
      if(entry.second)
        classes.emplace_back();
      class_of[n] = entry.first->second;
      classes[class_of[n]].push_back(n);
    }
  }

  /// The candidate that is equivalent to \p n: a constant, or the node with
  /// the smallest number in the class, which may be \p n itself
  literalt representative(literalt::var_not n) const
  {
    const auto c = class_of[n];
    if(c == 0)
      return const_literal(phase[n]);
    const auto first = classes[c].front();
    return literalt{first, phase[first] != phase[n]};
  }

  /// identifies the class of \p n until the next call of refine
  std::size_t class_index(literalt::var_not n) const
  {
    return class_of[n];
  }

  /// The values of some of the leaves
  using patternt = std::vector<std::pair<literalt::var_not, bool>>;

  /// Simulates up to 64 patterns, and random variants of them, and splits
  /// the classes
  void refine(const std::vector<patternt> &patterns)
  {
    PRECONDITION(!patterns.empty() && patterns.size() <= 64);

    // The leaves that are not given have random values.
    std::vector<std::uint64_t> leaf_values(aig.number_of_nodes());
    for(std::size_t n = 0; n < aig.number_of_nodes(); n++)
      if(!aig.nodes[n].is_and())
        leaf_values[n] = generator();

    for(std::size_t bit = 0; bit < 64; bit++)
    {
      const auto mask = std::uint64_t(1) << bit;
      const bool is_variant = bit >= patterns.size();

      for(const auto &[leaf, value] : patterns[bit % patterns.size()])
      {
        // A variant has one in 16 values flipped.
        const bool flip = is_variant && generator() % 16 == 0;
        if(value != flip)
          leaf_values[leaf] |= mask;
        else
          leaf_values[leaf] &= ~mask;
      }
    }

    simulate([&leaf_values](literalt::var_not n) { return leaf_values[n]; });

    // new classes are appended, and have no need to be split
    const std::size_t number_of_classes = classes.size();
    for(std::size_t c = 0; c < number_of_classes; c++)
      if(c == 0 || classes[c].size() >= 2)
        split(c);
  }

  std::uint64_t nodes_simulated = 0;

protected:
  const aigt &aig;
  std::mt19937_64 generator;

  /// the values of the nodes in the most recent simulation, one bit per
  /// pattern
  std::vector<std::uint64_t> values;

  /// the value of the node in the very first pattern
  std::vector<bool> phase;

  std::vector<std::size_t> class_of;

  /// The nodes are in ascending order.
  std::vector<std::vector<literalt::var_not>> classes;

  static std::uint64_t combine(std::uint64_t hash, std::uint64_t value)
  {
    // the finalizer of splitmix64
    hash = (hash ^ value) + 0x9e3779b97f4a7c15;
    hash = (hash ^ (hash >> 30)) * 0xbf58476d1ce4e5b9;
    hash = (hash ^ (hash >> 27)) * 0x94d049bb133111eb;
    return hash ^ (hash >> 31);
  }

  /// the values of the node or its negation, whichever is false in the very
  /// first pattern
  std::uint64_t normalized(literalt::var_not n) const
  {
    return phase[n] ? ~values[n] : values[n];
  }

  std::uint64_t value_of(literalt l) const
  {
    return l.sign() ? ~values[l.var_no()] : values[l.var_no()];
  }

  template <typename leaf_valuet>
  void simulate(const leaf_valuet &leaf_value)
  {
    for(std::size_t n = 0; n < aig.number_of_nodes(); n++)
    {
      const auto &node = aig.nodes[n];
      values[n] =
        node.is_and() ? value_of(node.a) & value_of(node.b) : leaf_value(n);
    }

    nodes_simulated += aig.number_of_nodes();
  }

  void split(std::size_t c)
  {
    // empty if all nodes were refuted to be constant
    if(classes[c].empty())
      return;

    // The nodes with this value remain in the class.
    const std::uint64_t value = c == 0 ? 0 : normalized(classes[c].front());

    if(std::all_of(
         classes[c].begin(),
         classes[c].end(),
         [this, value](literalt::var_not n) { return normalized(n) == value; }))
    {
      return;
    }

    std::vector<literalt::var_not> remaining;
    std::unordered_map<std::uint64_t, std::size_t> class_for_value;

    for(auto n : classes[c])
    {
      const auto v = normalized(n);
      if(v == value)
      {
        remaining.push_back(n);
        continue;
      }

      const auto entry = class_for_value.emplace(v, classes.size());
      if(entry.second)
        classes.emplace_back();
      class_of[n] = entry.first->second;
      classes[class_of[n]].push_back(n);
    }

    classes[c] = std::move(remaining);
  }
};
class sat_sweepingt
{
public:
  sat_sweepingt(
    const transition_aigt &_source,
    const sat_sweeping_optionst &_options)
    : source(_source),
      options(_options),
      classes(_source, _options.simulation_rounds),
      checker(reduced, _options.conflict_limit)
  {
    map.reserve(source.number_of_nodes());
    substitution.reserve(source.number_of_nodes());
  }

  void operator()()
  {
    for(std::size_t n = 0; n < source.number_of_nodes(); n++)
    {
      const auto &node = source.nodes[n];
      substitution.emplace_back(n, false);

      if(node.is_and())
      {
        map.push_back(reduced.land(translate(node.a), translate(node.b)));
        sweep(n);
        if(patterns.size() == 64 || deferred.size() >= 256)
          refine();
      }
      else
      {
        map.push_back(reduced.new_input());
        leaves.emplace_back(n, map.back().var_no());
      }
    }

    while(!deferred.empty())
      refine();
  }

  /// the replacement of each node, which has a smaller number
  bvt substitution;

  std::size_t merged = 0, refuted = 0, undecided = 0;
  bool limit_reached = false;

protected:
  const transition_aigt &source;
  const sat_sweeping_optionst &options;
  candidate_classest classes;

  // The nodes of the source are added to this AIG one by one, after
  // replacing their operands. This finds equivalences that are structural
  // once the operands have been merged, and the SAT solver benefits from
  // the nodes that are shared.
  aigt reduced;

  /// the literal of reduced for each node of the source
  bvt map;

  /// the leaves of the source, and their nodes in reduced
  std::vector<std::pair<literalt::var_not, literalt::var_not>> leaves;

  equivalence_checkert checker;

  // A simulation run is expensive, so the patterns that refute candidates
  // are collected. A class gives at most one pattern until the next run, as
  // that pattern is likely to refute further candidates of the class.
  // These are deferred.
  std::vector<candidate_classest::patternt> patterns;
  std::unordered_set<std::size_t> refuted_classes;
  std::vector<literalt::var_not> deferred;

  literalt translate(literalt l) const
  {
    return l.is_constant() ? l : map[l.var_no()] ^ l.sign();
  }

  /// Tries to merge \p n with the representative of its class
  void sweep(literalt::var_not n)
  {
    const literalt representative = classes.representative(n);

    if(representative == literalt(n, false))
      return; // there is no candidate with a smaller number

    const literalt reduced_representative = translate(representative);

    if(map[n] == reduced_representative)
    {
      merge(n, representative);
      return;
    }

    if(limit_reached)
      return;

    if(refuted_classes.find(classes.class_index(n)) != refuted_classes.end())
    {
      deferred.push_back(n);
      return;
    }

    switch(checker(map[n], reduced_representative))
    {
    case equivalence_checkert::resultt::EQUIVALENT:
      merge(n, representative);
      break;

    case equivalence_checkert::resultt::DIFFERENT:
      refuted++;
      refuted_classes.insert(classes.class_index(n));
      deferred.push_back(n);
      add_pattern();
      break;

    case equivalence_checkert::resultt::UNKNOWN:
      undecided++;
      break;
    }

    if(checker.propagations() >= options.propagation_limit)
      limit_reached = true;
  }

  void merge(literalt::var_not n, literalt representative)
  {
    map[n] = translate(representative);
    substitution[n] = representative;
    merged++;
  }

  /// Records the model of the SAT solver
  void add_pattern()
  {
    patterns.emplace_back();
    for(const auto &[leaf, reduced_leaf] : leaves)
    {
      const auto value = checker.value(reduced_leaf);
      if(value.has_value())
        patterns.back().emplace_back(leaf, *value);
    }
  }

  /// Simulates the patterns, and tries the deferred nodes again
  void refine()
  {
    const auto nodes = std::move(deferred);
    deferred.clear();

    if(classes.nodes_simulated >= options.simulation_limit)
      limit_reached = true;

    if(limit_reached)
      return;

    classes.refine(patterns);
    patterns.clear();
    refuted_classes.clear();

    for(auto n : nodes)
      sweep(n);
  }
};
} // namespace

simplified_aigt sat_sweep(
  const transition_aigt &source,
  const bvt &roots,
  const sat_sweeping_optionst &options,
  message_handlert &message_handler)
{
  sat_sweepingt sweeping{source, options};
  sweeping();

  messaget message{message_handler};
  message.statistics() << "SAT sweeping: " << sweeping.merged
                       << " nodes merged, " << sweeping.refuted
                       << " candidates refuted, " << sweeping.undecided
                       << " undecided"
                       << (sweeping.limit_reached ? ", limit reached" : "")
                       << messaget::eom;

  return rebuild(source, sweeping.substitution, roots, source.initial);
}
