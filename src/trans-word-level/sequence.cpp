/*******************************************************************\

Module: Encoding SVA sequences

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "sequence.h"

#include <util/arith_tools.h>
#include <util/mathematical_types.h>

#include <ebmc/ebmc_error.h>
#include <temporal-logic/rewrite_sva_sequence.h>
#include <temporal-logic/temporal_logic.h>
#include <verilog/sva_expr.h>

#include "instantiate_word_level.h"
#include "obligations.h"

#include <map>
#include <optional>

// true iff there is a pending match in the given set
static bool has_pending(const sequence_matchest &matches)
{
  for(auto &m : matches)
    if(m.is_pending())
      return true;
  return false;
}

/// Merges the matches that have the same end time into one match, the
/// condition of which is the disjunction of the conditions of the merged
/// matches. The pending matches are merged in the same way. This keeps
/// the number of matches linear in the number of timeframes, as opposed
/// to exponential in the length of the sequence.
static sequence_matchest merge_matches(const sequence_matchest &matches)
{
  if(matches.size() <= 1)
    return matches;

  std::map<mp_integer, exprt::operandst> by_end_time;
  exprt::operandst pending_conditions;
  sequence_matchest result;

  for(auto &match : matches)
  {
    if(match.empty_match())
      result.push_back(match);
    else if(match.is_pending())
      pending_conditions.push_back(match.condition());
    else
      by_end_time[match.end_time()].push_back(match.condition());
  }

  for(auto &[end_time, conditions] : by_end_time)
    result.emplace_back(end_time, disjunction(conditions));

  if(!pending_conditions.empty())
  {
    result.push_back(
      sequence_matcht::pending_match(disjunction(pending_conditions)));
  }

  return result;
}

/// The timeline on which a sequence is instantiated.
///
/// Without a lasso, this is the sequence of timeframes
/// 0, ..., no_timeframes-1 of the unwinding.
///
/// With a lasso, the timeline is the infinite path that visits the
/// timeframes 0, ..., lasso_end-1, and then repeats the loop
/// lasso_start, ..., lasso_end-1 forever. The timeline is cut off at
/// no_timeframes, which is chosen large enough to find any match.
/// Timeframe t of the timeline with t >= lasso_end is mapped to the
/// timeframe of the unwinding that holds the respective state of the loop.
class sequence_timelinet
{
public:
  explicit sequence_timelinet(mp_integer __no_timeframes)
    : no_timeframes(std::move(__no_timeframes))
  {
  }

  sequence_timelinet(
    mp_integer __no_timeframes,
    mp_integer __lasso_start,
    mp_integer __lasso_end)
    : no_timeframes(std::move(__no_timeframes)),
      lasso(lassot{std::move(__lasso_start), std::move(__lasso_end)})
  {
    PRECONDITION(lasso->start < lasso->end);
  }

  /// the number of timeframes of the timeline
  const mp_integer no_timeframes;

  /// the timeframe of the unwinding that holds the state
  /// in timeframe t of the timeline
  mp_integer unwinding_timeframe(const mp_integer &t) const
  {
    PRECONDITION(t >= 0 && t < no_timeframes);

    if(lasso.has_value() && t >= lasso->end)
    {
      auto loop_length = lasso->end - lasso->start;
      return lasso->start + (t - lasso->start) % loop_length;
    }
    else
      return t;
  }

  /// instantiate an expression, which may contain next_symbol,
  /// in timeframe t of the timeline
  exprt instantiate(const exprt &expr, const mp_integer &t) const
  {
    return ::instantiate(expr, unwinding_timeframe(t), no_timeframes);
  }

  /// instantiate a state predicate in timeframe t of the timeline
  exprt
  instantiate_state_predicate(const exprt &expr, const mp_integer &t) const
  {
    return ::instantiate_state_predicate(
      expr, unwinding_timeframe(t), no_timeframes);
  }

  /// The last timeframe to consider for a concrete match of a sequence
  /// that follows an unbounded delay (##[n:$]) ending no earlier than
  /// timeframe 'from'. Note that the delay can also wait forever, which
  /// yields a pending match.
  ///
  /// Without a lasso, this is the last timeframe of the unwinding.
  ///
  /// With a lasso, the states of the path repeat with the loop, and so do
  /// the matches of the sequence that follows the delay: the sequence
  /// has the same matches when starting in timeframe t >= lasso_start
  /// and in timeframe t + loop_length. Thus, one loop length beyond
  /// max(from, lasso_start) suffices.
  mp_integer unbounded_delay_end(const mp_integer &from) const
  {
    if(lasso.has_value())
    {
      auto loop_length = lasso->end - lasso->start;
      return std::min(
        no_timeframes - 1, std::max(from, lasso->start) + loop_length - 1);
    }
    else
      return no_timeframes - 1;
  }

  /// The largest number of repetitions to consider for an unbounded
  /// repetition op[*from:$] that starts in timeframe t.
  ///
  /// Without a lasso, this is the number of timeframes from t to the
  /// end of the unwinding, as any match of op has length at least one.
  /// Near the end of the unwinding, this may be less than 'from'; we
  /// then use 'from', and the repetitions beyond the bound yield a
  /// pending match.
  ///
  /// With a lasso, consider the timeframes in which the repetitions of
  /// op start. At most lasso_start - t of these are before the loop.
  /// Once in the loop, two such timeframes that hold the same state of
  /// the loop allow cutting out the repetitions in between, while
  /// retaining at least 'from' repetitions. Hence, the shortest match
  /// has no more than from + (lasso_start - t) + loop_length repetitions.
  mp_integer
  unbounded_repetitions(const mp_integer &t, const mp_integer &from) const
  {
    if(lasso.has_value())
    {
      auto loop_length = lasso->end - lasso->start;
      return from + std::max(mp_integer{0}, lasso->start - t) + loop_length;
    }
    else
      return std::max(from, no_timeframes - t);
  }

  bool has_lasso() const
  {
    return lasso.has_value();
  }

protected:
  struct lassot
  {
    mp_integer start, end;
  };

  std::optional<lassot> lasso;
};

/// Returns an upper bound on the number of states of a nondeterministic
/// finite automaton that accepts the matches of the given sequence.
/// This is used to bound the length of the shortest match of a sequence
/// on a lasso-shaped path. The automaton is the Glushkov automaton of
/// the sequence seen as a regular expression, i.e., one state per
/// Boolean plus an initial state, with the exception of the operators
/// that require a product automaton.
static mp_integer sequence_automaton_states(const exprt &expr)
{
  if(expr.id() == ID_sva_boolean)
  {
    return 2;
  }
  else if(expr.id() == ID_sva_cycle_delay)
  {
    auto &cycle_delay = to_sva_cycle_delay_expr(expr);

    // The delay between the lhs and the rhs is a sequence of 'true',
    // the length of which is in the given range. An unbounded range
    // yields a self-loop, which does not need a further state.
    mp_integer delay_states;

    if(!cycle_delay.is_range()) // ##n
      delay_states = numeric_cast_v<mp_integer>(cycle_delay.from());
    else if(cycle_delay.is_unbounded()) // ##[from:$]
      delay_states = numeric_cast_v<mp_integer>(cycle_delay.from());
    else // ##[from:to]
      delay_states = numeric_cast_v<mp_integer>(cycle_delay.to());

    // The initial state of the rhs is the final state of the lhs.
    mp_integer lhs_states =
      cycle_delay.lhs().is_nil()
        ? 0
        : sequence_automaton_states(cycle_delay.lhs()) - 1;

    return lhs_states + delay_states +
           sequence_automaton_states(cycle_delay.rhs());
  }
  else if(expr.id() == ID_sva_cycle_delay_star) // ##[*] something
  {
    return sequence_automaton_states(
      to_sva_cycle_delay_star_expr(expr).lower());
  }
  else if(expr.id() == ID_sva_cycle_delay_plus) // ##[+] something
  {
    return sequence_automaton_states(
      to_sva_cycle_delay_plus_expr(expr).lower());
  }
  else if(expr.id() == ID_sva_sequence_repetition_star) // [*...]
  {
    // op[*n] is n copies of op, sharing initial and final states.
    // Unbounded repetition adds a back edge, but no state.
    auto &repetition = to_sva_sequence_repetition_star_expr(expr);
    auto op_states = sequence_automaton_states(repetition.op()) - 1;

    mp_integer copies;

    if(!repetition.repetitions_given()) // [*]
      copies = 1;
    else if(repetition.is_singleton()) // [*n]
      copies = numeric_cast_v<mp_integer>(repetition.repetitions());
    else if(repetition.is_unbounded()) // [*from:$]
      copies =
        std::max(numeric_cast_v<mp_integer>(repetition.from()), mp_integer{1});
    else // [*from:to]
      copies = numeric_cast_v<mp_integer>(repetition.to());

    return copies * op_states + 1;
  }
  else if(expr.id() == ID_sva_sequence_repetition_plus) // [+]
  {
    return sequence_automaton_states(
      to_sva_sequence_repetition_plus_expr(expr).op());
  }
  else if(
    expr.id() == ID_sva_sequence_goto_repetition ||          // [->...]
    expr.id() == ID_sva_sequence_non_consecutive_repetition) // [=...]
  {
    // One state per occurrence of the Boolean; the 'not op' in between
    // and the trailing 'not op' of the non-consecutive repetition are
    // self-loops. The unbounded case has one further state with a loop.
    auto &repetition = to_sva_sequence_repetition_expr(expr);

    mp_integer occurrences;

    if(repetition.is_singleton()) // [->n]
      occurrences = numeric_cast_v<mp_integer>(repetition.repetitions());
    else if(repetition.is_unbounded()) // [->from:$]
      occurrences = numeric_cast_v<mp_integer>(repetition.from()) + 1;
    else // [->from:to]
      occurrences = numeric_cast_v<mp_integer>(repetition.to());

    return occurrences + 1;
  }
  else if(expr.id() == ID_sva_or)
  {
    // The operands share the initial state.
    mp_integer result = 1;
    for(auto &op : expr.operands())
      result += sequence_automaton_states(op) - 1;
    return result;
  }
  else if(expr.id() == ID_sva_and)
  {
    // product automaton; the operand that completes first waits
    auto &and_expr = to_sva_and_expr(expr);
    return (sequence_automaton_states(and_expr.lhs()) + 1) *
           (sequence_automaton_states(and_expr.rhs()) + 1);
  }
  else if(expr.id() == ID_sva_sequence_intersect)
  {
    // product automaton
    auto &intersect = to_sva_sequence_intersect_expr(expr);
    return sequence_automaton_states(intersect.lhs()) *
           sequence_automaton_states(intersect.rhs());
  }
  else if(expr.id() == ID_sva_sequence_within)
  {
    // (1[*] ##1 lhs ##1 1[*]) intersect rhs
    auto &within = to_sva_sequence_within_expr(expr);
    return (sequence_automaton_states(within.lhs()) + 2) *
           sequence_automaton_states(within.rhs());
  }
  else if(expr.id() == ID_sva_sequence_throughout)
  {
    // (lhs[*]) intersect rhs, where lhs[*] has a single state
    auto &throughout = to_sva_sequence_throughout_expr(expr);
    return sequence_automaton_states(throughout.sequence());
  }
  else if(expr.id() == ID_sva_sequence_first_match)
  {
    auto &first_match = to_sva_sequence_first_match_expr(expr);
    return sequence_automaton_states(first_match.sequence());
  }
  else
  {
    DATA_INVARIANT_WITH_DIAGNOSTICS(
      false, "unexpected sequence expression", expr.pretty());
  }
}

bool is_bounded_sequence(const exprt &expr)
{
  if(expr.id() == ID_sva_cycle_delay)
  {
    auto &cycle_delay = to_sva_cycle_delay_expr(expr);
    if(cycle_delay.is_unbounded())
      return false;
    return (cycle_delay.lhs().is_nil() ||
            is_bounded_sequence(cycle_delay.lhs())) &&
           is_bounded_sequence(cycle_delay.rhs());
  }
  else if(
    expr.id() == ID_sva_cycle_delay_star ||
    expr.id() == ID_sva_cycle_delay_plus)
  {
    return false;
  }
  else if(expr.id() == ID_sva_sequence_repetition_star) // [*...]
  {
    auto &repetition = to_sva_sequence_repetition_star_expr(expr);
    if(!repetition.repetitions_given() || repetition.is_unbounded())
      return false;
    return is_bounded_sequence(repetition.op());
  }
  else if(
    expr.id() == ID_sva_sequence_repetition_plus ||
    expr.id() == ID_sva_sequence_goto_repetition ||
    expr.id() == ID_sva_sequence_non_consecutive_repetition)
  {
    return false;
  }
  else if(expr.id() == ID_sva_boolean)
  {
    return true;
  }
  else
  {
    // or, and, intersect, within, throughout, first_match
    for(auto &op : expr.operands())
      if(op.type().id() == ID_verilog_sva_sequence && !is_bounded_sequence(op))
        return false;
    return true;
  }
}

// condition on counters for ocurrences of non-consecutive repetitions
exprt sequence_count_condition(
  const sva_sequence_repetition_exprt &expr,
  const exprt &counter)
{
  if(expr.is_range())
  {
    // number of repetitions inside a range
    auto from = numeric_cast_v<mp_integer>(expr.from());

    if(expr.is_unbounded())
    {
      return binary_relation_exprt{
        counter, ID_ge, from_integer(from, counter.type())};
    }
    else
    {
      auto to = numeric_cast_v<mp_integer>(expr.to());

      return and_exprt{
        binary_relation_exprt{
          counter, ID_ge, from_integer(from, counter.type())},
        binary_relation_exprt{
          counter, ID_le, from_integer(to, counter.type())}};
    }
  }
  else
  {
    // fixed number of repetitions
    auto repetitions = numeric_cast_v<mp_integer>(expr.repetitions());
    return equal_exprt{counter, from_integer(repetitions, counter.type())};
  }
}

/// determine type for the repetition counter
typet sequence_count_type(
  const sva_sequence_repetition_exprt &expr,
  const mp_integer &no_timeframes)
{
  mp_integer max;

  if(expr.is_range())
  {
    if(expr.is_unbounded())
      max = numeric_cast_v<mp_integer>(expr.from());
    else
      max = numeric_cast_v<mp_integer>(expr.to());
  }
  else
    max = numeric_cast_v<mp_integer>(expr.repetitions());

  max = std::max(no_timeframes, max);

  auto bits = address_bits(max + 1);
  return unsignedbv_typet{bits};
}

static sequence_matchest instantiate_sequence_rec(
  exprt expr,
  const mp_integer &t,
  const sequence_timelinet &timeline);

/// instantiate_sequence_rec without merging the matches
static sequence_matchest instantiate_sequence_rec_unmerged(
  exprt expr,
  const mp_integer &t,
  const sequence_timelinet &timeline);

/// The matches of lhs ##[from:to] rhs, given the matches of the lhs.
/// The delay is unbounded if 'to' is not given.
static sequence_matchest delay_concatenation(
  const sequence_matchest &lhs_matches,
  const mp_integer &from,
  const std::optional<mp_integer> &to,
  const exprt &rhs,
  const sequence_timelinet &timeline)
{
  const auto &no_timeframes = timeline.no_timeframes;

  DATA_INVARIANT(from >= 0, "##n must not be negative");

  // This is the product of the match points on the LHS and RHS,
  // with appropriate delay in between.
  sequence_matchest result;

  // The matches of the rhs, by start time. These are typically needed
  // for several matches of the lhs.
  std::map<mp_integer, sequence_matchest> rhs_matches_cache;

  for(auto &lhs_match : lhs_matches)
  {
    if(lhs_match.empty_match())
      continue; // handled by rewrite_sva_sequence

    // A pending match represents a sequence that may complete beyond
    // the bound. Propagate without evaluating the RHS.
    if(lhs_match.is_pending())
    {
      result.push_back(lhs_match);
      continue;
    }

    // now delay
    auto t_rhs_from = lhs_match.end_time() + from;
    mp_integer t_rhs_to;

    if(!to.has_value()) // ##[from:$] something
    {
      // The last timeframe to consider for a concrete match;
      // the pending match is added below.
      t_rhs_to = timeline.unbounded_delay_end(t_rhs_from);
    }
    else // ##[from:to] something
    {
      DATA_INVARIANT(*to >= from, "##[a:b] must have a<=b");
      t_rhs_to = lhs_match.end_time() + *to;
    }

    // Add a potential match for each timeframe in the range
    for(mp_integer t_rhs = t_rhs_from; t_rhs <= t_rhs_to; ++t_rhs)
    {
      // Do we exceed the bound?
      if(t_rhs >= no_timeframes)
      {
        result.push_back(sequence_matcht::pending_match(lhs_match.condition()));
      }
      else // still inside bound
      {
        auto cache_entry =
          rhs_matches_cache.emplace(t_rhs, sequence_matchest{});
        if(cache_entry.second)
          cache_entry.first->second =
            instantiate_sequence_rec(rhs, t_rhs, timeline);
        const auto &rhs_matches = cache_entry.first->second;

        for(auto &rhs_match : rhs_matches)
        {
          // empty matches are handled by rewrite_sva_sequence
          if(!rhs_match.empty_match())
          {
            auto cond = and_exprt{lhs_match.condition(), rhs_match.condition()};
            if(rhs_match.is_pending())
            {
              result.push_back(sequence_matcht::pending_match(std::move(cond)));
            }
            else
              result.emplace_back(rhs_match.end_time(), std::move(cond));
          }
        }
      }
    }

    // An unbounded delay can wait forever, which yields a pending match.
    // Note that the loop above does not generate this pending match,
    // and may not execute at all when the delay starts at the end of
    // the unwinding.
    if(!to.has_value())
    {
      result.push_back(sequence_matcht::pending_match(lhs_match.condition()));
    }
  }

  return result;
}

static sequence_matchest instantiate_sequence_rec_unmerged(
  exprt expr,
  const mp_integer &t,
  const sequence_timelinet &timeline)
{
  const auto &no_timeframes = timeline.no_timeframes;

  PRECONDITION(t < no_timeframes);

  if(expr.id() == ID_sva_cycle_delay) // ##[1:2] something
  {
    auto &sva_cycle_delay_expr = to_sva_cycle_delay_expr(expr);

    sequence_matchest lhs_matches;

    if(sva_cycle_delay_expr.lhs().is_nil())
    {
      // defaults to a length-1 match with condition 'true'
      lhs_matches = {{t, true_exprt{}}};
    }
    else
    {
      lhs_matches =
        instantiate_sequence_rec(sva_cycle_delay_expr.lhs(), t, timeline);
    }

    const auto from = numeric_cast_v<mp_integer>(sva_cycle_delay_expr.from());

    std::optional<mp_integer> to;

    if(!sva_cycle_delay_expr.is_range()) // ##1 something
      to = from;
    else if(sva_cycle_delay_expr.is_unbounded()) // ##[from:$] something
      to = {};
    else // ##[from:to] something
      to = numeric_cast_v<mp_integer>(sva_cycle_delay_expr.to());

    return delay_concatenation(
      lhs_matches, from, to, sva_cycle_delay_expr.rhs(), timeline);
  }
  else if(expr.id() == ID_sva_cycle_delay_star) // ##[*] something
  {
    auto &cycle_delay_star = to_sva_cycle_delay_star_expr(expr);
    return instantiate_sequence_rec(cycle_delay_star.lower(), t, timeline);
  }
  else if(expr.id() == ID_sva_cycle_delay_plus) // ##[+] something
  {
    auto &cycle_delay_plus = to_sva_cycle_delay_plus_expr(expr);
    return instantiate_sequence_rec(cycle_delay_plus.lower(), t, timeline);
  }
  else if(expr.id() == ID_sva_sequence_intersect)
  {
    // IEEE 1800-2017 16.9.6
    // For the intersection of the two operand sequences to match, the following
    // must hold:
    // — Both the operands shall match.
    // — The lengths of the two matches of the operand sequences shall be the same.
    auto &intersect = to_sva_sequence_intersect_expr(expr);

    const auto lhs_matches =
      instantiate_sequence_rec(intersect.lhs(), t, timeline);
    const auto rhs_matches =
      instantiate_sequence_rec(intersect.rhs(), t, timeline);

    sequence_matchest result;

    exprt::operandst concrete_match_conditions;

    for(auto &lhs_match : lhs_matches)
    {
      for(auto &rhs_match : rhs_matches)
      {
        if(!lhs_match.is_pending() && !rhs_match.is_pending())
        {
          // An empty match has length 0, and a non-empty match ending at
          // time u has length u-t+1.  The end time alone does not tell
          // them apart: an empty match at t has the same end time as a
          // one-letter match at t.
          if(lhs_match.empty_match() != rhs_match.empty_match())
            continue;

          // Same length?
          if(lhs_match.end_time() == rhs_match.end_time())
          {
            auto cond = and_exprt{lhs_match.condition(), rhs_match.condition()};
            concrete_match_conditions.push_back(cond);

            if(lhs_match.empty_match()) // both are empty
              result.push_back(sequence_matcht::empty_match(t));
            else
              result.emplace_back(lhs_match.end_time(), std::move(cond));
          }
        }
      }
    }

    // If either operand has a pending match, the intersect might
    // still match beyond the bound. The pending condition is:
    // no concrete match has fired.
    if(has_pending(lhs_matches) || has_pending(rhs_matches))
    {
      auto no_concrete = concrete_match_conditions.empty()
                           ? static_cast<exprt>(true_exprt{})
                           : not_exprt{disjunction(concrete_match_conditions)};
      result.push_back(sequence_matcht::pending_match(no_concrete));
    }

    return result;
  }
  else if(expr.id() == ID_sva_sequence_first_match)
  {
    auto &first_match = to_sva_sequence_first_match_expr(expr);

    const auto matches =
      instantiate_sequence_rec(first_match.sequence(), t, timeline);

    // first_match(seq): the match of seq with the earliest ending
    // clock tick. In the symbolic setting, we must encode that a
    // match at time t fires only if no earlier match has fired.
    sequence_matchest result;

    // Collect concrete matches sorted by end_time (they already are).
    // Build an "no earlier match" guard for each match point.
    exprt no_earlier_match = true_exprt{};

    // Group by end_time and process in order.
    std::map<mp_integer, exprt::operandst> by_time;
    for(auto &match : matches)
    {
      if(!match.is_pending())
        by_time[match.end_time()].push_back(match.condition());
    }

    for(auto &[end_time, conditions] : by_time)
    {
      auto any_match_here = disjunction(conditions);
      auto guarded = and_exprt{no_earlier_match, any_match_here};
      result.emplace_back(end_time, std::move(guarded));
      // For the next time point, add the condition that no match
      // fired at this time point or earlier.
      no_earlier_match = and_exprt{no_earlier_match, not_exprt{any_match_here}};
    }

    // Propagate pending matches, guarded by no concrete match firing.
    for(auto &match : matches)
    {
      if(match.is_pending())
      {
        result.push_back(sequence_matcht::pending_match(
          and_exprt{no_earlier_match, match.condition()}));
      }
    }

    return result;
  }
  else if(expr.id() == ID_sva_sequence_throughout)
  {
    // IEEE 1800-2017 16.9.9
    // exp throughout seq matches along an interval provided
    // - seq matches along the interval and
    // - exp evaluates to true at each clock tick of the interval.
    auto &throughout = to_sva_sequence_throughout_expr(expr);

    const auto matches =
      instantiate_sequence_rec(throughout.sequence(), t, timeline);

    sequence_matchest result;

    for(auto &match : matches)
    {
      if(match.is_pending())
      {
        // Propagate pending status.
        result.push_back(match);
        continue;
      }

      // e throughout R is e[*0:$] intersect R (1800-2017 F.3.4.2.4).
      // e[*0] matches the empty word, which does not constrain e.
      if(match.empty_match())
      {
        result.push_back(match);
        continue;
      }

      exprt::operandst conjuncts = {match.condition()};

      for(mp_integer new_t = t; new_t <= match.end_time(); ++new_t)
      {
        auto lhs_inst =
          timeline.instantiate_state_predicate(throughout.lhs(), new_t);
        conjuncts.push_back(lhs_inst);
      }

      result.emplace_back(match.end_time(), conjunction(conjuncts));
    }

    return result;
  }
  else if(expr.id() == ID_sva_sequence_within)
  {
    // If the lhs match is contained anywhere within the rhs match,
    // then return the rhs match.

    auto &within_expr = to_sva_sequence_within_expr(expr);
    const auto matches_rhs =
      instantiate_sequence_rec(within_expr.rhs(), t, timeline);

    sequence_matchest result;
    bool has_pending = false;
    exprt::operandst concrete_match_conditions;

    for(auto &match_rhs : matches_rhs)
    {
      if(match_rhs.is_pending())
      {
        has_pending = true;
        continue;
      }

      // R1 within R2 is (1[*0:$] ##1 R1 ##1 1[*0:$]) intersect R2
      // (1800-2017 F.3.4.2.4).  An empty match of R2 only has the empty
      // match of R1 within it; a non-empty R1 does not fit.
      if(match_rhs.empty_match())
      {
        const auto matches_lhs =
          instantiate_sequence_rec(within_expr.lhs(), t, timeline);

        for(auto &match_lhs : matches_lhs)
        {
          if(match_lhs.empty_match())
          {
            concrete_match_conditions.push_back(match_lhs.condition());
            result.push_back(sequence_matcht::empty_match(t));
          }
        }

        continue;
      }
      for(auto start_lhs = t; start_lhs <= match_rhs.end_time(); ++start_lhs)
      {
        auto matches_lhs =
          instantiate_sequence_rec(within_expr.lhs(), start_lhs, timeline);

        for(auto &match_lhs : matches_lhs)
        {
          if(match_lhs.is_pending())
          {
            has_pending = true;
            continue;
          }

          // The end_time of the lhs match must be no later than the
          // end_time of the rhs match.
          if(match_lhs.end_time() <= match_rhs.end_time())
          {
            // return the rhs end_time
            auto cond = and_exprt{match_lhs.condition(), match_rhs.condition()};
            concrete_match_conditions.push_back(cond);
            result.emplace_back(match_rhs.end_time(), std::move(cond));
          }
        }
      }
    }

    // If either operand has a pending match, 'within' might
    // still match beyond the bound.
    if(has_pending)
    {
      auto no_concrete = concrete_match_conditions.empty()
                           ? static_cast<exprt>(true_exprt{})
                           : not_exprt{disjunction(concrete_match_conditions)};
      result.push_back(sequence_matcht::pending_match(no_concrete));
    }

    return result;
  }
  else if(expr.id() == ID_sva_and)
  {
    // IEEE 1800-2017 16.9.5
    // 1. Both operands must match.
    // 2. Both sequences start at the same time.
    // 3. The end time of the composite sequence is
    //    the end time of the operand sequence that completes last.
    auto &and_expr = to_sva_and_expr(expr);
    auto matches_lhs = instantiate_sequence_rec(and_expr.lhs(), t, timeline);
    auto matches_rhs = instantiate_sequence_rec(and_expr.rhs(), t, timeline);

    sequence_matchest result;
    exprt::operandst concrete_match_conditions;

    for(auto &match_lhs : matches_lhs)
      for(auto &match_rhs : matches_rhs)
      {
        if(!match_lhs.is_pending() && !match_rhs.is_pending())
        {
          auto end_time = std::max(match_lhs.end_time(), match_rhs.end_time());
          auto cond = and_exprt{match_lhs.condition(), match_rhs.condition()};
          concrete_match_conditions.push_back(cond);

          // The empty match is a prefix of every match.  The conjunction
          // of two empty matches is the empty match; otherwise the
          // longer match determines the result.
          if(match_lhs.empty_match() && match_rhs.empty_match())
            result.push_back(sequence_matcht::empty_match(t));
          else
            result.emplace_back(std::move(end_time), std::move(cond));
        }
      }

    // If either operand has a pending match, the 'and' might
    // still match beyond the bound. The pending condition is:
    // no concrete match has fired.
    if(has_pending(matches_lhs) || has_pending(matches_rhs))
    {
      auto no_concrete = concrete_match_conditions.empty()
                           ? static_cast<exprt>(true_exprt{})
                           : not_exprt{disjunction(concrete_match_conditions)};
      result.push_back(sequence_matcht::pending_match(no_concrete));
    }

    return result;
  }
  else if(expr.id() == ID_sva_or)
  {
    // IEEE 1800-2017 16.9.7
    // The set of matches of a or b is the set union of the matches of a
    // and the matches of b.
    sequence_matchest result;

    for(auto &op : expr.operands())
      for(auto &match : instantiate_sequence_rec(op, t, timeline))
      {
        result.push_back(match);
      }

    return result;
  }
  else if(expr.id() == ID_sva_sequence_repetition_star) // [*...]
  {
    auto &repetition = to_sva_sequence_repetition_star_expr(expr);

    if(repetition.is_empty_match())
    {
      // [*0] denotes the empty match.
      return {sequence_matcht::empty_match(t)};
    }

    // The range of the number of repetitions.
    mp_integer from, to;
    bool unbounded = false;

    if(!repetition.repetitions_given()) // [*]
    {
      // [*] is the same as [*0:$]; rewrite_sva_sequence yields [*1:$]
      from = 1;
      to = timeline.unbounded_repetitions(t, from);
      unbounded = true;
    }
    else if(repetition.is_singleton()) // [*n]
    {
      from = to = numeric_cast_v<mp_integer>(repetition.repetitions());
    }
    else if(repetition.is_unbounded()) // [*from:$]
    {
      from = numeric_cast_v<mp_integer>(repetition.from());
      to = timeline.unbounded_repetitions(t, from);
      unbounded = true;
    }
    else // [*from:to]
    {
      from = numeric_cast_v<mp_integer>(repetition.from());
      to = numeric_cast_v<mp_integer>(repetition.to());
    }

    DATA_INVARIANT(from >= 1, "number of repetitions must be at least one");
    DATA_INVARIANT(to >= from, "number of repetitions must be interval");

    // We build the matches of op[*n] incrementally,
    // as op[*n] ##1 op for n = 1, 2, ..., to.
    sequence_matchest result;
    auto chain = instantiate_sequence_rec(repetition.op(), t, timeline);

    for(mp_integer n = 1;; ++n)
    {
      // Any pending match of op[*n] with n < from is propagated by the
      // concatenation below, and is thus added when n reaches 'from'.
      if(n >= from)
        result.insert(result.end(), chain.begin(), chain.end());

      if(n == to)
        break;

      chain = merge_matches(
        delay_concatenation(chain, 1, 1, repetition.op(), timeline));
    }

    // On a lasso, the number of repetitions is cut off at 'to'. A match
    // of op[*to] then implies that op can be repeated forever, which
    // yields a pending match.
    if(unbounded && timeline.has_lasso())
    {
      for(auto &match : chain)
        if(!match.is_pending() && !match.empty_match())
          result.push_back(sequence_matcht::pending_match(match.condition()));
    }

    return result;
  }
  else if(expr.id() == ID_sva_sequence_repetition_plus) // [+]
  {
    auto &repetition = to_sva_sequence_repetition_plus_expr(expr);
    return instantiate_sequence_rec(repetition.lower(), t, timeline);
  }
  else if(
    expr.id() == ID_sva_sequence_goto_repetition ||          // [->...]
    expr.id() == ID_sva_sequence_non_consecutive_repetition) // [=...]
  {
    auto &repetition = to_sva_sequence_repetition_expr(expr);
    auto &condition = repetition.op();

    sequence_matchest result;

    // We add up the number of matches of 'op' starting from
    // timeframe u, until the end of our unwinding.
    const auto type = sequence_count_type(repetition, no_timeframes);
    const auto zero = from_integer(0, type);
    const auto one = from_integer(1, type);
    exprt matches = zero;

    for(mp_integer u = t; u < no_timeframes; ++u)
    {
      // match of op in timeframe u?
      auto rec_op = timeline.instantiate(condition, u);

      // add up
      matches = plus_exprt{matches, if_exprt{rec_op, one, zero}};

      // We have a match for op[->n] if there is a match in timeframe
      // u and matches is n.
      // We have a match for op[=n] if matches is n.
      auto count_cond = sequence_count_condition(repetition, matches);
      if(expr.id() == ID_sva_sequence_goto_repetition)
        result.emplace_back(u, and_exprt{rec_op, count_cond});
      else
        result.emplace_back(u, count_cond);
    }

    // Weak semantics: the sequence could still complete beyond the
    // bound. Add a pending match when the count hasn't yet reached
    // the required minimum.
    auto min = repetition.is_range()
                 ? numeric_cast_v<mp_integer>(repetition.from())
                 : numeric_cast_v<mp_integer>(repetition.repetitions());
    result.push_back(sequence_matcht::pending_match(binary_relation_exprt{
      matches, ID_lt, from_integer(min, matches.type())}));

    return result;
  }
  else if(expr.id() == ID_sva_boolean)
  {
    // a state predicate
    auto &predicate = to_sva_boolean_expr(expr).op();
    auto instantiated = timeline.instantiate_state_predicate(predicate, t);
    return {{t, instantiated}};
  }
  else
  {
    DATA_INVARIANT_WITH_DIAGNOSTICS(
      false, "unexpected sequence expression", expr.pretty());
  }
}

static sequence_matchest instantiate_sequence_rec(
  exprt expr,
  const mp_integer &t,
  const sequence_timelinet &timeline)
{
  return merge_matches(
    instantiate_sequence_rec_unmerged(std::move(expr), t, timeline));
}

sequence_matchest instantiate_sequence(
  exprt expr,
  const mp_integer &t,
  const mp_integer &no_timeframes)
{
  auto rewritten = rewrite_sva_sequence(expr);
  return instantiate_sequence_rec(
    rewritten, t, sequence_timelinet{no_timeframes});
}

sequence_matchest instantiate_sequence_lasso(
  exprt expr,
  const mp_integer &t,
  const mp_integer &lasso_start,
  const mp_integer &lasso_end)
{
  PRECONDITION(lasso_start < lasso_end);
  PRECONDITION(t >= 0);

  auto loop_length = lasso_end - lasso_start;

  // Timeframes from lasso_end onwards repeat the loop.
  auto start_time =
    t < lasso_end ? t : lasso_start + (t - lasso_start) % loop_length;

  // Consider a run of an automaton with S states for the sequence on the
  // lasso-shaped path, starting at t. Once the run is in the loop, it
  // cannot visit the same pair of automaton state and loop state twice
  // without being shortenable. Thus, if there is a match at all, there
  // is one that ends within (lasso_end - t) + S * loop_length cycles.
  // This also implies that a sequence that has not failed after that
  // many cycles can run forever.
  auto states = sequence_automaton_states(expr);
  auto no_timeframes = lasso_end + states * loop_length;

  auto rewritten = rewrite_sva_sequence(expr);
  return instantiate_sequence_rec(
    rewritten,
    start_time,
    sequence_timelinet{no_timeframes, lasso_start, lasso_end});
}
