/*******************************************************************\

Module: Encoding SVA sequences

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#ifndef CPROVER_TRANS_WORD_LEVEL_SEQUENCE_H
#define CPROVER_TRANS_WORD_LEVEL_SEQUENCE_H

#include <util/expr.h>
#include <util/mp_arith.h>

#include <verilog/sva_expr.h>

/// A potential match for an SVA sequence.
class sequence_matcht
{
public:
  sequence_matcht(mp_integer __end_time, exprt __condition)
    : _is_empty_match(false),
      _is_pending(false),
      _condition(std::move(__condition)),
      _end_time(std::move(__end_time))
  {
  }

  const exprt &condition() const
  {
    return _condition;
  }

  const mp_integer &end_time() const
  {
    return _end_time;
  }

  bool empty_match() const
  {
    return _is_empty_match;
  }

  /// A pending match represents a sequence that may still complete beyond
  /// the verification bound. Under weak semantics, such matches are
  /// vacuously true; the sequence must not be evaluated further.
  bool is_pending() const
  {
    return _is_pending;
  }

  static sequence_matcht empty_match(mp_integer end_time)
  {
    auto result = sequence_matcht{end_time, true_exprt{}};
    result._is_empty_match = true;
    return result;
  }

  /// A pending match carries no end time: it represents a sequence that
  /// may complete beyond the verification bound.
  static sequence_matcht pending_match(exprt condition)
  {
    auto result = sequence_matcht{0, std::move(condition)};
    result._is_pending = true;
    return result;
  }

protected:
  bool _is_empty_match;
  bool _is_pending;
  exprt _condition;
  mp_integer _end_time;
};

/// A set of matches of an SVA sequence.
using sequence_matchest = std::vector<sequence_matcht>;

/// Returns a list of match points and matching conditions
/// for the given sequence expression starting at time t
[[nodiscard]] sequence_matchest instantiate_sequence(
  exprt expr,
  const mp_integer &t,
  const mp_integer &no_timeframes);

/// Returns a list of match points and matching conditions for the given
/// sequence expression starting at time t on a lasso-shaped path.
/// The path visits the timeframes 0, ..., lasso_end-1, and then repeats
/// the loop lasso_start, ..., lasso_end-1 forever. This requires that the
/// states in the timeframes lasso_start and lasso_end are equal.
/// A start time t >= lasso_end denotes the respective timeframe of the loop.
///
/// The path is infinite, but every match of the sequence is finite, and
/// if there is a match at all, then there is one within a bounded number
/// of cycles. The result thus has a non-pending match for every match of
/// the sequence on the path. A pending match in the result indicates that
/// the sequence can run forever on the path without failing.
///
/// All matching conditions refer to timeframes before lasso_end only.
/// The end times of the matches may be beyond lasso_end.
[[nodiscard]] sequence_matchest instantiate_sequence_lasso(
  exprt expr,
  const mp_integer &t,
  const mp_integer &lasso_start,
  const mp_integer &lasso_end);

/// Returns true iff the length of every match of the given sequence is
/// bounded by a constant, i.e., the sequence does not use any of
/// ##[n:$], ##[*], ##[+], [*n:$], [*], [+], [->...] or [=...].
[[nodiscard]] bool is_bounded_sequence(const exprt &);

#endif // CPROVER_TRANS_WORD_LEVEL_SEQUENCE_H
