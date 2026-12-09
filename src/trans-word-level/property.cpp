/*******************************************************************\

Module: Unwinding the Properties

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "property.h"

#include <util/arith_tools.h>
#include <util/ebmc_util.h>
#include <util/expr_iterator.h>
#include <util/expr_util.h>
#include <util/format_expr.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <ebmc/ebmc_error.h>
#include <temporal-logic/ctl.h>
#include <temporal-logic/ltl.h>
#include <temporal-logic/nnf.h>
#include <temporal-logic/temporal_logic.h>
#include <verilog/sva_expr.h>

#include "instantiate_word_level.h"
#include "lasso.h"
#include "ltl_linear_lasso.h"
#include "obligations.h"
#include "sequence.h"

#include <cstdlib>
#include <optional>

/*******************************************************************\

Function: bmc_supports_LTL_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool bmc_supports_LTL_property(const exprt &expr)
{
  return true;
}

/*******************************************************************\

Function: bmc_supports_CTL_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool bmc_supports_CTL_property(const exprt &expr)
{
  // We map a subset of ACTL to LTL, following
  // Monika Maidl. "The common fragment of CTL and LTL"
  // http://dx.doi.org/10.1109/SFCS.2000.892332
  //
  // Specificially, we allow
  // * state predicates
  // * conjunctions of allowed formulas
  // * AX φ, where φ is allowed
  // * AF φ, where φ is allowed
  // * AG φ, where φ is allowed
  if(!has_CTL_operator(expr))
  {
    return true;
  }
  else if(expr.id() == ID_and)
  {
    for(auto &op : expr.operands())
      if(!bmc_supports_CTL_property(op))
        return false;
    return true;
  }
  else if(expr.id() == ID_AX)
  {
    return bmc_supports_CTL_property(to_AX_expr(expr).op());
  }
  else if(expr.id() == ID_AF)
  {
    return bmc_supports_CTL_property(to_AF_expr(expr).op());
  }
  else if(expr.id() == ID_AG)
  {
    return bmc_supports_CTL_property(to_AG_expr(expr).op());
  }
  else
    return false;
}

/*******************************************************************\

Function: bmc_supports_SVA_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool bmc_supports_SVA_property(const exprt &expr)
{
  return true;
}

/*******************************************************************\

Function: bmc_supports_property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool bmc_supports_property(const exprt &expr)
{
  if(is_LTL(expr))
    return bmc_supports_LTL_property(expr);
  else if(is_CTL(expr))
    return bmc_supports_CTL_property(expr);
  else if(is_SVA(expr))
    return bmc_supports_SVA_property(expr);
  else
    return false; // unknown category
}

/*******************************************************************\

Function: property_obligations_rec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

/// Timeframe index of the start and end of the loop of the lasso.
struct bmc_lassot
{
  // State 'start' is required to be equal to state 'end'.
  mp_integer start, end;
};

/// The timeframes visited, in path order, starting at (and including)
/// 'current'. This is used by operators whose semantics depend on the
/// order in which states are visited, e.g. until and release.
///
/// Without a lasso, this is simply current, current+1, ...,
/// no_timeframes-1.
///
/// With a lasso, the path loops back from state 'end' to state 'start'
/// (which are equal). Starting at 'current' (which lies within the loop
/// body [start, end)), the order is current, current+1, ..., end-1,
/// start, start+1, ..., current-1. One lap suffices to visit every
/// distinct state of the loop; further laps only repeat states.
/// Crucially, this never visits a state that precedes 'current' in the
/// path, which would evaluate the operands before the start of the
/// evaluation attempt.
static std::vector<mp_integer> path_order_timeframes(
  const mp_integer &current,
  const mp_integer &no_timeframes,
  const std::optional<bmc_lassot> &lasso)
{
  std::vector<mp_integer> result;

  if(lasso.has_value())
  {
    for(mp_integer j = current; j < lasso.value().end; ++j)
      result.push_back(j);
    for(mp_integer j = lasso.value().start; j < current; ++j)
      result.push_back(j);
  }
  else
  {
    for(mp_integer j = current; j < no_timeframes; ++j)
      result.push_back(j);
  }

  return result;
}

/// Returns x ∨ acc, or x if acc is empty. The result shares the
/// expression of 'acc', which allows building a disjunction over a
/// sequence of timeframes incrementally with linear size.
static exprt or_accumulate(std::optional<exprt> acc, exprt x)
{
  if(acc.has_value())
    return or_exprt{std::move(x), std::move(*acc)};
  else
    return x;
}

static obligationst property_obligations_rec(
  const exprt &property_expr,
  bool allow_pending_matches,
  const mp_integer &current,
  const mp_integer &no_timeframes,
  const std::optional<bmc_lassot> &lasso)
{
  PRECONDITION(current >= 0 && current < no_timeframes);

  if(lasso.has_value())
  {
    PRECONDITION(lasso.value().start < lasso.value().end);
    PRECONDITION(lasso.value().end < no_timeframes);
  }

  if(
    property_expr.id() == ID_AG || property_expr.id() == ID_G ||
    property_expr.id() == ID_sva_always)
  {
    // We want AG phi.
    auto &phi = [](const exprt &expr) -> const exprt &
    {
      if(expr.id() == ID_AG)
        return to_AG_expr(expr).op();
      else if(expr.id() == ID_G)
        return to_G_expr(expr).op();
      else if(expr.id() == ID_sva_always)
        return to_sva_always_expr(expr).op();
      else
        PRECONDITION(false);
    }(property_expr);

    mp_integer from, to;

    if(lasso.has_value())
    {
      // From 'current', but include the loop of the lasso in case
      // we loop back before 'current'.
      from = std::min(current, lasso.value().start);

      // Up to the end of the lasso.
      to = lasso.value().end;
    }
    else
    {
      // From current, including, to the very end.
      from = current;
      to = no_timeframes - 1;
    }

    obligationst obligations;

    for(mp_integer c = from; c <= to; ++c)
    {
      obligations.add(property_obligations_rec(
        phi, allow_pending_matches, c, no_timeframes, lasso));
    }

    return obligations;
  }
  else if(property_expr.id() == ID_sva_eventually)
  {
    const auto &eventually_expr = to_sva_eventually_expr(property_expr);
    const auto &op = eventually_expr.op();

    // These are always bounded, no need for a lasso.
    mp_integer from = numeric_cast_v<mp_integer>(eventually_expr.from());
    mp_integer to = numeric_cast_v<mp_integer>(eventually_expr.to());

    // We rely on NNF.
    if(current + from >= no_timeframes || current + to >= no_timeframes)
    {
      DATA_INVARIANT(no_timeframes != 0, "must have timeframe");
      return obligationst{no_timeframes - 1, true_exprt()};
    }

    exprt::operandst disjuncts = {};

    for(mp_integer u = current + from; u <= current + to; ++u)
    {
      auto obligations_rec = property_obligations_rec(
        op, allow_pending_matches, u, no_timeframes, lasso);
      disjuncts.push_back(obligations_rec.conjunction().second);
    }

    DATA_INVARIANT(no_timeframes != 0, "must have timeframe");
    return obligationst{no_timeframes - 1, disjunction(disjuncts)};
  }
  else if(
    property_expr.id() == ID_AF || property_expr.id() == ID_F ||
    property_expr.id() == ID_sva_s_eventually)
  {
    const auto &phi = to_unary_expr(property_expr).op();

    // Counterexamples to Fφ are infinite paths, and we look
    // for a lasso.

    if(!lasso.has_value())
      return {};

    const auto l = lasso.value();

    // we want counterexamples starting no later than 'current'
    if(l.start < current)
      return {};

    // The following needs to be satisfied for a counterexample
    // to Fφ that is a lassp with loop from l.start to l.end:
    //
    // (stem) No state j with current<j<l.start satisfies 'φ'.
    // (loop) No state j with l.start<=j<l.end satisfies 'φ'.
    //
    // There is no need to check state l.end, since that state
    // is equal to state l.start.
    exprt::operandst phi_disjuncts;

    phi_disjuncts.reserve(numeric_cast_v<std::size_t>(l.end - current));

    for(mp_integer j = current; j < l.end; ++j)
    {
      auto tmp = property_obligations_rec(
        phi, allow_pending_matches, j, no_timeframes, lasso);
      phi_disjuncts.push_back(tmp.conjunction().second);
    }

    auto phi_disjunction = disjunction(phi_disjuncts);

    // We want the counterexample to end with state l.end.
    return obligationst{l.end, std::move(phi_disjunction)};
  }
  else if(property_expr.id() == ID_sva_ranged_s_eventually)
  {
    const auto &s_eventually = to_sva_ranged_s_eventually_expr(property_expr);
    auto from = numeric_cast_v<mp_integer>(s_eventually.from());

    if(from < 0)
      throw ebmc_errort() << "SVA s_eventually from index must not be negative";

    mp_integer to;

    if(s_eventually.is_unbounded())
    {
      // 1800-2017 F.3.4.3.9:
      // s_eventually [m:$] p is s_nexttime[m] s_eventually p.
      // s_nexttime[m] is encoded as s_always[m:m], as in normalize_property.
      auto s_eventually_op = sva_s_eventually_exprt{s_eventually.op()};
      s_eventually_op.type() = bool_typet{};
      exprt tmp = sva_s_always_exprt{
        s_eventually.from(),
        s_eventually.from(),
        std::move(s_eventually_op),
        bool_typet{}};

      return property_obligations_rec(
        tmp, allow_pending_matches, current, no_timeframes, lasso);
    }
    else
    {
      auto to_opt = numeric_cast<mp_integer>(s_eventually.to());
      if(!to_opt.has_value())
        throw ebmc_errort() << "failed to convert SVA s_eventually to index";
      to = *to_opt;
    }

    // We rely on NNF.
    // If the window extends beyond the bound, the operand may hold in a
    // time frame that is not part of the unwinding.  Such an attempt is
    // inconclusive and must not produce a counterexample.
    if(current + from >= no_timeframes || current + to >= no_timeframes)
    {
      DATA_INVARIANT(no_timeframes != 0, "must have timeframe");
      return obligationst{no_timeframes - 1, true_exprt()};
    }

    exprt::operandst disjuncts;
    mp_integer time = 0;

    for(mp_integer c = current + from; c <= current + to; ++c)
    {
      auto tmp =
        property_obligations_rec(
          s_eventually.op(), allow_pending_matches, c, no_timeframes, lasso)
          .conjunction();
      time = std::max(time, tmp.first);
      disjuncts.push_back(tmp.second);
    }

    return obligationst{time, disjunction(disjuncts)};
  }
  else if(
    property_expr.id() == ID_sva_ranged_always ||
    property_expr.id() == ID_sva_s_always)
  {
    auto &phi = property_expr.id() == ID_sva_ranged_always
                  ? to_sva_ranged_always_expr(property_expr).op()
                  : to_sva_s_always_expr(property_expr).op();
    auto &from_expr = property_expr.id() == ID_sva_ranged_always
                        ? to_sva_ranged_always_expr(property_expr).from()
                        : to_sva_s_always_expr(property_expr).from();
    auto &to_expr = property_expr.id() == ID_sva_ranged_always
                      ? to_sva_ranged_always_expr(property_expr).to()
                      : to_sva_s_always_expr(property_expr).to();

    auto from_opt = numeric_cast<mp_integer>(from_expr);
    if(!from_opt.has_value())
      throw ebmc_errort() << "failed to convert SVA always from index";

    if(*from_opt < 0)
      throw ebmc_errort() << "SVA always from index must not be negative";

    auto from = current + *from_opt;

    mp_integer to;

    if(to_expr.id() == ID_infinity)
    {
      to = no_timeframes - 1;
    }
    else
    {
      auto to_opt = numeric_cast<mp_integer>(to_expr);
      if(!to_opt.has_value())
        throw ebmc_errort() << "failed to convert SVA always to index";
      to = std::min(current + *to_opt, no_timeframes - 1);
    }

    obligationst obligations;

    for(mp_integer c = from; c <= to; ++c)
    {
      obligations.add(property_obligations_rec(
        phi, allow_pending_matches, c, no_timeframes, lasso));
    }

    return obligations;
  }
  else if(
    property_expr.id() == ID_X || property_expr.id() == ID_AX ||
    property_expr.id() == ID_sva_nexttime ||
    property_expr.id() == ID_sva_s_nexttime)
  {
    auto &phi = [](const exprt &expr) -> const exprt &
    {
      if(expr.id() == ID_X)
        return to_X_expr(expr).op();
      else if(expr.id() == ID_AX)
        return to_AX_expr(expr).op();
      else if(expr.id() == ID_sva_nexttime)
        return to_sva_nexttime_expr(expr).op();
      else if(expr.id() == ID_sva_s_nexttime)
        return to_sva_s_nexttime_expr(expr).op();
      else
        PRECONDITION(false);
    }(property_expr);

    if(lasso.has_value())
    {
      mp_integer next;
      if(current == lasso.value().end)
      {
        // we follow the loop
        next = lasso.value().start;
      }
      else
      {
        PRECONDITION(current < lasso.value().end);
        next = current + 1;
      }

      return property_obligations_rec(
        phi, allow_pending_matches, next, no_timeframes, lasso);
    }
    else
    {
      const auto next = current + 1;

      if(next < no_timeframes)
      {
        return property_obligations_rec(
          phi, allow_pending_matches, next, no_timeframes, lasso);
      }
      else
      {
        DATA_INVARIANT(no_timeframes != 0, "must have timeframe");
        return obligationst{
          no_timeframes - 1, true_exprt()}; // works on NNF only
      }
    }
  }
  else if(property_expr.id() == ID_sva_s_until || property_expr.id() == ID_U)
  {
    auto &p = to_binary_expr(property_expr).lhs();
    auto &q = to_binary_expr(property_expr).rhs();

    // p U q ≡ Fq ∧ (p W q)
    exprt tmp = and_exprt{F_exprt{q}, weak_U_exprt{p, q}};

    return property_obligations_rec(
      tmp, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_sva_until || property_expr.id() == ID_weak_U)
  {
    auto &binary_expr = to_binary_expr(property_expr);
    auto &p = binary_expr.lhs();
    auto &q = binary_expr.rhs();

    // p has to to be true until (not including) q is true
    obligationst obligations;

    // The disjunction of q over the timeframes visited so far,
    // including the current one. This is built incrementally, sharing
    // the expression for the previous timeframe, to keep the size of
    // the encoding linear in the number of timeframes.
    std::optional<exprt> q_so_far;

    // The condition for timeframe j refers to the timeframes up to j;
    // it is keyed by the last one, which is the length of the
    // counterexample when it is violated.
    mp_integer q_time = current;

    // Visit the timeframes in path order starting at 'current'; the
    // operands must not be evaluated before the start of the attempt.
    auto timeframes = path_order_timeframes(current, no_timeframes, lasso);

    for(auto j : timeframes)
    {
      auto q_rec = property_obligations_rec(
                     q, allow_pending_matches, j, no_timeframes, lasso)
                     .conjunction();
      q_so_far = or_accumulate(std::move(q_so_far), q_rec.second);
      q_time = std::max(q_time, q_rec.first);

      auto p_rec = property_obligations_rec(
                     p, allow_pending_matches, j, no_timeframes, lasso)
                     .conjunction();
      auto cond = or_exprt{p_rec.second, *q_so_far};

      obligations.add(std::max(p_rec.first, q_time), cond);
    }

    return obligations;
  }
  else if(property_expr.id() == ID_R)
  {
    auto &R_expr = to_R_expr(property_expr);
    auto &p = R_expr.lhs();
    auto &q = R_expr.rhs();

    // q has to be true until (including) p is true
    obligationst obligations;

    // The disjunction of p over the timeframes visited so far,
    // excluding the current one. This is built incrementally, sharing
    // the expression for the previous timeframe, to keep the size of
    // the encoding linear in the number of timeframes.
    std::optional<exprt> p_so_far;

    // The condition for timeframe j refers to the timeframes up to j;
    // it is keyed by the last one, which is the length of the
    // counterexample when it is violated.
    mp_integer p_time = current;

    // Visit the timeframes in path order starting at 'current'; the
    // operands must not be evaluated before the start of the attempt.
    auto timeframes = path_order_timeframes(current, no_timeframes, lasso);

    for(auto j : timeframes)
    {
      auto q_rec = property_obligations_rec(
                     q, allow_pending_matches, j, no_timeframes, lasso)
                     .conjunction();
      auto time = std::max(q_rec.first, p_time);
      if(p_so_far.has_value())
        obligations.add(time, or_exprt{std::move(q_rec.second), *p_so_far});
      else
        obligations.add(time, std::move(q_rec.second));

      auto p_rec = property_obligations_rec(
                     p, allow_pending_matches, j, no_timeframes, lasso)
                     .conjunction();
      p_so_far = or_accumulate(std::move(p_so_far), p_rec.second);
      p_time = std::max(p_time, p_rec.first);
    }

    return obligations;
  }
  else if(property_expr.id() == ID_strong_R)
  {
    auto &p = to_strong_R_expr(property_expr).lhs();
    auto &q = to_strong_R_expr(property_expr).rhs();

    // p strongR q ≡ Fp ∧ (p R q)
    exprt tmp = and_exprt{F_exprt{p}, R_exprt{p, q}};

    return property_obligations_rec(
      tmp, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_sva_until_with)
  {
    // Rewrite to LTL (weak) R.
    // Note that lhs and rhs are flipped.
    auto &until_with = to_sva_until_with_expr(property_expr);
    auto R = R_exprt{until_with.rhs(), until_with.lhs()};
    return property_obligations_rec(
      R, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_sva_s_until_with)
  {
    // Rewrite to LTL (strong) R.
    // Note that lhs and rhs are flipped.
    auto &s_until_with = to_sva_s_until_with_expr(property_expr);
    auto strong_R = strong_R_exprt{s_until_with.rhs(), s_until_with.lhs()};
    return property_obligations_rec(
      strong_R, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_and)
  {
    // Generate seperate sets of obligations for each conjunct,
    // and then return the union.
    obligationst obligations;

    for(auto &op : to_and_expr(property_expr).operands())
    {
      obligations.add(property_obligations_rec(
        op, allow_pending_matches, current, no_timeframes, lasso));
    }

    return obligations;
  }
  else if(property_expr.id() == ID_or)
  {
    // Generate seperate obligations for each disjunct,
    // and then 'or' these.
    mp_integer t = 0;
    exprt::operandst disjuncts;
    obligationst obligations;

    for(auto &op : to_or_expr(property_expr).operands())
    {
      auto obligations = property_obligations_rec(
        op, allow_pending_matches, current, no_timeframes, lasso);
      auto conjunction = obligations.conjunction();
      t = std::max(t, conjunction.first);
      disjuncts.push_back(conjunction.second);
    }

    return obligationst{t, disjunction(disjuncts)};
  }
  else if(
    property_expr.id() == ID_equal &&
    to_equal_expr(property_expr).lhs().type().id() == ID_bool)
  {
    // we rely on NNF: a<=>b ---> a=>b && b=>a
    auto &equal_expr = to_equal_expr(property_expr);
    auto tmp = and_exprt{
      implies_exprt{equal_expr.lhs(), equal_expr.rhs()},
      implies_exprt{equal_expr.rhs(), equal_expr.lhs()}};
    return property_obligations_rec(
      tmp, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_implies)
  {
    // we rely on NNF
    auto &implies_expr = to_implies_expr(property_expr);
    auto tmp = or_exprt{not_exprt{implies_expr.lhs()}, implies_expr.rhs()};
    return property_obligations_rec(
      tmp, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_if)
  {
    // we rely on NNF
    auto &if_expr = to_if_expr(property_expr);
    auto cond =
      instantiate_state_predicate(if_expr.cond(), current, no_timeframes);
    auto obligations_true = property_obligations_rec(
                              if_expr.true_case(),
                              allow_pending_matches,
                              current,
                              no_timeframes,
                              lasso)
                              .conjunction();
    auto obligations_false = property_obligations_rec(
                               if_expr.false_case(),
                               allow_pending_matches,
                               current,
                               no_timeframes,
                               lasso)
                               .conjunction();
    return obligationst{
      std::max(obligations_true.first, obligations_false.first),
      if_exprt{cond, obligations_true.second, obligations_false.second}};
  }
  else if(
    property_expr.id() == ID_typecast &&
    to_typecast_expr(property_expr).op().type().id() == ID_bool)
  {
    // drop reduntant type casts
    return property_obligations_rec(
      to_typecast_expr(property_expr).op(),
      allow_pending_matches,
      current,
      no_timeframes,
      lasso);
  }
  else if(property_expr.id() == ID_not)
  {
    // We need NNF, try to eliminate the negation.
    auto &op = to_not_expr(property_expr).op();

    auto op_negated_opt = negate_property_node(op);

    if(op_negated_opt.has_value())
    {
      return property_obligations_rec(
        op_negated_opt.value(),
        allow_pending_matches,
        current,
        no_timeframes,
        lasso);
    }
    else if(
      op.id() == ID_sva_strong || op.id() == ID_sva_weak ||
      op.id() == ID_sva_implicit_strong || op.id() == ID_sva_implicit_weak)
    {
      auto &sequence = to_sva_sequence_property_expr_base(op).sequence();

      const auto matches =
        instantiate_sequence(sequence, current, no_timeframes);

      obligationst obligations;

      for(auto &match : matches)
      {
        // A pending match represents a sequence that cannot complete
        // within the bound.  It is inconclusive and provides no evidence
        // that the sequence matches, hence it must not refute the negated
        // sequence (IEEE 1800-2017 16.12.9).  Such matches are therefore
        // always dropped here, irrespective of allow_pending_matches.
        if(match.is_pending())
          continue;

        // The sequence must not match.
        if(!match.empty_match())
          obligations.add(match.end_time(), not_exprt{match.condition()});
      }

      return obligations;
    }
    else if(is_temporal_operator(op))
    {
      throw ebmc_errort() << "failed to make NNF for " << op.id();
    }
    else
    {
      // state formula
      return obligationst{
        current,
        instantiate_state_predicate(property_expr, current, no_timeframes)};
    }
  }
  else if(property_expr.id() == ID_sva_implies)
  {
    // We need NNF, hence we go via implies_exprt.
    // Note that this is not an SVA sequence operator.
    auto &sva_implies_expr = to_sva_implies_expr(property_expr);
    auto implies_expr =
      implies_exprt{sva_implies_expr.lhs(), sva_implies_expr.rhs()};
    return property_obligations_rec(
      implies_expr, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(property_expr.id() == ID_sva_iff)
  {
    // We need NNF, hence we go via equal_exprt.
    // Note that this is not an SVA sequence operator.
    auto &sva_iff_expr = to_sva_iff_expr(property_expr);
    auto equal_expr = equal_exprt{sva_iff_expr.lhs(), sva_iff_expr.rhs()};
    return property_obligations_rec(
      equal_expr, allow_pending_matches, current, no_timeframes, lasso);
  }
  else if(
    property_expr.id() == ID_sva_overlapped_implication ||
    property_expr.id() == ID_sva_non_overlapped_implication)
  {
    auto &implication = to_binary_expr(property_expr);

    // The LHS is a sequence, the RHS is a property.
    // The implication must hold for _all_ (strong) matches on the LHS,
    // i.e., each pair of LHS match and RHS obligation yields an obligation.
    const auto lhs_match_points =
      instantiate_sequence(implication.lhs(), current, no_timeframes);

    const bool overlapped = property_expr.id() == ID_sva_overlapped_implication;

    obligationst result;

    for(auto &lhs_match_point : lhs_match_points)
    {
      // drop pending matches
      if(lhs_match_point.is_pending())
        continue;

      if(lhs_match_point.empty_match() && overlapped)
      {
        // does not yield an obligation
        continue;
      }

      // The RHS of the non-overlapped implication starts one timeframe later,
      // unless the LHS is an empty match.
      auto t_rhs = !overlapped && !lhs_match_point.empty_match()
                     ? lhs_match_point.end_time() + 1
                     : lhs_match_point.end_time();

      // Do we exceed the bound? Make it 'true'
      if(t_rhs >= no_timeframes)
      {
        // The consequent can't be checked beyond the bound.
        // The implication is vacuously true for this match point.
        continue;
      }

      // Get obligations for RHS
      auto rhs_obligations_rec = property_obligations_rec(
        implication.rhs(), allow_pending_matches, t_rhs, no_timeframes, lasso);

      for(auto &rhs_obligation : rhs_obligations_rec.map)
      {
        auto rhs_conjunction = conjunction(rhs_obligation.second);
        auto cond = implies_exprt{lhs_match_point.condition(), rhs_conjunction};
        result.add(rhs_obligation.first, cond);
      }
    }

    return result;
  }
  else if(
    property_expr.id() == ID_sva_nonoverlapped_followed_by ||
    property_expr.id() == ID_sva_overlapped_followed_by)
  {
    // The LHS is a sequence, the RHS is a property expression,
    // the result is a property expression.
    auto &followed_by = to_sva_followed_by_expr(property_expr);

    // get match points for LHS sequence
    auto matches =
      instantiate_sequence(followed_by.antecedent(), current, no_timeframes);

    exprt::operandst disjuncts;
    mp_integer t = current;

    for(auto &match : matches)
    {
      if(match.is_pending())
      {
        // The antecedent may still match beyond the bound. Under weak
        // semantics, the attempt is inconclusive and must not yield a
        // counterexample (relies on NNF). Otherwise, drop the match.
        if(allow_pending_matches)
        {
          t = std::max(t, no_timeframes - 1);
          disjuncts.push_back(match.condition());
        }
        continue;
      }

      bool overlapped = property_expr.id() == ID_sva_overlapped_followed_by;

      // empty match?
      if(match.empty_match() && overlapped)
      {
        // won't yield a disjunct
        continue;
      }

      mp_integer property_start = match.end_time();

      // #=# advances the clock by one from the sequence match point,
      // unless the LHS is an empty match.
      if(!match.empty_match() && !overlapped)
        property_start += 1;

      // at the end?
      if(property_start >= no_timeframes)
      {
        // relies on NNF
        t = std::max(t, no_timeframes - 1);
        disjuncts.push_back(match.condition());
      }
      else
      {
        auto obligations_rec = property_obligations_rec(
                                 followed_by.consequent(),
                                 allow_pending_matches,
                                 property_start,
                                 no_timeframes,
                                 lasso)
                                 .conjunction();

        disjuncts.push_back(
          and_exprt{match.condition(), obligations_rec.second});
        t = std::max(t, obligations_rec.first);
      }
    }
    return obligationst{t, disjunction(disjuncts)};
  }
  else if(
    property_expr.id() == ID_sva_strong || property_expr.id() == ID_sva_weak ||
    property_expr.id() == ID_sva_implicit_strong ||
    property_expr.id() == ID_sva_implicit_weak)
  {
    // sequence expressions -- these may have multiple potential
    // match points, and evaluate to true if any of them matches
    auto &sequence =
      to_sva_sequence_property_expr_base(property_expr).sequence();

    const auto matches = instantiate_sequence(sequence, current, no_timeframes);
    exprt::operandst disjuncts;
    disjuncts.reserve(matches.size());
    mp_integer max = current;

    for(auto &match : matches)
    {
      // drop pending matches when not allowed
      if(match.is_pending() && !allow_pending_matches)
        continue;

      // empty matches are not considered
      if(!match.empty_match())
      {
        disjuncts.push_back(match.condition());
        max = std::max(max, match.end_time());
      }
    }

    return obligationst{max, disjunction(disjuncts)};
  }
  else if(property_expr.id() == ID_sva_sequence_property)
  {
    // Should have been turned into sva_implict_weak or sva_implict_strong in the type checker.
    PRECONDITION(false);
  }
  else if(
    property_expr.id() == ID_sva_accept_on ||
    property_expr.id() == ID_sva_sync_accept_on ||
    property_expr.id() == ID_sva_reject_on ||
    property_expr.id() == ID_sva_sync_reject_on)
  {
    // 1800-2017 16.12.11: the abort condition is checked at every cycle
    // until the evaluation of the operand property completes, not only in
    // the first cycle.
    //
    // accept_on (c) p : if c becomes true at any cycle during the
    //   evaluation of p (and before p has definitively failed), the
    //   attempt is accepted (evaluates to true).  Each obligation of p at
    //   timeframe t is discharged if c holds at any timeframe between the
    //   start of the attempt and t.
    //
    // reject_on (c) p : if c becomes true at any cycle during the
    //   evaluation of p, the attempt is rejected (evaluates to false).
    //   The operand property p must hold, and c must be false throughout
    //   the entire evaluation window.
    auto &abort_expr = to_sva_abort_expr(property_expr);

    const bool accept = property_expr.id() == ID_sva_accept_on ||
                        property_expr.id() == ID_sva_sync_accept_on;

    auto p_obligations = property_obligations_rec(
      abort_expr.property(),
      allow_pending_matches,
      current,
      no_timeframes,
      lasso);

    if(accept)
    {
      // Discharge each obligation of p at timeframe t if the abort
      // condition holds at some timeframe in [current, t].
      obligationst result;

      for(auto &obligation : p_obligations.map)
      {
        const auto t = obligation.first;

        exprt::operandst condition_disjuncts;
        for(mp_integer j = current; j <= t; ++j)
        {
          condition_disjuncts.push_back(instantiate_state_predicate(
            abort_expr.condition(), j, no_timeframes));
        }

        auto abort_so_far = disjunction(condition_disjuncts);

        for(auto &cond : obligation.second)
          result.add(t, or_exprt{abort_so_far, cond});
      }

      return result;
    }
    else
    {
      // reject_on: p must hold, and the abort condition must be false at
      // every timeframe of the evaluation window.
      auto window_end = p_obligations.conjunction().first;

      obligationst result = p_obligations;

      exprt::operandst condition_absent;
      for(mp_integer j = current; j <= window_end; ++j)
      {
        condition_absent.push_back(not_exprt{instantiate_state_predicate(
          abort_expr.condition(), j, no_timeframes)});
      }

      result.add(window_end, conjunction(condition_absent));

      return result;
    }
  }
  else
  {
    return obligationst{
      current,
      instantiate_state_predicate(property_expr, current, no_timeframes)};
  }
}

/*******************************************************************\

Function: property_obligations_lasso

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

/// Does the property use a lasso? This assumes NNF.
static bool nnf_uses_lasso(const exprt &property_expr)
{
  auto uses_lasso_pred = [](const exprt &expr)
  {
    return expr.id() == ID_F || expr.id() == ID_AF ||
           expr.id() == ID_sva_s_eventually || expr.id() == ID_sva_s_until ||
           expr.id() == ID_sva_s_until_with || expr.id() == ID_U ||
           expr.id() == ID_strong_R ||
           (expr.id() == ID_sva_ranged_s_eventually &&
            to_sva_ranged_s_eventually_expr(expr).is_unbounded());
  };

  return has_subexpr(property_expr, uses_lasso_pred);
}

obligationst property_obligations_lasso(
  const exprt &property_expr,
  const mp_integer &no_timeframes)
{
  PRECONDITION(no_timeframes >= 1);

  // Does the property use a lasso? This assumes NNF.
  if(!nnf_uses_lasso(property_expr))
    return {};

  obligationst obligations;

  // This iterates over the possible shapes of a lasso.
  // This is quadratic in the bound.
  // State loop.start is required to be equal to state loop.end.
  bmc_lassot lasso;

  for(lasso.end = 1; lasso.end < no_timeframes; ++lasso.end)
    for(lasso.start = 0; lasso.start < lasso.end; ++lasso.start)
    {
      // There is no need to consider pending matches on lasso-shaped
      // traces -- the length of the trace is infinite.
      auto obligations_lasso =
        property_obligations_rec(property_expr, false, 0, no_timeframes, lasso);

      auto lasso_symbol = ::lasso_symbol(lasso.start, lasso.end);

      for(auto &[_, expr_vector] : obligations_lasso.map)
      {
        for(auto &expr : expr_vector)
        {
          // add the lasso constraint
          auto new_expr = implies_exprt{lasso_symbol, expr};

          // override the timeframe of the obligation to use the
          // end of the lasso -- we want to see the entire lasso
          obligations.add(lasso.end, new_expr);
        }
      }
    }

  return obligations;
}

/*******************************************************************\

Function: property_obligations

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static obligationst property_obligations(
  const exprt &property_expr,
  bool allow_pending_matches,
  message_handlert &message_handler,
  const mp_integer &no_timeframes,
  decision_proceduret *linear_lasso_solver)
{
  // The word-level BMC encoding works on NNF.
  auto nnf = property_nnf(property_expr);

  messaget message{message_handler};
  message.debug() << "NNF: " << format(nnf) << messaget::eom;

  // A counterexample to an LTL property can have one of two forms.
  // 1. A linear, finite path
  // 2. An infinite path, given in the form of a lasso, i.e.,
  //    a stem followed by a loop.

  obligationst obligations;

  // Form 1 -- linear path
  auto form_1 =
    property_obligations_rec(nnf, allow_pending_matches, 0, no_timeframes, {});

  // Form 2 -- lasso
  obligationst form_2;

  if(
    linear_lasso_solver != nullptr && nnf_uses_lasso(nnf) &&
    ltl_linear_lasso_supported(nnf))
  {
    message.debug() << "Using the linear lasso encoding" << messaget::eom;

    // Linear encoding, with the loop closing in the last timeframe.
    // The counterexample hence comprises all timeframes.
    form_2.add(
      no_timeframes - 1,
      ltl_linear_lasso_obligation(nnf, no_timeframes, *linear_lasso_solver));
  }
  else
    form_2 = property_obligations_lasso(nnf, no_timeframes);

  return obligations_union(form_1, form_2);
}

/*******************************************************************\

Function: property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

static exprt::operandst property(
  const exprt &property_expr,
  bool allow_pending_matches,
  message_handlert &message_handler,
  std::size_t no_timeframes,
  decision_proceduret *linear_lasso_solver)
{
  // The first element of the pair is the length of the
  // counterexample, and the second is the condition that
  // must be valid for the property to hold.
  auto obligations = property_obligations(
    property_expr,
    allow_pending_matches,
    message_handler,
    no_timeframes,
    linear_lasso_solver);

  // Map obligations onto timeframes.
  exprt::operandst prop_handles{no_timeframes, true_exprt()};

  for(auto &obligation_it : obligations.map)
  {
    auto t = obligation_it.first;
    DATA_INVARIANT(
      t >= 0 && t < no_timeframes, "obligation must have valid timeframe");
    auto t_int = numeric_cast_v<std::size_t>(t);
    prop_handles[t_int] = conjunction(obligation_it.second);
  }

  return prop_handles;
}

/*******************************************************************\

Function: property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt::operandst property(
  const exprt &property_expr,
  bool allow_pending_matches,
  message_handlert &message_handler,
  std::size_t no_timeframes)
{
  return property(
    property_expr,
    allow_pending_matches,
    message_handler,
    no_timeframes,
    nullptr);
}

/*******************************************************************\

Function: property

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

exprt::operandst property(
  const exprt &property_expr,
  bool allow_pending_matches,
  message_handlert &message_handler,
  std::size_t no_timeframes,
  decision_proceduret &solver)
{
  return property(
    property_expr,
    allow_pending_matches,
    message_handler,
    no_timeframes,
    &solver);
}

/*******************************************************************\

Function: property_uses_lasso

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool property_uses_lasso(const exprt &property_expr)
{
  return nnf_uses_lasso(property_nnf(property_expr));
}

/*******************************************************************\

Function: property_uses_linear_lasso

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

bool property_uses_linear_lasso(const exprt &property_expr)
{
  auto nnf = property_nnf(property_expr);
  return nnf_uses_lasso(nnf) && ltl_linear_lasso_supported(nnf);
}

/*******************************************************************\

Function: property_linear_lasso_constraint

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::optional<exprt> property_linear_lasso_constraint(
  const exprt &property_expr,
  std::size_t no_timeframes,
  decision_proceduret &solver)
{
  auto nnf = property_nnf(property_expr);

  if(!ltl_linear_lasso_supported(nnf))
    return {};

  return ltl_linear_lasso_obligation(nnf, no_timeframes, solver);
}
