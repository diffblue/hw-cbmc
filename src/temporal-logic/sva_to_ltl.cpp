/*******************************************************************\

Module: SVA to LTL

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "sva_to_ltl.h"

#include <util/arith_tools.h>

#include <verilog/sva_expr.h>

#include "ltl.h"
#include "rewrite_sva_sequence.h"
#include "sva_sequence_match.h"
#include "temporal_logic.h"

static exprt n_Xes(mp_integer n, exprt op)
{
  PRECONDITION(n >= 0);
  if(n == 0)
    return op;
  else
    return n_Xes(n - 1, X_exprt{std::move(op)});
}

// c0 ∧ X c1 ∧ XX c2 ....
static exprt ltl(const sva_sequence_matcht &match)
{
  exprt::operandst conjuncts;
  conjuncts.reserve(match.cond_vector.size());
  for(std::size_t i = 0; i < match.cond_vector.size(); i++)
  {
    auto &c = match.cond_vector[i];
    if(c != true)
      conjuncts.push_back(n_Xes(i, c));
  }
  return conjunction(conjuncts);
}

static exprt and_guard(const exprt &guard, exprt what)
{
  if(guard == true)
    return what;
  else if(what == true)
    return guard;
  else
    return and_exprt{guard, std::move(what)};
}

/// The range of a repetition operator, where an empty upper end
/// denotes an unbounded range.
static std::pair<mp_integer, std::optional<mp_integer>>
repetition_range(const sva_sequence_repetition_exprt &repetition)
{
  if(repetition.is_singleton())
  {
    auto n = numeric_cast_v<mp_integer>(repetition.repetitions());
    return {n, n};
  }
  else if(repetition.is_unbounded())
    return {numeric_cast_v<mp_integer>(repetition.from()), {}};
  else if(repetition.is_bounded_range())
  {
    return {
      numeric_cast_v<mp_integer>(repetition.from()),
      numeric_cast_v<mp_integer>(repetition.to())};
  }
  else
    throw sva_to_ltl_unsupportedt{repetition};
}

/// (g & X (g & X ... X ψ)), with n X operators, i.e., ψ holds n cycles
/// from now, and the guard holds at the n-1 cycles in between.
static exprt guarded_Xes(const mp_integer &n, const exprt &guard, exprt psi)
{
  PRECONDITION(n >= 0);
  for(mp_integer i = 0; i < n; ++i)
  {
    psi = X_exprt{std::move(psi)};
    if(i + 1 < n)
      psi = and_guard(guard, std::move(psi));
  }
  return psi;
}

/// ψ holds n or more cycles from now, and the guard holds in between.
static exprt
guarded_Xes_unbounded(const mp_integer &n, const exprt &guard, exprt psi)
{
  // guard U ψ, which is F ψ when the guard is true
  exprt until =
    guard == true ? exprt{F_exprt{psi}} : exprt{U_exprt{guard, psi}};

  if(n == 0)
    return or_exprt{std::move(psi), X_exprt{std::move(until)}};
  else
    return guarded_Xes(n, guard, std::move(until));
}

/// An LTL formula that holds iff there is a match of the given sequence
/// that starts now, in which the guard holds at every cycle, and at the
/// last cycle of which \p cont holds.  The sequence is expected to be
/// rewritten by rewrite_sva_sequence.  Unlike LTL_sequence_matches, this
/// supports unbounded ranges, and hence only applies to a sequence that
/// is required to match, e.g., a strong sequence or a cover.
static exprt
sequence_match_LTL(const exprt &sequence, const exprt &guard, const exprt &cont)
{
  if(sequence.id() == ID_sva_boolean)
  {
    return and_guard(
      guard, and_guard(to_sva_boolean_expr(sequence).op(), cont));
  }
  else if(sequence.id() == ID_sva_cycle_delay)
  {
    // r ##[m:n] s: s starts m to n cycles after the last cycle of r
    auto &delay = to_sva_cycle_delay_expr(sequence);
    auto from = numeric_cast_v<mp_integer>(delay.from());
    auto rhs = sequence_match_LTL(delay.rhs(), guard, cont);

    exprt after_lhs;

    if(!delay.is_range())
      after_lhs = guarded_Xes(from, guard, rhs);
    else if(delay.is_unbounded())
      after_lhs = guarded_Xes_unbounded(from, guard, rhs);
    else
    {
      auto to = numeric_cast_v<mp_integer>(delay.to());
      exprt::operandst disjuncts;
      for(mp_integer i = from; i <= to; ++i)
        disjuncts.push_back(guarded_Xes(i, guard, rhs));
      after_lhs = disjunction(disjuncts);
    }

    // ##n s is the same as 1 ##n s
    if(delay.lhs().is_nil())
      return and_guard(guard, std::move(after_lhs));
    else
      return sequence_match_LTL(delay.lhs(), guard, after_lhs);
  }
  else if(sequence.id() == ID_sva_or)
  {
    exprt::operandst disjuncts;
    for(auto &op : sequence.operands())
      disjuncts.push_back(sequence_match_LTL(op, guard, cont));
    return disjunction(disjuncts);
  }
  else if(sequence.id() == ID_sva_sequence_throughout)
  {
    // e throughout r: e holds at every cycle of the match of r
    auto &throughout = to_sva_sequence_throughout_expr(sequence);
    return sequence_match_LTL(
      throughout.sequence(), and_guard(guard, throughout.lhs()), cont);
  }
  else if(
    sequence.id() == ID_sva_sequence_first_match && cont == true &&
    to_sva_sequence_first_match_expr(sequence).rhs().is_nil())
  {
    // first_match(r) has a match iff r has one
    return sequence_match_LTL(
      to_sva_sequence_first_match_expr(sequence).lhs(), guard, cont);
  }
  else if(
    sequence.id() == ID_sva_sequence_repetition_star ||
    sequence.id() == ID_sva_sequence_repetition_plus)
  {
    auto &repetition = to_sva_sequence_repetition_expr(sequence);

    if(
      sequence.id() == ID_sva_sequence_repetition_star &&
      to_sva_sequence_repetition_star_expr(sequence).is_empty_match())
    {
      return false_exprt{}; // no match
    }

    // op[+] is op[*1:$]
    auto [from, to] =
      sequence.id() == ID_sva_sequence_repetition_plus
        ? std::pair<mp_integer, std::optional<mp_integer>>{1, {}}
        : repetition_range(repetition);

    if(from < 1)
      throw sva_to_ltl_unsupportedt{sequence}; // rewritten to 1 before

    auto &op = repetition.op();

    // op[*n] followed by ψ
    auto repeat = [&op, &guard](const mp_integer &n, exprt psi)
    {
      for(mp_integer i = 0; i < n; ++i)
      {
        if(i != 0)
          psi = X_exprt{std::move(psi)};
        psi = sequence_match_LTL(op, guard, psi);
      }
      return psi;
    };

    if(to.has_value())
    {
      exprt::operandst disjuncts;
      for(mp_integer n = from; n <= *to; ++n)
        disjuncts.push_back(repeat(n, cont));
      return disjunction(disjuncts);
    }
    else if(op.id() == ID_sva_boolean)
    {
      // b[*m:$] is b[*m-1] ##1 b[*1:$], and b[*1:$] followed by ψ is
      // (g & b) U (g & b & ψ).
      auto b = and_guard(guard, to_sva_boolean_expr(op).op());
      exprt plus = U_exprt{b, and_guard(b, cont)};
      if(from == 1)
        return plus;
      else
        return repeat(from - 1, X_exprt{std::move(plus)});
    }
    else
      throw sva_to_ltl_unsupportedt{sequence};
  }
  else if(
    sequence.id() == ID_sva_sequence_goto_repetition ||
    sequence.id() == ID_sva_sequence_non_consecutive_repetition)
  {
    // b[->n] is (!b[*0:$] ##1 b)[*n], and b[=n] is b[->n] ##1 !b[*0:$]
    auto &repetition = to_sva_sequence_repetition_expr(sequence);
    auto [from, to] = repetition_range(repetition);

    if(!to.has_value() || from < 1)
      throw sva_to_ltl_unsupportedt{sequence};

    auto &b = repetition.op();
    auto not_b = and_guard(guard, not_exprt{b});
    auto yes_b = and_guard(guard, b);

    exprt end = cont;

    if(sequence.id() == ID_sva_sequence_non_consecutive_repetition)
    {
      // the match may end at any later cycle, with !b in between
      end = or_exprt{cont, X_exprt{U_exprt{not_b, and_guard(not_b, cont)}}};
    }

    // !b[*0:$] ##1 b followed by ψ is (g & !b) U (g & b & ψ)
    auto goto1 = [&not_b, &yes_b](exprt psi) -> exprt {
      return U_exprt{not_b, and_guard(yes_b, std::move(psi))};
    };

    auto repeat = [&goto1](const mp_integer &n, exprt psi)
    {
      for(mp_integer i = 0; i < n; ++i)
      {
        if(i != 0)
          psi = X_exprt{std::move(psi)};
        psi = goto1(std::move(psi));
      }
      return psi;
    };

    exprt::operandst disjuncts;
    for(mp_integer n = from; n <= *to; ++n)
      disjuncts.push_back(repeat(n, end));
    return disjunction(disjuncts);
  }
  else
  {
    // fall back to the matches of the bounded sequence
    try
    {
      auto matches = LTL_sequence_matches(sequence);
      exprt::operandst disjuncts;

      for(auto &match : matches)
      {
        if(match.empty_match())
          continue;

        // c0 & X (c1 & ... X (cn & cont))
        exprt formula = cont;
        for(std::size_t i = match.cond_vector.size(); i-- > 0;)
        {
          if(i + 1 != match.cond_vector.size())
            formula = X_exprt{std::move(formula)};
          formula = and_guard(
            guard, and_guard(match.cond_vector[i], std::move(formula)));
        }

        disjuncts.push_back(std::move(formula));
      }

      return disjunction(disjuncts);
    }
    catch(sva_sequence_match_unsupportedt error)
    {
      throw sva_to_ltl_unsupportedt{std::move(error.expr)};
    }
  }
}

/// takes an SVA property as input, and returns an equivalent LTL property
exprt SVA_to_LTL(exprt expr)
{
  // Some SVA is directly mappable to LTL
  if(expr.id() == ID_sva_always)
  {
    auto rec = SVA_to_LTL(to_sva_always_expr(expr).op());
    return G_exprt{rec};
  }
  else if(expr.id() == ID_sva_ranged_always)
  {
    auto &ranged_always = to_sva_ranged_always_expr(expr);
    auto rec = SVA_to_LTL(ranged_always.op());
    // always [l:u] op ---> X ... X (op ∧ X op ∧ ... ∧ X ... X op)
    auto from_int = numeric_cast_v<mp_integer>(ranged_always.from());

    // Is there an upper end of the range?
    if(ranged_always.to().is_constant())
    {
      // upper end set
      auto to_int =
        numeric_cast_v<mp_integer>(to_constant_expr(ranged_always.to()));
      PRECONDITION(to_int >= from_int);
      auto diff = to_int - from_int;

      exprt::operandst conjuncts;

      for(auto i = 0; i <= diff; i++)
        conjuncts.push_back(n_Xes(i, rec));

      return n_Xes(from_int, conjunction(conjuncts));
    }
    else if(ranged_always.to().id() == ID_infinity)
    {
      // always [l:$] op ---> X ... X G op
      return n_Xes(from_int, G_exprt{rec});
    }
    else
      PRECONDITION(false);
  }
  else if(expr.id() == ID_sva_s_always)
  {
    auto &ranged_always = to_sva_s_always_expr(expr);
    auto rec = SVA_to_LTL(ranged_always.op());

    // s_always [l:u] op ---> X ... X (op ∧ X op ∧ ... ∧ X ... X op)
    auto from_int = numeric_cast_v<mp_integer>(ranged_always.from());
    auto to_int = numeric_cast_v<mp_integer>(ranged_always.to());
    PRECONDITION(to_int >= from_int);
    auto diff = to_int - from_int;

    exprt::operandst conjuncts;

    for(auto i = 0; i <= diff; i++)
      conjuncts.push_back(n_Xes(i, rec));

    return n_Xes(from_int, conjunction(conjuncts));
  }
  else if(expr.id() == ID_sva_s_eventually)
  {
    auto rec = SVA_to_LTL(to_sva_s_eventually_expr(expr).op());
    return F_exprt{std::move(rec)};
  }
  else if(expr.id() == ID_sva_s_nexttime)
  {
    auto rec = SVA_to_LTL(to_sva_s_nexttime_expr(expr).op());
    return X_exprt{std::move(rec)};
  }
  else if(expr.id() == ID_sva_nexttime)
  {
    auto rec = SVA_to_LTL(to_sva_nexttime_expr(expr).op());
    return X_exprt{std::move(rec)};
  }
  else if(
    expr.id() == ID_sva_overlapped_implication ||
    expr.id() == ID_sva_non_overlapped_implication)
  {
    auto &implication = to_sva_implication_base_expr(expr);

    try
    {
      auto matches = LTL_sequence_matches(implication.sequence());

      // All matches must be followed
      // by the property being true
      exprt::operandst conjuncts;

      auto property_rec = SVA_to_LTL(implication.property());

      for(auto &match : matches)
      {
        const auto overlapped = expr.id() == ID_sva_overlapped_implication;
        if(match.empty_match() && overlapped)
        {
          // ignore the empty match
        }
        else
        {
          auto delay = match.length() + (overlapped ? 0 : 1) - 1;
          auto delayed_property = n_Xes(delay, property_rec);
          conjuncts.push_back(implies_exprt{ltl(match), delayed_property});
        }
      }

      return conjunction(conjuncts);
    }
    catch(sva_sequence_match_unsupportedt error)
    {
      throw sva_to_ltl_unsupportedt{std::move(error.expr)};
    }
  }
  else if(
    expr.id() == ID_sva_nonoverlapped_followed_by ||
    expr.id() == ID_sva_overlapped_followed_by)
  {
    auto &followed_by = to_sva_followed_by_expr(expr);

    try
    {
      auto matches = LTL_sequence_matches(followed_by.sequence());

      // There must be at least one match that is followed
      // by the property being true
      exprt::operandst disjuncts;

      auto property_rec = SVA_to_LTL(followed_by.property());

      for(auto &match : matches)
      {
        const auto overlapped = expr.id() == ID_sva_overlapped_followed_by;
        if(match.empty_match() && overlapped)
        {
          // ignore the empty match
        }
        else
        {
          auto delay = match.length() + (overlapped ? 0 : 1) - 1;
          auto delayed_property = n_Xes(delay, property_rec);
          disjuncts.push_back(and_exprt{ltl(match), delayed_property});
        }
      }

      return disjunction(disjuncts);
    }
    catch(sva_sequence_match_unsupportedt error)
    {
      throw sva_to_ltl_unsupportedt{std::move(error.expr)};
    }
  }
  else if(expr.id() == ID_sva_sequence_property)
  {
    // should have been turned into sva_implicit_weak or sva_implicit_strong
    PRECONDITION(false);
  }
  else if(
    expr.id() == ID_sva_weak || expr.id() == ID_sva_strong ||
    expr.id() == ID_sva_implicit_weak || expr.id() == ID_sva_implicit_strong)
  {
    auto &sequence = to_sva_sequence_property_expr_base(expr).sequence();

    try
    {
      // evaluates to true if there's at least one non-empty match of the sequence
      auto matches = LTL_sequence_matches(sequence);

      exprt::operandst disjuncts;

      for(auto &match : matches)
      {
        if(!match.empty_match())
          disjuncts.push_back(ltl(match));
      }

      return disjunction(disjuncts);
    }
    catch(sva_sequence_match_unsupportedt error)
    {
      // A strong sequence must match.  We can then also translate
      // sequences with unbounded ranges, e.g., a ##[1:$] b.
      if(expr.id() == ID_sva_strong || expr.id() == ID_sva_implicit_strong)
      {
        return sequence_match_LTL(
          rewrite_sva_sequence(sequence), true_exprt{}, true_exprt{});
      }

      throw sva_to_ltl_unsupportedt{std::move(error.expr)};
    }
  }
  else if(expr.id() == ID_sva_s_until)
  {
    auto &until = to_sva_s_until_expr(expr);
    auto rec_lhs = SVA_to_LTL(until.lhs());
    auto rec_rhs = SVA_to_LTL(until.rhs());
    return U_exprt{rec_lhs, rec_rhs};
  }
  else if(expr.id() == ID_sva_s_until_with)
  {
    // This is strong release with swapped operands.
    auto &until_with = to_sva_s_until_with_expr(expr);
    auto rec_lhs = SVA_to_LTL(until_with.lhs());
    auto rec_rhs = SVA_to_LTL(until_with.rhs());
    return strong_R_exprt{rec_rhs, rec_lhs}; // swapped
  }
  else if(!has_temporal_operator(expr))
  {
    return expr;
  }
  else if(expr.id() == ID_sva_implies)
  {
    // maps cleanly to 'implies'
    auto &sva_implies = to_sva_implies_expr(expr);
    auto rec_lhs = SVA_to_LTL(sva_implies.lhs());
    auto rec_rhs = SVA_to_LTL(sva_implies.rhs());
    return implies_exprt{rec_rhs, rec_lhs};
  }
  else if(expr.id() == ID_sva_iff)
  {
    // maps cleanly to =
    auto &sva_iff = to_sva_iff_expr(expr);
    auto rec_lhs = SVA_to_LTL(sva_iff.lhs());
    auto rec_rhs = SVA_to_LTL(sva_iff.rhs());
    return equal_exprt{rec_rhs, rec_lhs};
  }
  else if(expr.id() == ID_sva_and)
  {
    // maps cleanly to Boolean and
    auto &sva_iff = to_sva_iff_expr(expr);
    auto rec_lhs = SVA_to_LTL(sva_iff.lhs());
    auto rec_rhs = SVA_to_LTL(sva_iff.rhs());
    return and_exprt{rec_rhs, rec_lhs};
  }
  else if(expr.id() == ID_sva_or)
  {
    // maps cleanly to Boolean or
    auto &sva_iff = to_sva_iff_expr(expr);
    auto rec_lhs = SVA_to_LTL(sva_iff.lhs());
    auto rec_rhs = SVA_to_LTL(sva_iff.rhs());
    return or_exprt{rec_rhs, rec_lhs};
  }
  else if(
    expr.id() == ID_and || expr.id() == ID_implies || expr.id() == ID_or ||
    expr.id() == ID_not ||
    (expr.id() == ID_equal && to_equal_expr(expr).lhs().type().id() == ID_bool))
  {
    for(auto &op : expr.operands())
    {
      auto rec = SVA_to_LTL(op);
      op = rec;
    }
    return expr;
  }
  else
  {
    throw sva_to_ltl_unsupportedt{std::move(expr)};
  }
}
