/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "expr2smv.h"
#include "expr2smv_class.h"

#include <util/arith_tools.h>
#include <util/expr_util.h>
#include <util/mathematical_types.h>

#include <temporal-logic/ltl.h>

#include "smv_expr.h"
#include "smv_types.h"

/// true iff the expression contains an LTL or CTL operator
static bool has_temporal_operator(const exprt &expr)
{
  return has_subexpr(
    expr,
    [](const exprt &node)
    {
      auto &id = node.id();
      return id == ID_G || id == ID_F || id == ID_X || id == ID_U ||
             id == ID_R || id == ID_weak_U || id == ID_strong_R ||
             id == ID_AG || id == ID_EG || id == ID_AF || id == ID_EF ||
             id == ID_AX || id == ID_EX || id == ID_AU || id == ID_EU ||
             id == ID_AR || id == ID_ER || id == ID_smv_H || id == ID_smv_O ||
             id == ID_smv_Y || id == ID_smv_Z || id == ID_smv_S ||
             id == ID_smv_T;
    });
}

/*******************************************************************\

Function: expr2smvt::convert_smv_set

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_smv_set(const smv_set_exprt &src)
{
  std::string dest = "{ ";

  bool first=true;

  forall_operands(it, src)
  {
    if(first)
      first=false;
    else
      dest+=", ";

    dest += convert_rec(*it).s;
  }

  dest+=" }";
  return {precedencet::MAX, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_cond

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_cond(const exprt &src)
{
  std::string dest = "case ";

  bool condition=true;

  forall_operands(it, src)
  {
    dest += convert_rec(*it).s;

    if(condition)
      dest+=": ";
    else
      dest+="; ";
    
    condition=!condition;
  }

  dest+="esac";
  return {precedencet::MAX, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_binary

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_binary(
  const binary_exprt &src,
  const std::string &symbol,
  precedencet precedence)
{
  std::string dest;

  {
    // lhs
    auto lhs_rec = convert_rec(src.lhs());

    if(precedence >= lhs_rec.p)
      dest += '(';

    dest += lhs_rec.s;

    if(precedence >= lhs_rec.p)
      dest += ')';
  }

  dest += ' ';
  dest += symbol;
  dest += ' ';

  {
    // rhs
    auto rhs_rec = convert_rec(src.rhs());

    if(precedence >= rhs_rec.p)
      dest += '(';

    dest += rhs_rec.s;

    if(precedence >= rhs_rec.p)
      dest += ')';
  }

  return {precedence, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_binary_ctl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_binary_ctl(
  const binary_exprt &src,
  const std::string &symbol)
{
  PRECONDITION(symbol.size() == 2);
  PRECONDITION(symbol[0] == 'A' || symbol[0] == 'E');
  /* R is not part of the NuSMV grammar */
  PRECONDITION(symbol[1] == 'U' || symbol[1] == 'R');

  auto dest =
    symbol.substr(0, 1) + " [" +
    convert_binary(src, symbol.substr(1, 1), precedencet::TEMPORAL).s + ']';

  return {precedencet::TEMPORAL, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_binary_associative

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_binary_associative(
  const exprt &src,
  const std::string &symbol,
  precedencet precedence)
{
  if(src.operands().size()<2)
    return convert_norep(src);

  bool first=true;

  std::string dest;

  forall_operands(it, src)
  {
    if(first)
      first=false;
    else
    {
      dest+=' ';
      dest+=symbol;
      dest+=' ';
    }

    auto op_rec = convert_rec(*it);

    // Special case for bitwise negation (!) vs :: (concatenation).
    // We always add the parentheses since the precedence has
    // changed between CMU SMV and NuSMV.

    // clang-format off
    bool use_parentheses =
        src.id() == it->id() ? false
      : src.id() == ID_concatenation && it->id() == ID_bitnot ? true
      : precedence >= op_rec.p;
    // clang-format on

    if(use_parentheses)
      dest += '(';

    dest += op_rec.s;

    if(use_parentheses)
      dest += ')';
  }

  return {precedence, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_function_application

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_function_application(
  const std::string &symbol,
  const exprt &src)
{
  bool first = true;

  std::string dest = symbol + '(';

  for(auto &op : src.operands())
  {
    if(first)
      first = false;
    else
    {
      dest += ',';
      dest += ' ';
    }

    auto op_rec = convert_rec(op);
    dest += op_rec.s;
  }

  return {precedencet::MAX, dest + ')'};
}

/*******************************************************************\

Function: expr2smvt::convert_typecast

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_typecast(const typecast_exprt &expr)
{
  // typecasts can repesent a variety of functions
  auto &src_type = expr.op().type();
  auto &dest_type = expr.type();

  if(src_type.id() == ID_unsignedbv && dest_type.id() == ID_signedbv)
  {
    // unsigned to signed
    auto src_width = to_unsignedbv_type(src_type).get_width();
    auto dest_width = to_signedbv_type(dest_type).get_width();

    if(src_width == dest_width)
    {
      // signedness change only
      return convert_rec(smv_signed_cast_exprt{expr.op(), dest_type});
    }
    else if(dest_width > src_width)
    {
      // Signedness _and_ width change. First zero-extend (extend
      // on an unsigned word), then go signed.
      return convert_rec(smv_signed_cast_exprt{
        smv_extend_exprt{
          expr.op(), dest_width - src_width, unsignedbv_typet{dest_width}},
        dest_type});
    }
    else
    {
      // First shrink, then go signed.
      return convert_rec(smv_signed_cast_exprt{
        smv_resize_exprt{expr.op(), dest_width, unsignedbv_typet{dest_width}},
        dest_type});
    }
  }
  else if(src_type.id() == ID_signedbv && dest_type.id() == ID_unsignedbv)
  {
    // signed to unsigned
    auto src_width = to_signedbv_type(src_type).get_width();
    auto dest_width = to_unsignedbv_type(dest_type).get_width();

    if(
      to_signedbv_type(src_type).get_width() ==
      to_unsignedbv_type(dest_type).get_width())
    {
      // signedness change only
      return convert_rec(smv_unsigned_cast_exprt{expr.op(), dest_type});
    }
    else if(dest_width > src_width)
    {
      // Signedness _and_ width change.
      // First enlarge, then go unsigned.
      return convert_rec(smv_unsigned_cast_exprt{
        smv_extend_exprt{
          expr.op(), dest_width - src_width, signedbv_typet{dest_width}},
        dest_type});
    }
    else
    {
      // First go unsigned, then shrink
      return convert_rec(smv_resize_exprt{
        smv_unsigned_cast_exprt{expr.op(), unsignedbv_typet{src_width}},
        dest_width,
        dest_type});
    }
  }
  else if(src_type.id() == ID_signedbv && dest_type.id() == ID_signedbv)
  {
    // signed to signed, width change.
    auto src_width = to_signedbv_type(src_type).get_width();
    auto dest_width = to_signedbv_type(dest_type).get_width();
    if(dest_width > src_width)
    {
      // enlarge using extend
      return convert_rec(
        smv_extend_exprt{expr.op(), dest_width - src_width, dest_type});
    }
    else
    {
      // Note that SMV's resize(...) preserves the sign bit, unlike our typecast.
      // We therefore first go unsigned, then resize, then go signed again.
      return convert_rec(smv_signed_cast_exprt{
        smv_resize_exprt{
          smv_unsigned_cast_exprt{expr.op(), unsignedbv_typet{src_width}},
          dest_width,
          unsignedbv_typet{dest_width}},
        dest_type});
    }
  }
  else if(src_type.id() == ID_unsignedbv && dest_type.id() == ID_unsignedbv)
  {
    // Unsigned to unsigned, width change. Use extend when enlarging.
    auto src_width = to_unsignedbv_type(src_type).get_width();
    auto dest_width = to_unsignedbv_type(dest_type).get_width();
    if(dest_width > src_width)
    {
      return convert_rec(
        smv_extend_exprt{expr.op(), dest_width - src_width, dest_type});
    }
    else
    {
      return convert_rec(smv_resize_exprt{expr.op(), dest_width, dest_type});
    }
  }
  else if(src_type.id() == ID_bv && dest_type.id() == ID_unsignedbv)
  {
    // Uninterpreted to unsigned. No change in representation.
    auto src_width = to_bv_type(src_type).get_width();
    auto dest_width = to_unsignedbv_type(dest_type).get_width();
    if(src_width == dest_width)
      return convert_rec(expr.op());
    else
      return convert_norep(expr);
  }
  else if(src_type.id() == ID_unsignedbv && dest_type.id() == ID_bv)
  {
    // Unsigned to uninterpreted. No change in representation.
    auto src_width = to_unsignedbv_type(src_type).get_width();
    auto dest_width = to_bv_type(dest_type).get_width();
    if(src_width == dest_width)
      return convert_rec(expr.op());
    else
      return convert_norep(expr);
  }
  else if(src_type.id() == ID_bool && dest_type.id() == ID_bv)
  {
    // Boolean to bit vector -- NuSMV has got the word1 expression for this
    auto dest_width = to_bv_type(dest_type).get_width();
    if(dest_width == 1)
      return convert_rec(smv_word1_exprt{expr.op(), dest_type});
    else
      return convert_norep(expr);
  }
  else if(src_type.id() == ID_bool && dest_type.id() == ID_unsignedbv)
  {
    // Boolean to unsigned word: word1(...) yields unsigned word[1],
    // which is then zero-extended as needed.
    auto dest_width = to_unsignedbv_type(dest_type).get_width();
    smv_word1_exprt word1{expr.op(), unsignedbv_typet{1}};
    if(dest_width == 1)
      return convert_rec(word1);
    else
      return convert_rec(
        smv_extend_exprt{std::move(word1), dest_width - 1, dest_type});
  }
  else if(src_type.id() == ID_bool && dest_type.id() == ID_signedbv)
  {
    // Boolean to signed word: zero-extend word1(...), then go signed.
    auto dest_width = to_signedbv_type(dest_type).get_width();
    return convert_rec(smv_signed_cast_exprt{
      typecast_exprt{expr.op(), unsignedbv_typet{dest_width}}, dest_type});
  }
  else if(
    (src_type.id() == ID_unsignedbv || src_type.id() == ID_signedbv ||
     src_type.id() == ID_bv) &&
    dest_type.id() == ID_bool)
  {
    // bit vector to Boolean: true iff any bit is set
    auto src_width = to_bitvector_type(src_type).get_width();

    if(expr.op().is_constant())
    {
      auto &value = to_constant_expr(expr.op()).get_value();
      bool is_zero = true;
      for(std::size_t i = 0; i < src_width; i++)
        if(get_bvrep_bit(value, src_width, i))
          is_zero = false;
      return {precedencet::MAX, is_zero ? "FALSE" : "TRUE"};
    }
    else if(src_width == 1 && src_type.id() != ID_bv)
    {
      // bool(...) takes a word of width one
      return convert_rec(smv_bool_exprt{expr.op(), bool_typet{}});
    }
    else
    {
      // w != 0
      auto zero = src_type.id() == ID_bv
                    ? from_integer(0, unsignedbv_typet{src_width})
                    : from_integer(0, src_type);
      auto op = src_type.id() == ID_bv
                  ? typecast_exprt{expr.op(), unsignedbv_typet{src_width}}
                  : expr.op();
      return convert_rec(notequal_exprt{std::move(op), std::move(zero)});
    }
  }
  else if(
    src_type.id() == ID_smv_enumeration && dest_type.id() == ID_smv_enumeration)
  {
    // added by SMV typechecker, implicit
    return convert_rec(expr.op());
  }
  else
    return convert_norep(expr);
}

/*******************************************************************\

Function: expr2smvt::convert_zero_extend

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_zero_extend(const zero_extend_exprt &expr)
{
  // Both "extend" and "resize" do sign extension.
  // Hence, use lowering.
  return convert_rec(expr.lower());
}

/*******************************************************************\

Function: expr2smvt::convert_rtctl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_rtctl(
  const ternary_exprt &src,
  const std::string &symbol,
  precedencet precedence)
{
  std::string op0 = convert_rec(src.op0()).s;
  std::string op1 = convert_rec(src.op1()).s;
  std::string op2 = convert_rec(src.op2()).s;
  return {precedence, symbol + ' ' + op0 + ".." + op1 + ' ' + op2};
}

/*******************************************************************\

Function: expr2smvt::convert_rtctl

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_rtctl(
  const multi_ary_exprt &src,
  const std::string &symbol1,
  const std::string &symbol2,
  precedencet precedence)
{
  std::string op0 = convert_rec(src.op0()).s;
  std::string op1 = convert_rec(src.op1()).s;
  std::string op2 = convert_rec(src.op2()).s;
  std::string op3 = convert_rec(src.op3()).s;
  return {
    precedence,
    symbol1 + '[' + op0 + ' ' + symbol2 + ' ' + op1 + ".." + op2 + ' ' + op3 +
      ']'};
}

/*******************************************************************\

Function: expr2smvt::convert_unary

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_unary(
  const unary_exprt &src,
  const std::string &symbol,
  precedencet precedence)
{
  auto &op = src.op();

  auto op_rec = convert_rec(op);

  // We special-case negation (!), since the precedence
  // of this operator changed between CMU SMV and NuSMV.

  // An operand with one operand is printed in prefix form, unless it is
  // lowered to an expression with an infix operator, e.g., a reduction.
  const bool op_prefix_form =
    op_rec.p == precedencet::MAX || op_rec.p == precedencet::NOT ||
    op_rec.p == precedencet::UMINUS || op_rec.p == precedencet::TEMPORAL;

  // clang-format off
  bool parentheses =
      op.operands().size() == 1 && op_prefix_form ? false
    : src.id() == ID_not && !op.operands().empty() ? true
    : op.id() == ID_concatenation ? true
    : precedence >= op_rec.p;
  // clang-format on

  std::string dest = symbol;

  if(parentheses)
    dest += '(';

  dest += op_rec.s;

  if(parentheses)
    dest += ')';

  return {precedence, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_index

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt
expr2smvt::convert_index(const index_exprt &src, precedencet precedence)
{
  // nuXmv cannot index an array-typed WRITE(...) or (c ? a : b).
  // We push the index into these.
  if(src.array().id() == ID_with && src.array().operands().size() == 3)
  {
    // WRITE(a, j, v)[i] ---> (i = j ? v : a[i])
    auto &with_expr = to_with_expr(src.array());
    auto index =
      typecast_exprt::conditional_cast(src.index(), with_expr.where().type());
    return convert_rec(if_exprt{
      equal_exprt{std::move(index), with_expr.where()},
      with_expr.new_value(),
      index_exprt{with_expr.old(), src.index(), src.type()}});
  }
  else if(src.array().id() == ID_array_of)
  {
    // CONSTARRAY(t, v)[i] ---> v
    return convert_rec(to_array_of_expr(src.array()).what());
  }
  else if(src.array().id() == ID_array && !src.array().operands().empty())
  {
    auto &elements = src.array().operands();
    if(src.index().is_constant())
    {
      // {e0, ..., en}[k] ---> ek
      auto index_opt = numeric_cast<mp_integer>(to_constant_expr(src.index()));
      if(
        index_opt.has_value() && *index_opt >= 0 &&
        *index_opt < elements.size())
      {
        return convert_rec(elements[numeric_cast_v<std::size_t>(*index_opt)]);
      }
    }
    else
    {
      // {e0, ..., en}[i] ---> (i = 0 ? e0 : ... (i = n-1 ? en-1 : en))
      exprt result = elements.back();
      for(std::size_t k = elements.size() - 1; k-- > 0;)
      {
        result = if_exprt{
          equal_exprt{src.index(), from_integer(k, src.index().type())},
          elements[k],
          std::move(result)};
      }
      return convert_rec(result);
    }
  }
  else if(src.array().id() == ID_if)
  {
    // (c ? a : b)[i] ---> (c ? a[i] : b[i])
    auto &if_expr = to_if_expr(src.array());
    return convert_rec(if_exprt{
      if_expr.cond(),
      index_exprt{if_expr.true_case(), src.index(), src.type()},
      index_exprt{if_expr.false_case(), src.index(), src.type()}});
  }

  auto op0_rec = convert_rec(src.op0());

  std::string dest;

  if(precedence > op0_rec.p)
    dest += '(';
  dest += op0_rec.s;
  if(precedence > op0_rec.p)
    dest += ')';

  auto op1_rec = convert_rec(src.op1());

  dest+='[';
  dest += op1_rec.s;
  dest+=']';

  return {precedence, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_extractbit

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_extractbit(const extractbit_exprt &expr)
{
  // NuSMV doesn't have an operator that extracts one bit from
  // a word -- the "index subscript" operator applies to arrays only.
  // We use bool(op[x:x]) instead.
  // The indices of the bit selection operator must be integer constants.
  // A non-constant index becomes a case split over the bit positions.
  // An index that is out of range yields FALSE.
  if(!expr.index().is_constant())
  {
    auto &src_type = expr.src().type();
    if(
      src_type.id() != ID_unsignedbv && src_type.id() != ID_signedbv &&
      src_type.id() != ID_bv)
    {
      return convert_norep(expr);
    }

    auto &index_type = expr.index().type();
    if(index_type.id() != ID_unsignedbv && index_type.id() != ID_signedbv)
      return convert_norep(expr);

    auto width = to_bitvector_type(src_type).get_width();
    auto index_width = to_bitvector_type(index_type).get_width();
    exprt::operandst cases;

    for(std::size_t i = 0; i < width; i++)
    {
      // skip the positions that the index cannot reach
      if(
        index_type.id() == ID_unsignedbv && index_width < 64 &&
        i >= (std::size_t(1) << index_width))
      {
        break;
      }

      cases.push_back(equal_exprt{expr.index(), from_integer(i, index_type)});
      cases.push_back(
        extractbit_exprt{expr.src(), from_integer(i, natural_typet{})});
    }

    cases.push_back(true_exprt{});
    cases.push_back(false_exprt{});

    return convert_cond(cond_exprt{std::move(cases), bool_typet{}});
  }

  auto op_rec = convert_rec(expr.src());
  auto index_int = numeric_cast_v<mp_integer>(to_constant_expr(expr.index()));
  auto index_string = integer2string(index_int);

  std::string dest = "bool(";

  // the precedence of the operand must be above that of [:]
  if(precedencet::INDEX >= op_rec.p)
    dest += '(' + op_rec.s + ')';
  else
    dest += op_rec.s;

  dest += '[' + index_string + ':' + index_string + "])";

  return {precedencet::MAX, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_extractbits

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_extractbits(const extractbits_exprt &expr)
{
  const precedencet precedence = precedencet::INDEX;
  auto op_rec = convert_rec(expr.src());

  std::string dest;

  if(precedence >= op_rec.p)
    dest += '(';
  dest += op_rec.s;
  if(precedence >= op_rec.p)
    dest += ')';

  dest += '[';

  // We can only do constant indices.
  if(expr.index().is_constant())
  {
    auto index_int = numeric_cast_v<mp_integer>(to_constant_expr(expr.index()));
    auto width = to_unsignedbv_type(expr.type()).get_width();
    dest += integer2string(index_int + width - 1);
    dest += ':';
    dest += integer2string(index_int);
  }
  else
  {
    return convert_norep(expr);
  }

  dest += ']';

  return {precedence, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_smv_bit_select

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt
expr2smvt::convert_smv_bit_selection(const ternary_exprt &expr)
{
  const precedencet precedence = precedencet::INDEX;
  auto op_rec = convert_rec(expr.op0());

  std::string dest;

  if(precedence >= op_rec.p)
    dest += '(';
  dest += op_rec.s;
  if(precedence >= op_rec.p)
    dest += ')';

  dest += '[';
  dest += convert_rec(expr.op1()).s;
  dest += ':';
  dest += convert_rec(expr.op2()).s;
  dest += ']';

  return {precedence, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_if

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt
expr2smvt::convert_if(const if_exprt &src, precedencet precedence)
{
  auto cond_rec = convert_rec(src.cond());

  std::string dest;

  if(precedence >= cond_rec.p)
    dest += '(';
  dest += cond_rec.s;
  if(precedence >= cond_rec.p)
    dest += ')';
  dest += '?';

  auto true_case_rec = convert_rec(src.true_case());

  dest += true_case_rec.s;
  dest += ':';

  auto false_case_rec = convert_rec(src.false_case());

  if(precedence > false_case_rec.p)
    dest += '(';
  dest += false_case_rec.s;
  if(precedence > false_case_rec.p)
    dest += ')';

  return {precedence, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_norep

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_norep(const exprt &src)
{
  return {precedencet::MAX, src.pretty()};
}

/*******************************************************************\

Function: expr2smvt::convert_smv_identifier

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt
expr2smvt::convert_smv_identifier(const smv_identifier_exprt &src)
{
  return {precedencet::MAX, id2string(src.identifier())};
}

/*******************************************************************\

Function: expr2smvt::convert_symbol

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_symbol(const symbol_exprt &src)
{
  auto &symbol = ns.lookup(src);

  return {precedencet::MAX, id2string(symbol.display_name())};
}

/*******************************************************************\

Function: expr2smvt::convert_next_symbol

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_next_symbol(const exprt &src)
{
  auto tmp_rec =
    convert_symbol(symbol_exprt{src.get(ID_identifier), src.type()});

  return {precedencet::MAX, "next(" + tmp_rec.s + ")"};
}

/*******************************************************************\

Function: expr2smvt::convert_constant

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_constant(const constant_exprt &src)
{
  const typet &type = src.type();

  auto use_hex = [](const exprt &src)
  {
    auto verilog_value = id2string(src.get("#verilog_value"));
    auto tick_pos = verilog_value.find('\'');
    if(tick_pos != std::string::npos)
    {
      auto base_char = std::string(verilog_value, tick_pos + 1, 1);
      return base_char == "h" || base_char == "H";
    }
    else
      return false;
  };

  std::string dest;

  if(type.id()==ID_bool)
  {
    if(src == true)
      dest+="TRUE";
    else
      dest+="FALSE";
  }
  else if(
    type.id() == ID_integer || type.id() == ID_natural ||
    type.id() == ID_range || type.id() == ID_smv_enumeration ||
    type.id() == ID_enumeration)
  {
    // ID_enumeration is the lowered form of ID_smv_enumeration;
    // the value is the name of the element in both
    dest = id2string(src.get_value());
  }
  else if(type.id() == ID_signedbv || type.id() == ID_unsignedbv)
  {
    auto value_int = numeric_cast_v<mp_integer>(src);
    auto value_abs = value_int < 0 ? -value_int : value_int;
    auto minus = value_int < 0 ? "-" : "";
    auto sign_specifier = type.id() == ID_signedbv ? 's' : 'u';
    auto word_width = to_bitvector_type(type).width();

    if(use_hex(src))
    {
      dest = minus + std::string("0") + sign_specifier + 'h' +
             std::to_string(word_width) + '_' + integer2string(value_abs, 16);
    }
    else
    {
      dest = minus + std::string("0") + sign_specifier + 'd' +
             std::to_string(word_width) + '_' + integer2string(value_abs);
    }
  }
  else if(type.id() == ID_bv)
  {
    // we encode these uninterpreted bit vectors as 'unsigned'
    auto &bv_type = to_bv_type(type);
    auto width = bv_type.width();
    auto &src_value = src.get_value();
    dest = std::string("0ub");
    dest += std::to_string(width);
    dest += '_';
    for(std::size_t i = 0; i < width; i++)
    {
      bool bit = get_bvrep_bit(src_value, width, width - i - 1);
      dest += bit ? '1' : '0';
    }
  }
  else
    return convert_norep(src);

  return {precedencet::MAX, std::move(dest)};
}

/*******************************************************************\

Function: expr2smvt::convert_update_bit

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_update_bit(const update_bit_exprt &expr)
{
  return convert_rec(expr.lower());
}

/*******************************************************************\

Function: expr2smvt::convert_update_bits

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_update_bits(const update_bits_exprt &expr)
{
  return convert_rec(expr.lower());
}

/*******************************************************************\

Function: expr2smvt::convert_with

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_with(const with_exprt &expr)
{
  auto &type = expr.type();

  // These may be used for updating arrays, or replace pieces of bit-vectors
  if(
    type.id() == ID_unsignedbv || type.id() == ID_signedbv ||
    type.id() == ID_bv)
  {
    if(expr.new_value().type().id() == ID_bool)
    {
      // single bit
      auto update_bit_expr =
        update_bit_exprt{expr.old(), expr.where(), expr.new_value()};
      return convert_rec(update_bit_expr);
    }
    else if(
      expr.new_value().type().id() == ID_unsignedbv ||
      expr.new_value().type().id() == ID_signedbv ||
      expr.new_value().type().id() == ID_bv)
    {
      // multiple bits
      auto update_bits_expr =
        update_bits_exprt{expr.old(), expr.where(), expr.new_value()};
      return convert_rec(update_bits_expr);
    }
    else
      return convert_norep(expr);
  }
  else if(type.id() == ID_array)
  {
    // array update -- nuXmv has WRITE(a, i, v); the updates are
    // applied from left to right
    auto &operands = expr.operands();
    if(operands.size() < 3 || operands.size() % 2 != 1)
      return convert_norep(expr);

    std::string dest = convert_rec(expr.old()).s;

    for(std::size_t i = 1; i + 1 < operands.size(); i += 2)
    {
      dest = "WRITE(" + dest + ", " + convert_rec(operands[i]).s + ", " +
             convert_rec(operands[i + 1]).s + ')';
    }

    return {precedencet::MAX, std::move(dest)};
  }
  else
    return convert_norep(expr);
}

/*******************************************************************\

Function: expr2smvt::convert_rec

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

expr2smvt::resultt expr2smvt::convert_rec(const exprt &src)
{
  if(src.id()==ID_plus)
    return convert_binary_associative(src, "+", precedencet::PLUS);

  else if(src.id()==ID_minus)
    return convert_binary_associative(src, "-", precedencet::PLUS);

  else if(src.id()==ID_unary_minus)
  {
    if(src.operands().size()!=1)
      return convert_norep(src);
    else
      return convert_unary(to_unary_minus_expr(src), "-", precedencet::UMINUS);
  }

  else if(src.id()==ID_index)
    return convert_index(to_index_expr(src), precedencet::INDEX);

  else if(src.id() == ID_mult)
    return convert_binary_associative(src, src.id_string(), precedencet::MULT);

  else if(src.id() == ID_div)
    return convert_binary(to_div_expr(src), src.id_string(), precedencet::MULT);

  else if(src.id() == ID_mod)
    return convert_binary(to_mod_expr(src), src.id_string(), precedencet::MULT);

  else if(src.id() == ID_smv_next)
    return convert_function_application("next", to_smv_next_expr(src));

  else if(src.id() == ID_smv_range)
    return convert_binary(to_smv_range_expr(src), "..", precedencet::UNION);
  // precedence is unknown

  else if(src.id() == ID_smv_set)
    return convert_smv_set(to_smv_set_expr(src));

  else if(src.id() == ID_smv_setin)
    return convert_binary(to_smv_setin_expr(src), "in", precedencet::IN);

  else if(src.id() == ID_smv_union)
    return convert_binary(to_smv_union_expr(src), "union", precedencet::UNION);

  else if(src.id()==ID_lt || src.id()==ID_gt ||
          src.id()==ID_le || src.id()==ID_ge)
    return convert_binary(
      to_binary_expr(src), src.id_string(), precedencet::REL);

  else if(src.id()==ID_equal)
  {
    auto &equal_expr = to_equal_expr(src);

    // nuXmv does not allow temporal operators below '='; use '<->'
    if(
      equal_expr.get_bool(ID_C_smv_iff) ||
      (equal_expr.lhs().type().id() == ID_bool &&
       (has_temporal_operator(equal_expr.lhs()) ||
        has_temporal_operator(equal_expr.rhs()))))
    {
      return convert_binary(equal_expr, "<->", precedencet::IFF);
    }
    else
      return convert_binary(equal_expr, "=", precedencet::REL);
  }

  else if(src.id()==ID_notequal)
    return convert_binary(to_notequal_expr(src), "!=", precedencet::REL);

  else if(src.id() == ID_not || src.id() == ID_bitnot)
    return convert_unary(to_unary_expr(src), "!", precedencet::NOT);

  else if(src.id() == ID_and || src.id() == ID_bitand)
    return convert_binary_associative(src, "&", precedencet::AND);

  else if(src.id() == ID_or || src.id() == ID_bitor)
    return convert_binary_associative(src, "|", precedencet::OR);

  else if(
    src.id() == ID_nand || src.id() == ID_bitnand || src.id() == ID_nor ||
    src.id() == ID_bitnor)
  {
    // SMV has no nand/nor: !(a & b), !(a | b)
    exprt tmp = src;
    tmp.id(
      src.id() == ID_nand      ? ID_and
      : src.id() == ID_bitnand ? ID_bitand
      : src.id() == ID_nor     ? ID_or
                               : ID_bitor);
    if(tmp.operands().size() == 1)
      tmp = to_multi_ary_expr(src).op0(); // a gate with one input
    return convert_rec(unary_exprt{
      src.type().id() == ID_bool ? ID_not : ID_bitnot,
      std::move(tmp),
      src.type()});
  }

  else if(src.id() == ID_unary_plus)
    return convert_rec(to_unary_plus_expr(src).op());

  else if(src.id() == ID_implies || src.id() == ID_smv_bitimplies)
    return convert_binary(to_binary_expr(src), "->", precedencet::IMPLIES);

  else if(src.id() == ID_xor || src.id() == ID_bitxor)
    return convert_binary_associative(src, "xor", precedencet::OR);

  else if(src.id() == ID_xnor || src.id() == ID_bitxnor)
  {
    auto &binary_expr = to_binary_expr(src);

    if(src.get_bool(ID_C_smv_iff))
      return convert_binary(binary_expr, "<->", precedencet::IFF);
    else
      return convert_binary(binary_expr, "xnor", precedencet::OR);
  }

  else if(
    src.id() == ID_AG || src.id() == ID_EG || src.id() == ID_AF ||
    src.id() == ID_EF || src.id() == ID_AX || src.id() == ID_EX ||
    src.id() == ID_G || src.id() == ID_F || src.id() == ID_X)
  {
    return convert_unary(
      to_unary_expr(src), src.id_string() + " ", precedencet::TEMPORAL);
  }

  else if(
    src.id() == ID_smv_H || src.id() == ID_smv_O || src.id() == ID_smv_Y ||
    src.id() == ID_smv_Z)
  {
    return convert_unary(
      to_unary_expr(src),
      std::string(src.id_string(), 4, std::string::npos) + " ",
      precedencet::TEMPORAL);
  }

  else if(src.id() == ID_smv_bounded_H || src.id() == ID_smv_bounded_O)
  {
    return convert_unary(
      to_unary_expr(src),
      std::string(src.id_string(), 12, std::string::npos) + " ",
      precedencet::TEMPORAL);
  }

  else if(src.id() == ID_U)
  {
    return convert_binary(
      to_U_expr(src), src.id_string(), precedencet::TEMPORAL);
  }

  else if(
    src.id() == ID_AU || src.id() == ID_EU || src.id() == ID_AR ||
    src.id() == ID_ER)
  {
    return convert_binary_ctl(to_binary_expr(src), src.id_string());
  }

  else if(
    src.id() == ID_smv_EBF || src.id() == ID_smv_ABF ||
    src.id() == ID_smv_EBG || src.id() == ID_smv_ABG)
  {
    return convert_rtctl(
      to_ternary_expr(src),
      std::string(src.id_string(), 4, std::string::npos),
      precedencet::TEMPORAL);
  }

  else if(src.id() == ID_smv_EBU || src.id() == ID_smv_ABU)
  {
    return convert_rtctl(
      to_multi_ary_expr(src),
      std::string(src.id_string(), 4, 1),
      std::string(src.id_string(), 5, std::string::npos),
      precedencet::TEMPORAL);
  }

  else if(src.id() == ID_R)
  {
    // LTL release is "V" in NuSMV
    return convert_binary(to_R_expr(src), "V", precedencet::TEMPORAL);
  }

  else if(src.id() == ID_smv_S || src.id() == ID_smv_T)
  {
    return convert_binary(
      to_binary_expr(src),
      std::string(src.id_string(), 4, std::string::npos),
      precedencet::TEMPORAL);
  }

  else if(src.id() == ID_if)
    return convert_if(to_if_expr(src), precedencet::IF);

  else if(src.id() == ID_smv_identifier)
    return convert_smv_identifier(to_smv_identifier_expr(src));

  else if(src.id()==ID_symbol)
    return convert_symbol(to_symbol_expr(src));

  else if(src.id()==ID_next_symbol)
    return convert_next_symbol(src);

  else if(src.id()==ID_constant)
    return convert_constant(to_constant_expr(src));

  else if(src.id()==ID_nondet_bool)
    return convert_smv_set(smv_set_exprt{{false_exprt(), true_exprt()}});

  else if(src.id()==ID_cond)
    return convert_cond(src);

  else if(src.id() == ID_concatenation)
  {
    // The operands of SMV's :: must be words. Use word1(...) to turn
    // Boolean operands into a word.
    auto concatenation = to_concatenation_expr(src);
    for(auto &op : concatenation.operands())
    {
      if(op.type().id() == ID_bool)
        op = smv_word1_exprt{op, unsignedbv_typet{1}};
    }
    if(concatenation.operands().size() == 1)
    {
      // {x} is x, as a word
      return convert_rec(typecast_exprt::conditional_cast(
        concatenation.operands().front(), src.type()));
    }
    return convert_binary_associative(concatenation, "::", precedencet::CONCAT);
  }

  else if(src.id() == ID_shl || src.id() == ID_lshr || src.id() == ID_ashr)
  {
    // The shift distance must be an integer or an unsigned word.
    auto shift = to_binary_expr(src);
    auto &distance_type = shift.rhs().type();
    if(shift.rhs().is_constant() && distance_type.id() == ID_signedbv)
    {
      auto distance_int =
        numeric_cast_v<mp_integer>(to_constant_expr(shift.rhs()));
      if(distance_int >= 0)
        shift.rhs() = from_integer(distance_int, natural_typet{});
    }
    else if(distance_type.id() == ID_signedbv)
    {
      auto width = to_signedbv_type(distance_type).get_width();
      shift.rhs() = smv_unsigned_cast_exprt{
        std::move(shift.rhs()), unsignedbv_typet{width}};
    }

    // SMV's >> is arithmetic on signed words and logical on unsigned ones.
    auto &type = shift.lhs().type();
    if(src.id() == ID_lshr && type.id() == ID_signedbv)
    {
      auto width = to_signedbv_type(type).get_width();
      shift.lhs() = smv_unsigned_cast_exprt{
        std::move(shift.lhs()), unsignedbv_typet{width}};
      shift.type() = shift.lhs().type();
      return convert_rec(smv_signed_cast_exprt{std::move(shift), type});
    }
    else if(src.id() == ID_ashr && type.id() == ID_unsignedbv)
    {
      auto width = to_unsignedbv_type(type).get_width();
      shift.lhs() =
        smv_signed_cast_exprt{std::move(shift.lhs()), signedbv_typet{width}};
      shift.type() = shift.lhs().type();
      return convert_rec(smv_unsigned_cast_exprt{std::move(shift), type});
    }

    return convert_binary(
      shift, src.id() == ID_shl ? "<<" : ">>", precedencet::SHIFT);
  }

  else if(src.id() == ID_extractbit)
    return convert_extractbit(to_extractbit_expr(src));

  else if(src.id() == ID_extractbits)
    return convert_extractbits(to_extractbits_expr(src));

  else if(src.id() == ID_smv_bit_selection)
    return convert_smv_bit_selection(to_ternary_expr(src));

  else if(src.id() == ID_smv_extend)
    return convert_function_application("extend", src);

  else if(src.id() == ID_smv_resize)
    return convert_function_application("resize", src);

  else if(src.id() == ID_smv_signed_cast)
    return convert_function_application("signed", src);

  else if(src.id() == ID_smv_unsigned_cast)
    return convert_function_application("unsigned", src);

  else if(src.id() == ID_smv_abs)
    return convert_function_application("abs", src);

  else if(src.id() == ID_smv_bool)
    return convert_function_application("bool", src);

  else if(src.id() == ID_smv_cases)
    return convert_cond(to_smv_cases_expr(src).lower());

  else if(src.id() == ID_smv_count)
    return convert_function_application("count", src);

  else if(src.id() == ID_smv_max)
    return convert_function_application("max", src);

  else if(src.id() == ID_smv_min)
    return convert_function_application("min", src);

  else if(src.id() == ID_smv_toint)
    return convert_function_application("toint", src);

  else if(src.id() == ID_smv_word1)
    return convert_function_application("word1", src);

  else if(src.id() == ID_typecast)
  {
    return convert_typecast(to_typecast_expr(src));
  }

  else if(src.id() == ID_update_bit)
    return convert_update_bit(to_update_bit_expr(src));

  else if(src.id() == ID_update_bits)
    return convert_update_bits(to_update_bits_expr(src));

  else if(src.id() == ID_with)
    return convert_with(to_with_expr(src));

  else if(src.id() == ID_array_of && src.type().id() == ID_array)
  {
    // nuXmv's CONSTARRAY(type, value)
    auto &array_of = to_array_of_expr(src);
    return {
      precedencet::MAX,
      "CONSTARRAY(" + type2smv(src.type(), ns) + ", " +
        convert_rec(array_of.what()).s + ')'};
  }

  else if(
    src.id() == ID_array && src.type().id() == ID_array &&
    !src.operands().empty())
  {
    // nuXmv has no array literal. We write the first element to all
    // positions with CONSTARRAY, and then the others with WRITE.
    auto &elements = src.operands();
    std::string dest = "CONSTARRAY(" + type2smv(src.type(), ns) + ", " +
                       convert_rec(elements.front()).s + ')';
    for(std::size_t k = 1; k < elements.size(); k++)
    {
      if(elements[k] == elements.front())
        continue;
      dest = "WRITE(" + dest + ", " + std::to_string(k) + ", " +
             convert_rec(elements[k]).s + ')';
    }
    return {precedencet::MAX, std::move(dest)};
  }

  else if(src.id() == ID_zero_extend)
    return convert_zero_extend(to_zero_extend_expr(src));

  else if(src.id() == ID_reduction_and)
    return convert_rec(to_reduction_and_expr(src).lower());

  else if(src.id() == ID_reduction_nand)
    return convert_rec(to_reduction_nand_expr(src).lower());

  else if(src.id() == ID_reduction_or)
    return convert_rec(to_reduction_or_expr(src).lower());

  else if(src.id() == ID_reduction_nor)
    return convert_rec(to_reduction_nor_expr(src).lower());

  else if(src.id() == ID_reduction_xor)
    return convert_rec(to_reduction_xor_expr(src).lower());

  else if(src.id() == ID_reduction_xnor)
    return convert_rec(to_reduction_xnor_expr(src).lower());

  else if(src.id() == ID_replication)
    return convert_rec(to_replication_expr(src).lower());

  else // no SMV language expression for internal representation
    return convert_norep(src);
}

/*******************************************************************\

Function: expr2smv

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string expr2smv(const exprt &expr, const namespacet &ns)
{
  expr2smvt expr2smv{ns};
  return expr2smv.convert(expr);
}

/*******************************************************************\

Function: type2smv

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

std::string type2smv(const typet &type, const namespacet &ns)
{
  if(type.id()==ID_bool)
    return "boolean";
  else if(type.id()==ID_array)
  {
    auto &array_type = to_array_type(type);
    auto size_const = to_constant_expr(array_type.size());
    auto size_int = numeric_cast_v<mp_integer>(size_const);
    std::string code = "array ";
    // The index type cannot be any type, but must be a range low..high
    code += "0..";
    code += integer2string(size_int - 1);
    code+=" of ";
    code += type2smv(array_type.element_type(), ns);
    return code;
  }
  else if(type.id() == ID_smv_enumeration)
  {
    auto elements = to_smv_enumeration_type(type).elements();
    std::string code = "{ ";
    bool first=true;
    for(auto &element : elements)
    {
      if(first) first=false; else code+=", ";
      code += id2string(element);
    }
    code+=" }";
    return code;
  }
  else if(type.id()==ID_range)
  {
    return type.get_string(ID_from) + ".." + type.get_string(ID_to);
  }
  else if(type.id() == ID_smv_set)
  {
    return "set of " + type2smv(to_smv_set_type(type).subtype(), ns);
  }
  else if(type.id() == ID_smv_module_instance)
  {
    auto code = id2string(to_smv_module_instance_type(type).base_name());
    const exprt &e=(exprt &)type;
    if(e.has_operands())
    {
      code+='(';
      bool first=true;
      forall_operands(it, e)
      {
        if(first) first=false; else code+=", ";
        code += expr2smv(*it, ns);
      }
      code+=')';
    }
    return code;
  }
  else if(type.id() == ID_signedbv)
  {
    return "signed word[" + std::to_string(to_signedbv_type(type).width()) +
           ']';
  }
  else if(type.id() == ID_unsignedbv)
  {
    return "unsigned word[" + std::to_string(to_unsignedbv_type(type).width()) +
           ']';
  }
  else
    return "no conversion for " + type.id_string();
}
