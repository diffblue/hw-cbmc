/*******************************************************************\

Module: Verilog Lowering Unit Tests

Author: Daniel Kroening, Amazon, dkr@amazon.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/floatbv_expr.h>
#include <util/ieee_float.h>
#include <util/mathematical_types.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>

#include <testing-utils/use_catch.h>
#include <verilog/verilog_lowering.h>
#include <verilog/verilog_types.h>

#include <unordered_set>
#include <vector>

/// helper: a constant of the given Verilog real type, with the value
/// encoded as for the back-ends
static constant_exprt real_constant(double value, const typet &type)
{
  ieee_float_valuet f{ieee_float_spect::double_precision()};
  if(type.id() == ID_verilog_shortreal)
    f = ieee_float_valuet{ieee_float_spect::single_precision()};
  f.from_double(value);
  return constant_exprt{f.to_expr().get_value(), type};
}

static const exprt round_to_even =
  ieee_floatt::rounding_mode_expr(ieee_floatt::rounding_modet::ROUND_TO_EVEN);

SCENARIO("verilog_lowering lowers real arithmetic to IEEE 754 operations")
{
  auto real = verilog_real_typet{};
  auto floatbv = verilog_lowering(real);
  auto a = real_constant(1.5, real);
  auto b = real_constant(2.0, real);
  auto c = real_constant(4.0, real);

  GIVEN("binary arithmetic on reals")
  {
    const std::pair<exprt, irep_idt> cases[] = {
      {plus_exprt{a, b}, ID_floatbv_plus},
      {minus_exprt{a, b}, ID_floatbv_minus},
      {mult_exprt{a, b}, ID_floatbv_mult},
      {div_exprt{a, b}, ID_floatbv_div}};

    for(auto &[expr, id] : cases)
    {
      THEN("the result is " + id2string(id) + " with round-to-even")
      {
        auto result = verilog_lowering(expr);
        REQUIRE(result.id() == id);
        REQUIRE(result.type() == floatbv);
        auto &op = to_ieee_float_op_expr(result);
        REQUIRE(op.lhs() == verilog_lowering(a));
        REQUIRE(op.rhs() == verilog_lowering(b));
        REQUIRE(op.rounding_mode() == round_to_even);
      }
    }
  }

  GIVEN("a sum with three operands")
  {
    plus_exprt expr{a, b};
    expr.add_to_operands(c);

    THEN("the operands are added left to right")
    {
      auto result = verilog_lowering(expr);
      REQUIRE(result.id() == ID_floatbv_plus);
      auto &outer = to_ieee_float_op_expr(result);
      REQUIRE(outer.rhs() == verilog_lowering(c));
      REQUIRE(outer.lhs().id() == ID_floatbv_plus);
      auto &inner = to_ieee_float_op_expr(outer.lhs());
      REQUIRE(inner.lhs() == verilog_lowering(a));
      REQUIRE(inner.rhs() == verilog_lowering(b));
    }
  }

  GIVEN("shortreal arithmetic")
  {
    auto shortreal = verilog_shortreal_typet{};
    plus_exprt expr{
      real_constant(1.5, shortreal), real_constant(2.0, shortreal)};

    THEN("the result is single precision")
    {
      auto result = verilog_lowering(expr);
      REQUIRE(result.id() == ID_floatbv_plus);
      REQUIRE(result.type() == verilog_lowering(shortreal));
      REQUIRE(to_floatbv_type(result.type()).get_width() == 32);
    }
  }
}

SCENARIO("verilog_lowering lowers the type of a conditional on reals")
{
  auto real = verilog_real_typet{};
  auto a = real_constant(1.5, real);
  auto b = real_constant(2.5, real);
  symbol_exprt cond{"c", bool_typet{}};

  GIVEN("a conditional with real operands")
  {
    if_exprt expr{cond, a, b, real};

    THEN("the conditional and its operands have the floatbv type")
    {
      auto result = verilog_lowering(expr);
      REQUIRE(result.id() == ID_if);
      REQUIRE(result.type() == verilog_lowering(real));
      REQUIRE(to_if_expr(result).true_case() == verilog_lowering(a));
      REQUIRE(to_if_expr(result).false_case() == verilog_lowering(b));
    }
  }
}

SCENARIO("verilog_lower_symbol_types lowers the Verilog-specific types")
{
  symbol_tablet symbol_table;

  auto add = [&symbol_table](const irep_idt &name, const typet &type)
  {
    symbolt symbol{name, type, ID_Verilog};
    symbol.is_state_var = true;
    symbol.is_lvalue = true;
    symbol_table.insert(std::move(symbol));
  };

  add("r", verilog_real_typet{});
  add("s", verilog_shortreal_typet{});
  add("t", verilog_realtime_typet{});
  add("h", verilog_chandle_typet{});
  add("e", verilog_event_typet{});
  // an unsignedbv is a lowered type already, and is left unchanged
  add("b", unsignedbv_typet{8});
  // four-valued vectors, as given by the type checker
  {
    auto reg_type = verilog_unsignedbv_typet{8};
    reg_type.set(ID_C_verilog_vector_type, ID_reg);
    add("v", reg_type);
    add("w", verilog_signedbv_typet{4});
    auto logic_type = verilog_unsignedbv_typet{1};
    logic_type.set(ID_C_verilog_type, ID_verilog_logic);
    add("l", logic_type);
    add(
      "a",
      array_typet{
        verilog_unsignedbv_typet{2}, from_integer(3, integer_typet{})});
  }

  // a parameter: substituted by its value, and left unchanged
  {
    symbolt p{"p", verilog_real_typet{}, ID_Verilog};
    p.is_macro = true;
    symbol_table.insert(std::move(p));
  }

  verilog_lower_symbol_types(symbol_table);

  THEN("the real types become floatbv, keeping the Verilog type")
  {
    for(const auto &name : {"r", "t"})
    {
      auto &type = symbol_table.lookup_ref(name).type;
      REQUIRE(type == ieee_float_spect::double_precision().to_type());
    }

    auto &s_type = symbol_table.lookup_ref("s").type;
    REQUIRE(s_type == ieee_float_spect::single_precision().to_type());
    REQUIRE(s_type.get(ID_C_verilog_type) == ID_verilog_shortreal);
  }

  THEN("chandle and event become bv, keeping the Verilog type")
  {
    auto &h_type = symbol_table.lookup_ref("h").type;
    REQUIRE(h_type.id() == ID_bv);
    REQUIRE(h_type.get(ID_C_verilog_type) == ID_verilog_chandle);

    auto &e_type = symbol_table.lookup_ref("e").type;
    REQUIRE(e_type.id() == ID_bv);
    REQUIRE(e_type.get(ID_C_verilog_type) == ID_verilog_event);
  }

  THEN("already-lowered and parameter symbols are unchanged")
  {
    REQUIRE(symbol_table.lookup_ref("b").type == unsignedbv_typet{8});
    REQUIRE(symbol_table.lookup_ref("p").type == verilog_real_typet{});
  }

  THEN("four-valued vectors are modelled two-valued, keeping attributes")
  {
    auto &v_type = symbol_table.lookup_ref("v").type;
    REQUIRE(v_type == unsignedbv_typet{8});
    REQUIRE(v_type.get(ID_C_verilog_vector_type) == ID_reg);

    REQUIRE(symbol_table.lookup_ref("w").type == signedbv_typet{4});

    // a single bit becomes bool
    auto &l_type = symbol_table.lookup_ref("l").type;
    REQUIRE(l_type == bool_typet{});
    REQUIRE(l_type.get(ID_C_verilog_type) == ID_verilog_logic);

    // the element type of an array is lowered
    auto &a_type = symbol_table.lookup_ref("a").type;
    REQUIRE(a_type.id() == ID_array);
    REQUIRE(to_array_type(a_type).element_type() == unsignedbv_typet{2});
  }
}

SCENARIO("verilog_lowering replaces enum types by their base type")
{
  const irep_idt enum_identifier = "Verilog::$root.main.enum-0";

  GIVEN("an enum type with a four-valued base type")
  {
    auto enum_type =
      verilog_enum_typet{verilog_unsignedbv_typet{2}, enum_identifier};

    THEN("the type lowers to the two-valued base type, annotated")
    {
      auto lowered = verilog_lowering(enum_type);
      REQUIRE(lowered == unsignedbv_typet{2});
      REQUIRE(lowered.get(ID_C_verilog_type) == ID_verilog_enum);
      REQUIRE(lowered.get(ID_C_identifier) == enum_identifier);
    }

    THEN("a symbol of the enum type gets the lowered type")
    {
      auto lowered = verilog_lowering(symbol_exprt{"s", enum_type});
      REQUIRE(lowered == symbol_exprt{"s", unsignedbv_typet{2}});
      REQUIRE(lowered.type().get(ID_C_identifier) == enum_identifier);
    }

    THEN("a constant of the enum type lowers to a two-valued constant")
    {
      auto lowered = verilog_lowering(verilog_from_integer(2, enum_type));
      REQUIRE(lowered == from_integer(2, unsignedbv_typet{2}));
      REQUIRE(lowered.type().get(ID_C_identifier) == enum_identifier);
    }
  }

  GIVEN("a struct with an enum member")
  {
    auto enum_type = verilog_enum_typet{signedbv_typet{32}, enum_identifier};
    auto struct_type = struct_typet{{{"e", enum_type}}};

    THEN("the member type is lowered")
    {
      auto lowered = verilog_lowering(struct_type);
      auto &component = to_struct_type(lowered).components().front();
      REQUIRE(component.type() == signedbv_typet{32});
      REQUIRE(component.type().get(ID_C_verilog_type) == ID_verilog_enum);
    }
  }
}

/// helper: the number of distinct nodes of \p root, counting a node that
/// several operands share once
static std::size_t distinct_nodes(const exprt &root)
{
  std::unordered_set<const void *> seen{&root.read()};
  std::vector<const exprt *> todo{&root};
  while(!todo.empty())
  {
    const exprt &expr = *todo.back();
    todo.pop_back();
    for(const auto &op : expr.operands())
    {
      if(seen.insert(&op.read()).second)
        todo.push_back(&op);
    }
  }
  return seen.size();
}

SCENARIO("verilog_lowering keeps shared subterms shared")
{
  // In the expressions below, e_0 is a leaf, and e_{k+1} uses e_k twice:
  // there are depth levels, but 2^depth paths to e_0.
  const std::size_t depth = 16;

  GIVEN("a four-valued expression, all of whose nodes are changed")
  {
    exprt expr = symbol_exprt{"a", verilog_unsignedbv_typet{8}};
    for(std::size_t k = 0; k < depth; k++)
      expr = plus_exprt{expr, expr};
    REQUIRE(distinct_nodes(expr) == depth + 1);

    THEN("the lowered expression has a number of nodes linear in the depth")
    {
      auto lowered = verilog_lowering(expr);
      // At most one copy of a lowered subterm for each operand that uses it.
      REQUIRE(distinct_nodes(lowered) <= 3 * depth + 1);
    }
  }

  GIVEN("an expression with operands of enum type")
  {
    const verilog_enum_typet type{
      verilog_unsignedbv_typet{2}, "Verilog::$root.main.enum-0"};
    exprt expr = symbol_exprt{"s", type};
    for(std::size_t k = 0; k < depth; k++)
      expr = if_exprt{symbol_exprt{"c", bool_typet{}}, expr, expr};

    THEN("the lowered expression has a number of nodes linear in the depth")
    {
      REQUIRE(distinct_nodes(verilog_lowering(expr)) <= 3 * depth + 1);
    }
  }
}

SCENARIO("verilog_lowering keeps the node of an unchanged expression")
{
  GIVEN("a two-valued expression")
  {
    const symbol_exprt a{"a", unsignedbv_typet{8}};
    const exprt expr = plus_exprt{a, a};

    THEN("lowering returns that node")
    {
      auto lowered = verilog_lowering(expr);
      REQUIRE(&lowered.read() == &expr.read());
    }
  }

  GIVEN("an unchanged operand of a changed expression")
  {
    const symbol_exprt a{"a", unsignedbv_typet{8}};
    const exprt sum = plus_exprt{a, a};
    const symbol_exprt b{"b", verilog_unsignedbv_typet{8}};
    const exprt expr = equal_exprt{sum, typecast_exprt{b, sum.type()}};

    THEN("the lowered expression keeps the node of that operand")
    {
      auto lowered = verilog_lowering(expr);
      REQUIRE(&lowered.read() != &expr.read());
      // the constructor of equal_exprt may have copied the node of sum
      const exprt &operand = to_equal_expr(expr).lhs();
      REQUIRE(
        &to_equal_expr(std::as_const(lowered)).lhs().read() == &operand.read());
    }
  }
}
