/*******************************************************************\

Module: VHDL Parser Unit Tests

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/message.h>

#include <testing-utils/use_catch.h>
#include <vhdl/vhdl_expr.h>
#include <vhdl/vhdl_parser.h>
#include <vhdl/vhdl_types.h>

#include <sstream>

/// parse the given VHDL text; returns the parse tree
static vhdl_parse_treet parse(const std::string &text, bool &error)
{
  null_message_handlert message_handler;
  vhdl_parsert parser{message_handler};
  std::istringstream in{text};
  parser.set_file("test.vhd");
  parser.in = &in;
  parser.grammar = vhdl_parsert::LANGUAGE;
  error = parser.parse();
  return std::move(parser.parse_tree);
}

SCENARIO("Parsing VHDL design units")
{
  GIVEN("An entity and an architecture")
  {
    bool error;
    auto parse_tree = parse(
      "library ieee;\n"
      "use ieee.std_logic_1164.all;\n"
      "entity E is\n"
      "  port(clk : in std_logic; q : out std_logic_vector(7 downto 0));\n"
      "end entity E;\n"
      "architecture rtl of E is\n"
      "  signal r : std_logic_vector(7 downto 0) := (others => '0');\n"
      "begin\n"
      "  q <= r(6 downto 0) & r(7);\n"
      "  p: process(clk) begin\n"
      "    if rising_edge(clk) then r <= not r; end if;\n"
      "  end process;\n"
      "end rtl;\n",
      error);

    REQUIRE(!error);

    THEN("the parse tree has the library, use, entity and architecture")
    {
      REQUIRE(parse_tree.items.size() == 4);
      auto it = parse_tree.items.begin();
      REQUIRE(it->is_library());
      ++it;
      REQUIRE(it->is_use());
      ++it;
      REQUIRE(it->is_entity());
      REQUIRE(it->get_identifier() == "e");
      REQUIRE(it->find(ID_ports).get_sub().size() == 2);
      ++it;
      REQUIRE(it->is_architecture());
      REQUIRE(it->get_entity_identifier() == "e");

      auto &architecture = *it;

      THEN("the port types are subtype indications with constraints")
      {
        auto port = parse_tree.items.begin();
        std::advance(port, 2);
        auto &q = port->find(ID_ports).get_sub()[1];
        auto &q_type = to_vhdl_subtype_indication(
          static_cast<const typet &>(q.find(ID_type)));
        REQUIRE(q_type.type_mark().get(ID_identifier) == "std_logic_vector");
        REQUIRE(q_type.has_constraint());
        REQUIRE(q_type.index_constraint().size() == 1);
        auto &range = to_vhdl_range_expr(
          static_cast<const exprt &>(q_type.index_constraint().front()));
        REQUIRE(range.direction() == ID_vhdl_downto);
        REQUIRE(range.left().get(ID_value) == "7");
        REQUIRE(range.right().get(ID_value) == "0");
      }

      THEN("the signal declaration has an aggregate initial value")
      {
        auto &decl = architecture.find(ID_decl).get_sub();
        REQUIRE(decl.size() == 1);
        REQUIRE(decl.front().id() == ID_signal);
        auto &init = static_cast<const exprt &>(decl.front().find(ID_init));
        REQUIRE(init.id() == ID_vhdl_aggregate);
        auto &association = to_vhdl_aggregate_expr(init).association(0);
        REQUIRE(!association.is_positional());
        REQUIRE(association.choices().front().id() == ID_vhdl_others);
      }

      THEN("the concurrent statements are a signal assignment and a process")
      {
        auto &body = architecture.find(ID_body).get_sub();
        REQUIRE(body.size() == 2);

        auto &assignment =
          to_vhdl_signal_assign(static_cast<const exprt &>(body[0]));
        REQUIRE(assignment.target().get(ID_identifier) == "q");
        REQUIRE(assignment.value().id() == ID_concatenation);
        auto &slice = to_vhdl_slice_expr(assignment.value().operands()[0]);
        REQUIRE(slice.prefix().get(ID_identifier) == "r");
        REQUIRE(
          to_vhdl_range_expr(slice.range()).direction() == ID_vhdl_downto);
        auto &indexed = to_vhdl_indexed_expr(assignment.value().operands()[1]);
        REQUIRE(indexed.number_of_arguments() == 1);
        REQUIRE(!indexed.argument(0).is_named());

        auto &process = to_vhdl_process(static_cast<const exprt &>(body[1]));
        REQUIRE(process.label() == "p");
        REQUIRE(process.sensitivity().get_sub().size() == 1);
        REQUIRE(process.body().id() == ID_block);
        REQUIRE(process.body().operands().size() == 1);
        REQUIRE(process.body().operands()[0].id() == ID_ifthenelse);
      }
    }
  }

  GIVEN("A character literal after an identifier and after an operator")
  {
    // IEEE 1076-2008 15.6: the tick after a name is an attribute,
    // a tick elsewhere starts a character literal
    bool error;
    auto parse_tree = parse(
      "entity e is end;\n"
      "architecture a of e is\n"
      "  signal x : bit;\n"
      "begin\n"
      "  x <= bit'('1');\n"
      "  assert x'event or x = '0';\n"
      "end;\n",
      error);

    REQUIRE(!error);
    auto &architecture = parse_tree.items.back();
    auto &body = architecture.find(ID_body).get_sub();
    REQUIRE(body.size() == 2);
    auto &assignment =
      to_vhdl_signal_assign(static_cast<const exprt &>(body[0]));
    auto &qualified = to_vhdl_qualified_expr(assignment.value());
    REQUIRE(qualified.type_mark().get(ID_identifier) == "bit");
    REQUIRE(qualified.op().get(ID_value) == "1");
  }

  GIVEN("The attributes 'subtype and 'element as type marks")
  {
    // IEEE 1076-2008 16.2.2: the designator subtype is a reserved word;
    // the tick after it starts a qualified expression, not a character
    // literal
    bool error;
    auto parse_tree = parse(
      "entity e is end;\n"
      "architecture a of e is\n"
      "  signal x : v'subtype;\n"
      "  signal y : v'element;\n"
      "begin\n"
      "  y <= v'element'('1');\n"
      "  assert v'subtype'length = w'subtype'('1')'length;\n"
      "end;\n",
      error);

    REQUIRE(!error);
    auto &architecture = parse_tree.items.back();

    auto &decl = architecture.find(ID_decl).get_sub();
    REQUIRE(decl.size() == 2);
    auto &x_type = to_vhdl_subtype_indication(
      static_cast<const typet &>(decl[0].find(ID_type)));
    auto &x_mark = to_vhdl_attribute_expr(x_type.type_mark());
    REQUIRE(x_mark.attribute() == "subtype");
    REQUIRE(x_mark.prefix().get(ID_identifier) == "v");
    auto &y_type = to_vhdl_subtype_indication(
      static_cast<const typet &>(decl[1].find(ID_type)));
    REQUIRE(
      to_vhdl_attribute_expr(y_type.type_mark()).attribute() == "element");

    auto &body = architecture.find(ID_body).get_sub();
    REQUIRE(body.size() == 2);
    auto &assignment =
      to_vhdl_signal_assign(static_cast<const exprt &>(body[0]));
    auto &qualified = to_vhdl_qualified_expr(assignment.value());
    REQUIRE(
      to_vhdl_attribute_expr(qualified.type_mark()).attribute() == "element");
    REQUIRE(qualified.op().get(ID_value) == "1");

    auto &assertion = to_vhdl_assert(static_cast<const exprt &>(body[1]));
    auto &equal = to_binary_expr(assertion.condition());
    auto &length = to_vhdl_attribute_expr(equal.lhs());
    REQUIRE(length.attribute() == "length");
    REQUIRE(to_vhdl_attribute_expr(length.prefix()).attribute() == "subtype");
    auto &rhs = to_vhdl_attribute_expr(equal.rhs());
    auto &rhs_qualified = to_vhdl_qualified_expr(rhs.prefix());
    REQUIRE(
      to_vhdl_attribute_expr(rhs_qualified.type_mark()).attribute() ==
      "subtype");
    REQUIRE(rhs_qualified.op().get(ID_value) == "1");
  }

  GIVEN("A syntax error")
  {
    bool error;
    parse(
      "entity e is end;\narchitecture a of e is begin x <= ; end;\n", error);
    REQUIRE(error);
  }

  GIVEN("The shift operators")
  {
    // IEEE 1076-2008 9.2.4: each has its own operator id
    bool error;
    auto parse_tree = parse(
      "entity e is end;\n"
      "architecture a of e is begin\n"
      "  a <= v sll 1; b <= v srl 1; c <= v sla 1;\n"
      "  d <= v sra 1; f <= v rol 1; g <= v ror 1;\n"
      "end;\n",
      error);
    REQUIRE(!error);

    auto &body = parse_tree.items.back().body().get_sub();
    REQUIRE(body.size() == 6);
    const irep_idt expected[] = {
      ID_shl, ID_lshr, ID_vhdl_sla, ID_ashr, ID_rol, ID_ror};
    for(std::size_t i = 0; i < 6; i++)
    {
      auto &assignment =
        to_vhdl_signal_assign(static_cast<const exprt &>(body[i]));
      REQUIRE(assignment.value().id() == expected[i]);
      REQUIRE(assignment.value().operands().size() == 2);
    }
  }

  GIVEN("The unary logical operators")
  {
    // IEEE 1076-2008 9.1, 9.2.2: logical_operator primary is a factor,
    // with the id of the binary operator and one operand
    bool error;
    auto parse_tree = parse(
      "entity e is end;\n"
      "architecture a of e is begin\n"
      "  a <= and v; b <= or v; c <= nand v;\n"
      "  d <= nor v; f <= xor v; g <= xnor v;\n"
      "  h <= and v and w;\n"
      "end;\n",
      error);
    REQUIRE(!error);

    auto &body = parse_tree.items.back().body().get_sub();
    REQUIRE(body.size() == 7);
    const irep_idt expected[] = {
      ID_and, ID_or, ID_nand, ID_nor, ID_xor, ID_xnor};
    for(std::size_t i = 0; i < 6; i++)
    {
      auto &assignment =
        to_vhdl_signal_assign(static_cast<const exprt &>(body[i]));
      REQUIRE(assignment.value().id() == expected[i]);
      REQUIRE(assignment.value().operands().size() == 1);
    }

    // the unary form binds tighter: (and v) and w
    auto &assignment =
      to_vhdl_signal_assign(static_cast<const exprt &>(body[6]));
    REQUIRE(assignment.value().id() == ID_and);
    REQUIRE(assignment.value().operands().size() == 2);
    auto &reduction = to_binary_expr(assignment.value()).lhs();
    REQUIRE(reduction.id() == ID_and);
    REQUIRE(reduction.operands().size() == 1);
  }

  GIVEN("Non-associative relational operators")
  {
    // IEEE 1076-2008 9.1: a = b = c is not an expression
    bool error;
    parse(
      "entity e is end;\n"
      "architecture a of e is begin assert a = b = c; end;\n",
      error);
    REQUIRE(error);
  }
}

SCENARIO("Parsing VHDL generate statements")
{
  // IEEE 1076-2008 11.8
  GIVEN("A for generate statement with a declarative part and an end")
  {
    bool error;
    auto parse_tree = parse(
      "entity e is end;\n"
      "architecture a of e is begin\n"
      "  g: for i in 0 to 3 generate\n"
      "    signal t : bit;\n"
      "    constant k : natural := i;\n"
      "  begin\n"
      "    t <= a(i);\n"
      "    y(i) <= t;\n"
      "  end;\n"
      "  end generate g;\n"
      "end;\n",
      error);
    REQUIRE(!error);

    auto &body = parse_tree.items.back().body().get_sub();
    REQUIRE(body.size() == 1);
    auto &for_generate =
      to_vhdl_for_generate(static_cast<const exprt &>(body[0]));
    REQUIRE(for_generate.label() == "g");
    REQUIRE(for_generate.loop_variable().get_identifier() == "i");
    REQUIRE(for_generate.range().id() == ID_range);
    REQUIRE(for_generate.body().declarations().get_sub().size() == 2);
    REQUIRE(for_generate.body().declarations().get_sub()[0].id() == ID_signal);
    REQUIRE(
      for_generate.body().declarations().get_sub()[1].id() == ID_constant);
    REQUIRE(for_generate.body().statements().size() == 2);
    REQUIRE(for_generate.body().statements()[0].id() == ID_vhdl_signal_assign);
  }

  GIVEN("A for generate statement with an empty body")
  {
    bool error;
    auto parse_tree = parse(
      "entity e is end;\n"
      "architecture a of e is begin\n"
      "  g: for i in 0 to 3 generate end generate;\n"
      "  h: for i in 0 to 3 generate begin end generate;\n"
      "end;\n",
      error);
    REQUIRE(!error);

    auto &body = parse_tree.items.back().body().get_sub();
    REQUIRE(body.size() == 2);
    for(auto &statement : body)
    {
      auto &for_generate =
        to_vhdl_for_generate(static_cast<const exprt &>(statement));
      REQUIRE(for_generate.body().declarations().get_sub().empty());
      REQUIRE(for_generate.body().statements().empty());
    }
  }

  GIVEN("An if generate statement with elsif and else alternatives")
  {
    bool error;
    auto parse_tree = parse(
      "entity e is end;\n"
      "architecture a of e is begin\n"
      "  g: if l1 : m = 0 generate\n"
      "    y <= a when s = '1' else b;\n"
      "  end l1;\n"
      "  elsif m = 1 generate\n"
      "    signal t : bit;\n"
      "  begin\n"
      "    y <= t;\n"
      "  else l3 : generate\n"
      "    y <= '0';\n"
      "  end L1;\n"
      "  end generate;\n"
      "end;\n",
      error);

    // the end label of the else alternative does not match
    REQUIRE(error);

    auto parse_tree2 = parse(
      "entity e is end;\n"
      "architecture a of e is begin\n"
      "  g: if l1 : m = 0 generate\n"
      "    y <= a when s = '1' else b;\n"
      "  end l1;\n"
      "  elsif m = 1 generate\n"
      "    signal t : bit;\n"
      "  begin\n"
      "    y <= t;\n"
      "  else l3 : generate\n"
      "    y <= '0';\n"
      "  end L3;\n"
      "  end generate;\n"
      "end;\n",
      error);
    REQUIRE(!error);

    auto &body = parse_tree2.items.back().body().get_sub();
    REQUIRE(body.size() == 1);
    auto &if_generate =
      to_vhdl_if_generate(static_cast<const exprt &>(body[0]));
    REQUIRE(if_generate.label() == "g");
    REQUIRE(if_generate.alternatives().size() == 3);

    auto &first = to_vhdl_generate_alternative(if_generate.alternatives()[0]);
    REQUIRE(first.label() == "l1");
    REQUIRE(first.has_condition());
    REQUIRE(first.condition().id() == ID_equal);
    REQUIRE(first.body().statements().size() == 1);
    // the else of the conditional assignment is inside the statement
    REQUIRE(
      to_vhdl_signal_assign(first.body().statements()[0]).value().id() ==
      ID_if);

    auto &second = to_vhdl_generate_alternative(if_generate.alternatives()[1]);
    REQUIRE(!second.has_label());
    REQUIRE(second.has_condition());
    REQUIRE(second.body().declarations().get_sub().size() == 1);
    REQUIRE(second.body().statements().size() == 1);

    auto &third = to_vhdl_generate_alternative(if_generate.alternatives()[2]);
    REQUIRE(third.label() == "l3");
    REQUIRE(!third.has_condition());
    REQUIRE(third.body().statements().size() == 1);
  }

  GIVEN("A case generate statement")
  {
    bool error;
    auto parse_tree = parse(
      "entity e is end;\n"
      "architecture a of e is begin\n"
      "  g: case w generate\n"
      "    when 0 => y <= '0';\n"
      "    when alt : 1 | 2 =>\n"
      "      signal t : bit;\n"
      "    begin\n"
      "      y <= t;\n"
      "    end alt;\n"
      "    when others => y <= a;\n"
      "  end generate;\n"
      "end;\n",
      error);
    REQUIRE(!error);

    auto &body = parse_tree.items.back().body().get_sub();
    REQUIRE(body.size() == 1);
    auto &case_generate =
      to_vhdl_case_generate(static_cast<const exprt &>(body[0]));
    REQUIRE(case_generate.label() == "g");
    REQUIRE(case_generate.selector().get(ID_identifier) == "w");
    REQUIRE(case_generate.alternatives().size() == 3);

    auto &first = to_vhdl_generate_alternative(case_generate.alternatives()[0]);
    REQUIRE(!first.has_label());
    REQUIRE(!first.has_condition());
    REQUIRE(first.choices().size() == 1);
    REQUIRE(first.body().statements().size() == 1);

    auto &second =
      to_vhdl_generate_alternative(case_generate.alternatives()[1]);
    REQUIRE(second.label() == "alt");
    REQUIRE(second.choices().size() == 2);
    REQUIRE(second.body().declarations().get_sub().size() == 1);

    auto &third = to_vhdl_generate_alternative(case_generate.alternatives()[2]);
    REQUIRE(third.choices().size() == 1);
    REQUIRE(third.choices()[0].id() == ID_vhdl_others);
  }

  GIVEN("Generate statements without a label")
  {
    bool error;
    parse(
      "entity e is end;\n"
      "architecture a of e is begin\n"
      "  if true generate end generate;\n"
      "end;\n",
      error);
    REQUIRE(error);

    parse(
      "entity e is end;\n"
      "architecture a of e is begin\n"
      "  case 1 generate when others => end generate;\n"
      "end;\n",
      error);
    REQUIRE(error);
  }

  GIVEN("A configuration specification in a generate statement body")
  {
    // IEEE 1076-2008 7.3; both this and a for generate start with "for"
    bool error;
    auto parse_tree = parse(
      "entity e is end;\n"
      "architecture a of e is begin\n"
      "  g: if true generate\n"
      "    for all : c use entity work.c_impl;\n"
      "  begin\n"
      "    h: for i in 0 to 1 generate\n"
      "      u: c port map(a, b);\n"
      "    end generate;\n"
      "  end generate;\n"
      "end;\n",
      error);
    REQUIRE(!error);

    auto &body = parse_tree.items.back().body().get_sub();
    REQUIRE(body.size() == 1);
    auto &if_generate =
      to_vhdl_if_generate(static_cast<const exprt &>(body[0]));
    auto &alternative =
      to_vhdl_generate_alternative(if_generate.alternatives()[0]);
    // the configuration specification is ignored
    REQUIRE(alternative.body().declarations().get_sub().empty());
    REQUIRE(alternative.body().statements().size() == 1);
    REQUIRE(alternative.body().statements()[0].id() == ID_vhdl_generate_for);
  }
}
