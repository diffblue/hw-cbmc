/*******************************************************************\

Module: AIG Unit Tests

Author: Daniel Kroening, Amazon, dkr@amazon.com

\*******************************************************************/

#include <testing-utils/use_catch.h>
#include <trans-netlist/aig.h>

#include <set>
#include <sstream>
#include <utility>
#include <vector>

static std::string print_aig(const aigt &aig)
{
  std::ostringstream oss;
  aig.print(oss);
  return oss.str();
}

static std::string aig_to_dot(const aigt &aig)
{
  std::ostringstream oss;
  aig.output_dot(oss);
  return oss.str();
}

SCENARIO("aigt output without labels")
{
  GIVEN("An AIG with two input nodes")
  {
    aigt aig{aigt::input_node(), aigt::input_node()};

    THEN("print outputs the nodes with numeric identifiers")
    {
      REQUIRE(print_aig(aig) == "n0 = 0\nn1 = 1\n");
    }

    THEN("output_dot outputs the nodes with numeric identifiers")
    {
      REQUIRE(
        aig_to_dot(aig) ==
        "TRUE [label=\"TRUE\", shape=box]\n"
        "0 [label=\"0\",shape=box]\n"
        "1 [label=\"1\",shape=box]\n");
    }
  }

  GIVEN("An AIG with an AND node")
  {
    aigt aig{
      aigt::input_node(),
      aigt::input_node(),
      aigt::and_node({0, false}, {1, false})};

    THEN("print outputs the AND as a conjunction")
    {
      REQUIRE(print_aig(aig) == "n0 = 0\nn1 = 1\nn2 = 0 & 1\n");
    }

    THEN("output_dot outputs the AND node and edges")
    {
      REQUIRE(
        aig_to_dot(aig) ==
        "TRUE [label=\"TRUE\", shape=box]\n"
        "0 [label=\"0\",shape=box]\n"
        "1 [label=\"1\",shape=box]\n"
        "2 [label=\"2\"]\n"
        "0 -> 2\n"
        "1 -> 2\n");
    }
  }

  GIVEN("An AIG with negated inputs to AND")
  {
    aigt aig;
    auto lit0 = aig.new_input();
    auto lit1 = aig.new_input();
    (void)aig.land(!lit0, lit1);

    THEN("print outputs the negation")
    {
      REQUIRE(print_aig(aig) == "n0 = 0\nn1 = 1\nn2 = !(0) & 1\n");
    }

    THEN("output_dot shows negated edge with odiamond arrowhead")
    {
      REQUIRE(
        aig_to_dot(aig) ==
        "TRUE [label=\"TRUE\", shape=box]\n"
        "0 [label=\"0\",shape=box]\n"
        "1 [label=\"1\",shape=box]\n"
        "2 [label=\"2\"]\n"
        "0 -> 2 [arrowhead=odiamond]\n"
        "1 -> 2\n");
    }
  }
}

SCENARIO("aigt output with labels")
{
  GIVEN("An AIG with labeled input nodes")
  {
    aigt aig;
    (void)aig.new_input("a");
    (void)aig.new_input("b");

    THEN("print outputs the nodes with labels")
    {
      REQUIRE(print_aig(aig) == "n0 = a\nn1 = b\n");
    }

    THEN("output_dot outputs the nodes with labels")
    {
      REQUIRE(
        aig_to_dot(aig) ==
        "TRUE [label=\"TRUE\", shape=box]\n"
        "0 [label=\"a\",shape=box]\n"
        "1 [label=\"b\",shape=box]\n");
    }
  }

  GIVEN("An AIG with labeled AND node")
  {
    aigt aig;
    auto lit0 = aig.new_input();
    auto lit1 = aig.new_input();
    auto lit2 = aig.land(lit0, lit1);
    aig.label(lit0, "a");
    aig.label(lit1, "b");
    aig.label(lit2, "c");

    THEN("print outputs the AND with labels")
    {
      REQUIRE(print_aig(aig) == "n0 = a\nn1 = b\nn2 = a & b\n");
    }

    THEN("output_dot outputs the AND node with label")
    {
      REQUIRE(
        aig_to_dot(aig) ==
        "TRUE [label=\"TRUE\", shape=box]\n"
        "0 [label=\"a\",shape=box]\n"
        "1 [label=\"b\",shape=box]\n"
        "2 [label=\"c\"]\n"
        "0 -> 2\n"
        "1 -> 2\n");
    }
  }

  GIVEN("An AIG with negated labeled literal")
  {
    aigt aig;
    auto lit0 = aig.new_input("a");
    aig.label(!lit0, "not_a");

    THEN("print outputs the negated label with !")
    {
      REQUIRE(print_aig(aig) == "n0 = a,!not_a\n");
    }

    THEN("output_dot shows the negated label")
    {
      REQUIRE(
        aig_to_dot(aig) ==
        "TRUE [label=\"TRUE\", shape=box]\n"
        "0 [label=\"a,!not_a\",shape=box]\n");
    }
  }

  GIVEN("An AIG with multiple labels on the same node")
  {
    aigt aig;
    auto lit0 = aig.new_input();
    aig.label(lit0, "x");
    aig.label(!lit0, "y");

    THEN("output_dot combines labels with comma")
    {
      auto dot = aig_to_dot(aig);
      REQUIRE(
        dot ==
        "TRUE [label=\"TRUE\", shape=box]\n"
        "0 [label=\"x,!y\",shape=box]\n");
    }
  }
}

SCENARIO("aigt convenience helpers")
{
  GIVEN("input_node factory")
  {
    auto node = aigt::input_node();
    REQUIRE(node.is_var());
    REQUIRE(!node.is_and());
  }

  GIVEN("and_node factory")
  {
    auto node = aigt::and_node({0, false}, {1, false});
    REQUIRE(node.is_and());
    REQUIRE(!node.is_var());
    REQUIRE(node.a == literalt{0, false});
    REQUIRE(node.b == literalt{1, false});
  }

  GIVEN("and_node factory with literals with different polarity")
  {
    auto node = aigt::and_node({0, true}, {1, false});
    REQUIRE(node.is_and());
    REQUIRE(node.a == literalt{0, true});
    REQUIRE(node.b == literalt{1, false});
  }

  GIVEN("initializer list constructor")
  {
    aigt aig{aigt::input_node(), aigt::input_node()};
    REQUIRE(aig.number_of_nodes() == 2);
    REQUIRE(aig.nodes[0].is_var());
    REQUIRE(aig.nodes[1].is_var());
  }

  GIVEN("initializer list constructor with and nodes")
  {
    aigt aig{
      aigt::input_node(),
      aigt::input_node(),
      aigt::and_node({0, false}, {1, false})};
    REQUIRE(aig.number_of_nodes() == 3);
    REQUIRE(aig.nodes[0].is_var());
    REQUIRE(aig.nodes[1].is_var());
    REQUIRE(aig.nodes[2].is_and());
    REQUIRE(aig.nodes[2].a == literalt{0, false});
    REQUIRE(aig.nodes[2].b == literalt{1, false});
  }

  GIVEN("empty initializer list")
  {
    aigt aig{};
    REQUIRE(aig.empty());
  }
}

SCENARIO("aigt::land simplifies and hashes")
{
  aigt aig;
  const auto a = aig.new_input(), b = aig.new_input(), c = aig.new_input();
  const auto t = const_literal(true), f = const_literal(false);

  THEN("constants and equal operands are folded")
  {
    REQUIRE(aig.land(a, t) == a);
    REQUIRE(aig.land(t, a) == a);
    REQUIRE(aig.land(a, f) == f);
    REQUIRE(aig.land(f, a) == f);
    REQUIRE(aig.land(a, a) == a);
    REQUIRE(aig.land(a, !a) == f);
    REQUIRE(aig.number_of_nodes() == 3);
  }

  THEN("nodes are shared, independently of the order of the operands")
  {
    const auto ab = aig.land(a, b);
    REQUIRE(aig.land(b, a) == ab);
    REQUIRE(aig.land(a, !b) != ab);
    REQUIRE(aig.number_of_nodes() == 5);
  }

  THEN("the operands of an operand are considered")
  {
    const auto ab = aig.land(a, b);
    const auto na_b = aig.land(!a, b);
    const auto a_nb = aig.land(a, !b);
    REQUIRE(aig.land(a, ab) == ab);
    REQUIRE(aig.land(ab, b) == ab);
    REQUIRE(aig.land(a, !ab) == a_nb);
    REQUIRE(aig.land(a, na_b) == f);
    REQUIRE(aig.land(a, !na_b) == a);
    REQUIRE(aig.number_of_nodes() == 6);
  }

  THEN("land computes the conjunction, and keeps the invariants")
  {
    // all conjunctions of two literals, three levels deep,
    // with the truth table over a, b, c as reference
    std::vector<std::pair<literalt, unsigned>> functions = {
      {a, 0xaa}, {b, 0xcc}, {c, 0xf0}};

    for(std::size_t level = 0; level < 2; level++)
    {
      const auto size = functions.size();
      for(std::size_t i = 0; i < size; i++)
        for(std::size_t j = 0; j < size; j++)
          for(unsigned signs = 0; signs < 4; signs++)
          {
            const bool s1 = signs & 1, s2 = signs & 2;
            const auto l =
              aig.land(functions[i].first ^ s1, functions[j].first ^ s2);
            const auto value = (functions[i].second ^ (s1 ? 0xff : 0)) &
                               (functions[j].second ^ (s2 ? 0xff : 0));
            functions.emplace_back(l, value);
          }
    }

    // evaluate the graph
    std::vector<unsigned> values;
    auto value_of = [&values](literalt l) -> unsigned
    {
      if(l.is_constant())
        return l.is_true() ? 0xff : 0;
      return values[l.var_no()] ^ (l.sign() ? 0xff : 0);
    };

    std::set<std::pair<literalt, literalt>> operands;
    for(auto &node : aig.nodes)
    {
      if(node.is_and())
      {
        REQUIRE(operands.emplace(node.a, node.b).second);
        values.push_back(value_of(node.a) & value_of(node.b));
      }
      else
        values.push_back(functions[node.index()].second);
    }

    bool all_match = true;
    for(auto &[l, value] : functions)
      all_match = all_match && value_of(l) == value;
    REQUIRE(all_match);

    aig.check_ordering();
  }
}

SCENARIO("aigt registers and inputs")
{
  aigt aig;
  const auto i = aig.new_input(bv_varidt{"i", 0});
  const auto r = aig.new_register(bv_varidt{"r", 3});
  const auto nondet = aig.new_input();

  THEN("the nodes have the right kind, and refer to the tables")
  {
    REQUIRE(aig.get_node(i).is_input());
    REQUIRE(!aig.get_node(i).is_register());
    REQUIRE(aig.get_node(r).is_register());
    REQUIRE(!aig.get_node(r).is_input());
    REQUIRE(!aig.get_node(r).is_and());
    REQUIRE(aig.is_register(!r));
    REQUIRE(!aig.is_register(i));
    REQUIRE(!aig.is_register(const_literal(true)));
    REQUIRE(aig.inputs[aig.get_node(i).index()].node == i.var_no());
    REQUIRE(aig.inputs[aig.get_node(nondet).index()].node == nondet.var_no());
    REQUIRE(aig.inputs[0].label == bv_varidt{"i", 0});
    REQUIRE(!aig.inputs[1].label.has_value());
    REQUIRE(aig.get_register(r).label == bv_varidt{"r", 3});
  }

  THEN("the next-state function and the initial value can be set")
  {
    REQUIRE(!aig.get_register(r).next.has_value());
    REQUIRE(aig.get_register(r).init == r);

    // the next-state function may have a larger node number
    const auto next = aig.land(!r, i);
    aig.set_next(r, !next);
    aig.set_init(r, true);

    REQUIRE(aig.get_register(r).next == !next);
    REQUIRE(aig.get_register(r).init.is_true());
    aig.check_ordering();
  }

  THEN("truncate removes nodes, table entries and hash entries")
  {
    const auto ir = aig.land(i, r);
    const auto size = aig.number_of_nodes();
    const auto r2 = aig.new_register(bv_varidt{"r2", 0});
    const auto x = aig.land(r2, aig.new_input());

    aig.truncate(size);

    REQUIRE(aig.number_of_nodes() == size);
    REQUIRE(aig.registers.size() == 1);
    REQUIRE(aig.inputs.size() == 2);
    REQUIRE(aig.land(r, i) == ir);

    // the numbers of the removed nodes are used again
    REQUIRE(aig.land(nondet, !i).var_no() == r2.var_no());
    REQUIRE(aig.land(nondet, r).var_no() != x.var_no());
    REQUIRE(aig.number_of_nodes() == size + 2);
  }
}
