/*******************************************************************\

Module: IC3 Solver Unit Tests

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/std_types.h>

#include <ic3/ic3_solver.h>
#include <testing-utils/use_catch.h>
#include <trans-netlist/netlist.h>

/// Helper: build a netlist with a single 1-bit latch. The latch's
/// current-state is AIG node 0, next-state is `next_lit`. The
/// property literal is `prop_lit`. Initial state is constrained to
/// `init_lit` (a literal over the latch's current-state node).
static netlistt make_single_latch_netlist(
  literalt next_lit,
  literalt init_lit,
  literalt prop_lit)
{
  netlistt netlist;

  // Node 0: primary input (represents the current-state bit)
  literalt current = netlist.new_register(bv_varidt{"current", 0});
  REQUIRE(current.var_no() == 0);

  netlist.set_next(current, next_lit);

  // Initial state constraint
  netlist.initial.push_back(init_lit);

  return netlist;
}

SCENARIO("ic3_solvert proves a trivially safe property")
{
  GIVEN("A 1-bit latch initialized to 0 with next=current, property = !latch")
  {
    // Latch: current = node 0, next = node 0 (stays the same)
    // Init: latch = 0 (i.e., !current)
    // Property: !latch (i.e., !current) — always true since latch stays 0
    literalt current{0, false};
    literalt prop_lit = !current; // property is !latch, always true

    auto netlist = make_single_latch_netlist(current, !current, prop_lit);

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 proves the property")
    {
      REQUIRE(solver.solve().outcome == ic3_resultt::outcomet::PROVED);
    }
  }
}

SCENARIO("ic3_solvert refutes a property violated in the initial state")
{
  GIVEN("A 1-bit latch initialized to 1, property = !latch")
  {
    // Latch: current = node 0, next = node 0 (stays the same)
    // Init: latch = 1 (i.e., current is positive)
    // Property: !latch — violated immediately
    literalt current{0, false};
    literalt prop_lit = !current;

    auto netlist = make_single_latch_netlist(current, current, current);

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 refutes the property with a single-state counterexample")
    {
      auto result = solver.solve();
      REQUIRE(result.outcome == ic3_resultt::outcomet::REFUTED);
      REQUIRE(result.counterexample_length == 1);
    }
  }
}

SCENARIO("ic3_solvert refutes a property violated after one step")
{
  GIVEN("A 1-bit latch initialized to 0, next=1, property = !latch")
  {
    // Latch: current = node 0, next = const_literal(true) (flips to 1)
    // Init: latch = 0
    // Property: !latch — holds initially but violated at step 1
    literalt current{0, false};
    literalt prop_lit = !current;

    auto netlist =
      make_single_latch_netlist(const_literal(true), !current, prop_lit);

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 refutes the property with a two-state counterexample")
    {
      auto result = solver.solve();
      REQUIRE(result.outcome == ic3_resultt::outcomet::REFUTED);
      REQUIRE(result.counterexample_length == 2);
    }
  }
}

SCENARIO("ic3_solvert proves a property on a two-latch system")
{
  GIVEN("Two latches: a toggles, b stays 0; property = !b")
  {
    netlistt netlist;

    // Node 0: latch a (toggles)
    literalt a_current = netlist.new_register(bv_varidt{"a_current", 0});
    // Node 1: latch b (stays 0)
    literalt b_current = netlist.new_register(bv_varidt{"b_current", 0});

    // a's next = !a (toggle)
    literalt a_next = !a_current;
    // b's next = b (stays the same)
    literalt b_next = b_current;

    netlist.set_next(a_current, a_next);

    netlist.set_next(b_current, b_next);

    // Init: a=0, b=0
    netlist.initial.push_back(!a_current);
    netlist.initial.push_back(!b_current);

    // Property: !b (always true since b stays 0)
    literalt prop_lit = !b_current;

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 proves the property")
    {
      REQUIRE(solver.solve().outcome == ic3_resultt::outcomet::PROVED);
    }
  }
}

SCENARIO("ic3_solvert proves a property requiring inductive strengthening")
{
  GIVEN("A 2-bit counter that stays in {0,1,2}, property = counter != 3")
  {
    netlistt netlist;

    // Node 0: bit 0 of counter
    literalt b0 = netlist.new_register(bv_varidt{"b0", 0});
    // Node 1: bit 1 of counter
    literalt b1 = netlist.new_register(bv_varidt{"b1", 0});
    // Node 2: input (nondeterministic choice to increment or not)
    literalt inp = netlist.new_input();

    // Counter increments when inp=1, saturates at 2.
    // next_b0 = b0 XOR (inp AND !b1)
    //         = b0 XOR (inp AND !b1)
    // next_b1 = b1 XOR (b0 AND inp AND !b1)
    //
    // Simpler encoding: use AND gates in the AIG.
    // !b1
    literalt not_b1 = !b1;

    // inp AND !b1 (only increment if counter < 2, i.e. b1=0)
    literalt inc = netlist.land(inp, not_b1);

    // b0 XOR inc = (b0 AND !inc) OR (!b0 AND inc)
    //            = !( !(b0 AND !inc) AND !(!b0 AND inc) )
    //            -- build with AND nodes
    literalt b0_and_not_inc = netlist.land(b0, !inc);
    literalt not_b0_and_inc = netlist.land(!b0, inc);
    // XOR = !(!a AND !b) when a,b are the two AND terms... no.
    // XOR(a,b) = (a OR b) AND !(a AND b)
    // OR(a,b) = !(!a AND !b)
    literalt or_node = !netlist.land(!b0_and_not_inc, !not_b0_and_inc);
    // a AND b cannot both be true (they share b0/!b0), so XOR = OR here
    literalt next_b0 = or_node;

    // b0 AND inc (carry into bit 1)
    literalt carry = netlist.land(b0, inc);

    // b1 XOR carry
    literalt b1_and_not_carry = netlist.land(b1, !carry);
    literalt not_b1_and_carry = netlist.land(!b1, carry);
    literalt next_b1 = !netlist.land(!b1_and_not_carry, !not_b1_and_carry);

    netlist.set_next(b0, next_b0);

    netlist.set_next(b1, next_b1);

    // Init: counter = 0
    netlist.initial.push_back(!b0);
    netlist.initial.push_back(!b1);

    // Property: counter != 3, i.e., !(b0 AND b1) = !b0 OR !b1 = NAND
    literalt prop_lit = !netlist.land(b0, b1);

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 proves the property (requires inductive strengthening)")
    {
      REQUIRE(solver.solve().outcome == ic3_resultt::outcomet::PROVED);
    }
  }
}

SCENARIO("ic3_solvert reports the length of a deeper counterexample")
{
  GIVEN("A 2-bit counter that increments every cycle, property = counter != 3")
  {
    netlistt netlist;

    // Node 0: bit 0 of counter
    literalt b0 = netlist.new_register(bv_varidt{"b0", 0});
    // Node 1: bit 1 of counter
    literalt b1 = netlist.new_register(bv_varidt{"b1", 0});

    // The counter increments unconditionally:
    // next_b0 = !b0
    literalt next_b0 = !b0;

    // next_b1 = b1 XOR b0, built with AND nodes
    literalt b1_and_not_b0 = netlist.land(b1, !b0);
    literalt not_b1_and_b0 = netlist.land(!b1, b0);
    literalt next_b1 = !netlist.land(!b1_and_not_b0, !not_b1_and_b0);

    netlist.set_next(b0, next_b0);

    netlist.set_next(b1, next_b1);

    // Init: counter = 0
    netlist.initial.push_back(!b0);
    netlist.initial.push_back(!b1);

    // Property: counter != 3, i.e., !(b0 AND b1)
    literalt prop_lit = !netlist.land(b0, b1);

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 refutes the property with a four-state counterexample")
    {
      // The system is deterministic with a unique initial state, so
      // the only counterexample is 0, 1, 2, 3: four states.
      auto result = solver.solve();
      REQUIRE(result.outcome == ic3_resultt::outcomet::REFUTED);
      REQUIRE(result.counterexample_length == 4);
    }
  }
}

SCENARIO("ic3_solvert gives the same verdicts after a query fallback")
{
  GIVEN("A conflict budget of 0, so that queries fall back at once")
  {
    literalt current{0, false};
    null_message_handlert mh;

    WHEN("a safe property is checked")
    {
      literalt prop_lit = !current;
      auto netlist = make_single_latch_netlist(current, !current, prop_lit);
      ic3_solvert solver(std::move(netlist), prop_lit, mh);
      solver.set_fallback_conflict_budget(0);

      THEN("it is still proved, and a fallback has happened")
      {
        REQUIRE(solver.solve().outcome == ic3_resultt::outcomet::PROVED);
        REQUIRE(solver.number_of_fallbacks() > 0);
      }
    }

    WHEN("a property violated after one step is checked")
    {
      literalt prop_lit = !current;
      auto netlist =
        make_single_latch_netlist(const_literal(true), !current, prop_lit);
      ic3_solvert solver(std::move(netlist), prop_lit, mh);
      solver.set_fallback_conflict_budget(0);

      THEN("it is still refuted with a two-state counterexample")
      {
        auto result = solver.solve();
        REQUIRE(result.outcome == ic3_resultt::outcomet::REFUTED);
        REQUIRE(result.counterexample_length == 2);
        REQUIRE(solver.number_of_fallbacks() > 0);
      }
    }
  }

  GIVEN("The default conflict budget")
  {
    literalt current{0, false};
    literalt prop_lit = !current;
    auto netlist = make_single_latch_netlist(current, !current, prop_lit);
    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("a small design needs no fallback")
    {
      REQUIRE(solver.solve().outcome == ic3_resultt::outcomet::PROVED);
      REQUIRE(solver.number_of_fallbacks() == 0);
    }
  }
}

/// Helper: a netlist with the latches a, x, y and z, which keep their
/// value, except that z becomes 1 when a is 0. The property is !z.
/// The initial states have z = 0, and \p initial is called to add
/// further initial-state constraints over a, x and y.
template <typename initialt>
static std::pair<netlistt, literalt> make_gate_initial_netlist(initialt initial)
{
  netlistt netlist;

  literalt a = netlist.new_register(bv_varidt{"a", 0});
  literalt x = netlist.new_register(bv_varidt{"x", 0});
  literalt y = netlist.new_register(bv_varidt{"y", 0});
  literalt z = netlist.new_register(bv_varidt{"z", 0});

  // next_z = z OR !a
  literalt next_z = !netlist.land(!z, a);

  netlist.set_next(a, a);
  netlist.set_next(x, x);
  netlist.set_next(y, y);
  netlist.set_next(z, next_z);

  netlist.initial.push_back(!z);
  initial(netlist, a, x, y);

  return {std::move(netlist), !z};
}

SCENARIO("ic3_solvert with initial states that are given by gates")
{
  // l1 OR l2 OR l3
  auto lor = [](netlistt &dest, literalt l1, literalt l2, literalt l3)
  { return !dest.land(dest.land(!l1, !l2), !l3); };

  GIVEN("Initial-state constraints that imply a, but not by propagation")
  {
    // The four clauses over x and y that remain when a is 0 are
    // unsatisfiable. No next-state function depends on x or y.
    auto [netlist, prop_lit] = make_gate_initial_netlist(
      [&lor](netlistt &dest, literalt a, literalt x, literalt y)
      {
        dest.initial.push_back(lor(dest, a, x, y));
        dest.initial.push_back(lor(dest, a, !x, y));
        dest.initial.push_back(lor(dest, a, x, !y));
        dest.initial.push_back(lor(dest, a, !x, !y));
      });

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 proves the property")
    {
      REQUIRE(solver.solve().outcome == ic3_resultt::outcomet::PROVED);
    }
  }

  GIVEN("Initial-state constraints that allow a = 0")
  {
    auto [netlist, prop_lit] = make_gate_initial_netlist(
      [&lor](netlistt &dest, literalt a, literalt x, literalt y)
      { dest.initial.push_back(lor(dest, a, x, y)); });

    null_message_handlert mh;
    ic3_solvert solver(std::move(netlist), prop_lit, mh);

    THEN("IC3 refutes the property with a two-state counterexample")
    {
      auto result = solver.solve();
      REQUIRE(result.outcome == ic3_resultt::outcomet::REFUTED);
      REQUIRE(result.counterexample_length == 2);
    }
  }
}
