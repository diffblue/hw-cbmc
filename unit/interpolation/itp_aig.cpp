/*******************************************************************\

Module: Interpolant AIG Unit Tests

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <interpolation/itp_aig.h>
#include <solvers/sat/satcheck.h>
#include <testing-utils/use_catch.h>

#include <map>

SCENARIO("itp_aigt simplifies and hashes")
{
  itp_aigt aig;
  auto a = aig.leaf(10), b = aig.leaf(20);

  REQUIRE(aig.leaf(10) == a);
  REQUIRE(aig.land(a, itp_aigt::const_true) == a);
  REQUIRE(aig.land(a, itp_aigt::const_false) == itp_aigt::const_false);
  REQUIRE(aig.land(a, a) == a);
  REQUIRE(aig.land(a, itp_aigt::neg(a)) == itp_aigt::const_false);
  REQUIRE(aig.lor(a, itp_aigt::neg(a)) == itp_aigt::const_true);
  REQUIRE(aig.land(a, b) == aig.land(b, a));
  REQUIRE(aig.cone_size(aig.lor(a, b)) == 1);
}

SCENARIO("itp_aigt evaluates, copies and encodes")
{
  itp_aigt aig;
  auto a = aig.leaf(1), b = aig.leaf(2), c = aig.leaf(3);
  // (a ∧ b) ∨ ¬c
  auto f = aig.lor(aig.land(a, b), itp_aigt::neg(c));

  itp_aigt copy;
  auto g = copy.copy(aig, f, [&copy](unsigned id) { return copy.leaf(id); });

  for(unsigned v = 0; v < 8; v++)
  {
    auto value = [v](unsigned id) { return ((v >> (id - 1)) & 1) != 0; };
    bool expected = (value(1) && value(2)) || !value(3);
    REQUIRE(aig.evaluate(f, value) == expected);
    REQUIRE(copy.evaluate(g, value) == expected);

    // the encoding agrees with the evaluation
    null_message_handlert message_handler;
    satcheckt solver{message_handler};
    std::map<unsigned, literalt> leaves;
    for(unsigned id = 1; id <= 3; id++)
    {
      leaves[id] = solver.new_variable();
      solver.l_set_to(leaves[id], value(id));
    }
    auto l = aig.encode(f, solver, [&](unsigned id) { return leaves.at(id); });
    solver.l_set_to(l, !expected);
    REQUIRE(solver.prop_solve() == propt::resultt::P_UNSATISFIABLE);
  }
}
