/*******************************************************************\

Module: Unit Tests for the Domain-Restricting SAT Solver of IC3

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <ic3/ic3_domain_sat.h>
#include <testing-utils/use_catch.h>

/// The gates 3 = 1 & 2 and 5 = 3 & 4 over the leaves 1, 2, 4, 6, with
/// their Tseitin clauses.
static std::shared_ptr<ic3_gatest> two_gates(std::list<bvt> &clauses)
{
  auto gate = [&clauses](unsigned o, unsigned a, unsigned b)
  {
    literalt O(o, false), A(a, false), B(b, false);
    clauses.push_back({!O, A});
    clauses.push_back({!O, B});
    clauses.push_back({O, !A, !B});
  };
  gate(3, 1, 2);
  gate(5, 3, 4);

  std::vector<std::pair<literalt, literalt>> fanin(7);
  std::vector<bool> has_fanin(7, false);
  fanin[3] = {literalt(1, false), literalt(2, false)};
  fanin[5] = {literalt(3, false), literalt(4, false)};
  has_fanin[3] = has_fanin[5] = true;

  auto gates = std::make_shared<ic3_gatest>();
  std::vector<bool> is_gate_clause;
  gates->analyze(7, clauses, fanin, has_fanin, is_gate_clause);
  for(bool b : is_gate_clause)
    REQUIRE(b);
  return gates;
}

static std::unique_ptr<ic3_satt> make_solver()
{
  std::list<bvt> clauses;
  auto gates = two_gates(clauses);
  REQUIRE(gates->is_gate(3));
  REQUIRE(gates->is_gate(5));
  REQUIRE(!gates->is_gate(4));
  auto S = new_ic3_domain_sat(gates);
  S->set_no_variables(7);
  for(const auto &c : clauses)
    S->add_gate_clause(c);
  return S;
}

TEST_CASE("ic3_gatest rejects an incomplete gate", "[core][ic3]")
{
  std::list<bvt> clauses = {
    {literalt(3, true), literalt(1, false)},
    {literalt(3, true), literalt(2, false)}};
  std::vector<std::pair<literalt, literalt>> fanin(4);
  std::vector<bool> has_fanin(4, false);
  fanin[3] = {literalt(1, false), literalt(2, false)};
  has_fanin[3] = true;
  ic3_gatest gates;
  std::vector<bool> is_gate_clause;
  gates.analyze(4, clauses, fanin, has_fanin, is_gate_clause);
  REQUIRE(!gates.is_gate(3));
  REQUIRE(!is_gate_clause[0]);
  REQUIRE(!is_gate_clause[1]);
}

TEST_CASE("ic3_domain_satt restricts the model to the domain", "[core][ic3]")
{
  auto S = make_solver();
  // assume the gate 3: its cone is 1, 2, 3; gate 5 and leaf 4 are outside
  REQUIRE(S->solve({literalt(3, false)}) == ic3_satt::resultt::SAT);
  REQUIRE(S->model_value(literalt(3, false)).is_true());
  REQUIRE(S->model_value(literalt(1, false)).is_true());
  REQUIRE(S->model_value(literalt(2, false)).is_true());
  REQUIRE(S->model_value(literalt(4, false)).is_unknown());
  REQUIRE(S->model_value(literalt(5, false)).is_unknown());

  // a leaf assumption outside the domain takes the assumed value
  REQUIRE(
    S->solve({literalt(3, false), literalt(6, true)}) ==
    ic3_satt::resultt::SAT);
  REQUIRE(S->model_value(literalt(6, false)).is_false());
}

TEST_CASE("ic3_domain_satt: permanent clauses join the domain", "[core][ic3]")
{
  auto S = make_solver();
  // !5 is a permanent clause: the cone of 5 is in every domain
  S->add_clause({literalt(5, true)});
  REQUIRE(
    S->solve({literalt(3, false), literalt(4, false)}) ==
    ic3_satt::resultt::UNSAT);
  REQUIRE(S->failed(literalt(3, false)));
  REQUIRE(S->failed(literalt(4, false)));
}

TEST_CASE(
  "ic3_domain_satt: the conflict of complementary assumptions has both",
  "[core][ic3]")
{
  auto S = make_solver();
  S->add_clause({literalt(1, false), literalt(4, false)});
  REQUIRE(
    S->solve({literalt(1, true), literalt(1, false)}) ==
    ic3_satt::resultt::UNSAT);
  REQUIRE(S->failed(literalt(1, true)));
  REQUIRE(S->failed(literalt(1, false)));
}

TEST_CASE("ic3_domain_satt: temporary clauses", "[core][ic3]")
{
  auto S = make_solver();
  // ¬1 ∨ ¬2 under an activation literal contradicts the gate 3
  literalt act =
    S->add_temporary_clause({literalt(1, true), literalt(2, true)});
  REQUIRE(S->solve({act, literalt(3, false)}) == ic3_satt::resultt::UNSAT);
  REQUIRE(S->failed(act));
  REQUIRE(S->failed(literalt(3, false)));
  // without it, the query is satisfiable
  REQUIRE(S->solve({literalt(3, false)}) == ic3_satt::resultt::SAT);
  S->release_temporary(act);
  REQUIRE(S->solve({literalt(3, false)}) == ic3_satt::resultt::SAT);
  // the activation variable is reused
  literalt act2 = S->add_temporary_clause({literalt(1, true)});
  REQUIRE(act2 == act);
  REQUIRE(S->solve({act2, literalt(5, false)}) == ic3_satt::resultt::UNSAT);
  S->release_temporary(act2);
  REQUIRE(S->solve({literalt(5, false)}) == ic3_satt::resultt::SAT);
  REQUIRE(S->model_value(literalt(4, false)).is_true());
}
