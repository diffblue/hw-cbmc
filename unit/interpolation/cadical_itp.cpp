/*******************************************************************\

Module: Craig Interpolation with CaDiCaL Unit Tests

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#ifdef HAVE_CADICAL

#  include <interpolation/cadical_itp.h>
#  include <solvers/sat/satcheck.h>
#  include <testing-utils/use_catch.h>

#  include <random>

namespace
{
using clausest = std::vector<std::vector<int>>;

/// A ∧ B, with variables 1..n; variable 0 is unused.
struct problemt
{
  std::size_t n;
  clausest A, B;
};

/// Random 3-CNF: A over the variables [1, b_end), B over [a_end, n].
/// The variables in [a_end, b_end) may be shared.
problemt random_problem(
  std::mt19937 &rng,
  std::size_t n,
  std::size_t a_end,
  std::size_t b_end,
  std::size_t clauses_per_side)
{
  problemt problem{n, {}, {}};

  auto random_clause = [&rng](std::size_t from, std::size_t to)
  {
    std::uniform_int_distribution<std::size_t> var(from, to);
    std::bernoulli_distribution sign(0.5);
    std::vector<int> clause;
    for(int i = 0; i < 3; i++)
    {
      int v = static_cast<int>(var(rng));
      clause.push_back(sign(rng) ? v : -v);
    }
    return clause;
  };

  for(std::size_t i = 0; i < clauses_per_side; i++)
  {
    problem.A.push_back(random_clause(1, b_end - 1));
    problem.B.push_back(random_clause(a_end, n));
  }

  return problem;
}

literalt to_literal(int lit)
{
  return literalt(lit < 0 ? -lit : lit, lit < 0);
}

void add_clauses(cnft &solver, const clausest &clauses)
{
  for(const auto &clause : clauses)
  {
    bvt bv;
    for(auto lit : clause)
      bv.push_back(to_literal(lit));
    solver.lcnf(bv);
  }
}

struct interpolantt
{
  itp_aigt aig;
  itp_aigt::litt itp;
};

/// Solves A ∧ B; returns the interpolant if unsatisfiable.
std::optional<interpolantt> interpolate(const problemt &problem)
{
  null_message_handlert message_handler;
  cadical_itpt solver{message_handler};
  solver.new_variables(problem.n);

  solver.set_partition(cadical_itpt::partitiont::A);
  add_clauses(solver, problem.A);
  solver.set_partition(cadical_itpt::partitiont::B);
  add_clauses(solver, problem.B);

  if(solver.prop_solve() == propt::resultt::P_SATISFIABLE)
    return {};

  interpolantt result;
  result.itp = solver.interpolant(result.aig);

  // the leaves are shared variables
  for(std::size_t n = 0; n < result.aig.number_of_nodes(); n++)
    if(result.aig.is_leaf(n))
      REQUIRE(solver.is_shared(result.aig.leaf_id(n)));

  return result;
}

/// Is clauses ∧ (I = value) unsatisfiable?
bool unsat_with(
  const problemt &problem,
  const clausest &clauses,
  const interpolantt &interpolant,
  bool value)
{
  null_message_handlert message_handler;
  satcheckt solver{message_handler};
  solver.new_variables(problem.n);
  add_clauses(solver, clauses);
  auto l = interpolant.aig.encode(
    interpolant.itp, solver, [](unsigned var) { return literalt(var, false); });
  solver.l_set_to(l, value);
  return solver.prop_solve() == propt::resultt::P_UNSATISFIABLE;
}

void check_interpolant(const problemt &problem, const interpolantt &itp)
{
  // A ⇒ I
  REQUIRE(unsat_with(problem, problem.A, itp, false));
  // I ∧ B is unsatisfiable
  REQUIRE(unsat_with(problem, problem.B, itp, true));
}
} // namespace

SCENARIO("cadical_itpt computes a simple interpolant")
{
  // A = x ∧ (¬x ∨ y), B = ¬y ∧ (y ∨ z): the interpolant is y
  problemt problem{3, {{1}, {-1, 2}}, {{-2}, {2, 3}}};
  auto itp = interpolate(problem);
  REQUIRE(itp.has_value());
  check_interpolant(problem, *itp);

  for(bool y : {false, true})
  {
    REQUIRE(
      itp->aig.evaluate(
        itp->itp, [y](unsigned var) { return var == 2 && y; }) == y);
  }
}

SCENARIO("cadical_itpt handles trivial partitions")
{
  GIVEN("A unsatisfiable on its own")
  {
    problemt problem{2, {{1}, {-1}}, {{2}}};
    auto itp = interpolate(problem);
    REQUIRE(itp.has_value());
    REQUIRE(itp->itp == itp_aigt::const_false);
  }

  GIVEN("B unsatisfiable on its own")
  {
    problemt problem{2, {{1}}, {{2}, {-2}}};
    auto itp = interpolate(problem);
    REQUIRE(itp.has_value());
    REQUIRE(itp->itp == itp_aigt::const_true);
  }

  GIVEN("an empty clause in A")
  {
    problemt problem{2, {{}}, {{2}}};
    auto itp = interpolate(problem);
    REQUIRE(itp.has_value());
    REQUIRE(itp->itp == itp_aigt::const_false);
  }
}

SCENARIO("cadical_itpt computes interpolants of small random problems")
{
  std::mt19937 rng{1};
  std::size_t unsat = 0, non_constant = 0;

  for(int i = 0; i < 2000; i++)
  {
    // A over 1..6, B over 4..10, 4..6 shared
    auto problem = random_problem(rng, 10, 4, 7, 16);
    auto itp = interpolate(problem);
    if(itp.has_value())
    {
      unsat++;
      if(!itp_aigt::is_constant(itp->itp))
        non_constant++;
      check_interpolant(problem, *itp);
    }
  }

  // make sure that the test is not vacuous
  REQUIRE(unsat >= 200);
  REQUIRE(non_constant >= 100);
}

SCENARIO("cadical_itpt computes interpolants of larger random problems")
{
  // These are big enough for CaDiCaL to simplify, e.g., with variable
  // elimination and vivification.
  std::mt19937 rng{2};
  std::size_t unsat = 0, non_constant = 0;

  for(int i = 0; i < 20; i++)
  {
    // A over 1..119, B over 80..200, 80..119 shared
    auto problem = random_problem(rng, 200, 80, 120, 520);
    auto itp = interpolate(problem);
    if(itp.has_value())
    {
      unsat++;
      if(!itp_aigt::is_constant(itp->itp))
        non_constant++;
      check_interpolant(problem, *itp);
    }
  }

  REQUIRE(unsat >= 5);
  REQUIRE(non_constant >= 5);
}

#endif // HAVE_CADICAL
