/*******************************************************************\

Module: Word-Level Instantiation Unit Tests

Author: Abhinandan Pal

\*******************************************************************/

#include <util/bitvector_types.h>
#include <util/std_expr.h>

#include <testing-utils/use_catch.h>
#include <trans-word-level/instantiate_word_level.h>

#include <unordered_set>
#include <vector>

/// the number of distinct nodes of \p root, counting a node that several
/// operands share once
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

SCENARIO("instantiate keeps shared subterms shared")
{
  GIVEN("an expression in which each subterm is both operands of the next")
  {
    // e_0 = a + next(b), e_{k+1} = e_k + e_k: one new node per level, but
    // 2^depth paths to a
    const std::size_t depth = 16;
    const unsignedbv_typet type{8};
    exprt expr =
      plus_exprt{symbol_exprt{"a", type}, exprt{ID_next_symbol, type}};
    expr.operands()[1].set(ID_identifier, "b");
    exprt expected =
      plus_exprt{symbol_exprt{"a@3", type}, symbol_exprt{"b@4", type}};
    for(std::size_t k = 0; k < depth; k++)
    {
      expr = plus_exprt{expr, expr};
      expected = plus_exprt{expected, expected};
    }
    REQUIRE(distinct_nodes(expr) == depth + 3);

    THEN("the instance has as many nodes, and refers to time frames 3 and 4")
    {
      auto instance = instantiate(expr, 3, 5);
      REQUIRE(distinct_nodes(instance) == depth + 3);
      REQUIRE(instance == expected);
    }
  }
}
