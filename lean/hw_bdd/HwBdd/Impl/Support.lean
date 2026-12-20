/-
Module: Implementation — `support`, `one_sat`

`support`:

    std::vector<unsigned> hw_bdd_mgrt::support(const hw_bddt &f)
    {
      std::vector<char> visited(nodes.size(), 0);
      std::vector<char> in_support(labels.size(), 0);
      std::vector<std::uint32_t> stack;
      stack.push_back(f.e >> 1);
      while(!stack.empty())
      {
        std::uint32_t i = stack.back();
        stack.pop_back();
        if(i == 0 || visited[i])
          continue;
        visited[i] = 1;
        in_support[nodes[i].var] = 1;
        stack.push_back(nodes[i].low >> 1);
        stack.push_back(nodes[i].high >> 1);
      }
      ...
    }

The traversal visits every node reachable from `f` once (`visited`) and
records its variable; the result is the set of variables of the nodes of
`f`, which in the tree model is `Edge.vars` (as a set: the order and the
duplicates of the list do not matter).  The depth-first traversal itself is
not modelled.

`one_sat`:

    bool hw_bdd_mgrt::one_sat(
      const hw_bddt &f,
      std::map<unsigned, bool> &assignment)
    {
      if(f.is_false())
        return false;
      std::uint32_t e = f.e;
      while((e >> 1) != 0)
      {
        const nodet &n = nodes[e >> 1];
        std::uint32_t low = n.low ^ (e & 1), high = n.high ^ (e & 1);
        if(high != 1)
        {
          assignment[n.var] = true;
          e = high;
        }
        else
        {
          assignment[n.var] = false;
          e = low;
        }
      }
      return e == 0;
    }

The assignment is modelled as the list of the `(var, value)` pairs
written, in order.
-/

import HwBdd.Impl.Mgr

namespace HwBdd

/-- `hw_bdd_mgrt::support`, as a list whose elements are the support. -/
def support (f : Edge) : List Nat := f.vars

/-- The loop of `one_sat`: the pairs written, and the final edge. -/
def oneSatLoop : Edge → List (Nat × Bool) × Edge
  | .term c => ([], .term c)
  | .node c v lo hi =>
    if hi.cx c ≠ Edge.ff then
      let r := oneSatLoop (hi.cx c)
      ((v, true) :: r.1, r.2)
    else
      let r := oneSatLoop (lo.cx c)
      ((v, false) :: r.1, r.2)
termination_by e => e.size
decreasing_by
  all_goals simp only [Edge.size_cx, Edge.size]; omega

/-- `hw_bdd_mgrt::one_sat`: the return value and the pairs written. -/
def oneSat (f : Edge) : Bool × List (Nat × Bool) :=
  if f = Edge.ff then (false, [])
  else ((oneSatLoop f).2 = Edge.tt, (oneSatLoop f).1)

end HwBdd
