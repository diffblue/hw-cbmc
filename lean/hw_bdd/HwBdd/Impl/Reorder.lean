/-
Module: Implementation — reordering: `swap_levels`, `swap_groups`

`swap_levels`:

    void hw_bdd_mgrt::swap_levels(std::uint32_t l)
    {
      std::uint32_t x = level_var[l], y = level_var[l + 1];

      // the x-nodes that have a y-child need to be rewritten
      std::vector<std::uint32_t> rewrite;
      {
        subtablet &st = subtables[x];
        for(auto &head : st.buckets)
        {
          std::uint32_t *p = &head;
          while(*p != nil)
          {
            std::uint32_t i = *p;
            nodet &n = nodes[i];
            bool low_y = (n.low >> 1) != 0 && nodes[n.low >> 1].var == y;
            bool high_y = (n.high >> 1) != 0 && nodes[n.high >> 1].var == y;
            if(low_y || high_y)
            {
              *p = n.next; // unlink
              st.count--;
              rewrite.push_back(i);
            }
            else
              p = &n.next;
          }
        }
      }

      // swap the levels
      var_level[x] = l + 1;
      var_level[y] = l;
      level_var[l] = y;
      level_var[l + 1] = x;

      for(auto i : rewrite)
      {
        std::uint32_t F0 = nodes[i].low, F1 = nodes[i].high;
        std::uint32_t f00, f01, f10, f11;

        auto cof = [this, y](std::uint32_t f, std::uint32_t &c0, std::uint32_t &c1)
        {
          if((f >> 1) != 0 && nodes[f >> 1].var == y)
          {
            c0 = nodes[f >> 1].low ^ (f & 1);
            c1 = nodes[f >> 1].high ^ (f & 1);
          }
          else
            c0 = c1 = f;
        };

        cof(F0, f00, f01);
        cof(F1, f10, f11);

        std::uint32_t A = mk(x, f00, f10);
        ref(A);
        std::uint32_t B = mk(x, f01, f11);
        ref(B);
        INVARIANT((B & 1) == 0, "high edge stays regular in a swap");

        nodet &n = nodes[i];
        n.var = y;
        n.low = A;
        n.high = B;
        subtable_insert(y, i);

        deref_rec(F0);
        deref_rec(F1);
      }
    }

The model is a function on trees, `swapNode x y`: an `x`-node with a
`y`-child becomes the `y`-node with children `A` and `B`; every other node
keeps its variable, and its children are the (possibly rewritten) nodes
they were.  This is the effect of the in-place rewrite on *every* edge in
the manager, live or not: since a node is rewritten in place, all edges to
it, from parents and from `hw_bddt` handles alike, see the new content with
unchanged complement flag.  The new `y`-node keeps the node index, so the
complement flag `c` of an edge to it is untouched.  `deref_rec(F0)`,
`deref_rec(F1)` and the unique-table bookkeeping are not modelled: they free
nodes that are no longer referenced, which is sound by assumption G of the
README (a live node is never freed).

`Order.swap l` is the new `var_level`/`level_var`.

`swap_groups`:

    void hw_bdd_mgrt::swap_groups(std::uint32_t l)
    {
      // the group starting at level l, and the group after it
      std::uint32_t g1 = group_first[level_var[l]];
      std::uint32_t size1 = group_size[g1];
      std::uint32_t g2 = group_first[level_var[l + size1]];
      std::uint32_t size2 = group_size[g2];

      // move each variable of the second group up through the first
      for(std::uint32_t k = 0; k < size2; k++)
        for(std::uint32_t j = 0; j < size1; j++)
          swap_levels(l + size1 + k - j - 1);
    }

`swapGroupsSeq l size1 size2` is the sequence of levels passed to
`swap_levels`.  `sift_group` and `reorder` call `swap_groups` at group
boundaries, and nothing else that changes the order or the nodes; which
calls they make is a heuristic (sizes, `sift_max_growth_numerator`) that is
not modelled: the theorems hold for every sequence of swaps.
-/

import HwBdd.Impl.Mgr

namespace HwBdd

/-- The `cof` lambda of `swap_levels`: the cofactors with respect to `y`
if the edge points to a `y`-node, else the edge twice. -/
def ycof (y : Nat) : Edge → Edge × Edge
  | .term c => (.term c, .term c)
  | .node c v lo hi => if v = y then (lo.cx c, hi.cx c) else (.node c v lo hi, .node c v lo hi)

/-- `(f >> 1) != 0 && nodes[f >> 1].var == y` -/
def isYNode (y : Nat) : Edge → Bool
  | .term _ => false
  | .node _ v _ _ => v == y

/-- The effect of `swap_levels` on the node an edge points to, and on all
nodes below it. -/
def swapNode (x y : Nat) : Edge → Edge
  | .term c => .term c
  | .node c v lo hi =>
    if v = x ∧ (isYNode y lo || isYNode y hi) then
      let f0 := ycof y lo
      let f1 := ycof y hi
      .node c y (mk x f0.1 f1.1) (mk x f0.2 f1.2)
    else .node c v (swapNode x y lo) (swapNode x y hi)

/-- The variable order after `swap_levels(l)`. -/
def Order.swap (O : Order) (l : Nat) : Order where
  lv v := if v = O.var l then l + 1 else if v = O.var (l + 1) then l else O.lv v
  var n := if n = l then O.var (l + 1) else if n = l + 1 then O.var l else O.var n
  var_lv v := by
    have hne : O.var (l + 1) ≠ O.var l := fun e => by
      have := congrArg O.lv e; rw [O.lv_var, O.lv_var] at this; omega
    by_cases hx : v = O.var l
    · simp [hx]
    · by_cases hy : v = O.var (l + 1)
      · subst hy; simp [hne]
      · have h1 : O.lv v ≠ l := fun e => hx (by rw [← e, O.var_lv])
        have h2 : O.lv v ≠ l + 1 := fun e => hy (by rw [← e, O.var_lv])
        simp [hx, hy, h1, h2, O.var_lv]
  lv_var n := by
    by_cases h1 : n = l
    · subst h1
      have : O.var (n + 1) ≠ O.var n := fun e => by
        have := congrArg O.lv e; rw [O.lv_var, O.lv_var] at this; omega
      simp [this]
    · by_cases h2 : n = l + 1
      · subst h2; simp
      · have h3 : O.var n ≠ O.var l := fun e => by
          have := congrArg O.lv e; rw [O.lv_var, O.lv_var] at this; exact h1 this
        have h4 : O.var n ≠ O.var (l + 1) := fun e => by
          have := congrArg O.lv e; rw [O.lv_var, O.lv_var] at this; exact h2 this
        simp [h1, h2, h3, h4, O.lv_var]

/-- `swap_levels(l)`, on an edge. -/
def swapLevel (O : Order) (l : Nat) (e : Edge) : Edge :=
  swapNode (O.var l) (O.var (l + 1)) e

/-- A sequence of `swap_levels` calls: the order and the edge after them. -/
def swapSeq : Order → List Nat → Edge → Order × Edge
  | O, [], e => (O, e)
  | O, l :: ls, e => swapSeq (O.swap l) ls (swapLevel O l e)

/-- The levels `swap_groups(l)` passes to `swap_levels`. -/
def swapGroupsSeq (l size1 size2 : Nat) : List Nat :=
  (List.range size2).flatMap fun k =>
    (List.range size1).map fun j => l + size1 + k - j - 1

end HwBdd
