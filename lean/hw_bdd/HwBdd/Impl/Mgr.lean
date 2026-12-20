/-
Module: Implementation — the manager, `mk` and `COFACTORS`

The manager state that the recursive operations read is bundled as `Mgr`:
the variable order (`var_level`, `level_var`), the computed table, the
registered rename maps, and the outcome of comparing two edges as integers
(`f > g`), which only decides the order of the arguments of a commutative
operation and is left arbitrary.

`mk` models

    std::uint32_t
    hw_bdd_mgrt::mk(std::uint32_t var, std::uint32_t low, std::uint32_t high)
    {
      if(low == high)
        return low;

      // canonical form: the high edge is regular
      std::uint32_t complement = high & 1;
      low ^= complement;
      high ^= complement;

      subtablet &st = subtables[var];
      std::size_t h = hash_node(low, high, st.buckets.size() - 1);

      for(std::uint32_t i = st.buckets[h]; i != nil; i = nodes[i].next)
      {
        const nodet &n = nodes[i];
        if(n.low == low && n.high == high)
          return (i << 1) | complement;
      }

      std::uint32_t index = new_node();
      nodet &n = nodes[index];
      n.var = var;
      n.low = low;
      n.high = high;
      n.ref = 0;
      ref(low);
      ref(high);
      subtable_insert(var, index);

      return (index << 1) | complement;
    }

The unique-table search and the node allocation are not modelled: in the
tree model the node *is* its triple `(var, low, high)`, so "find the node
with this triple, or create it" is the constructor `Edge.node`.  That the C++
search returns the one existing node with that triple is assumption H.

`cof` models the macro

    #define COFACTORS(f, l, f0, f1)
      if(top_level(f) == (l))
      {
        const nodet &n_ = nodes[(f) >> 1];
        f0 = n_.low ^ ((f)&1);
        f1 = n_.high ^ ((f)&1);
      }
      else
      {
        f0 = f;
        f1 = f;
      }
-/

import HwBdd.Spec.Cache

namespace HwBdd

/-- The manager state read by the recursive operations. -/
structure Mgr (C : Type) where
  /-- `var_level` and `level_var` -/
  O : Order
  /-- the computed table -/
  K : CacheOps C
  /-- `f > g` on the edges as integers: arbitrary -/
  gt : Edge → Edge → Bool
  /-- `rename_maps[id][var]` -/
  maps : Nat → Nat → Nat

namespace Edge

/-- `(f >> 1) == 0`: the edge points to the terminal. -/
def isTerm : Edge → Bool
  | term _ => true
  | node _ _ _ _ => false

/-- `f & ~1u`: the regular edge to the same node. -/
def reg (e : Edge) : Edge := e.cx e.compl

/-- `nodes[e >> 1].high`: the high field of the node, without the
complement flag of the edge. -/
def hiF : Edge → Edge
  | term c => term c
  | node _ _ _ hi => hi

end Edge

/-- `if(f > g) std::swap(f, g);` -/
def order2 (gt : Edge → Edge → Bool) (f g : Edge) : Edge × Edge :=
  if gt f g then (g, f) else (f, g)

/-- `COFACTORS(f, l, f0, f1)`, returning `(f0, f1)`. -/
def cof (O : Order) (l : Option Nat) (f : Edge) : Edge × Edge :=
  if top O f = l then
    match f with
    | .term _ => (f, f)
    | .node c _ lo hi => (lo.cx c, hi.cx c)
  else (f, f)

/-- `hw_bdd_mgrt::mk`. -/
def mk (v : Nat) (lo hi : Edge) : Edge :=
  if lo = hi then lo
  else .node hi.compl v (lo.cx hi.compl) (hi.cx hi.compl)

/-! Size lemmas, used by the termination proofs of the recursive
operations (`decreasing_by`). -/

theorem Edge.size_cx (e : Edge) (b : Bool) : (e.cx b).size = e.size := by
  cases e <;> rfl

theorem Edge.size_neg (e : Edge) : e.neg.size = e.size := Edge.size_cx e true

theorem Edge.size_reg (e : Edge) : e.reg.size = e.size := Edge.size_cx _ _

theorem Edge.size_pos (e : Edge) : 0 < e.size := by
  cases e <;> simp [Edge.size]

theorem order2_size (gt : Edge → Edge → Bool) (f g : Edge) :
    (order2 gt f g).1.size + (order2 gt f g).2.size = f.size + g.size := by
  unfold order2; split <;> simp; omega

theorem cof_size_le (O : Order) (l : Option Nat) (f : Edge) :
    (cof O l f).1.size ≤ f.size ∧ (cof O l f).2.size ≤ f.size := by
  unfold cof
  split
  · cases f with
    | term _ => simp
    | node c v lo hi => simp [Edge.size_cx, Edge.size]; omega
  · simp

theorem cof_size_lt (O : Order) (n : Nat) (f : Edge) (h : top O f = some n) :
    (cof O (some n) f).1.size < f.size ∧ (cof O (some n) f).2.size < f.size := by
  cases f with
  | term _ => simp [top] at h
  | node c v lo hi => simp [cof, h, Edge.size_cx, Edge.size]; omega

theorem lvMin_some {a b : Option Nat} {n : Nat} (h : lvMin a b = some n) :
    a = some n ∨ b = some n := by
  cases a with
  | none => exact Or.inr h
  | some x =>
    cases b with
    | none => exact Or.inl h
    | some y =>
      simp only [lvMin, Option.some.injEq] at h
      subst h
      by_cases hxy : x ≤ y
      · left; simp [hxy]
      · right; simp [Nat.min_def, hxy]

theorem cof_dec2 (O : Order) (a b : Edge) (n : Nat)
    (h : lvMin (top O a) (top O b) = some n) :
    (cof O (some n) a).1.size + (cof O (some n) b).1.size < a.size + b.size ∧
    (cof O (some n) a).2.size + (cof O (some n) b).2.size < a.size + b.size := by
  have la := cof_size_le O (some n) a
  have lb := cof_size_le O (some n) b
  rcases lvMin_some h with h | h
  · have := cof_size_lt O n a h; omega
  · have := cof_size_lt O n b h; omega

theorem cof_dec3 (O : Order) (a b c : Edge) (n : Nat)
    (h : lvMin (top O a) (lvMin (top O b) (top O c)) = some n) :
    (cof O (some n) a).1.size + (cof O (some n) b).1.size +
        (cof O (some n) c).1.size < a.size + b.size + c.size ∧
    (cof O (some n) a).2.size + (cof O (some n) b).2.size +
        (cof O (some n) c).2.size < a.size + b.size + c.size := by
  have la := cof_size_le O (some n) a
  have lb := cof_size_le O (some n) b
  have lc := cof_size_le O (some n) c
  rcases lvMin_some h with h | h
  · have := cof_size_lt O n a h; omega
  · rcases lvMin_some h with h | h
    · have := cof_size_lt O n b h; omega
    · have := cof_size_lt O n c h; omega

end HwBdd
