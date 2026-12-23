/-
Module: Implementation — `and_rec`, `xor_rec`, `ite_rec`

Each recursive operation takes the computed table as a state `c : C` and
returns the result edge together with the new table, so that entries
inserted by one recursive call are visible to the next, as in the C++.  A
lookup that hits returns the stored entry; one that misses computes the
result and inserts it.

`and_rec`:

    std::uint32_t hw_bdd_mgrt::and_rec(std::uint32_t f, std::uint32_t g)
    {
      if(f == g)
        return f;
      if(f == (g ^ 1))
        return 1;
      if(f == 0)
        return g;
      if(g == 0)
        return f;
      if(f == 1 || g == 1)
        return 1;

      if(f > g)
        std::swap(f, g);

      std::uint32_t result;
      if(cache_lookup(OP_AND, f, g, 0, result))
        return result;

      std::uint32_t lf = top_level(f), lg = top_level(g);
      std::uint32_t l = std::min(lf, lg);
      std::uint32_t var = level_var[l];
      std::uint32_t f0, f1, g0, g1;
      COFACTORS(f, l, f0, f1);
      COFACTORS(g, l, g0, g1);

      std::uint32_t r1 = and_rec(f1, g1);
      std::uint32_t r0 = and_rec(f0, g0);
      result = mk(var, r0, r1);

      cache_insert(OP_AND, f, g, 0, result);
      return result;
    }

`xor_rec`:

    std::uint32_t hw_bdd_mgrt::xor_rec(std::uint32_t f, std::uint32_t g)
    {
      if(f == g)
        return 1;
      if(f == (g ^ 1))
        return 0;
      if(f == 1)
        return g;
      if(g == 1)
        return f;
      if(f == 0)
        return g ^ 1;
      if(g == 0)
        return f ^ 1;

      std::uint32_t complement = (f ^ g) & 1;
      f &= ~1u;
      g &= ~1u;
      if(f > g)
        std::swap(f, g);

      std::uint32_t result;
      if(cache_lookup(OP_XOR, f, g, 0, result))
        return result ^ complement;

      std::uint32_t lf = top_level(f), lg = top_level(g);
      std::uint32_t l = std::min(lf, lg);
      std::uint32_t var = level_var[l];
      std::uint32_t f0, f1, g0, g1;
      COFACTORS(f, l, f0, f1);
      COFACTORS(g, l, g0, g1);

      std::uint32_t r1 = xor_rec(f1, g1);
      std::uint32_t r0 = xor_rec(f0, g0);
      result = mk(var, r0, r1);

      cache_insert(OP_XOR, f, g, 0, result);
      return result ^ complement;
    }

`ite_rec`:

    std::uint32_t
    hw_bdd_mgrt::ite_rec(std::uint32_t f, std::uint32_t g, std::uint32_t h)
    {
      // terminal cases
      if(f == 0)
        return g;
      if(f == 1)
        return h;
      if(g == f)
        g = 0;
      else if(g == (f ^ 1))
        g = 1;
      if(h == f)
        h = 1;
      else if(h == (f ^ 1))
        h = 0;
      if(g == h)
        return g;
      if(g == 0 && h == 1)
        return f;
      if(g == 1 && h == 0)
        return f ^ 1;
      if(g == 0)
        return and_rec(f ^ 1, h ^ 1) ^ 1; // f | h
      if(g == 1)
        return and_rec(f ^ 1, h); // !f & h
      if(h == 1)
        return and_rec(f, g);
      if(h == 0)
        return and_rec(f, g ^ 1) ^ 1; // !f | g
      if(g == (h ^ 1))
        return xor_rec(f, h);

      // normalise: f regular, g regular
      if(f & 1)
      {
        f ^= 1;
        std::swap(g, h);
      }
      std::uint32_t complement = 0;
      if(g & 1)
      {
        g ^= 1;
        h ^= 1;
        complement = 1;
      }

      std::uint32_t result;
      if(cache_lookup(OP_ITE, f, g, h, result))
        return result ^ complement;

      std::uint32_t l = std::min(top_level(f), std::min(top_level(g), top_level(h)));
      std::uint32_t var = level_var[l];
      std::uint32_t f0, f1, g0, g1, h0, h1;
      COFACTORS(f, l, f0, f1);
      COFACTORS(g, l, g0, g1);
      COFACTORS(h, l, h0, h1);

      std::uint32_t r1 = ite_rec(f1, g1, h1);
      std::uint32_t r0 = ite_rec(f0, g0, h0);
      result = mk(var, r0, r1);

      cache_insert(OP_ITE, f, g, h, result);
      return result ^ complement;
    }

The public operations (`operator!`, `operator&`, `operator|`,
`operator^`, `operator==`, `ite`) are at the end; `maintenance()` is not
modelled (it runs garbage collection and reordering *between* operations,
see `Impl/Reorder.lean`).

Modelling device: in the C++, `l` is never the terminal level, because the
terminal cases have returned before.  The model matches on `l` and returns
an arbitrary value if it is the terminal level; `Proof/Apply.lean` shows
that this branch is never taken, and Lean needs it for the termination
proof (one of the arguments has its top node at level `l`, so its
cofactors are smaller).
-/

import HwBdd.Impl.Mgr

namespace HwBdd

set_option linter.unusedVariables false

variable {C : Type}

/-- `hw_bdd_mgrt::and_rec`. -/
def andRec (M : Mgr C) (c : C) (f g : Edge) : Edge × C :=
  if f = g then (f, c)
  else if f = g.neg then (Edge.ff, c)
  else if f = Edge.tt then (g, c)
  else if g = Edge.tt then (f, c)
  else if f = Edge.ff ∨ g = Edge.ff then (Edge.ff, c)
  else
    let p := order2 M.gt f g
    let k : Key := ⟨.conj, p.1, p.2, Edge.tt⟩
    match M.K.lookup c k with
    | some r => (r, c)
    | none =>
      match hl : lvMin (top M.O p.1) (top M.O p.2) with
      | none => (Edge.ff, c)
      | some l =>
        let fc := cof M.O (some l) p.1
        let gc := cof M.O (some l) p.2
        let q1 := andRec M c fc.2 gc.2
        let q0 := andRec M q1.2 fc.1 gc.1
        let r := mk (M.O.var l) q0.1 q1.1
        (r, M.K.insert q0.2 k r)
termination_by f.size + g.size
decreasing_by
  all_goals
    have h1 := cof_dec2 M.O (order2 M.gt f g).1 (order2 M.gt f g).2 _ hl
    have h2 := order2_size M.gt f g
    omega

/-- `hw_bdd_mgrt::xor_rec`. -/
def xorRec (M : Mgr C) (c : C) (f g : Edge) : Edge × C :=
  if f = g then (Edge.ff, c)
  else if f = g.neg then (Edge.tt, c)
  else if f = Edge.ff then (g, c)
  else if g = Edge.ff then (f, c)
  else if f = Edge.tt then (g.neg, c)
  else if g = Edge.tt then (f.neg, c)
  else
    let cpl := f.compl ^^ g.compl
    let p := order2 M.gt f.reg g.reg
    let k : Key := ⟨.xor, p.1, p.2, Edge.tt⟩
    match M.K.lookup c k with
    | some r => (r.cx cpl, c)
    | none =>
      match hl : lvMin (top M.O p.1) (top M.O p.2) with
      | none => (Edge.ff, c)
      | some l =>
        let fc := cof M.O (some l) p.1
        let gc := cof M.O (some l) p.2
        let q1 := xorRec M c fc.2 gc.2
        let q0 := xorRec M q1.2 fc.1 gc.1
        let r := mk (M.O.var l) q0.1 q1.1
        (r.cx cpl, M.K.insert q0.2 k r)
termination_by f.size + g.size
decreasing_by
  all_goals
    have h1 := cof_dec2 M.O (order2 M.gt f.reg g.reg).1
      (order2 M.gt f.reg g.reg).2 _ hl
    have h2 := order2_size M.gt f.reg g.reg
    have h3 := Edge.size_reg f
    have h4 := Edge.size_reg g
    omega

/-- `if(g == f) g = 0; else if(g == (f ^ 1)) g = 1;` -/
def iteG (f g : Edge) : Edge :=
  if g = f then Edge.tt else if g = f.neg then Edge.ff else g

/-- `if(h == f) h = 1; else if(h == (f ^ 1)) h = 0;` -/
def iteH (f h : Edge) : Edge :=
  if h = f then Edge.ff else if h = f.neg then Edge.tt else h

/-- The normalisation `f` regular, `g` regular, as `(f, g, h, complement)`. -/
def iteNorm (f g h : Edge) : Edge × Edge × Edge × Bool :=
  let fgh := if f.compl then (f.neg, h, g) else (f, g, h)
  if fgh.2.1.compl then (fgh.1, fgh.2.1.neg, fgh.2.2.neg, true)
  else (fgh.1, fgh.2.1, fgh.2.2, false)

theorem iteG_size (f g : Edge) : (iteG f g).size ≤ g.size := by
  unfold iteG; have := Edge.size_pos g
  split
  · simp [Edge.tt, Edge.size]; omega
  · split
    · simp [Edge.ff, Edge.size]; omega
    · exact Nat.le_refl _

theorem iteH_size (f h : Edge) : (iteH f h).size ≤ h.size := by
  unfold iteH; have := Edge.size_pos h
  split
  · simp [Edge.ff, Edge.size]; omega
  · split
    · simp [Edge.tt, Edge.size]; omega
    · exact Nat.le_refl _

theorem iteNorm_size (f g h : Edge) :
    (iteNorm f g h).1.size + (iteNorm f g h).2.1.size +
      (iteNorm f g h).2.2.1.size = f.size + g.size + h.size := by
  unfold iteNorm
  cases f.compl <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    split <;> simp only [Edge.size_neg] <;> omega

/-- `hw_bdd_mgrt::ite_rec`. -/
def iteRec (M : Mgr C) (c : C) (f g0 h0 : Edge) : Edge × C :=
  if f = Edge.tt then (g0, c)
  else if f = Edge.ff then (h0, c)
  else
    let g := iteG f g0
    let h := iteH f h0
    if g = h then (g, c)
    else if g = Edge.tt ∧ h = Edge.ff then (f, c)
    else if g = Edge.ff ∧ h = Edge.tt then (f.neg, c)
    else if g = Edge.tt then
      let q := andRec M c f.neg h.neg
      (q.1.neg, q.2)
    else if g = Edge.ff then andRec M c f.neg h
    else if h = Edge.ff then andRec M c f g
    else if h = Edge.tt then
      let q := andRec M c f g.neg
      (q.1.neg, q.2)
    else if g = h.neg then xorRec M c f h
    else
      let n := iteNorm f g h
      let k : Key := ⟨.ite, n.1, n.2.1, n.2.2.1⟩
      match M.K.lookup c k with
      | some r => (r.cx n.2.2.2, c)
      | none =>
        match hl : lvMin (top M.O n.1) (lvMin (top M.O n.2.1) (top M.O n.2.2.1))
        with
        | none => (Edge.ff, c)
        | some l =>
          let fc := cof M.O (some l) n.1
          let gc := cof M.O (some l) n.2.1
          let hc := cof M.O (some l) n.2.2.1
          let q1 := iteRec M c fc.2 gc.2 hc.2
          let q0 := iteRec M q1.2 fc.1 gc.1 hc.1
          let r := mk (M.O.var l) q0.1 q1.1
          (r.cx n.2.2.2, M.K.insert q0.2 k r)
termination_by f.size + g0.size + h0.size
decreasing_by
  all_goals
    have h1 := cof_dec3 M.O (iteNorm f (iteG f g0) (iteH f h0)).1
      (iteNorm f (iteG f g0) (iteH f h0)).2.1
      (iteNorm f (iteG f g0) (iteH f h0)).2.2.1 _ hl
    have h2 := iteNorm_size f (iteG f g0) (iteH f h0)
    have h3 := iteG_size f g0
    have h4 := iteH_size f h0
    omega

/-! The public operations, on edges.  `maintenance()` is not modelled. -/

/-- `hw_bddt::operator!`: `e ^ 1`. -/
def bddNot (e : Edge) : Edge := e.neg

/-- `hw_bddt::operator&`. -/
def bddAnd (M : Mgr C) (c : C) (f g : Edge) : Edge × C := andRec M c f g

/-- `hw_bddt::operator|`: `and_rec(e ^ 1, other.e ^ 1) ^ 1`. -/
def bddOr (M : Mgr C) (c : C) (f g : Edge) : Edge × C :=
  let q := andRec M c f.neg g.neg
  (q.1.neg, q.2)

/-- `hw_bddt::operator^`. -/
def bddXor (M : Mgr C) (c : C) (f g : Edge) : Edge × C := xorRec M c f g

/-- `hw_bddt::operator==`: `xor_rec(e, other.e) ^ 1`. -/
def bddEquiv (M : Mgr C) (c : C) (f g : Edge) : Edge × C :=
  let q := xorRec M c f g
  (q.1.neg, q.2)

/-- `hw_bdd_mgrt::ite`. -/
def bddIte (M : Mgr C) (c : C) (f g h : Edge) : Edge × C := iteRec M c f g h

/-- `hw_bdd_mgrt::var_bdd`: `mk(var, 1, 0)`. -/
def varBdd (v : Nat) : Edge := mk v Edge.ff Edge.tt

end HwBdd
