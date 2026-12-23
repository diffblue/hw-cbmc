/-
Module: Implementation — `exists_rec`, `and_exists_rec`, `cube`

`exists_rec`:

    std::uint32_t hw_bdd_mgrt::exists_rec(std::uint32_t f, std::uint32_t cube)
    {
      if((f >> 1) == 0 || cube == 0)
        return f;

      std::uint32_t lf = top_level(f);

      // skip the quantified variables above the top of f
      while(cube != 0 && top_level(cube) < lf)
        cube = nodes[cube >> 1].high;

      if(cube == 0)
        return f;

      std::uint32_t result;
      if(cache_lookup(OP_EXISTS, f, cube, 0, result))
        return result;

      std::uint32_t var = level_var[lf];
      std::uint32_t f0, f1;
      COFACTORS(f, lf, f0, f1);

      if(top_level(cube) == lf)
      {
        std::uint32_t rest = nodes[cube >> 1].high;
        std::uint32_t r0 = exists_rec(f0, rest);
        if(r0 == 0)
          result = 0;
        else
        {
          std::uint32_t r1 = exists_rec(f1, rest);
          result = and_rec(r0 ^ 1, r1 ^ 1) ^ 1;
        }
      }
      else
      {
        std::uint32_t r1 = exists_rec(f1, cube);
        std::uint32_t r0 = exists_rec(f0, cube);
        result = mk(var, r0, r1);
      }

      cache_insert(OP_EXISTS, f, cube, 0, result);
      return result;
    }

`and_exists_rec`:

    std::uint32_t hw_bdd_mgrt::and_exists_rec(
      std::uint32_t f,
      std::uint32_t g,
      std::uint32_t cube)
    {
      if(f == 1 || g == 1 || f == (g ^ 1))
        return 1;
      if(f == 0 && g == 0)
        return 0;
      if(cube == 0)
        return and_rec(f, g);
      if(f == 0)
        return exists_rec(g, cube);
      if(g == 0 || f == g)
        return exists_rec(f, cube);

      std::uint32_t l = std::min(top_level(f), top_level(g));

      while(cube != 0 && top_level(cube) < l)
        cube = nodes[cube >> 1].high;

      if(cube == 0)
        return and_rec(f, g);

      if(f > g)
        std::swap(f, g);

      std::uint32_t result;
      if(cache_lookup(OP_AND_EXISTS, f, g, cube, result))
        return result;

      std::uint32_t var = level_var[l];
      std::uint32_t f0, f1, g0, g1;
      COFACTORS(f, l, f0, f1);
      COFACTORS(g, l, g0, g1);

      if(top_level(cube) == l)
      {
        std::uint32_t rest = nodes[cube >> 1].high;
        std::uint32_t r0 = and_exists_rec(f0, g0, rest);
        if(r0 == 0)
          result = 0;
        else
        {
          std::uint32_t r1 = and_exists_rec(f1, g1, rest);
          result = and_rec(r0 ^ 1, r1 ^ 1) ^ 1;
        }
      }
      else
      {
        std::uint32_t r1 = and_exists_rec(f1, g1, cube);
        std::uint32_t r0 = and_exists_rec(f0, g0, cube);
        result = mk(var, r0, r1);
      }

      cache_insert(OP_AND_EXISTS, f, g, cube, result);
      return result;
    }

`cube`, `exists`, `forall`, `and_exists`:

    hw_bddt hw_bdd_mgrt::cube(const std::vector<unsigned> &vars)
    {
      maintenance();
      // build bottom-up, in the order of the levels
      std::vector<unsigned> sorted = vars;
      std::sort(
        sorted.begin(),
        sorted.end(),
        [this](unsigned a, unsigned b) { return var_level[a] > var_level[b]; });
      sorted.erase(std::unique(sorted.begin(), sorted.end()), sorted.end());
      std::uint32_t result = 0;
      for(auto v : sorted)
        result = mk(v, 1, result);
      return hw_bddt(this, result);
    }

    hw_bddt hw_bdd_mgrt::forall(const hw_bddt &f, const hw_bddt &cube)
    {
      maintenance();
      return hw_bddt(this, exists_rec(f.e ^ 1, cube.e) ^ 1);
    }

The sort and `std::unique` are not modelled: `cubeOf` takes the sorted,
duplicate-free list (decreasing levels) and models the loop.
-/

import HwBdd.Impl.Apply

namespace HwBdd

set_option linter.unusedVariables false

variable {C : Type}

/-- `while(cube != 0 && top_level(cube) < lf) cube = nodes[cube >> 1].high;` -/
def skipCube (O : Order) (lf : Option Nat) : Edge → Edge
  | .term c => .term c
  | .node c v lo hi =>
    if lvLt (some (O.lv v)) lf then skipCube O lf hi else .node c v lo hi

/-- `hw_bdd_mgrt::exists_rec`. -/
def existsRec (M : Mgr C) (c : C) (f cube0 : Edge) : Edge × C :=
  if f.isTerm ∨ cube0 = Edge.tt then (f, c)
  else
    let cube := skipCube M.O (top M.O f) cube0
    if cube = Edge.tt then (f, c)
    else
      let k : Key := ⟨.exist, f, cube, Edge.tt⟩
      match M.K.lookup c k with
      | some r => (r, c)
      | none =>
        match hl : top M.O f with
        | none => (f, c)
        | some l =>
          let fc := cof M.O (some l) f
          if top M.O cube = some l then
            let rest := cube.hiF
            let q0 := existsRec M c fc.1 rest
            if q0.1 = Edge.tt then (Edge.tt, M.K.insert q0.2 k Edge.tt)
            else
              let q1 := existsRec M q0.2 fc.2 rest
              let q := andRec M q1.2 q0.1.neg q1.1.neg
              (q.1.neg, M.K.insert q.2 k q.1.neg)
          else
            let q1 := existsRec M c fc.2 cube
            let q0 := existsRec M q1.2 fc.1 cube
            let r := mk (M.O.var l) q0.1 q1.1
            (r, M.K.insert q0.2 k r)
termination_by f.size
decreasing_by
  all_goals
    have := cof_size_lt M.O l f hl
    omega

/-- `hw_bdd_mgrt::and_exists_rec`. -/
def andExistsRec (M : Mgr C) (c : C) (f g cube0 : Edge) : Edge × C :=
  if f = Edge.ff ∨ g = Edge.ff ∨ f = g.neg then (Edge.ff, c)
  else if f = Edge.tt ∧ g = Edge.tt then (Edge.tt, c)
  else if cube0 = Edge.tt then andRec M c f g
  else if f = Edge.tt then existsRec M c g cube0
  else if g = Edge.tt ∨ f = g then existsRec M c f cube0
  else
    let lv := lvMin (top M.O f) (top M.O g)
    let cube := skipCube M.O lv cube0
    if cube = Edge.tt then andRec M c f g
    else
      let p := order2 M.gt f g
      let k : Key := ⟨.andExist, p.1, p.2, cube⟩
      match M.K.lookup c k with
      | some r => (r, c)
      | none =>
        match hl : lvMin (top M.O p.1) (top M.O p.2) with
        | none => (f, c)
        | some l =>
          let fc := cof M.O (some l) p.1
          let gc := cof M.O (some l) p.2
          if top M.O cube = some l then
            let rest := cube.hiF
            let q0 := andExistsRec M c fc.1 gc.1 rest
            if q0.1 = Edge.tt then (Edge.tt, M.K.insert q0.2 k Edge.tt)
            else
              let q1 := andExistsRec M q0.2 fc.2 gc.2 rest
              let q := andRec M q1.2 q0.1.neg q1.1.neg
              (q.1.neg, M.K.insert q.2 k q.1.neg)
          else
            let q1 := andExistsRec M c fc.2 gc.2 cube
            let q0 := andExistsRec M q1.2 fc.1 gc.1 cube
            let r := mk (M.O.var l) q0.1 q1.1
            (r, M.K.insert q0.2 k r)
termination_by f.size + g.size
decreasing_by
  all_goals
    have h1 := cof_dec2 M.O (order2 M.gt f g).1 (order2 M.gt f g).2 _ hl
    have h2 := order2_size M.gt f g
    omega

/-- The loop of `hw_bdd_mgrt::cube`, on the sorted list (decreasing
levels, no duplicates): `result = mk(v, 1, result)`. -/
def cubeOf (vs : List Nat) : Edge :=
  vs.foldl (fun r v => mk v Edge.ff r) Edge.tt

/-- `hw_bdd_mgrt::exists`. -/
def bddExists (M : Mgr C) (c : C) (f cube : Edge) : Edge × C := existsRec M c f cube

/-- `hw_bdd_mgrt::forall`: `exists_rec(f.e ^ 1, cube.e) ^ 1`. -/
def bddForall (M : Mgr C) (c : C) (f cube : Edge) : Edge × C :=
  let q := existsRec M c f.neg cube
  (q.1.neg, q.2)

/-- `hw_bdd_mgrt::and_exists`. -/
def bddAndExists (M : Mgr C) (c : C) (f g cube : Edge) : Edge × C :=
  andExistsRec M c f g cube

end HwBdd
