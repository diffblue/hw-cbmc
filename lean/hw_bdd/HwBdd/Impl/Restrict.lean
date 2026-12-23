/-
Module: Implementation — `restrict_rec` (Coudert–Madre restrict)

    std::uint32_t hw_bdd_mgrt::restrict_rec(std::uint32_t f, std::uint32_t c)
    {
      if(c == 0 || (f >> 1) == 0)
        return f;
      if(c == 1)
        return f; // no care states; any result is fine
      if(f == c)
        return 0;
      if(f == (c ^ 1))
        return 1;

      std::uint32_t lf = top_level(f), lc = top_level(c);

      if(lc < lf)
      {
        // c's top variable does not occur in f: quantify it from c
        std::uint32_t c0, c1;
        COFACTORS(c, lc, c0, c1);
        std::uint32_t c_or = and_rec(c0 ^ 1, c1 ^ 1) ^ 1;
        return restrict_rec(f, c_or);
      }

      std::uint32_t result;
      if(cache_lookup(OP_RESTRICT, f, c, 0, result))
        return result;

      std::uint32_t var = level_var[lf];
      std::uint32_t f0, f1, c0, c1;
      COFACTORS(f, lf, f0, f1);
      COFACTORS(c, lf, c0, c1);

      if(c0 == 1)
        result = restrict_rec(f1, c1);
      else if(c1 == 1)
        result = restrict_rec(f0, c0);
      else
      {
        std::uint32_t r1 = restrict_rec(f1, c1);
        std::uint32_t r0 = restrict_rec(f0, c0);
        result = mk(var, r0, r1);
      }

      cache_insert(OP_RESTRICT, f, c, 0, result);
      return result;
    }

    hw_bdd_mgrt::restrict_care(f, c)  ==  restrict_rec(f.e, c.e)

Termination is lexicographic: the size of `f` decreases in the cofactor
calls; in the `lc < lf` call `f` is unchanged, and the distance from the top
level of `c` down to `lf` decreases, because `c_or` does not depend on the
variable at level `lc` or any above it.  That last fact holds only if
`and_rec` returns a correct result, which depends on the computed table.
With a corrupted table the C++ could recurse forever.  So the model guards
that call with the condition `lc < top_level(c_or)` and returns `f` if it
fails.  `Proof/Restrict.lean` shows that the guard always holds, for
well-formed arguments and a correct table; the guard and the two
terminal-level fallbacks are the only lines without a C++ counterpart.
-/

import HwBdd.Impl.Apply

namespace HwBdd

set_option linter.unusedVariables false

variable {C : Type}

/-- The termination measure of the `lc < lf` recursion. -/
def gap : Option Nat → Option Nat → Nat
  | some a, some b => a - b
  | _, _ => 0

/-- `hw_bdd_mgrt::restrict_rec`. -/
def restrictRec (M : Mgr C) (cc : C) (f c : Edge) : Edge × C :=
  if c = Edge.tt ∨ f.isTerm then (f, cc)
  else if c = Edge.ff then (f, cc)
  else if f = c then (Edge.tt, cc)
  else if f = c.neg then (Edge.ff, cc)
  else
    match hf : top M.O f, hc : top M.O c with
    | some lf, some lc =>
      if hlt : lc < lf then
        let cp := cof M.O (some lc) c
        let q := andRec M cc cp.1.neg cp.2.neg
        let cor := q.1.neg
        if hg : lvLt (some lc) (top M.O cor) = true then restrictRec M q.2 f cor
        else (f, q.2)
      else
        let k : Key := ⟨.restrict, f, c, Edge.tt⟩
        match M.K.lookup cc k with
        | some r => (r, cc)
        | none =>
          let fc := cof M.O (some lf) f
          let ccf := cof M.O (some lf) c
          if ccf.1 = Edge.ff then
            let q := restrictRec M cc fc.2 ccf.2
            (q.1, M.K.insert q.2 k q.1)
          else if ccf.2 = Edge.ff then
            let q := restrictRec M cc fc.1 ccf.1
            (q.1, M.K.insert q.2 k q.1)
          else
            let q1 := restrictRec M cc fc.2 ccf.2
            let q0 := restrictRec M q1.2 fc.1 ccf.1
            let r := mk (M.O.var lf) q0.1 q1.1
            (r, M.K.insert q0.2 k r)
    | _, _ => (f, cc)
termination_by (f.size, gap (top M.O f) (top M.O c))
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; have := cof_size_lt M.O lf f hf; omega)
    | (apply Prod.Lex.right
       rw [hf, hc]
       cases h : top M.O (andRec M cc (cof M.O (some lc) c).1.neg
         (cof M.O (some lc) c).2.neg).1.neg with
       | none => simp [gap]; omega
       | some k => rw [h] at hg; simp [gap, lvLt] at hg ⊢; omega)

/-- `hw_bdd_mgrt::restrict_care`. -/
def bddRestrict (M : Mgr C) (cc : C) (f c : Edge) : Edge × C := restrictRec M cc f c

end HwBdd
