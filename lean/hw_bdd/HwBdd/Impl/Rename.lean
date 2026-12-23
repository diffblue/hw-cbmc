/-
Module: Implementation — `rename_rec`

    std::uint32_t hw_bdd_mgrt::rename_rec(std::uint32_t f, unsigned map_id)
    {
      if((f >> 1) == 0)
        return f;

      std::uint32_t complement = f & 1;
      f ^= complement;

      std::uint32_t op = OP_RENAME_BASE + map_id;
      std::uint32_t result;
      if(cache_lookup(op, f, 0, 0, result))
        return result ^ complement;

      const nodet &n = nodes[f >> 1];
      std::uint32_t var = n.var, low = n.low, high = n.high;
      std::uint32_t new_var = rename_maps[map_id][var];

      std::uint32_t r1 = rename_rec(high, map_id);
      std::uint32_t r0 = rename_rec(low, map_id);

      std::uint32_t new_level = var_level[new_var];
      if(new_level < top_level(r0) && new_level < top_level(r1))
        result = mk(new_var, r0, r1);
      else
        result = ite_rec(mk(new_var, 1, 0), r1, r0);

      cache_insert(op, f, 0, 0, result);
      return result ^ complement;
    }

`rename_maps[map_id][var]` is `M.maps map_id var`; `register_rename` is not
modelled beyond that (its `PRECONDITION` that the map covers every variable
makes `M.maps id` total).  The recursion is structural.
-/

import HwBdd.Impl.Apply

namespace HwBdd

variable {C : Type}

/-- `hw_bdd_mgrt::rename_rec`. -/
def renameRec (M : Mgr C) (id : Nat) : C → Edge → Edge × C
  | c, .term b => (.term b, c)
  | c, .node b v lo hi =>
    let k : Key := ⟨.rename id, .node false v lo hi, Edge.tt, Edge.tt⟩
    match M.K.lookup c k with
    | some r => (r.cx b, c)
    | none =>
      let nv := M.maps id v
      let q1 := renameRec M id c hi
      let q0 := renameRec M id q1.2 lo
      let nl := M.O.lv nv
      let p : Edge × C :=
        if lvLt (some nl) (top M.O q0.1) && lvLt (some nl) (top M.O q1.1) then
          (mk nv q0.1 q1.1, q0.2)
        else iteRec M q0.2 (mk nv Edge.ff Edge.tt) q1.1 q0.1
      (p.1.cx b, M.K.insert p.2 k p.1)

/-- `hw_bdd_mgrt::rename`. -/
def bddRename (M : Mgr C) (c : C) (f : Edge) (id : Nat) : Edge × C := renameRec M id c f

end HwBdd
