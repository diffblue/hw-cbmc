/-
Module: Proof — `rename_rec`

`renameRec_correct`: for a well-formed `f` and a correct computed table,
`rename_rec(f, id)` returns a well-formed edge denoting `f` with each
variable `v` replaced by `rename_maps[id][v]`, and the table stays correct.

The header of `hw_bdd_mgrt::register_rename` asks that the map be injective
on the support of `f`.  The theorem needs no such hypothesis: when the new
variable is not above both renamed children, `rename_rec` falls back to
`ite_rec`, which is correct for any map.  Injectivity, and more generally a
map that preserves the order, only make the `mk` branch the common case.
-/

import HwBdd.Proof.Apply
import HwBdd.Impl.Rename

namespace HwBdd

open Edge

variable {C : Type}

/-- The last line of `rename_rec`: complement the result, and insert the
uncomplemented result. -/
theorem OpOK.finish_cx {M : Mgr C} (hT : M.K.Transparent) {G F : BoolFun} {k : Key}
    {p : Edge × C} (b : Bool) (h : OpOK M G p) (hF : ∀ a, F a = (b ^^ G a))
    (hk : ∀ r, WF M.O r → (∀ a, r.eval a = G a) → EntryOK M.O M.maps k r) :
    OpOK M F (p.1.cx b, M.K.insert p.2 k p.1) :=
  ⟨h.1.cx b, fun a => by rw [eval_cx, h.2.1 a, hF a],
    CacheInv.insert hT h.2.2 (hk _ h.1 h.2.1)⟩

theorem renameRec_correct (M : Mgr C) (hT : M.K.Transparent) (id : Nat) :
    ∀ (f : Edge) (c : C), WF M.O f → CacheInv M.O M.maps M.K c →
    OpOK M (renameFn (M.maps id) f.eval) (renameRec M id c f)
  | .term b, c, _, hc => ⟨trivial, fun _ => rfl, hc⟩
  | .node b v lo hi, c, wf, hc => by
    have wreg : WF M.O (.node false v lo hi) := wf
    have ereg : ∀ a, renameFn (M.maps id) (Edge.node b v lo hi).eval a =
        (b ^^ renameFn (M.maps id) (Edge.node false v lo hi).eval a) := by
      intro a; simp [renameFn, eval]
    have enode : ∀ a, renameFn (M.maps id) (Edge.node false v lo hi).eval a =
        (if a (M.maps id v) then renameFn (M.maps id) hi.eval a
          else renameFn (M.maps id) lo.eval a) := by
      intro a; simp [renameFn, eval]
    simp only [renameRec]
    split
    · rename_i r hr
      obtain ⟨w, e⟩ := hc _ _ hr wreg
      exact ⟨w.cx b, fun a => by rw [eval_cx, e a, ereg a], hc⟩
    · obtain ⟨w1, e1, c1⟩ := renameRec_correct M hT id hi c wf.2.1 hc
      obtain ⟨w0, e0, c0⟩ := renameRec_correct M hT id lo _ wf.1 c1
      refine OpOK.finish_cx hT b (G := renameFn (M.maps id) (Edge.node false v lo hi).eval)
        ?_ ereg (fun r wr er => fun _ => ⟨wr, er⟩)
      refine OpOK.congr ?_ (fun a => (enode a).symm)
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        exact ⟨mk_wf w0 w1 hcond.1 hcond.2, fun a => by rw [mk_eval, e0, e1], c0⟩
      · obtain ⟨wv, ev⟩ := varBdd_correct M.O (M.maps id v)
        exact (iteRec_correct M hT wv w1 w0 c0).congr fun a => by
          rw [ev, e1, e0]

/-- **`rename`**. -/
theorem bddRename_correct (M : Mgr C) (hT : M.K.Transparent) {c : C} {f : Edge}
    (id : Nat) (wf : WF M.O f) (hc : CacheInv M.O M.maps M.K c) :
    OpOK M (renameFn (M.maps id) f.eval) (bddRename M c f id) :=
  renameRec_correct M hT id f c wf hc

end HwBdd
