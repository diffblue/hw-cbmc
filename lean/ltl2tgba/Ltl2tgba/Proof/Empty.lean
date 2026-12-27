/-
Module: Proofs — emptiness of the product of two automata

`isEmpty_sound`: when `isEmpty A B limit` holds, no word is accepted by
both `A` and `B`.  Only `check` matters (`check_sound`).  Given accepting
runs of both automata on one word, the pair of their states is listed in
the certificate at every position, by induction, since every enabled
product edge from a listed pair leads to a listed pair.  The component
numbers along the run never increase, so they settle (`Acc.settle`);
from then on every product edge carries no mark of the missing set of
the final component, which contradicts the acceptance of the run of `A`
or of `B`, whichever owns that set.  `isEmpty_sound_hoa` states the same
for the printed HOA automata of `Spec/Omega.lean`.
-/

import Std.Data.HashMap.Lemmas
import Ltl2tgba.Impl.Empty
import Ltl2tgba.Proof.Acc
import Ltl2tgba.Proof.Bdd
import Ltl2tgba.Proof.Post

namespace Ltl2tgba
namespace Empty

theorem foldl_insert_mem : ∀ (L : List ((Nat × Nat) × Nat)) (m : Std.HashMap (Nat × Nat) Nat)
    (x : Nat × Nat) (k : Nat),
    (L.foldl (fun m x => m.insert x.1 x.2) m)[x]? = some k → m[x]? = some k ∨ (x, k) ∈ L
  | [], _, _, _, h => Or.inl h
  | y :: ys, m, x, k, h => by
      rcases foldl_insert_mem ys (m.insert y.1 y.2) x k h with h1 | h1
      · rw [Std.HashMap.getElem?_insert] at h1
        split at h1
        · rename_i hy
          have hy : y.1 = x := by simpa using hy
          cases h1
          right; rw [← hy]; exact List.mem_cons_self ..
        · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- Every entry of the table comes from the certificate. -/
theorem table_mem (L : List ((Nat × Nat) × Nat)) (x : Nat × Nat) (k : Nat)
    (h : (table L)[x]? = some k) : (x, k) ∈ L := by
  rcases foldl_insert_mem L {} x k h with h1 | h1
  · simp at h1
  · exact h1

/-- One step of a pair of runs from a listed pair. -/
theorem check_step (A B : GAut) (c : Cert) (h : check A B c = true) (p q k : Nat)
    (hk : (table c.cls)[(p, q)]? = some k) (ea eb : IEdge) (hea : ea ∈ A.out p)
    (heb : eb ∈ B.out q) (v : Nat → Bool) (hva : ea.label.eval v = true)
    (hvb : eb.label.eval v = true) :
    ∃ k', (table c.cls)[(ea.dst, eb.dst)]? = some k' ∧
      (k' < k ∨ (k' = k ∧ missOk A B (c.miss.getD k 0) p q ea eb = true)) := by
  unfold check at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have he := h.2 ((p, q), k) (table_mem _ _ _ hk) ea hea eb heb
  unfold edgeOk at he
  simp only [Bool.or_eq_true, beq_iff_eq] at he
  rcases he with hff | he
  · have := Bdd.eval_and v ea.label eb.label
    rw [hff, hva, hvb] at this
    simp [Bdd.eval] at this
  · split at he
    · cases he
    · rename_i k' hk'
      refine ⟨k', hk', ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at he
      exact he

/-- The certificate check is sound. -/
theorem check_sound (A B : GAut) (c : Cert) (h : check A B c = true) (w : IWord) :
    A.Accepts w → B.Accepts w → False := by
  rintro ⟨qa, ea, ⟨ha0, har⟩, hacA⟩ ⟨qb, eb, ⟨hb0, hbr⟩, hacB⟩
  have hstart : ((table c.cls)[(A.start, B.start)]?).isSome = true := by
    unfold check at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  have hstep : ∀ i k, (table c.cls)[(qa i, qb i)]? = some k →
      ∃ k', (table c.cls)[(qa (i + 1), qb (i + 1))]? = some k' ∧
        (k' < k ∨ (k' = k ∧ missOk A B (c.miss.getD k 0) (qa i) (qb i) (ea i) (eb i) = true)) := by
    intro i k hk
    have := check_step A B c h (qa i) (qb i) k hk (ea i) (eb i) (har i).1 (hbr i).1 (w i)
      (har i).2.2 (hbr i).2.2
    rw [(har i).2.1, (hbr i).2.1] at this
    exact this
  have hall : ∀ i, ∃ k, (table c.cls)[(qa i, qb i)]? = some k := by
    intro i
    induction i with
    | zero => rw [ha0, hb0]; exact Option.isSome_iff_exists.mp hstart
    | succ i ih =>
        obtain ⟨k, hk⟩ := ih
        obtain ⟨k', hk', _⟩ := hstep i k hk
        exact ⟨k', hk'⟩
  let cl : Nat → Nat := fun i => ((table c.cls)[(qa i, qb i)]?).getD 0
  have hcl : ∀ i, (table c.cls)[(qa i, qb i)]? = some (cl i) := by
    intro i
    obtain ⟨k, hk⟩ := hall i
    simp only [cl, hk, Option.getD_some]
  have hstep' : ∀ i, cl (i + 1) < cl i ∨
      (cl (i + 1) = cl i ∧ missOk A B (c.miss.getD (cl i) 0) (qa i) (qb i) (ea i) (eb i) = true) := by
    intro i
    obtain ⟨k', hk', hr⟩ := hstep i (cl i) (hcl i)
    rw [hcl (i + 1)] at hk'
    cases hk'
    exact hr
  have hmono : ∀ i, cl (i + 1) ≤ cl i := by
    intro i
    rcases hstep' i with h1 | h1
    · omega
    · omega
  obtain ⟨N, hN⟩ := Acc.settle cl hmono
  have hmiss : ∀ i, N ≤ i →
      missOk A B (c.miss.getD (cl N) 0) (qa i) (qb i) (ea i) (eb i) = true := by
    intro i hi
    have h1 := hN i hi
    have h2 := hN (i + 1) (by omega)
    rcases hstep' i with h3 | h3
    · omega
    · rw [← h1]; exact h3.2
  generalize hj : c.miss.getD (cl N) 0 = j at hmiss
  by_cases hjA : j < A.numSets
  · obtain ⟨m, hm, hmk⟩ := hacA j hjA N
    have := hmiss m hm
    unfold missOk at this
    simp only [hjA, ite_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases hmk with hmk | hmk
    · have : (ea m).marks.contains j = true := by simpa using hmk
      simp_all
    · have : (A.marksOf (qa m)).contains j = true := by simpa using hmk
      simp_all
  · have h0 := hmiss N (Nat.le_refl _)
    unfold missOk at h0
    simp only [hjA, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h0
    obtain ⟨m, hm, hmk⟩ := hacB (j - A.numSets) h0.1.1 N
    have := hmiss m hm
    unfold missOk at this
    simp only [hjA, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases hmk with hmk | hmk
    · have : (eb m).marks.contains (j - A.numSets) = true := by simpa using hmk
      simp_all
    · have : (B.marksOf (qb m)).contains (j - A.numSets) = true := by simpa using hmk
      simp_all

/-- When `isEmpty` holds, no word is accepted by both automata. -/
theorem isEmpty_sound (A B : GAut) (limit : Nat) (h : isEmpty A B limit = true) (w : IWord) :
    A.Accepts w → B.Accepts w → False := by
  unfold isEmpty at h
  split at h
  · exact check_sound A B _ h w
  · cases h

/-- The same for the HOA automata (`Spec/Omega.lean`) that `toAut` prints,
over the propositions `aps`. -/
theorem isEmpty_sound_hoa (aps : List String) (A B : GAut) (limit : Nat)
    (h : isEmpty A B limit = true) (w : Word) :
    (toAut aps A).Accepts w → (toAut aps B).Accepts w → False := by
  rw [toAut_accepts, toAut_accepts]
  exact isEmpty_sound A B limit h _

end Empty
end Ltl2tgba
