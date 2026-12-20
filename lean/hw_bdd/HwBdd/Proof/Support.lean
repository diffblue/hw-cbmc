/-
Module: Proof — `support`, `one_sat`

* `support_exact`: for a well-formed edge, a variable is in `support(f)`
  iff `f` depends on it.  This discharges assumption M3 of
  `lean/bdd_engine` (a variable absent from `support` cannot influence the
  BDD) for this package.
* `oneSat_correct`: for a well-formed `f`, `one_sat` returns `true` iff `f`
  is satisfiable; it then writes each variable at most once, and every
  assignment that extends what it writes satisfies `f`.
-/

import HwBdd.Proof.Canon
import HwBdd.Impl.Support

namespace HwBdd

open Edge

/-- **`support`** is exact. -/
theorem support_correct {O : Order} {f : Edge} (w : WF O f) (v : Nat) :
    v ∈ support f ↔ ¬ Indep f.eval v :=
  support_exact w v

theorem oneSatLoop_spec {O : Order} : ∀ (n : Nat) (e : Edge), e.size < n → WF O e →
    e ≠ Edge.ff →
    (oneSatLoop e).2 = Edge.tt ∧
    (∀ m, lvLt (some m) (top O e) = true → ∀ p ∈ (oneSatLoop e).1, m < O.lv p.1) ∧
    ((oneSatLoop e).1.map Prod.fst).Nodup ∧
    ∀ a, (∀ p ∈ (oneSatLoop e).1, a p.1 = p.2) → e.eval a = true
  | 0, _, hs, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, .term c, _, _, hne => by
    cases c
    · simp [oneSatLoop, Edge.tt, eval]
    · exact absurd rfl hne
  | n + 1, .node c v lo hi, hs, w, _ => by
    obtain ⟨wl, wh, _, hlh, ll, lh⟩ := w
    rw [oneSatLoop]
    simp only [size] at hs
    split
    · rename_i hh
      obtain ⟨t, lt, nd, sat⟩ := oneSatLoop_spec n (hi.cx c) (by rw [size_cx]; omega)
        (wh.cx c) hh
      rw [top_cx] at lt
      refine ⟨t, fun m hm p hp => ?_, ?_, fun a ha => ?_⟩
      · simp only [List.mem_cons] at hp
        have hmv : m < O.lv v := lvLt_some_some.1 hm
        rcases hp with e | e
        · subst e; exact hmv
        · exact Nat.lt_trans hmv (lt _ lh p e)
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, nd⟩
        obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
        have := lt _ lh p hp; rw [e] at this; omega
      · have hv := ha (v, true) (List.mem_cons_self ..)
        have := sat a (fun p hp => ha p (List.mem_cons_of_mem _ hp))
        simp only at hv
        simp only [eval, hv, ite_true]
        rw [eval_cx] at this; exact this
    · rename_i hh
      have hl : lo.cx c ≠ Edge.ff := by
        intro e; apply hlh; apply cx_inj (b := c)
        rw [e]; exact (Classical.not_not.1 hh).symm
      obtain ⟨t, lt, nd, sat⟩ := oneSatLoop_spec n (lo.cx c) (by rw [size_cx]; omega)
        (wl.cx c) hl
      rw [top_cx] at lt
      refine ⟨t, fun m hm p hp => ?_, ?_, fun a ha => ?_⟩
      · simp only [List.mem_cons] at hp
        have hmv : m < O.lv v := lvLt_some_some.1 hm
        rcases hp with e | e
        · subst e; exact hmv
        · exact Nat.lt_trans hmv (lt _ ll p e)
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, nd⟩
        obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
        have := lt _ ll p hp; rw [e] at this; omega
      · have hv := ha (v, false) (List.mem_cons_self ..)
        have := sat a (fun p hp => ha p (List.mem_cons_of_mem _ hp))
        simp only at hv
        simp only [eval, hv, Bool.false_eq_true, ite_false]
        rw [eval_cx] at this; exact this

/-- **`one_sat`**: returns `true` iff `f` is satisfiable; then the
variables written are distinct, and every assignment extending them
satisfies `f`. -/
theorem oneSat_correct {O : Order} {f : Edge} (w : WF O f) :
    ((oneSat f).1 = true ↔ ∃ a, f.eval a = true) ∧
    ((oneSat f).2.map Prod.fst).Nodup ∧
    ∀ a, (∀ p ∈ (oneSat f).2, a p.1 = p.2) → (oneSat f).1 = true → f.eval a = true := by
  unfold oneSat
  split
  · rename_i h; subst h
    refine ⟨⟨fun h => (by cases h), fun ⟨a, ha⟩ => (by cases ha)⟩, List.nodup_nil, ?_⟩
    intro _ _ h; cases h
  · rename_i h
    obtain ⟨t, _, nd, sat⟩ := oneSatLoop_spec (O := O) _ f (Nat.lt_succ_self _) w h
    refine ⟨⟨fun _ => ?_, fun _ => by simp [t]⟩, nd, fun a ha _ => sat a ha⟩
    apply Classical.byContradiction
    intro hn
    apply h
    exact (eq_ff_iff w).2 fun a => by
      cases hfa : f.eval a
      · rfl
      · exact absurd ⟨a, hfa⟩ hn
