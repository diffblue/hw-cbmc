/-
Module: The two views are dual

Author: generated for diffblue/hw-cbmc, src/temporal-logic/rewrite_abort.cpp

`rewrite_abort` handles `reject_on` by negating:

    // reject_on(b) φ is ¬accept_on(b) ¬φ, 1800-2017 16.12.14
    return not_exprt{abort_rec(
      property_nnf(not_exprt{abort_expr.property()}), abort_expr.condition())};

For that to compute `reject_on` as `Spec.lean` defines it, negating the weak
view of the negated operand has to be the strong view of the operand.  That is
the theorem below, and it is where 1800-2017 F.3.4.3.7 -- "reject_on(b) P is
not accept_on(b) not P" -- becomes precise: the two are related by negation,
but only once the negation has been pushed into the atoms *and* the view has
been flipped.  Negating the weak view of `¬φ` without flipping the view would
be a different property.

Taking a path with nothing truncated recovers the ordinary fact that
`Formula.neg` is negation; that is `sat_neg` at the end.
-/

import RewriteAbort.Correctness

attribute [local instance] Classical.propDecidable

namespace RewriteAbort

variable {S : Type}

/-- **The strong view is the negation of the weak view of the negation.** -/
theorem satT_false_iff (ρ : Nat → Option S) (φ : Formula S) (i : Nat) :
    satT False ρ φ i ↔ ¬ satT True ρ φ.neg i := by
  induction φ generalizing i with
  | atom p =>
      cases hρ : ρ i with
      | none => simp [satT, Formula.neg, hρ]
      | some s =>
          simp only [satT, Formula.neg, hρ]
          exact Decidable.not_not.symm
  | and φ ψ ihφ ihψ =>
      simp only [satT, Formula.neg]
      constructor
      · intro hand hor
        rcases hor with h | h
        · exact (ihφ i).mp hand.1 h
        · exact (ihψ i).mp hand.2 h
      · intro h
        exact ⟨(ihφ i).mpr (fun hx => h (Or.inl hx)),
          (ihψ i).mpr (fun hx => h (Or.inr hx))⟩
  | or φ ψ ihφ ihψ =>
      simp only [satT, Formula.neg]
      constructor
      · intro hor hand
        rcases hor with h | h
        · exact (ihφ i).mp h hand.1
        · exact (ihψ i).mp h hand.2
      · intro h
        by_cases hx : satT True ρ φ.neg i
        · exact Or.inr ((ihψ i).mpr (fun hy => h ⟨hx, hy⟩))
        · exact Or.inl ((ihφ i).mpr hx)
  | X φ ih => exact ih (i + 1)
  | F φ ih =>
      simp only [satT, Formula.neg]
      constructor
      · intro hex h
        obtain ⟨k, hik, hk⟩ := hex
        exact (ih k).mp hk (h k hik)
      · intro h
        obtain ⟨k, hik, hk⟩ := not_forall_ge h
        exact ⟨k, hik, (ih k).mpr hk⟩
  | G φ ih =>
      simp only [satT, Formula.neg]
      constructor
      · intro hall hex
        obtain ⟨k, hik, hk⟩ := hex
        exact (ih k).mp (hall k hik) hk
      · intro h k hik
        exact (ih k).mpr (fun hx => h ⟨k, hik, hx⟩)
  | U φ ψ ihφ ihψ =>
      simp only [satT, Formula.neg]
      constructor
      · intro hex h
        obtain ⟨k, hik, hψk, hφ⟩ := hex
        rcases h k hik with hk | ⟨m, him, hmk, hm⟩
        · exact (ihψ k).mp hψk hk
        · exact (ihφ m).mp (hφ m him hmk) hm
      · intro h
        obtain ⟨k, hik, hk⟩ := not_forall_ge h
        refine ⟨k, hik, (ihψ k).mpr (fun hx => hk (Or.inl hx)),
          fun m him hmk => ?_⟩
        exact (ihφ m).mpr (fun hx => hk (Or.inr ⟨m, him, hmk, hx⟩))
  | R φ ψ ihφ ihψ =>
      simp only [satT, Formula.neg]
      constructor
      · intro hall hex
        obtain ⟨k, hik, hψk, hφ⟩ := hex
        rcases hall k hik with hk | ⟨m, him, hmk, hm⟩
        · exact (ihψ k).mp hk hψk
        · exact (ihφ m).mp hm (hφ m him hmk)
      · intro h k hik
        by_cases hψ : satT True ρ ψ.neg k
        · obtain ⟨m, him, hmk, hm⟩ :=
            not_forall_lt (fun hall => h ⟨k, hik, hψ, hall⟩)
          exact Or.inr ⟨m, him, hmk, (ihφ m).mpr hm⟩
        · exact Or.inl ((ihψ k).mpr hψ)
  | W φ ψ ihφ ihψ =>
      simp only [satT, Formula.neg]
      constructor
      · intro hW hM
        obtain ⟨k, hik, hφk, hψ⟩ := hM
        rcases hW with ⟨l, hil, hψl, hφ⟩ | hall
        · by_cases hlk : l ≤ k
          · exact (ihψ l).mp hψl (hψ l hil hlk)
          · exact (ihφ k).mp (hφ k hik (Nat.lt_of_not_le hlk)) hφk
        · exact (ihφ k).mp (hall k hik) hφk
      · intro h
        by_cases hex : ∃ k, i ≤ k ∧ ¬ satT False ρ φ k
        · obtain ⟨c, hc⟩ := hex
          obtain ⟨m, ⟨him, hm⟩, hleast⟩ :=
            exists_least (fun k => i ≤ k ∧ ¬ satT False ρ φ k) c hc
          have hmneg : satT True ρ φ.neg m :=
            Classical.byContradiction (fun hx => hm ((ihφ m).mpr hx))
          obtain ⟨l, hil, hlm, hl⟩ :=
            not_forall_le (fun hall => h ⟨m, him, hmneg, hall⟩)
          refine Or.inl ⟨l, hil, (ihψ l).mpr hl, fun d hid hdl => ?_⟩
          exact Classical.byContradiction
            (fun hd => hleast d (Nat.lt_of_lt_of_le hdl hlm) ⟨hid, hd⟩)
        · exact Or.inr (fun k hik =>
            Classical.byContradiction (fun hk => hex ⟨k, hik, hk⟩))
  | M φ ψ ihφ ihψ =>
      simp only [satT, Formula.neg]
      constructor
      · intro hM hW
        obtain ⟨k, hik, hφk, hψ⟩ := hM
        rcases hW with ⟨l, hil, hψl, hφ⟩ | hall
        · by_cases hlk : l ≤ k
          · exact (ihψ l).mp (hψ l hil hlk) hψl
          · exact (ihφ k).mp hφk (hφ k hik (Nat.lt_of_not_le hlk))
        · exact (ihφ k).mp hφk (hall k hik)
      · intro h
        have hex : ∃ k, i ≤ k ∧ satT False ρ φ k := by
          obtain ⟨k, hik, hk⟩ := not_forall_ge (fun hall => h (Or.inr hall))
          exact ⟨k, hik, (ihφ k).mpr hk⟩
        obtain ⟨c, hc⟩ := hex
        obtain ⟨m, ⟨him, hm⟩, hleast⟩ :=
          exists_least (fun k => i ≤ k ∧ satT False ρ φ k) c hc
        refine ⟨m, him, hm, fun d hid hdm => ?_⟩
        by_cases hd : satT False ρ ψ d
        · exact hd
        · exfalso
          refine h (Or.inl ⟨d, hid, Classical.byContradiction
            (fun hx => hd ((ihψ d).mpr hx)), fun l hil hld => ?_⟩)
          exact Classical.byContradiction (fun hl =>
            hleast l (Nat.lt_of_lt_of_le hld hdm) ⟨hil, (ihφ l).mpr hl⟩)
  | rangedG lo e φ ih =>
      simp only [satT, Formula.neg]
      constructor
      · intro hall hex
        obtain ⟨k, hk, hsat⟩ := hex
        exact (ih (i + k)).mp (hall k hk) hsat
      · intro h k hk
        exact (ih (i + k)).mpr (fun hx => h ⟨k, hk, hx⟩)
  | rangedF lo e φ ih =>
      simp only [satT, Formula.neg]
      constructor
      · intro hex h
        obtain ⟨k, hk, hsat⟩ := hex
        exact (ih (i + k)).mp hsat (h k hk)
      · intro h
        obtain ⟨k, hk, hsat⟩ := not_forall_inRange h
        exact ⟨k, hk, (ih (i + k)).mpr hsat⟩

/-- **`reject_on` is the rewrite of the negated operand, negated.** -/
theorem not_sat_A_neg_iff_rejectOn (b : S → Prop) (φ : Formula S)
    (π : Path S) (i : Nat) :
    (¬ sat π (A b φ.neg) i) ↔ RejectOn b φ π i := by
  rw [sat_A_iff_acceptOn]
  show (¬ satT True (trunc b π i) φ.neg i) ↔ satT False (trunc b π i) φ i
  exact (satT_false_iff _ φ i).symm

/-- `Formula.neg` is negation on an untruncated path: a corollary, and the
check that the duality above is the familiar one. -/
theorem sat_neg (π : Path S) (φ : Formula S) (i : Nat) :
    sat π φ.neg i ↔ ¬ sat π φ i := by
  have h := satT_false_iff (fun k => some (π k)) φ i
  rw [satT_of_total, satT_of_total] at h
  constructor
  · exact fun hneg hsat => (h.mp hsat) hneg
  · exact fun hnot => Classical.byContradiction (fun hx => hnot (h.mpr hx))

end RewriteAbort
