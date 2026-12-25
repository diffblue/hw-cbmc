/-
Module: The computed interpolant is a Craig interpolant

The invariant of McMillan's interpolation system: for a clause `c` with
partial interpolant `p`,

* `A` implies `p` or the A-local part of `c`;
* `B ∧ p` implies the rest of `c`;
* the leaves of `p` are shared variables.

For the empty clause, these say that `p` is an interpolant.  The original
clauses establish the invariant, a resolution step preserves it, adding
literals to the clause preserves it, and the replay of a chain yields a
subclause of the derived clause.
-/

import Interpolation.Impl.McMillan
import Interpolation.Proof.Aig

namespace Interpolation

variable (L : Labels) (A B : Cnf)

/-- The invariant of a clause `c` with partial interpolant `p`. -/
structure Inv (c : Clause) (p : Formula) : Prop where
  fromA : ∀ σ, CnfSat σ A →
    p.eval σ = true ∨ ∃ l ∈ c, L.aLocal l.var = true ∧ l.eval σ = true
  fromB : ∀ σ, CnfSat σ B → p.eval σ = true →
    ∃ l ∈ c, L.aLocal l.var = false ∧ l.eval σ = true
  leaves : ∀ v ∈ p.leaves, L.shared v = true

variable {L A B}

/-- Adding literals to a clause preserves the invariant. -/
theorem Inv.mono {c c' : Clause} {p : Formula} (h : Inv L A B c p)
    (hsub : ∀ l ∈ c, l ∈ c') : Inv L A B c' p where
  fromA σ hσ := (h.fromA σ hσ).imp id fun ⟨l, hl, h1, h2⟩ => ⟨l, hsub l hl, h1, h2⟩
  fromB σ hσ hp :=
    let ⟨l, hl, h1, h2⟩ := h.fromB σ hσ hp
    ⟨l, hsub l hl, h1, h2⟩
  leaves := h.leaves

theorem mem_resolvent {R c : Clause} {u l : Lit} :
    l ∈ R.filter (· != u.neg) ++ c.filter (· != u) ↔
      (l ∈ R ∧ l ≠ u.neg) ∨ (l ∈ c ∧ l ≠ u) := by
  simp [List.mem_filter]

theorem eval_of_neg_eval {σ : Nat → Bool} {u : Lit} (h : u.neg.eval σ = true) :
    u.eval σ = false := by
  simpa using h

/-- A resolution step on the unit literal `u` preserves the invariant. -/
theorem Inv.resolve {R c : Clause} {p q : Formula} (u : Lit)
    (h1 : Inv L A B R p) (h2 : Inv L A B c q) :
    Inv L A B (R.filter (· != u.neg) ++ c.filter (· != u)) (combine L u.var p q) where
  fromA σ hσ := by
    have hA1 := h1.fromA σ hσ
    have hA2 := h2.fromA σ hσ
    by_cases hu : L.aLocal u.var = true
    · simp only [combine, hu, ↓reduceIte, Formula.eval_lor, Bool.or_eq_true]
      rcases hA1 with hp | ⟨l1, hl1, ha1, he1⟩
      · exact Or.inl (Or.inl hp)
      rcases hA2 with hq | ⟨l2, hl2, ha2, he2⟩
      · exact Or.inl (Or.inr hq)
      right
      by_cases heq : l1 = u.neg
      · subst heq
        refine ⟨l2, mem_resolvent.2 (Or.inr ⟨hl2, ?_⟩), ha2, he2⟩
        rintro rfl
        rw [eval_of_neg_eval he1] at he2
        cases he2
      · exact ⟨l1, mem_resolvent.2 (Or.inl ⟨hl1, heq⟩), ha1, he1⟩
    · have hu' : L.aLocal u.var = false := by simpa using hu
      simp only [combine, hu', Bool.false_eq_true, ↓reduceIte, Formula.eval_land,
        Bool.and_eq_true]
      by_cases hp : p.eval σ = true
      · by_cases hq : q.eval σ = true
        · exact Or.inl ⟨hp, hq⟩
        · rcases hA2 with hq' | ⟨l2, hl2, ha2, he2⟩
          · exact absurd hq' hq
          · refine Or.inr ⟨l2, mem_resolvent.2 (Or.inr ⟨hl2, ?_⟩), ha2, he2⟩
            rintro rfl
            rw [hu'] at ha2
            cases ha2
      · rcases hA1 with hp' | ⟨l1, hl1, ha1, he1⟩
        · exact absurd hp' hp
        · refine Or.inr ⟨l1, mem_resolvent.2 (Or.inl ⟨hl1, ?_⟩), ha1, he1⟩
          rintro rfl
          rw [Lit.neg_var, hu'] at ha1
          cases ha1
  fromB σ hσ hpq := by
    by_cases hu : L.aLocal u.var = true
    · simp only [combine, hu, ↓reduceIte, Formula.eval_lor, Bool.or_eq_true] at hpq
      rcases hpq with hp | hq
      · obtain ⟨l1, hl1, ha1, he1⟩ := h1.fromB σ hσ hp
        refine ⟨l1, mem_resolvent.2 (Or.inl ⟨hl1, ?_⟩), ha1, he1⟩
        rintro rfl
        rw [Lit.neg_var, hu] at ha1
        cases ha1
      · obtain ⟨l2, hl2, ha2, he2⟩ := h2.fromB σ hσ hq
        refine ⟨l2, mem_resolvent.2 (Or.inr ⟨hl2, ?_⟩), ha2, he2⟩
        rintro rfl
        rw [hu] at ha2
        cases ha2
    · have hu' : L.aLocal u.var = false := by simpa using hu
      simp only [combine, hu', Bool.false_eq_true, ↓reduceIte, Formula.eval_land,
        Bool.and_eq_true] at hpq
      obtain ⟨l1, hl1, ha1, he1⟩ := h1.fromB σ hσ hpq.1
      obtain ⟨l2, hl2, ha2, he2⟩ := h2.fromB σ hσ hpq.2
      by_cases heq : l1 = u.neg
      · subst heq
        refine ⟨l2, mem_resolvent.2 (Or.inr ⟨hl2, ?_⟩), ha2, he2⟩
        rintro rfl
        rw [eval_of_neg_eval he1] at he2
        cases he2
      · exact ⟨l1, mem_resolvent.2 (Or.inl ⟨hl1, heq⟩), ha1, he1⟩
  leaves v hv := by
    by_cases hu : L.aLocal u.var = true
    · simp only [combine, hu, ↓reduceIte] at hv
      rcases Formula.leaves_lor _ _ v hv with h | h
      · exact h1.leaves v h
      · exact h2.leaves v h
    · have hu' : L.aLocal u.var = false := by simpa using hu
      simp only [combine, hu', Bool.false_eq_true, ↓reduceIte] at hv
      rcases Formula.leaves_land _ _ v hv with h | h
      · exact h1.leaves v h
      · exact h2.leaves v h

/-! ## The backward loop -/

theorem Inv.resolveStep {st : Clause × Formula} {a : Clause × Formula × Lit}
    (hst : Inv L A B st.1 st.2) (ha : Inv L A B a.1 a.2.1) :
    Inv L A B (Interpolation.resolveStep L st a).1 (Interpolation.resolveStep L st a).2 := by
  unfold Interpolation.resolveStep
  split
  · exact Inv.resolve a.2.2 hst ha
  · exact hst

theorem Inv.foldl_resolveStep :
    ∀ (ls : List (Clause × Formula × Lit)) (st : Clause × Formula),
      (∀ a ∈ ls, Inv L A B a.1 a.2.1) → Inv L A B st.1 st.2 →
      Inv L A B (ls.foldl (Interpolation.resolveStep L) st).1
        (ls.foldl (Interpolation.resolveStep L) st).2
  | [], _, _, hst => hst
  | a :: ls, _, hls, hst =>
    Inv.foldl_resolveStep ls _ (fun a' ha' => hls a' (List.mem_cons_of_mem _ ha'))
      (Inv.resolveStep hst (hls a (List.mem_cons_self)))

/-! ## The forward loop -/

theorem unitOf_conflict {τ : List Lit} {c : Clause} (h : unitOf τ c = .conflict) :
    ∀ l ∈ c, l.neg ∈ τ := by
  intro l hl
  unfold unitOf at h
  split at h
  · next hf =>
    by_cases hn : l.neg ∈ τ
    · exact hn
    · have : l ∈ c.filter (fun l => decide (l.neg ∉ τ)) :=
        List.mem_filter.2 ⟨hl, by simpa using hn⟩
      rw [hf] at this
      cases this
  · split at h <;> cases h

theorem unitOf_unit {τ : List Lit} {c : Clause} {u : Lit} (h : unitOf τ c = .unit u) :
    ∀ l ∈ c, l ≠ u → l.neg ∈ τ := by
  intro l hl hne
  unfold unitOf at h
  split at h
  · cases h
  · next u' rest hf =>
    split at h
    · next hall =>
      cases h
      by_cases hn : l.neg ∈ τ
      · exact hn
      · have : l ∈ c.filter (fun l => decide (l.neg ∉ τ)) :=
          List.mem_filter.2 ⟨hl, by simpa using hn⟩
        rw [hf] at this
        rcases List.mem_cons.1 this with h' | h'
        · exact absurd h' hne
        · have := List.all_eq_true.1 hall l h'
          exact absurd (by simpa using this) hne
    · cases h

/-- The antecedents that the forward loop returns are from the chain. -/
theorem forward_mem :
    ∀ (ants : List (Clause × Formula)) (τ : List Lit) r,
      forward τ ants = some r →
      (∀ a ∈ r.1, (a.1, a.2.1) ∈ ants) ∧ r.2 ∈ ants
  | [], _, _, h => by simp [forward] at h
  | (c, p) :: rest, τ, r, h => by
    simp only [forward] at h
    split at h
    · cases h
      exact ⟨fun _ h => by simp at h, List.mem_cons_self⟩
    · next u _ =>
      cases hf : forward (u :: τ) rest with
      | none => simp [hf] at h
      | some r' =>
        simp only [hf, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := forward_mem rest (u :: τ) r' hf
        refine ⟨?_, List.mem_cons_of_mem _ h2⟩
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h1 a ha)
    · cases h

theorem backward_cons (a : Clause × Formula × Lit) (us : List (Clause × Formula × Lit))
    (conf : Clause × Formula) :
    backward L (a :: us) conf = Interpolation.resolveStep L (backward L us conf) a := by
  simp [backward, List.foldl_append]

/-- Every literal of the resolvent is falsified by the trail that the
forward loop starts from. -/
theorem forward_falsified :
    ∀ (ants : List (Clause × Formula)) (τ : List Lit) r,
      forward τ ants = some r → ∀ l ∈ (backward L r.1 r.2).1, l.neg ∈ τ
  | [], _, _, h => by simp [forward] at h
  | (c, p) :: rest, τ, r, h => by
    simp only [forward] at h
    split at h
    · next hconf =>
      cases h
      intro l hl
      exact unitOf_conflict hconf l hl
    · next u hunit =>
      cases hf : forward (u :: τ) rest with
      | none => simp [hf] at h
      | some r' =>
        simp only [hf, Option.map_some, Option.some.injEq] at h
        subst h
        have ih := forward_falsified rest (u :: τ) r' hf
        intro l hl
        rw [backward_cons] at hl
        unfold Interpolation.resolveStep at hl
        split at hl
        · rcases mem_resolvent.1 hl with ⟨hl1, hne⟩ | ⟨hl2, hne⟩
          · rcases List.mem_cons.1 (ih l hl1) with h' | h'
            · exact absurd (by rw [← h']; simp) hne
            · exact h'
          · exact unitOf_unit hunit l hl2 hne
        · next hnot =>
          rcases List.mem_cons.1 (ih l hl) with h' | h'
          · exact absurd (by rw [← h']; simpa using hl) hnot
          · exact h'
    · cases h

/-- The replay of a chain establishes the invariant for the derived
clause. -/
theorem replay_inv {D : Clause} {ants : List (Clause × Formula)} {p : Formula}
    (hants : ∀ a ∈ ants, Inv L A B a.1 a.2) (h : replayItp L D ants = some p) :
    Inv L A B D p := by
  unfold replayItp at h
  cases hf : forward (D.map Lit.neg) ants with
  | none => simp [hf] at h
  | some r =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hmem, hconf⟩ := forward_mem ants _ r hf
    have hinv : Inv L A B (backward L r.1 r.2).1 (backward L r.1 r.2).2 :=
      Inv.foldl_resolveStep _ _
        (fun a ha => hants _ (hmem a (List.mem_reverse.1 ha)))
        (hants _ hconf)
    refine hinv.mono fun l hl => ?_
    obtain ⟨d, hd, hdl⟩ := List.mem_map.1 (forward_falsified ants _ r hf l hl)
    rw [Lit.neg_inj hdl] at hd
    exact hd

/-! ## Original clauses -/

theorem eval_litFormula (σ : Nat → Bool) (l : Lit) : (litFormula l).eval σ = l.eval σ := by
  cases l with
  | mk v pos => cases pos <;> cases h : σ v <;> simp [litFormula, Formula.eval, Lit.eval, h]

theorem leaves_litFormula (l : Lit) : ∀ v ∈ (litFormula l).leaves, v = l.var := by
  intro v hv
  unfold litFormula at hv
  split at hv
  · simpa [Formula.leaves] using hv
  · simpa [Formula.leaves] using Formula.leaves_not _ v hv

theorem eval_foldl_addShared (σ : Nat → Bool) :
    ∀ (c : Clause) (acc : Formula),
      (c.foldl (addShared L) acc).eval σ = true ↔
        acc.eval σ = true ∨ ∃ l ∈ c, L.shared l.var = true ∧ l.eval σ = true
  | [], acc => by simp
  | l :: c, acc => by
    rw [List.foldl_cons, eval_foldl_addShared σ c]
    unfold addShared
    by_cases hs : L.shared l.var = true
    · simp only [hs, ↓reduceIte, Formula.eval_lor, Bool.or_eq_true, eval_litFormula]
      constructor
      · rintro ((h | h) | ⟨l', hl', h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨l, List.mem_cons_self, hs, h⟩
        · exact Or.inr ⟨l', List.mem_cons_of_mem _ hl', h1, h2⟩
      · rintro (h | ⟨l', hl', h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 hl' with rfl | hl'
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨l', hl', h1, h2⟩
    · have hs' : L.shared l.var = false := by simpa using hs
      simp only [hs', Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | ⟨l', hl', h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨l', List.mem_cons_of_mem _ hl', h1, h2⟩
      · rintro (h | ⟨l', hl', h1, h2⟩)
        · exact Or.inl h
        · rcases List.mem_cons.1 hl' with rfl | hl'
          · rw [hs'] at h1; cases h1
          · exact Or.inr ⟨l', hl', h1, h2⟩

theorem leaves_foldl_addShared :
    ∀ (c : Clause) (acc : Formula),
      ∀ v ∈ (c.foldl (addShared L) acc).leaves, v ∈ acc.leaves ∨ L.shared v = true
  | [], _, v, hv => Or.inl hv
  | l :: c, acc, v, hv => by
    rw [List.foldl_cons] at hv
    rcases leaves_foldl_addShared c _ v hv with h | h
    · unfold addShared at h
      split at h
      · next hs =>
        rcases Formula.leaves_lor _ _ v h with h' | h'
        · exact Or.inl h'
        · rw [leaves_litFormula l v h']
          exact Or.inr hs
      · exact Or.inl h
    · exact Or.inr h

theorem shared_aLocal {v : Nat} (h : L.shared v = true) : L.aLocal v = false := by
  simp only [Labels.shared, Bool.and_eq_true] at h
  simp [Labels.aLocal, h.1, h.2]

/-- The partial interpolant of an A clause. -/
theorem inv_originalA {c : Clause} (hc : c ∈ A)
    (hlab : ∀ v, Occurs A v → L.inA v = true) : Inv L A B c (originalItp L .A c) where
  fromA σ hσ := by
    obtain ⟨l, hl, he⟩ := hσ c hc
    by_cases ha : L.aLocal l.var = true
    · exact Or.inr ⟨l, hl, ha, he⟩
    · left
      have hin : L.inA l.var = true := hlab _ ⟨c, hc, l, hl, rfl⟩
      have hB : L.inB l.var = true := by
        simp only [Labels.aLocal, hin, Bool.true_and, Bool.not_eq_true'] at ha
        simpa using ha
      exact (eval_foldl_addShared σ c _).2
        (Or.inr ⟨l, hl, by simp [Labels.shared, hin, hB], he⟩)
  fromB σ _ hp := by
    rcases (eval_foldl_addShared σ c _).1 hp with h | ⟨l, hl, hs, he⟩
    · cases h
    · exact ⟨l, hl, shared_aLocal hs, he⟩
  leaves v hv := by
    rcases leaves_foldl_addShared c _ v hv with h | h
    · cases h
    · exact h

/-- The partial interpolant of a B clause. -/
theorem inv_originalB {c : Clause} (hc : c ∈ B)
    (hlab : ∀ v, Occurs B v → L.inB v = true) : Inv L A B c (originalItp L .B c) where
  fromA _ _ := Or.inl rfl
  fromB σ hσ _ := by
    obtain ⟨l, hl, he⟩ := hσ c hc
    have hin : L.inB l.var = true := hlab _ ⟨c, hc, l, hl, rfl⟩
    exact ⟨l, hl, by simp [Labels.aLocal, hin], he⟩
  leaves v hv := by cases hv

/-! ## The proof -/

/-- All clauses of the environment satisfy the invariant. -/
def EnvInv (L : Labels) (A B : Cnf) (env : Env) : Prop :=
  ∀ e ∈ env, Inv L A B e.2.1 e.2.2

theorem Env.find_inv {env : Env} {id : Nat} {r : Clause × Formula}
    (henv : EnvInv L A B env) (h : env.find id = some r) : Inv L A B r.1 r.2 := by
  unfold Env.find at h
  cases hf : env.find? (fun e => e.1 == id) with
  | none => simp [hf] at h
  | some e =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    subst h
    exact henv e (List.mem_of_find?_eq_some hf)

theorem Env.findAll_inv {env : Env} (henv : EnvInv L A B env) :
    ∀ (ids : List Nat) (ants : List (Clause × Formula)),
      env.findAll ids = some ants → ∀ a ∈ ants, Inv L A B a.1 a.2
  | [], ants, h => by
    simp only [Env.findAll, Option.some.injEq] at h
    subst h
    intro a ha
    cases ha
  | id :: ids, ants, h => by
    simp only [Env.findAll] at h
    split at h
    · next a as ha has =>
      simp only [Option.some.injEq] at h
      subst h
      intro a' ha'
      rcases List.mem_cons.1 ha' with rfl | ha'
      · exact Env.find_inv henv ha
      · exact Env.findAll_inv henv ids as has a' ha'
    · cases h

/-- What the code relies on about the proof: an original clause of kind A
(B) is one of the clauses that `lcnf` added in the A (B) partition. -/
def ProofOk (A B : Cnf) (proof : List (Nat × Step)) : Prop :=
  ∀ id k c, (id, Step.original k c) ∈ proof →
    (k = .A → c ∈ A) ∧ (k = .B → c ∈ B)

theorem run_inv (hlA : ∀ v, Occurs A v → L.inA v = true)
    (hlB : ∀ v, Occurs B v → L.inB v = true) :
    ∀ (proof : List (Nat × Step)) (env : Env),
      ProofOk A B proof → EnvInv L A B env → EnvInv L A B (run L proof env)
  | [], _, _, henv => henv
  | (id, s) :: rest, env, hok, henv => by
    have hok' : ProofOk A B rest :=
      fun id' k c h => hok id' k c (List.mem_cons_of_mem _ h)
    simp only [run]
    split
    · next r hr =>
      apply run_inv hlA hlB rest _ hok'
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · cases s with
        | original k c =>
          simp only [stepItp, Option.some.injEq] at hr
          subst hr
          have := hok id k c (List.mem_cons_self)
          cases k with
          | A => exact inv_originalA (this.1 rfl) hlA
          | B => exact inv_originalB (this.2 rfl) hlB
        | derived c chain =>
          simp only [stepItp] at hr
          split at hr
          · cases hr
          · split at hr
            · cases hr
            · next ants hants =>
              cases hp : replayItp L c ants with
              | none => simp [hp] at hr
              | some p =>
                simp only [hp, Option.map_some, Option.some.injEq] at hr
                subst hr
                exact replay_inv (Env.findAll_inv henv chain ants hants) hp
      · exact henv e he
    · exact run_inv hlA hlB rest env hok' henv

/-- **Soundness of the interpolant.**  If `cadical_itpt::interpolant`
returns `p`, then `p` is a Craig interpolant of the clauses that were added
in the A partition and those that were added in the B partition, provided
that the labels are the occurrence marks of these clauses and that the
original clauses of the proof are clauses that were added. -/
theorem interpolant_sound {proof : List (Nat × Step)} {emptyId : Nat} {p : Formula}
    (hok : ProofOk A B proof)
    (hlA : ∀ v, L.inA v = true ↔ Occurs A v)
    (hlB : ∀ v, L.inB v = true ↔ Occurs B v)
    (h : interpolant L proof emptyId = some p) :
    IsInterpolant A B (fun σ => p.eval σ) := by
  unfold interpolant at h
  split at h
  · next p' hfind =>
    simp only [Option.some.injEq] at h
    subst h
    have henv := run_inv (L := L) (fun v hv => (hlA v).2 hv) (fun v hv => (hlB v).2 hv)
      proof [] hok (fun _ h => by cases h)
    have hinv : Inv L A B [] p' := Env.find_inv henv hfind
    refine ⟨fun σ hσ => ?_, fun σ hσ hp => ?_, fun σ τ hστ => ?_⟩
    · rcases hinv.fromA σ hσ with h | ⟨_, h, _⟩
      · exact h
      · cases h
    · obtain ⟨_, h, _⟩ := hinv.fromB σ hσ hp
      cases h
    · apply Formula.eval_congr
      intro v hv
      have hs := hinv.leaves v hv
      simp only [Labels.shared, Bool.and_eq_true] at hs
      exact hστ v ⟨(hlA v).1 hs.1, (hlB v).1 hs.2⟩
  · cases h

end Interpolation
