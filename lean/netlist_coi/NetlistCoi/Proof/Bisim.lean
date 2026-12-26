/-
Module: Proof — functional bisimulations preserve CTL

A map `π` from the states of `M` to the states of `N` is a functional
bisimulation if every step of `M` maps to a step of `N`, and every step of
`N` from `π s` is the image of a step of `M` from `s`.  Then `s` and `π s`
satisfy the same CTL formulas over observations of `π s`.
-/

import NetlistCoi.Spec.CTL

namespace NetlistCoi

variable {S T A : Type} (M : System S) (N : System T) (π : S → T)

/-- `π` maps the steps of `M` to steps of `N` and lifts the steps of `N` -/
structure Bisim : Prop where
  forth : ∀ s s', M.trans s s' → N.trans (π s) (π s')
  back : ∀ s t', N.trans (π s) t' → ∃ s', M.trans s s' ∧ π s' = t'

open Classical in
/-- a step of `M` from `s` that maps to `t`, if there is one -/
noncomputable def liftStep (s : S) (t : T) : S :=
  if h : ∃ s', M.trans s s' ∧ π s' = t then Classical.choose h else s

theorem liftStep_spec {s : S} {t : T} (h : ∃ s', M.trans s s' ∧ π s' = t) :
    M.trans s (liftStep M π s t) ∧ π (liftStep M π s t) = t := by
  unfold liftStep
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- the lifting of the path `τ` of `N` to a path of `M` from `s` -/
noncomputable def lift (s : S) (τ : Nat → T) : Nat → S
  | 0 => s
  | i + 1 => liftStep M π (lift s τ i) (τ (i + 1))

variable {M N π}

/-- the lifting of a path of `N` of length `n` from `π s` is a path of `M`
of length `n` from `s` that maps to it -/
theorem lift_spec (hb : Bisim M N π) {s : S} {τ : Nat → T} {n : Nat}
    (h0 : τ 0 = π s) (htr : ∀ i, i < n → N.trans (τ i) (τ (i + 1))) :
    ∀ i, i ≤ n → π (lift M π s τ i) = τ i ∧
      (i < n → M.trans (lift M π s τ i) (lift M π s τ (i + 1))) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨h0.symm, fun hi => ?_⟩
    have ht : N.trans (π s) (τ 1) := h0 ▸ htr 0 hi
    exact (liftStep_spec M π (hb.back _ _ ht)).1
  | succ i ih =>
    intro hi
    have ⟨hproj, _⟩ := ih (Nat.le_of_succ_le hi)
    have ht : N.trans (π (lift M π s τ i)) (τ (i + 1)) :=
      hproj ▸ htr i (Nat.lt_of_succ_le hi)
    have hp : π (lift M π s τ (i + 1)) = τ (i + 1) :=
      (liftStep_spec M π (hb.back _ _ ht)).2
    refine ⟨hp, fun hi' => ?_⟩
    have ht' : N.trans (π (lift M π s τ (i + 1))) (τ (i + 2)) :=
      hp ▸ htr (i + 1) hi'
    exact (liftStep_spec M π (hb.back _ _ ht')).1

/-- a functional bisimulation preserves all CTL formulas -/
theorem sat_iff (hb : Bisim M N π) (view : T → A) :
    ∀ (φ : Formula A) (s : S),
      Sat M (view ∘ π) φ s ↔ Sat N view φ (π s) := by
  intro φ
  induction φ with
  | atom p => intro s; rfl
  | not φ ih => intro s; simp only [Sat, ih]
  | and φ ψ ihφ ihψ => intro s; simp only [Sat, ihφ, ihψ]
  | EX φ ih =>
    intro s
    simp only [Sat]
    constructor
    · intro ⟨s', hs', h⟩
      exact ⟨π s', hb.forth _ _ hs', (ih s').1 h⟩
    · intro ⟨t', ht', h⟩
      have ⟨s', hs', hp⟩ := hb.back _ _ ht'
      exact ⟨s', hs', (ih s').2 (hp ▸ h)⟩
  | EU φ ψ ihφ ihψ =>
    intro s
    simp only [Sat]
    constructor
    · intro ⟨n, σ, h0, hψ, hφ⟩
      refine ⟨n, π ∘ σ, by simp [h0], (ihψ _).1 hψ, fun i hi => ?_⟩
      exact ⟨hb.forth _ _ (hφ i hi).1, (ihφ _).1 (hφ i hi).2⟩
    · intro ⟨n, τ, h0, hψ, hφ⟩
      have hl := lift_spec hb h0 (fun i hi => (hφ i hi).1)
      refine ⟨n, lift M π s τ, rfl, ?_, fun i hi => ?_⟩
      · exact (ihψ _).2 ((hl n (Nat.le_refl n)).1 ▸ hψ)
      · have ⟨hp, htr⟩ := hl i (Nat.le_of_lt hi)
        exact ⟨htr hi, (ihφ _).2 (hp ▸ (hφ i hi).2)⟩
  | EG φ ih =>
    intro s
    simp only [Sat]
    constructor
    · intro ⟨σ, h0, h⟩
      refine ⟨π ∘ σ, by simp [h0], fun i => ?_⟩
      exact ⟨hb.forth _ _ (h i).1, (ih _).1 (h i).2⟩
    · intro ⟨τ, h0, h⟩
      refine ⟨lift M π s τ, rfl, fun i => ?_⟩
      have ⟨hp, htr⟩ := lift_spec (n := i + 1) hb h0
        (fun j _ => (h j).1) i (Nat.le_succ i)
      exact ⟨htr (Nat.lt_succ_self i), (ih _).2 (hp ▸ (h i).2)⟩

/-- if, in addition, the initial states of `N` are exactly the images of
the initial states of `M`, then a formula holds in `M` if and only if it
holds in `N` -/
theorem holds_iff (hb : Bisim M N π) (view : T → A)
    (hinit : ∀ s, M.init s → N.init (π s))
    (hinit' : ∀ t, N.init t → ∃ s, M.init s ∧ π s = t) (φ : Formula A) :
    Holds M (view ∘ π) φ ↔ Holds N view φ := by
  constructor
  · intro h t ht
    have ⟨s, hs, hp⟩ := hinit' t ht
    exact hp ▸ (sat_iff hb view φ s).1 (h s hs)
  · intro h s hs
    exact (sat_iff hb view φ s).2 (h _ (hinit s hs))

end NetlistCoi
