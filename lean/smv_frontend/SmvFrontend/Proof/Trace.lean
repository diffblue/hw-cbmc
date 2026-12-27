/-
Module: soundness of the counterexamples

`Explicit.counterexample` (`Impl/Trace.lean`) returns a path of the
explicit graph, and the formula it was asked about is false on every
infinite continuation of the path (a bad prefix) or on the lasso that the
path closes.  "False" is `LTL.Sat` of `Spec/Logic.lean`, with the states of
the graph read as states of that specification.

`counterexample_refutes` (`Proof/Verdict.lean`) carries this over to the
model.  Not proved: that a CTL property and the LTL formula `pathFormula`
made of it have the same counterexamples, and that the path is the
shortest one.
-/

import SmvFrontend.Impl.Trace

namespace Smv
namespace Explicit

variable (M : Model)

/-! ## Negation normal form -/

theorem sat_U_not (ρ : Nat → State) (φ ψ : LTL) (i : Nat) :
    ¬ LTL.Sat M ρ (.U φ ψ) i ↔ LTL.Sat M ρ (.R (.not φ) (.not ψ)) i := by
  simp only [LTL.Sat]
  constructor
  · intro h k hk
    by_cases hψ : LTL.Sat M ρ ψ k
    · refine Or.inr (Classical.byContradiction fun hno => h ⟨k, hk, hψ, ?_⟩)
      intro j hj hjk
      exact Classical.byContradiction fun hφ => hno ⟨j, hj, hjk, hφ⟩
    · exact Or.inl hψ
  · intro h ⟨k, hk, hψ, hφ⟩
    rcases h k hk with h1 | ⟨j, hj, hjk, h2⟩
    · exact h1 hψ
    · exact h2 (hφ j hj hjk)

theorem sat_R_not (ρ : Nat → State) (φ ψ : LTL) (i : Nat) :
    ¬ LTL.Sat M ρ (.R φ ψ) i ↔ LTL.Sat M ρ (.U (.not φ) (.not ψ)) i := by
  simp only [LTL.Sat]
  constructor
  · intro h
    refine Classical.byContradiction fun hU => h fun k hk => ?_
    refine Classical.byContradiction fun hno => hU ⟨k, hk, ?_, ?_⟩
    · intro hψ; exact hno (Or.inl hψ)
    · intro j hj hjk hφ; exact hno (Or.inr ⟨j, hj, hjk, hφ⟩)
  · intro ⟨k, hk, hψ, hφ⟩ h
    rcases h k hk with h1 | ⟨j, hj, hjk, h2⟩
    · exact hψ h1
    · exact hφ j hj hjk h2

theorem nnf_and (n : Bool) (a b ψ : LTL) (h : nnf n (.and a b) = some ψ) : ∃ x y, nnf n a = some x ∧ nnf n b = some y ∧ ψ = (if n then .or x y else .and x y) := by
  cases n <;> cases h1 : nnf _ a <;> cases h2 : nnf _ b <;> simp [nnf, h1, h2] at h ⊢ <;> simp [h]
theorem nnf_or (n : Bool) (a b ψ : LTL) (h : nnf n (.or a b) = some ψ) : ∃ x y, nnf n a = some x ∧ nnf n b = some y ∧ ψ = (if n then .and x y else .or x y) := by
  cases n <;> cases h1 : nnf _ a <;> cases h2 : nnf _ b <;> simp [nnf, h1, h2] at h ⊢ <;> simp [h]
theorem nnf_X (n : Bool) (a ψ : LTL) (h : nnf n (.X a) = some ψ) : ∃ x, nnf n a = some x ∧ ψ = .X x := by
  cases h1 : nnf n a <;> simp [nnf, h1] at h ⊢ <;> simp [h]
theorem nnf_U (n : Bool) (a b ψ : LTL) (h : nnf n (.U a b) = some ψ) : ∃ x y, nnf n a = some x ∧ nnf n b = some y ∧ ψ = (if n then .R x y else .U x y) := by
  cases n <;> cases h1 : nnf _ a <;> cases h2 : nnf _ b <;> simp [nnf, h1, h2] at h ⊢ <;> simp [h]
theorem nnf_R (n : Bool) (a b ψ : LTL) (h : nnf n (.R a b) = some ψ) : ∃ x y, nnf n a = some x ∧ nnf n b = some y ∧ ψ = (if n then .U x y else .R x y) := by
  cases n <;> cases h1 : nnf _ a <;> cases h2 : nnf _ b <;> simp [nnf, h1, h2] at h ⊢ <;> simp [h]


theorem sat_U_congr (ρ : Nat → State) {φ φ' ψ ψ' : LTL}
    (hφ : ∀ j, LTL.Sat M ρ φ j ↔ LTL.Sat M ρ φ' j)
    (hψ : ∀ j, LTL.Sat M ρ ψ j ↔ LTL.Sat M ρ ψ' j) (i : Nat) :
    LTL.Sat M ρ (.U φ ψ) i ↔ LTL.Sat M ρ (.U φ' ψ') i := by
  simp only [LTL.Sat]
  constructor
  · rintro ⟨k, hk, h2, h1⟩
    exact ⟨k, hk, (hψ k).mp h2, fun j hj hjk => (hφ j).mp (h1 j hj hjk)⟩
  · rintro ⟨k, hk, h2, h1⟩
    exact ⟨k, hk, (hψ k).mpr h2, fun j hj hjk => (hφ j).mpr (h1 j hj hjk)⟩

theorem sat_R_congr (ρ : Nat → State) {φ φ' ψ ψ' : LTL}
    (hφ : ∀ j, LTL.Sat M ρ φ j ↔ LTL.Sat M ρ φ' j)
    (hψ : ∀ j, LTL.Sat M ρ ψ j ↔ LTL.Sat M ρ ψ' j) (i : Nat) :
    LTL.Sat M ρ (.R φ ψ) i ↔ LTL.Sat M ρ (.R φ' ψ') i := by
  simp only [LTL.Sat]
  constructor
  · intro h k hk
    rcases h k hk with h1 | ⟨j, hj, hjk, h2⟩
    · exact Or.inl ((hψ k).mp h1)
    · exact Or.inr ⟨j, hj, hjk, (hφ j).mp h2⟩
  · intro h k hk
    rcases h k hk with h1 | ⟨j, hj, hjk, h2⟩
    · exact Or.inl ((hψ k).mpr h1)
    · exact Or.inr ⟨j, hj, hjk, (hφ j).mpr h2⟩

/-- `nnf` is correct, for every formula it handles -/
theorem nnf_sat (ρ : Nat → State) :
    ∀ (φ ψ : LTL) (n : Bool) (i : Nat), nnf n φ = some ψ →
      (LTL.Sat M ρ ψ i ↔ (if n then ¬ LTL.Sat M ρ φ i else LTL.Sat M ρ φ i)) := by
  intro φ
  induction φ with
  | atom e =>
    intro ψ n i h
    cases n <;> simp [nnf] at h <;> subst h <;> simp [LTL.Sat]
  | not φ ih =>
    intro ψ n i h
    have := ih ψ (!n) i (by simpa [nnf] using h)
    cases n <;> simp_all [LTL.Sat]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ψ n i h
    obtain ⟨x, y, hx, hy, rfl⟩ := nnf_and n _ _ _ h
    have h1 := ih₁ x n i hx
    have h2 := ih₂ y n i hy
    cases n
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      simp only [LTL.Sat, h1, h2]
    · simp only [↓reduceIte] at h1 h2 ⊢
      simp only [LTL.Sat, h1, h2]
      exact (Classical.not_and_iff_not_or_not).symm
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro ψ n i h
    obtain ⟨x, y, hx, hy, rfl⟩ := nnf_or n _ _ _ h
    have h1 := ih₁ x n i hx
    have h2 := ih₂ y n i hy
    cases n
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      simp only [LTL.Sat, h1, h2]
    · simp only [↓reduceIte] at h1 h2 ⊢
      simp only [LTL.Sat, h1, h2]
      exact not_or.symm
  | X φ ih =>
    intro ψ n i h
    obtain ⟨x, hx, rfl⟩ := nnf_X n _ _ h
    have := ih x n (i + 1) hx
    cases n <;> simp_all [LTL.Sat]
  | U φ₁ φ₂ ih₁ ih₂ =>
    intro ψ n i h
    obtain ⟨x, y, hx, hy, rfl⟩ := nnf_U n _ _ _ h
    have e1 := ih₁ x n
    have e2 := ih₂ y n
    cases n
    · simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2 ⊢
      exact sat_U_congr M ρ (fun j => e1 j hx) (fun j => e2 j hy) i
    · simp only [↓reduceIte] at e1 e2 ⊢
      refine (sat_R_congr M ρ (φ' := .not φ₁) (ψ' := .not φ₂)
        (fun j => e1 j hx) (fun j => e2 j hy) i).trans (sat_U_not M ρ φ₁ φ₂ i).symm
  | R φ₁ φ₂ ih₁ ih₂ =>
    intro ψ n i h
    obtain ⟨x, y, hx, hy, rfl⟩ := nnf_R n _ _ _ h
    have e1 := ih₁ x n
    have e2 := ih₂ y n
    cases n
    · simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2 ⊢
      exact sat_R_congr M ρ (fun j => e1 j hx) (fun j => e2 j hy) i
    · simp only [↓reduceIte] at e1 e2 ⊢
      refine (sat_U_congr M ρ (φ' := .not φ₁) (ψ' := .not φ₂)
        (fun j => e1 j hx) (fun j => e2 j hy) i).trans (sat_R_not M ρ φ₁ φ₂ i).symm
  | Y φ _ => intro ψ n i h; cases n <;> simp [nnf] at h
  | Z φ _ => intro ψ n i h; cases n <;> simp [nnf] at h
  | S φ ψ' _ _ => intro ψ n i h; cases n <;> simp [nnf] at h
  | T φ ψ' _ _ => intro ψ n i h; cases n <;> simp [nnf] at h

/-! ## Bad prefixes -/

theorem weakU_sound (a b : Nat → Bool) (n j : Nat) (hj : j < n)
    (h : ∃ k, j ≤ k ∧ (k < n → b k = true) ∧
      ∀ i, j ≤ i → i < k → i < n → a i = true) :
    weakU a b n j = true := by
  rw [weakU]
  obtain ⟨k, hjk, hb, ha⟩ := h
  split
  · rename_i hn
    by_cases hkj : k = j
    · subst hkj; simp [hb hj]
    · have h1 : weakU a b n (j + 1) = true :=
        weakU_sound a b n (j + 1) hn
          ⟨k, by omega, hb, fun i hi hik hin => ha i (by omega) hik hin⟩
      have h2 : a j = true := ha j (Nat.le_refl j) (by omega) hj
      simp [h1, h2]
  · by_cases hkj : k = j
    · subst hkj; simp [hb hj]
    · have h2 : a j = true := ha j (Nat.le_refl j) (by omega) hj
      simp [h2]
termination_by n - j

theorem weakR_sound (a b : Nat → Bool) (n j : Nat) (hj : j < n)
    (h : ∀ k, j ≤ k → k < n → b k = true ∨ ∃ i, j ≤ i ∧ i < k ∧ a i = true) :
    weakR a b n j = true := by
  rw [weakR]
  have hbj : b j = true := by
    rcases h j (Nat.le_refl j) hj with h1 | ⟨i, hi, hij, _⟩
    · exact h1
    · omega
  split
  · rename_i hn
    by_cases haj : a j = true
    · simp [hbj, haj]
    · have h1 : weakR a b n (j + 1) = true := by
        refine weakR_sound a b n (j + 1) hn fun k hk hkn => ?_
        rcases h k (by omega) hkn with h1 | ⟨i, hi, hik, hai⟩
        · exact Or.inl h1
        · have : i ≠ j := fun hij => haj (hij ▸ hai)
          exact Or.inr ⟨i, by omega, hik, hai⟩
      simp [hbj, h1]
  · simp [hbj]
termination_by n - j

/-- A formula that holds on the path, whatever the rest of the path, is
true in the weak semantics -/
theorem weakAt_sound (g : Graph) (π : Array Nat) (ρ : Nat → State)
    (hρ : ∀ i, i < π.size → ρ i = g.stateOf π[i]!) :
    ∀ (φ : LTL) (j : Nat), j < π.size → LTL.Sat M ρ φ j → weakAt g π φ j = true := by
  intro φ
  induction φ with
  | atom e =>
    intro j hj h
    simp only [LTL.Sat, Holds, Env.at1] at h
    simpa [weakAt, Graph.atomAt, hρ j hj, Env.at1] using h
  | not φ ih =>
    intro j hj h
    cases φ with
    | atom e =>
      simp only [LTL.Sat, Holds, Env.at1] at h
      have : holds (Env.at1 (g.stateOf π[j]!)) e = false := by
        simpa [hρ j hj, Env.at1] using h
      simp [weakAt, Graph.atomAt, this]
    | _ => simp [weakAt]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro j hj h
    simp [weakAt, ih₁ j hj h.1, ih₂ j hj h.2]
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro j hj h
    rcases h with h | h
    · simp [weakAt, ih₁ j hj h]
    · simp [weakAt, ih₂ j hj h]
  | X φ ih =>
    intro j hj h
    by_cases hn : π.size ≤ j + 1
    · simp [weakAt, hn]
    · simp [weakAt, ih (j + 1) (by omega) h]
  | U φ₁ φ₂ ih₁ ih₂ =>
    intro j hj h
    obtain ⟨k, hk, h2, h1⟩ := h
    refine weakU_sound _ _ _ j hj ⟨k, hk, fun hkn => ih₂ k hkn h2, ?_⟩
    intro i hi hik hin
    exact ih₁ i hin (h1 i hi hik)
  | R φ₁ φ₂ ih₁ ih₂ =>
    intro j hj h
    refine weakR_sound _ _ _ j hj fun k hk hkn => ?_
    rcases h k hk with h1 | ⟨i, hi, hik, h2⟩
    · exact Or.inl (ih₂ k hkn h1)
    · exact Or.inr ⟨i, hi, hik, ih₁ i (by omega) h2⟩
  | Y φ _ => intro j _ _; simp [weakAt]
  | Z φ _ => intro j _ _; simp [weakAt]
  | S φ ψ _ _ => intro j _ _; simp [weakAt]
  | T φ ψ _ _ => intro j _ _; simp [weakAt]

/-! ## Lassos -/

/-- the infinite path that runs through `q` and then loops back to `l` -/
def lassoPath (g : Graph) (q : Array Nat) (l : Nat) : Nat → State :=
  fun m => g.stateOf q[lpos q.size l m]!

theorem lpos_lt {n l : Nat} (hl : l < n) (m : Nat) : lpos n l m < n := by
  unfold lpos
  split
  · omega
  · have : (m - l) % (n - l) < n - l := Nat.mod_lt _ (by omega)
    omega

theorem lpos_zero {n l : Nat} (hl : l < n) : lpos n l 0 = 0 := by
  unfold lpos
  split
  · rfl
  · have : l = 0 := by omega
    subst this; simp

/-- going one more step from a position of the lasso is going one more step
from the position of the unrolled path -/
theorem lpos_add {n l : Nat} (_hl : l < n) (m t : Nat) :
    lpos n l (lpos n l m + t) = lpos n l (m + t) := by
  unfold lpos
  by_cases h1 : m < l
  · simp [h1]
  · have h2 : ¬ (l + (m - l) % (n - l) < l) := by omega
    have h3 : ¬ (m + t < l) := by omega
    have h4 : ¬ (l + (m - l) % (n - l) + t < l) := by omega
    simp only [h1, h3, h4, ite_false]
    have : l + (m - l) % (n - l) + t - l = (m - l) % (n - l) + t := by omega
    have h5 : m + t - l = (m - l) + t := by omega
    rw [this, h5, Nat.mod_add_mod]

/-- the lasso repeats after `n - l` positions -/
theorem lpos_period {n l : Nat} (hl : l < n) (x : Nat) (hx : n ≤ x) :
    lpos n l x = lpos n l (x - (n - l)) := by
  unfold lpos
  have h1 : ¬ (x < l) := by omega
  have h2 : ¬ (x - (n - l) < l) := by omega
  simp only [h1, h2, ite_false]
  have : x - l = (x - (n - l) - l) + (n - l) := by omega
  rw [this, Nat.add_mod_right]

/-- a lasso formula that holds at a position of the lasso holds on the
infinite path -/
theorem lassoAt_sound (g : Graph) (q : Array Nat) (l : Nat) (hl : l < q.size) :
    ∀ (φ : LTL) (m : Nat), lassoAt g q l φ (lpos q.size l m) = true →
      LTL.Sat M (lassoPath g q l) φ m := by
  intro φ
  induction φ with
  | atom e =>
    intro m h
    simpa [lassoAt, Graph.atomAt, LTL.Sat, Holds, lassoPath, Env.at1] using h
  | not φ ih =>
    intro m h
    cases φ with
    | atom e =>
      simp only [lassoAt, Bool.not_eq_true', Graph.atomAt] at h
      simp only [LTL.Sat, Holds, lassoPath, h]
      simp
    | _ => simp [lassoAt] at h
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro m h
    simp only [lassoAt, Bool.and_eq_true] at h
    exact ⟨ih₁ m h.1, ih₂ m h.2⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro m h
    simp only [lassoAt, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl (ih₁ m h)
    · exact Or.inr (ih₂ m h)
  | X φ ih =>
    intro m h
    have := lpos_add hl m 1
    simp only [lassoAt] at h
    rw [this] at h
    exact ih (m + 1) h
  | U φ₁ φ₂ ih₁ ih₂ =>
    intro m h
    simp only [lassoAt, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨t, _, h2, h1⟩ := h
    rw [lpos_add hl] at h2
    refine ⟨m + t, by omega, ih₂ (m + t) h2, fun i hi hit => ?_⟩
    have := h1 (i - m) (by omega)
    rw [lpos_add hl, show m + (i - m) = i by omega] at this
    exact ih₁ i this
  | R φ₁ φ₂ ih₁ ih₂ =>
    intro m h
    simp only [lassoAt, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      List.any_eq_true] at h
    -- the check up to `n` suffices, because the lasso repeats
    have key : ∀ t, lassoAt g q l φ₂ (lpos q.size l (m + t)) = true ∨
        ∃ s, s < t ∧ lassoAt g q l φ₁ (lpos q.size l (m + s)) = true := by
      intro t
      induction t using Nat.strongRecOn with
      | _ t ih =>
        by_cases ht : t < q.size + 1
        · rcases h t ht with h1 | ⟨s, hs, h2⟩
          · rw [lpos_add hl] at h1; exact Or.inl h1
          · rw [lpos_add hl] at h2; exact Or.inr ⟨s, hs, h2⟩
        · have hP : 0 < q.size - l := by omega
          have h1 := lpos_period hl (m + t) (by omega)
          have h2 : m + t - (q.size - l) = m + (t - (q.size - l)) := by omega
          rw [h2] at h1
          rcases ih (t - (q.size - l)) (by omega) with h3 | ⟨s, hs, h3⟩
          · rw [h1]; exact Or.inl h3
          · exact Or.inr ⟨s, by omega, h3⟩
    intro k hk
    rcases key (k - m) with h1 | ⟨s, hs, h2⟩
    · rw [show m + (k - m) = k by omega] at h1
      exact Or.inl (ih₂ k h1)
    · refine Or.inr ⟨m + s, by omega, by omega, ih₁ (m + s) h2⟩
  | Y φ _ => intro m h; simp [lassoAt] at h
  | Z φ _ => intro m h; simp [lassoAt] at h
  | S φ ψ _ _ => intro m h; simp [lassoAt] at h
  | T φ ψ _ _ => intro m h; simp [lassoAt] at h

/-! ## The search -/

/-- consecutive states are connected by edges of the graph, and are live -/
def Chain (g : Graph) : Nat → List Nat → Prop
  | _, [] => True
  | a, t :: ts => t ∈ (g.succ[a]!).toList ∧ g.live[t]! = true ∧ Chain g t ts

/-- a path of the graph from a live initial state, through live states -/
def GraphPath (g : Graph) (π : Array Nat) : Prop :=
  ∃ s suf, π = (s :: suf).toArray ∧ g.initial[s]! = true ∧ g.live[s]! = true ∧
    Chain g s suf

theorem pathsFrom_spec {α : Type} (g : Graph) (check : Array Nat → Option α)
    (fuel : Nat)
    (ih : ∀ (path : Array Nat) (b : Nat) (r : α) (b' : Nat),
      paths g check fuel path b = (some r, b') →
      ∃ suf, Chain g path.back! suf ∧ check (path ++ suf.toArray) = some r) :
    ∀ (ts : List Nat) (path : Array Nat) (b : Nat) (r : α) (b' : Nat),
      pathsFrom g check fuel path ts b = (some r, b') →
      ∃ t, t ∈ ts ∧ g.live[t]! = true ∧ ∃ suf, Chain g t suf ∧
        check (path.push t ++ suf.toArray) = some r := by
  intro ts
  induction ts with
  | nil => intro path b r b' h; simp [pathsFrom] at h
  | cons t ts ihts =>
    intro path b r b' h
    unfold pathsFrom at h
    by_cases hl : g.live[t]! = true
    · simp only [hl, ite_true] at h
      split at h
      · rename_i r' b'' hres
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨suf, hc, hch⟩ := ih _ _ _ _ hres
        refine ⟨t, List.mem_cons_self, hl, suf, ?_, hch⟩
        simpa using hc
      · rename_i b'' hres
        split at h
        · simp at h
        · obtain ⟨t', ht', hl', suf, hc, hch⟩ := ihts path b'' r b' h
          exact ⟨t', List.mem_cons_of_mem _ ht', hl', suf, hc, hch⟩
    · simp only [hl] at h
      obtain ⟨t', ht', hl', suf, hc, hch⟩ := ihts path b r b' h
      exact ⟨t', List.mem_cons_of_mem _ ht', hl', suf, hc, hch⟩

/-- What `paths` returns is `check` of an extension of the path along
live edges -/
theorem paths_spec {α : Type} (g : Graph) (check : Array Nat → Option α) :
    ∀ (fuel : Nat) (path : Array Nat) (b : Nat) (r : α) (b' : Nat),
      paths g check fuel path b = (some r, b') →
      ∃ suf, Chain g path.back! suf ∧ check (path ++ suf.toArray) = some r := by
  intro fuel
  induction fuel with
  | zero =>
    intro path b r b' h
    unfold paths at h
    split at h
    · simp at h
    · simp only [Prod.mk.injEq] at h
      exact ⟨[], trivial, by simpa using h.1⟩
  | succ fuel ih =>
    intro path b r b' h
    unfold paths at h
    obtain ⟨t, ht, hl, suf, hc, hch⟩ :=
      pathsFrom_spec g check fuel ih _ _ _ _ _ h
    refine ⟨t :: suf, ⟨ht, hl, hc⟩, ?_⟩
    have : path ++ (t :: suf).toArray = path.push t ++ suf.toArray := by
      apply Array.ext'
      simp
    rw [this]; exact hch

theorem checkPath_spec {g : Graph} {bad neg : LTL} {path r : Array Nat}
    (h : checkPath g bad neg path = some r) :
    r = path ∧ isCounterexample g bad neg path = true := by
  unfold checkPath at h
  split at h
  · simp only [Option.some.injEq] at h
    exact ⟨h.symm, by assumption⟩
  · simp at h

theorem searchFrom_spec (g : Graph) (bad neg : LTL) (k : Nat) :
    ∀ (ss : List Nat) (π : Array Nat), searchFrom g bad neg k ss = some π →
      ∃ s suf, s ∈ ss ∧ Chain g s suf ∧ π = (s :: suf).toArray ∧
        isCounterexample g bad neg π = true := by
  intro ss
  induction ss with
  | nil => intro π h; simp [searchFrom] at h
  | cons s ss ih =>
    intro π h
    unfold searchFrom at h
    generalize hp : paths g (checkPath g bad neg) k #[s] budget = pr at h
    obtain ⟨r1, b1⟩ := pr
    cases r1 with
    | some path =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨suf, hc, hch⟩ := paths_spec g _ k #[s] budget path b1 hp
      obtain ⟨hr, hcex⟩ := checkPath_spec hch
      refine ⟨s, suf, List.mem_cons_self, by simpa using hc, ?_, ?_⟩
      · simpa using hr
      · rw [hr]; exact hcex
    | none =>
      obtain ⟨s', suf, hs, hc, hπ, hcex⟩ := ih π h
      exact ⟨s', suf, List.mem_cons_of_mem _ hs, hc, hπ, hcex⟩

theorem searchLengths_spec (g : Graph) (bad neg : LTL) (starts : List Nat) :
    ∀ (ks : List Nat) (π : Array Nat), searchLengths g bad neg starts ks = some π →
      ∃ s suf, s ∈ starts ∧ Chain g s suf ∧ π = (s :: suf).toArray ∧
        isCounterexample g bad neg π = true := by
  intro ks
  induction ks with
  | nil => intro π h; simp [searchLengths] at h
  | cons k ks ih =>
    intro π h
    unfold searchLengths at h
    cases hf : searchFrom g bad neg k starts with
    | some path =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      exact searchFrom_spec g bad neg k starts path hf
    | none =>
      rw [hf] at h
      exact ih π h

/-- The path that `counterexample` returns is a path of the graph, and it
is a counterexample to the formula the property was turned into, in one of
two ways: no infinite continuation of the path satisfies the formula, or the
path closes a lasso on which it is false. -/
theorem counterexample_sound (g : Graph) (p : Property) (π : Array Nat)
    (h : counterexample g p = some π) :
    GraphPath g π ∧ ∃ φ, toLTL (counterexampleFormula p) = some φ ∧
      ((∀ ρ : Nat → State, (∀ i, i < π.size → ρ i = g.stateOf π[i]!) →
          ¬ LTL.Sat M ρ φ 0) ∨
       ∃ l, l + 1 < π.size ∧ π[l]! = π.back! ∧
          ¬ LTL.Sat M (lassoPath g π.pop l) φ 0) := by
  unfold counterexample at h
  cases hφ : toLTL (counterexampleFormula p) with
  | none => rw [hφ] at h; simp at h
  | some φ =>
    rw [hφ] at h
    simp only at h
    split at h
    · simp at h
    · cases hb : nnf false φ with
      | none => rw [hb] at h; simp at h
      | some bad =>
        cases hn : nnf true φ with
        | none => rw [hb, hn] at h; simp at h
        | some neg =>
          rw [hb, hn] at h
          simp only at h
          obtain ⟨s, suf, hs, hc, hπ, hcex⟩ := searchLengths_spec g bad neg _ _ π h
          have hs' := List.mem_filter.mp hs
          simp only [Bool.and_eq_true] at hs'
          have hgp : GraphPath g π := ⟨s, suf, hπ, hs'.2.1, hs'.2.2, hc⟩
          refine ⟨hgp, φ, rfl, ?_⟩
          have hpos : 0 < π.size := by rw [hπ]; simp
          unfold isCounterexample at hcex
          simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
            Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
            List.mem_range] at hcex
          rcases hcex with hw | ⟨l, hl, ⟨hl1, hl2⟩, hlasso⟩
          · refine Or.inl fun ρ hρ hsat => ?_
            have h1 := (nnf_sat M ρ φ bad false 0 hb).mpr hsat
            have h2 := weakAt_sound M g π ρ hρ bad 0 hpos h1
            rw [hw] at h2
            exact Bool.false_ne_true h2
          · refine Or.inr ⟨l, hl1, hl2, fun hsat => ?_⟩
            have hlt : l < π.pop.size := by rw [Array.size_pop]; omega
            have h1 := lassoAt_sound M g π.pop l hlt neg 0
              (by rw [lpos_zero hlt]; exact hlasso)
            have h2 := (nnf_sat M (lassoPath g π.pop l) φ neg true 0 hn).mp h1
            exact h2 hsat

end Explicit
end Smv
