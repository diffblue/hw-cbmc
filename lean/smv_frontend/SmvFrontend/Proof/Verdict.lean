/-
Module: soundness of the verdicts of the explicit-state checker

For a well-formed model whose graph `build` makes:

* `verdict_proved_sound`: `PROVED` implies `Property.Proved`, for CTL and
  LTL properties;
* `verdict_refuted_sound`: `REFUTED` of a CTL property implies that the
  property is not proved;
* `counterexample_refutes`: a counterexample that `counterexample` finds
  for an LTL property implies that the property is not proved.

The LTL formulas are checked through `universal`, a CTL formula that
implies the LTL formula on every path from the state (`universal_sound`);
it is not equivalent in general, which is why `REFUTED` of an LTL property
needs the counterexample.
-/

import SmvFrontend.Proof.Model
import SmvFrontend.Proof.Trace

namespace Smv
open Explicit

/-! ## `universal` -/

section
variable (M : Model)

theorem exists_min {P : Nat → Prop} (h : ∃ m, P m) : ∃ m, P m ∧ ∀ j < m, ¬ P j := by
  refine Classical.byContradiction fun hno => ?_
  have : ∀ m, ¬ P m := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih => intro hm; exact hno ⟨m, hm, fun j hj hpj => ih j hj hpj⟩
  obtain ⟨m, hm⟩ := h
  exact this m hm

/-- the path from position `i` on -/
def shift (π : Nat → State) (i : Nat) : Nat → State := fun j => π (i + j)

theorem shift_path {π : Nat → State} (h : M.Path π) (i : Nat) : M.Path (shift π i) :=
  fun j => h (i + j)

theorem same_refl (s : State) : M.Same s s := fun _ _ => rfl

theorem sat_tt (s : State) : CTL.Sat M CTL.tt s := by
  simp [CTL.tt, CTL.Sat, Holds, holds, TExpr.tt, eval]

theorem stateFormula_sat : ∀ (φ : LTL) (c : CTL), stateFormula φ = some c →
    ∀ π i, (CTL.Sat M c (π i) ↔ LTL.Sat M π φ i) := by
  intro φ
  induction φ with
  | atom e => intro c h π i; simp [stateFormula] at h; subst h; simp [CTL.Sat, LTL.Sat]
  | not φ ih =>
    intro c h π i
    cases hs : stateFormula φ with
    | none => simp [stateFormula, hs] at h
    | some c' =>
      simp [stateFormula, hs] at h; subst h
      simp [CTL.Sat, LTL.Sat, ih c' hs π i]
  | and φ ψ ih₁ ih₂ =>
    intro c h π i
    cases h1 : stateFormula φ <;> cases h2 : stateFormula ψ <;> simp [stateFormula, h1, h2] at h
    subst h
    simp [CTL.Sat, LTL.Sat, ih₁ _ h1 π i, ih₂ _ h2 π i]
  | or φ ψ ih₁ ih₂ =>
    intro c h π i
    cases h1 : stateFormula φ <;> cases h2 : stateFormula ψ <;> simp [stateFormula, h1, h2] at h
    subst h
    simp [CTL.Sat, LTL.Sat, ih₁ _ h1 π i, ih₂ _ h2 π i]
  | _ => intro c h; simp [stateFormula] at h

theorem sat_AX {ψ : CTL} {s : State} (h : CTL.Sat M (CTL.AX ψ) s) :
    ∀ π, M.Path π → M.Same (π 0) s → CTL.Sat M ψ (π 1) := by
  intro π hπ hs
  simp only [CTL.AX, CTL.Sat] at h
  exact Classical.byContradiction fun hn => h ⟨π, hπ, hs, hn⟩

theorem sat_AG {ψ : CTL} {s : State} (h : CTL.Sat M (CTL.AG ψ) s) :
    ∀ π, M.Path π → M.Same (π 0) s → ∀ k, CTL.Sat M ψ (π k) := by
  intro π hπ hs k
  simp only [CTL.AG, CTL.EF, CTL.Sat] at h
  exact Classical.byContradiction fun hn =>
    h ⟨π, hπ, hs, k, hn, fun j _ => sat_tt M (π j)⟩

/-- `universal φ` implies `φ` on every path, at every position -/
theorem universal_sound : ∀ (φ : LTL) (ψ : CTL), universal φ = some ψ →
    ∀ π, M.Path π → ∀ i, CTL.Sat M ψ (π i) → LTL.Sat M π φ i := by
  intro φ
  induction φ with
  | atom e =>
    intro ψ h π _ i hs
    simp [universal, stateFormula] at h; subst h
    exact (stateFormula_sat M (.atom e) _ (by simp [stateFormula]) π i).mp hs
  | not φ ih =>
    intro ψ h π _ i hs
    unfold universal at h
    split at h
    · rename_i c hc
      simp only [Option.some.injEq] at h; subst h
      exact (stateFormula_sat M _ _ hc π i).mp hs
    · simp at h
  | and a b iha ihb =>
    intro ψ h π hπ i hs
    unfold universal at h
    split at h
    · rename_i c hc
      simp only [Option.some.injEq] at h; subst h
      exact (stateFormula_sat M _ _ hc π i).mp hs
    · cases ha : universal a <;> cases hb : universal b <;> simp [ha, hb] at h
      subst h
      exact ⟨iha _ ha π hπ i hs.1, ihb _ hb π hπ i hs.2⟩
  | or a b iha ihb =>
    intro ψ h π hπ i hs
    unfold universal at h
    split at h
    · rename_i c hc
      simp only [Option.some.injEq] at h; subst h
      exact (stateFormula_sat M _ _ hc π i).mp hs
    · cases hsa : stateFormula a with
      | some sa =>
        cases hb : universal b <;> simp [hsa, hb] at h
        subst h
        rcases hs with hs | hs
        · exact Or.inl ((stateFormula_sat M _ _ hsa π i).mp hs)
        · exact Or.inr (ihb _ hb π hπ i hs)
      | none =>
        cases hsb : stateFormula b with
        | some sb =>
          cases ha : universal a <;> simp [hsa, hsb, ha] at h
          subst h
          rcases hs with hs | hs
          · exact Or.inl (iha _ ha π hπ i hs)
          · exact Or.inr ((stateFormula_sat M _ _ hsb π i).mp hs)
        | none => simp [hsa, hsb] at h
  | X a iha =>
    intro ψ h π hπ i hs
    unfold universal at h
    split at h
    · rename_i c hc
      simp only [Option.some.injEq] at h; subst h
      exact (stateFormula_sat M _ _ hc π i).mp hs
    · cases ha : universal a <;> simp [ha] at h
      subst h
      exact iha _ ha π hπ (i + 1)
        (sat_AX M hs (shift π i) (shift_path M hπ i) (same_refl M _))
  | R a b iha ihb =>
    intro ψ h π hπ i hs
    unfold universal at h
    split at h
    · rename_i c hc
      simp only [Option.some.injEq] at h; subst h
      exact (stateFormula_sat M _ _ hc π i).mp hs
    · by_cases hfalse : isFalse a = true
      · cases hb : universal b <;> simp [hb, hfalse] at h
        subst h
        intro k hk
        left
        have := sat_AG M hs (shift π i) (shift_path M hπ i) (same_refl M _) (k - i)
        simp only [shift, show i + (k - i) = k by omega] at this
        exact ihb _ hb π hπ k this
      · cases hsa : stateFormula a <;> cases hsb : stateFormula b <;>
          simp [hsa, hsb, hfalse] at h
        subst h
        intro k hk
        refine Classical.byContradiction fun hno => ?_
        simp only [not_or, not_exists, not_and] at hno
        simp only [CTL.AR, CTL.Sat] at hs
        apply hs
        refine ⟨shift π i, shift_path M hπ i, same_refl M _, k - i, ?_, fun j hj => ?_⟩
        · simp only [shift, show i + (k - i) = k by omega]
          rw [stateFormula_sat M _ _ hsb π k]; exact hno.1
        · simp only [shift]
          rw [stateFormula_sat M _ _ hsa π (i + j)]
          exact hno.2 (i + j) (by omega) (by omega)
  | U a b iha ihb =>
    intro ψ h π hπ i hs
    unfold universal at h
    split at h
    · rename_i c hc
      simp only [Option.some.injEq] at h; subst h
      exact (stateFormula_sat M _ _ hc π i).mp hs
    · cases hsa : stateFormula a with
      | none => simp [hsa] at h
      | some sa =>
      cases hsb : stateFormula b with
      | none => simp [hsa, hsb] at h
      | some sb =>
      simp [hsa, hsb] at h
      subst h
      simp only [CTL.AU, CTL.Sat, not_or] at hs
      obtain ⟨hnoEU, hnoEG⟩ := hs
      have hb : ∃ m, CTL.Sat M sb (π (i + m)) :=
        Classical.byContradiction fun hno => hnoEG ⟨shift π i, shift_path M hπ i,
          same_refl M _, fun m hm => hno ⟨m, hm⟩⟩
      obtain ⟨m, hm, hmin⟩ := exists_min hb
      refine ⟨i + m, by omega, (stateFormula_sat M _ _ hsb π _).mp hm, fun j hij hjm => ?_⟩
      rw [← stateFormula_sat M _ _ hsa π j]
      refine Classical.byContradiction fun hna => hnoEU ⟨shift π i, shift_path M hπ i,
        same_refl M _, j - i, ?_, fun j' hj' => ?_⟩
      · simp only [shift, show i + (j - i) = j by omega]
        refine ⟨hna, fun hsbj => hmin (j - i) (by omega) ?_⟩
        simp only [show i + (j - i) = j by omega]; exact hsbj
      · exact hmin j' (by omega)
  | _ => intro ψ h; simp [universal, stateFormula] at h

end

/-! ## Scoping -/

/-- every atom of the formula reads only the variables `N` -/
def LTL.Scoped (N : List String) : LTL → Prop
  | .atom e => e.scoped N = true
  | .not φ | .X φ | .Y φ | .Z φ => φ.Scoped N
  | .and φ ψ | .or φ ψ | .U φ ψ | .R φ ψ | .S φ ψ | .T φ ψ => φ.Scoped N ∧ ψ.Scoped N

theorem tt_scoped (N : List String) : CTL.tt.Scoped N := by
  simp [CTL.tt, CTL.Scoped, TExpr.tt, TExpr.scoped]

theorem nnf_scoped {N : List String} : ∀ (φ ψ : LTL) (n : Bool), nnf n φ = some ψ →
    φ.Scoped N → ψ.Scoped N := by
  intro φ
  induction φ with
  | atom e => intro ψ n h hs; cases n <;> simp [nnf] at h <;> subst h <;> simpa [LTL.Scoped] using hs
  | not φ ih => intro ψ n h hs; exact ih ψ (!n) (by simpa [nnf] using h) hs
  | and a b iha ihb =>
    intro ψ n h hs
    obtain ⟨x, y, hx, hy, rfl⟩ := nnf_and n _ _ _ h
    cases n <;> exact ⟨iha x _ hx hs.1, ihb y _ hy hs.2⟩
  | or a b iha ihb =>
    intro ψ n h hs
    obtain ⟨x, y, hx, hy, rfl⟩ := nnf_or n _ _ _ h
    cases n <;> exact ⟨iha x _ hx hs.1, ihb y _ hy hs.2⟩
  | X a iha =>
    intro ψ n h hs
    obtain ⟨x, hx, rfl⟩ := nnf_X n _ _ h
    exact iha x _ hx hs
  | U a b iha ihb =>
    intro ψ n h hs
    obtain ⟨x, y, hx, hy, rfl⟩ := nnf_U n _ _ _ h
    cases n <;> exact ⟨iha x _ hx hs.1, ihb y _ hy hs.2⟩
  | R a b iha ihb =>
    intro ψ n h hs
    obtain ⟨x, y, hx, hy, rfl⟩ := nnf_R n _ _ _ h
    cases n <;> exact ⟨iha x _ hx hs.1, ihb y _ hy hs.2⟩
  | _ => intro ψ n h; cases n <;> simp [nnf] at h

theorem stateFormula_scoped {N : List String} : ∀ (φ : LTL) (c : CTL),
    stateFormula φ = some c → φ.Scoped N → c.Scoped N := by
  intro φ
  induction φ with
  | atom e => intro c h hs; simp [stateFormula] at h; subst h; exact hs
  | not φ ih =>
    intro c h hs
    cases h1 : stateFormula φ <;> simp [stateFormula, h1] at h
    subst h; simp only [CTL.Scoped]; exact ih _ h1 hs
  | and a b iha ihb =>
    intro c h hs
    cases h1 : stateFormula a <;> cases h2 : stateFormula b <;> simp [stateFormula, h1, h2] at h
    subst h; exact ⟨iha _ h1 hs.1, ihb _ h2 hs.2⟩
  | or a b iha ihb =>
    intro c h hs
    cases h1 : stateFormula a <;> cases h2 : stateFormula b <;> simp [stateFormula, h1, h2] at h
    subst h; exact ⟨iha _ h1 hs.1, ihb _ h2 hs.2⟩
  | _ => intro c h; simp [stateFormula] at h

theorem universal_scoped {N : List String} : ∀ (φ : LTL) (ψ : CTL),
    universal φ = some ψ → φ.Scoped N → ψ.Scoped N := by
  intro φ
  induction φ with
  | atom e => intro ψ h hs; simp [universal, stateFormula] at h; subst h; exact hs
  | not φ _ =>
    intro ψ h hs
    unfold universal at h
    split at h
    · rename_i c hc; simp only [Option.some.injEq] at h; subst h
      exact stateFormula_scoped _ _ hc hs
    · simp at h
  | and a b iha ihb =>
    intro ψ h hs
    unfold universal at h
    split at h
    · rename_i c hc; simp only [Option.some.injEq] at h; subst h
      exact stateFormula_scoped _ _ hc hs
    · cases ha : universal a <;> cases hb : universal b <;> simp [ha, hb] at h
      subst h; exact ⟨iha _ ha hs.1, ihb _ hb hs.2⟩
  | or a b iha ihb =>
    intro ψ h hs
    unfold universal at h
    split at h
    · rename_i c hc; simp only [Option.some.injEq] at h; subst h
      exact stateFormula_scoped _ _ hc hs
    · cases hsa : stateFormula a with
      | some sa =>
        cases hb : universal b <;> simp [hsa, hb] at h
        subst h; exact ⟨stateFormula_scoped _ _ hsa hs.1, ihb _ hb hs.2⟩
      | none =>
        cases hsb : stateFormula b with
        | some sb =>
          cases ha : universal a <;> simp [hsa, hsb, ha] at h
          subst h; exact ⟨iha _ ha hs.1, stateFormula_scoped _ _ hsb hs.2⟩
        | none => simp [hsa, hsb] at h
  | X a iha =>
    intro ψ h hs
    unfold universal at h
    split at h
    · rename_i c hc; simp only [Option.some.injEq] at h; subst h
      exact stateFormula_scoped _ _ hc hs
    · cases ha : universal a <;> simp [ha] at h
      subst h; simp only [CTL.AX, CTL.Scoped]; exact iha _ ha hs
  | R a b iha ihb =>
    intro ψ h hs
    unfold universal at h
    split at h
    · rename_i c hc; simp only [Option.some.injEq] at h; subst h
      exact stateFormula_scoped _ _ hc hs
    · by_cases hfalse : isFalse a = true
      · cases hb : universal b <;> simp [hb, hfalse] at h
        subst h
        simp only [CTL.AG, CTL.EF, CTL.Scoped]
        exact ⟨tt_scoped N, ihb _ hb hs.2⟩
      · cases hsa : stateFormula a <;> cases hsb : stateFormula b <;>
          simp [hsa, hsb, hfalse] at h
        subst h
        simp only [CTL.AR, CTL.Scoped]
        exact ⟨stateFormula_scoped _ _ hsa hs.1, stateFormula_scoped _ _ hsb hs.2⟩
  | U a b iha ihb =>
    intro ψ h hs
    unfold universal at h
    split at h
    · rename_i c hc; simp only [Option.some.injEq] at h; subst h
      exact stateFormula_scoped _ _ hc hs
    · cases hsa : stateFormula a with
      | none => simp [hsa] at h
      | some sa =>
      cases hsb : stateFormula b with
      | none => simp [hsa, hsb] at h
      | some sb =>
      simp [hsa, hsb] at h
      subst h
      have h1 := stateFormula_scoped (N := N) _ _ hsa hs.1
      have h2 := stateFormula_scoped (N := N) _ _ hsb hs.2
      simp only [CTL.AU, CTL.Scoped]
      exact ⟨⟨h2, h1, h2⟩, h2⟩
  | _ => intro ψ h; simp [universal, stateFormula] at h

/-! ## The verdicts -/

theorem build_ok {M : Model} {limit : Nat} {g : Graph} (h : build M limit = .ok g) :
    ∃ ds, g = graphOf M ds ∧ ds.length = M.vars.length ∧
      ∀ i (h1 : i < M.vars.length) (h2 : i < ds.length),
        M.vars[i].2.domain limit = some ds[i] := by
  unfold build at h
  cases hd : domains limit M.vars 1 with
  | error e => rw [hd] at h; simp [bind, Except.bind] at h
  | ok ds =>
    rw [hd] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨hl, hall⟩ := domains_ok limit M.vars 1 ds hd
    exact ⟨ds, h.symm, hl, hall⟩

/-- the CTL formula that `verdict` checks -/
def checkedFormula (p : Property) : Option CTL :=
  if p.ltl then (toLTL p.formula) >>= nnf false >>= universal else toCTL p.formula

theorem verdict_eq (g : Graph) (p : Property) : verdict g p =
    match checkedFormula p with
    | none => .unsupported (if p.ltl then "LTL formula" else "formula")
    | some φ =>
      if (List.range g.states.size).all (fun k =>
          !(g.initial[k]! && (cl g g.live)[k]!) || (check g φ)[k]!) then .proved
      else .refuted := rfl

theorem verdict_proved {g : Graph} {p : Property} (h : verdict g p = .proved) :
    ∃ ψ, checkedFormula p = some ψ ∧ ∀ k < g.states.size, g.initial[k]! = true →
      (cl g g.live)[k]! = true → (check g ψ)[k]! = true := by
  rw [verdict_eq] at h
  split at h
  · simp at h
  · rename_i ψ hψ
    split at h
    · rename_i hok
      refine ⟨ψ, hψ, fun k hk hi hc => ?_⟩
      rw [List.all_eq_true] at hok
      have := hok k (List.mem_range.mpr hk)
      simpa [hi, hc] using this
    · simp at h

theorem verdict_refuted {g : Graph} {p : Property} (h : verdict g p = .refuted) :
    ∃ ψ, checkedFormula p = some ψ ∧ ∃ k < g.states.size, g.initial[k]! = true ∧
      (cl g g.live)[k]! = true ∧ (check g ψ)[k]! = false := by
  rw [verdict_eq] at h
  split at h
  · simp at h
  · rename_i ψ hψ
    split at h
    · simp at h
    · rename_i hok
      refine ⟨ψ, hψ, ?_⟩
      simp only [List.all_eq_true, List.mem_range] at hok
      obtain ⟨k, hk, hno⟩ : ∃ k, k < g.states.size ∧
          ¬ (!(g.initial[k]! && (cl g g.live)[k]!) || (check g ψ)[k]!) = true :=
        Classical.byContradiction fun hn => hok fun k hk =>
          Classical.byContradiction fun hk' => hn ⟨k, hk, hk'⟩
      refine ⟨k, hk, ?_⟩
      cases h1 : g.initial[k]! <;> cases h2 : (cl g g.live)[k]! <;>
        cases h3 : (check g ψ)[k]! <;> simp_all

theorem lift_none (g : Graph) (k : Nat) : g.lift (fun _ => none) k = g.stateOf k := by
  funext x
  simp only [Graph.lift]
  split
  · rfl
  · rename_i hx; exact (stateOf_none hx).symm

theorem lpos_succ {n l : Nat} (hl : l < n) (m : Nat) :
    lpos n l (m + 1) = if lpos n l m + 1 < n then lpos n l m + 1 else l := by
  rw [← lpos_add hl m 1]
  have ha := lpos_lt hl m
  generalize lpos n l m = a at ha ⊢
  unfold lpos
  by_cases h1 : a + 1 < l
  · simp [h1, show a + 1 < n by omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a + 1 < n
    · simp only [h2, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [h2, ↓reduceIte]
      rw [show a + 1 - l = n - l by omega, Nat.mod_self]; omega

theorem chain_facts {g : Graph} (hg : g.OK) : ∀ (ts : List Nat) (a : Nat), Chain g a ts →
    a < g.states.size → ∀ i, i < ts.length →
      (a :: ts).getD (i + 1) 0 ∈ (g.succ[(a :: ts).getD i 0]!).toList ∧
      (a :: ts).getD (i + 1) 0 < g.states.size ∧ g.live[(a :: ts).getD (i + 1) 0]! = true
  | [], _, _, _, i, hi => absurd hi (by simp)
  | t :: ts, a, ⟨ht, hl, hc⟩, ha, i, hi => by
    have htn := hg.succ_lt a ha t ht
    cases i with
    | zero =>
      show t ∈ (g.succ[a]!).toList ∧ t < g.states.size ∧ g.live[t]! = true
      exact ⟨ht, htn, hl⟩
    | succ i =>
      have := chain_facts hg ts t hc htn i (by simp at hi; omega)
      simpa using this

section
variable {M : Model} {ds : List (List Value)} {limit : Nat}
  (hdl : ds.length = M.vars.length)
  (hdd : ∀ i (h1 : i < M.vars.length) (h2 : i < ds.length),
    M.vars[i].2.domain limit = some ds[i])
  (hwf : M.WellFormed)
local notation "𝔾" => graphOf M ds

include hdl hdd hwf

/-- a model state from which an infinite path starts is live in the graph -/
theorem cl_live_of_live {s : State} {k : Nat} (hk : k < (𝔾).states.size) (hs : (𝔾).Rep s k)
    (hl : M.Live s) : (cl (𝔾) (𝔾).live)[k]! = true := by
  obtain ⟨π, hπ, hsame⟩ := hl
  obtain ⟨p, hp, hrep⟩ := graph_path hdl hdd hwf hπ
  rw [cl_get hk]
  exact ⟨p 0, same_mem_cls hdl hdd hwf hk (hrep 0).2 hs (hrep 0).1 hsame,
    path_live (graphOf_ok M ds) hp 0⟩

/-- a state of the graph that is live in the sense of `cl` is live in the model -/
theorem live_of_cl_live {k : Nat} (hk : k < (𝔾).states.size) (j : State)
    (h : (cl (𝔾) (𝔾).live)[k]! = true) : M.Live ((𝔾).lift j k) := by
  rw [cl_get hk] at h
  obtain ⟨u, hu, hlu⟩ := h
  have hu' := (graphOf_ok M ds).cls_lt k hk u hu
  obtain ⟨p, hp, h0⟩ := (live_iff (graphOf_ok M ds) hu').mp hlu
  refine ⟨fun i => (𝔾).lift ((𝔾).lift j k) (p i), model_path hdl hdd hwf _ hp, ?_⟩
  simp only [h0]
  exact cls_same hdl hdd hwf hk (lift_rep _ j k) hu

theorem ctl_proved {p : Property} (hl : p.ltl = false)
    (hsc : ∀ φ, toCTL p.formula = some φ → φ.Scoped M.names)
    (hv : verdict (𝔾) p = .proved) : p.Proved M := by
  obtain ⟨ψ, hψ, hok⟩ := verdict_proved hv
  simp only [checkedFormula, hl, Bool.false_eq_true, ↓reduceIte] at hψ
  simp only [Property.Proved, hl, Bool.false_eq_true, ↓reduceIte]
  refine ⟨ψ, hψ, fun s hinit hlive => ?_⟩
  obtain ⟨k, hk, hs⟩ := exists_rep hdl hdd hwf hinit.1 hinit.2.1
  have hc := hok k hk ((init_iff hwf hk hs).mp hinit.2.2)
    (cl_live_of_live hdl hdd hwf hk hs hlive)
  rw [check_iff (graphOf_ok M ds) ψ k hk] at hc
  exact (gsat_iff hdl hdd hwf ψ (hsc ψ hψ) s k hk hs).mp hc

theorem ctl_refuted {p : Property} (hl : p.ltl = false)
    (hsc : ∀ φ, toCTL p.formula = some φ → φ.Scoped M.names)
    (hv : verdict (𝔾) p = .refuted) : ¬ p.Proved M := by
  obtain ⟨ψ, hψ, k, hk, hinit, hcl, hno⟩ := verdict_refuted hv
  simp only [checkedFormula, hl, Bool.false_eq_true, ↓reduceIte] at hψ
  simp only [Property.Proved, hl, Bool.false_eq_true, ↓reduceIte]
  rintro ⟨φ, hφ, hall⟩
  rw [hψ] at hφ
  injection hφ with hφ
  subst hφ
  let s := (𝔾).lift (fun _ => none) k
  have := hall s (lift_initial hdl hdd hwf _ hk hinit) (live_of_cl_live hdl hdd hwf hk _ hcl)
  rw [← gsat_iff hdl hdd hwf ψ (hsc ψ hψ) s k hk (lift_rep _ _ k),
    ← check_iff (graphOf_ok M ds) ψ k hk, hno] at this
  cases this

theorem ltl_proved {p : Property} (hl : p.ltl = true)
    (hsc : ∀ φ, toLTL p.formula = some φ → φ.Scoped M.names)
    (hv : verdict (𝔾) p = .proved) : p.Proved M := by
  obtain ⟨ψ, hψ, hok⟩ := verdict_proved hv
  simp only [checkedFormula, hl, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hψ
  obtain ⟨φ', ⟨φ, hφ, hn⟩, hu⟩ := hψ
  simp only [Property.Proved, hl, ↓reduceIte]
  refine ⟨φ, hφ, fun π hπ hinit => ?_⟩
  obtain ⟨k, hk, hs⟩ := exists_rep hdl hdd hwf hinit.1 hinit.2.1
  have hc := hok k hk ((init_iff hwf hk hs).mp hinit.2.2)
    (cl_live_of_live hdl hdd hwf hk hs ⟨π, hπ, same_refl M _⟩)
  have hψsc := universal_scoped φ' ψ hu (nnf_scoped φ φ' false hn (hsc φ hφ))
  rw [check_iff (graphOf_ok M ds) ψ k hk,
    gsat_iff hdl hdd hwf ψ hψsc (π 0) k hk hs] at hc
  have := universal_sound M φ' ψ hu π hπ 0 hc
  simpa using (nnf_sat M π φ φ' false 0 hn).mp this

/-- A counterexample that `counterexample` finds refutes an LTL property -/
theorem ltl_counterexample {p : Property} (hl : p.ltl = true) {π : Array Nat}
    (hc : counterexample (𝔾) p = some π) : ¬ p.Proved M := by
  have hg := graphOf_ok M ds
  obtain ⟨⟨s, suf, hπ, hinit, hlive, hchain⟩, φ, hφ, hcex⟩ := counterexample_sound M (𝔾) p π hc
  have hf : counterexampleFormula p = p.formula := by simp [counterexampleFormula, hl]
  rw [hf] at hφ
  simp only [Property.Proved, hl, ↓reduceIte]
  rintro ⟨φ', hφ', hall⟩
  rw [hφ] at hφ'
  injection hφ' with hφ'
  subst hφ'
  have hs : s < (𝔾).states.size := by
    refine Classical.byContradiction fun hn => ?_
    have : (𝔾).initial.size = (𝔾).states.size := by rw [graphOf_initial]; simp
    rw [getElem!_neg (𝔾).initial s (by omega)] at hinit
    cases hinit
  have hfacts := chain_facts hg suf s hchain hs
  have hlt : ∀ i < suf.length + 1, (s :: suf).getD i 0 < (𝔾).states.size := by
    intro i hi
    cases i with
    | zero => simpa using hs
    | succ i => exact (hfacts i (by omega)).2.1
  have hπget : ∀ i, π[i]! = (s :: suf).getD i 0 := by
    intro i; rw [hπ]; simp [List.getElem!_eq_getElem?_getD]
  have hsize : π.size = suf.length + 1 := by rw [hπ]; simp
  rcases hcex with hbad | ⟨l, hl1, hback, hlasso⟩
  · -- the bad prefix, continued by an infinite path from its last state
    have hlast : (𝔾).live[(s :: suf).getD suf.length 0]! = true := by
      cases hsl : suf.length with
      | zero => simpa using hlive
      | succ j => exact (hfacts j (by omega)).2.2
    obtain ⟨q, hq, hq0⟩ := (live_iff hg (hlt _ (by omega))).mp hlast
    let c : Nat → Nat := fun i =>
      if i < suf.length + 1 then (s :: suf).getD i 0 else q (i - suf.length)
    have hcq : ∀ i, suf.length ≤ i → c i = q (i - suf.length) := by
      intro i hi
      simp only [c]
      split
      · rename_i h
        have : i = suf.length := by omega
        subst this; simp [hq0]
      · rfl
    have hcpath : (𝔾).GPath c := by
      intro i
      by_cases hi : i + 1 < suf.length + 1
      · have h1 : c i = (s :: suf).getD i 0 := by simp [c, show i < suf.length + 1 by omega]
        have h2 : c (i + 1) = (s :: suf).getD (i + 1) 0 := by simp [c, hi]
        rw [h1, h2]
        exact ⟨hlt i (by omega), (hfacts i (by omega)).1⟩
      · rw [hcq i (by omega), hcq (i + 1) (by omega), show i + 1 - suf.length = i - suf.length + 1 by omega]
        exact hq (i - suf.length)
    let ρ := fun i => (𝔾).lift (fun _ => none) (c i)
    have hρ : M.Path ρ := model_path hdl hdd hwf _ hcpath
    have hρ0 : M.Initial (ρ 0) :=
      lift_initial hdl hdd hwf _ (hcpath 0).1 (by simpa [c] using hinit)
    refine hbad ρ (fun i hi => ?_) (hall ρ hρ hρ0)
    simp only [ρ, lift_none, hπget i, c, show i < suf.length + 1 by omega, ↓reduceIte]
  · -- the lasso
    have hpop : ∀ j, j < suf.length → π.pop[j]! = (s :: suf).getD j 0 := by
      intro j hj
      rw [getElem!_pos π.pop j (by simp; omega), Array.getElem_pop,
        ← getElem!_pos π j (by omega), hπget]
    have hpsize : π.pop.size = suf.length := by simp [hsize]
    have hl' : l < suf.length := by omega
    let d : Nat → Nat := fun m => π.pop[lpos π.pop.size l m]!
    have hd : ∀ m, d m = (s :: suf).getD (lpos suf.length l m) 0 := by
      intro m
      simp only [d, hpsize]
      exact hpop _ (lpos_lt hl' m)
    have hdpath : (𝔾).GPath d := by
      intro m
      have ha := lpos_lt hl' m
      refine ⟨by rw [hd]; exact hlt _ (by omega), ?_⟩
      rw [hd, hd, lpos_succ hl' m]
      split
      · exact (hfacts _ ha).1
      · rename_i h
        have hlb : (s :: suf).getD l 0 = (s :: suf).getD (lpos suf.length l m + 1) 0 := by
          rw [← hπget, hback, show lpos suf.length l m + 1 = suf.length by omega,
            Array.back!, hsize, Nat.add_sub_cancel, hπget]
        rw [hlb]
        exact (hfacts _ ha).1
    have hρ := model_path hdl hdd hwf (fun _ => none) hdpath
    have hρ0 : M.Initial ((𝔾).lift (fun _ => none) (d 0)) := by
      refine lift_initial hdl hdd hwf _ (hdpath 0).1 ?_
      rw [hd, lpos_zero hl']
      simpa using hinit
    apply hlasso
    have heq : lassoPath (𝔾) π.pop l = fun m => (𝔾).lift (fun _ => none) (d m) := by
      funext m; simp only [lassoPath, lift_none, d]
    rw [heq]
    exact hall _ hρ hρ0

end

/-! ## Scoping of the formulas -/


theorem foldl_and_scoped {N : List String} : ∀ (φs : List LTL) (acc : LTL),
    acc.Scoped N → (∀ x ∈ φs, x.Scoped N) → (φs.foldl .and acc).Scoped N
  | [], acc, h, _ => by simpa using h
  | x :: xs, acc, h, hx => by
    simp only [List.foldl_cons]
    exact foldl_and_scoped xs _ ⟨h, hx x List.mem_cons_self⟩ fun y hy => hx y (List.mem_cons_of_mem _ hy)

theorem foldl_or_scoped {N : List String} : ∀ (φs : List LTL) (acc : LTL),
    acc.Scoped N → (∀ x ∈ φs, x.Scoped N) → (φs.foldl .or acc).Scoped N
  | [], acc, h, _ => by simpa using h
  | x :: xs, acc, h, hx => by
    simp only [List.foldl_cons]
    exact foldl_or_scoped xs _ ⟨h, hx x List.mem_cons_self⟩ fun y hy => hx y (List.mem_cons_of_mem _ hy)

mutual
theorem toLTL_scoped {N : List String} : ∀ (e : TExpr) (φ : LTL), toLTL e = some φ →
    e.scoped N = true → φ.Scoped N
  | .app op args t, φ, h, hs => by
    unfold toLTL at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact hs
    · have hl : ∀ φs, toLTLList args = some φs → ∀ x ∈ φs, x.Scoped N :=
        fun φs h' => toLTLList_scoped args φs h' (by simpa [TExpr.scoped] using hs)
      simp only [TExpr.scoped] at hs
      cases op <;> rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      all_goals first
        | contradiction
        | skip
      all_goals simp only [TExpr.scopedList, Bool.and_eq_true, and_true] at hs
      all_goals first
        | (simp only [Option.map_eq_some_iff] at h
           obtain ⟨x, hx, rfl⟩ := h
           have := toLTL_scoped _ x hx hs
           simp_all [LTL.Scoped, LTL.F, LTL.G, LTL.H, LTL.O, LTL.tt, LTL.ff, TExpr.tt,
             TExpr.ff, TExpr.scoped])
        | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
           obtain ⟨x, hx, y, hy, rfl⟩ := h
           have h1 := toLTL_scoped _ x hx hs.1
           have h2 := toLTL_scoped _ y hy hs.2
           simp_all [LTL.Scoped, LTL.implies, LTL.iff])
        | (exact toLTL_scoped _ φ h hs)
        | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
           obtain ⟨φs, hφs, x, hx, rfl⟩ := h
           have hall := hl (x :: φs) (by rw [toLTLList, hx, hφs]; rfl)
           first
           | exact foldl_and_scoped φs x (hall x List.mem_cons_self)
               fun y hy => hall y (List.mem_cons_of_mem _ hy)
           | exact foldl_or_scoped φs x (hall x List.mem_cons_self)
               fun y hy => hall y (List.mem_cons_of_mem _ hy))
  | .const .., φ, h, hs | .var .., φ, h, hs | .define .., φ, h, hs | .typecast .., φ, h, hs
  | .cases .., φ, h, hs => by
    unfold toLTL at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; exact hs
theorem toLTLList_scoped {N : List String} : ∀ (es : List TExpr) (φs : List LTL),
    toLTLList es = some φs → TExpr.scopedList N es = true → ∀ x ∈ φs, x.Scoped N
  | [], φs, h, _ => by simp [toLTLList] at h; subst h; simp
  | e :: es, φs, h, hs => by
    simp only [TExpr.scopedList, Bool.and_eq_true] at hs
    simp only [toLTLList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φ, hφ, φs', hφs', rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact toLTL_scoped e x hφ hs.1
    · exact toLTLList_scoped es φs' hφs' hs.2 x hx
end
theorem ctl_foldl_and_scoped {N : List String} : ∀ (φs : List CTL) (acc : CTL),
    acc.Scoped N → (∀ x ∈ φs, x.Scoped N) → (φs.foldl .and acc).Scoped N
  | [], acc, h, _ => by simpa using h
  | x :: xs, acc, h, hx => by
    simp only [List.foldl_cons]
    exact ctl_foldl_and_scoped xs _ ⟨h, hx x List.mem_cons_self⟩
      fun y hy => hx y (List.mem_cons_of_mem _ hy)

theorem ctl_foldl_or_scoped {N : List String} : ∀ (φs : List CTL) (acc : CTL),
    acc.Scoped N → (∀ x ∈ φs, x.Scoped N) → (φs.foldl .or acc).Scoped N
  | [], acc, h, _ => by simpa using h
  | x :: xs, acc, h, hx => by
    simp only [List.foldl_cons]
    exact ctl_foldl_or_scoped xs _ ⟨h, hx x List.mem_cons_self⟩
      fun y hy => hx y (List.mem_cons_of_mem _ hy)

theorem foldAnd_scoped {N : List String} {φs : List CTL} {φ : CTL}
    (h : CTL.foldAnd φs = some φ) (hs : ∀ x ∈ φs, x.Scoped N) : φ.Scoped N := by
  cases φs with
  | nil => simp [CTL.foldAnd] at h; subst h; exact tt_scoped N
  | cons x xs =>
    simp [CTL.foldAnd] at h; subst h
    exact ctl_foldl_and_scoped xs x (hs x List.mem_cons_self)
      fun y hy => hs y (List.mem_cons_of_mem _ hy)

theorem foldOr_scoped {N : List String} {φs : List CTL} {φ : CTL}
    (h : CTL.foldOr φs = some φ) (hs : ∀ x ∈ φs, x.Scoped N) : φ.Scoped N := by
  cases φs with
  | nil => simp [CTL.foldOr] at h; subst h; exact tt_scoped N
  | cons x xs =>
    simp [CTL.foldOr] at h; subst h
    exact ctl_foldl_or_scoped xs x (hs x List.mem_cons_self)
      fun y hy => hs y (List.mem_cons_of_mem _ hy)

mutual
theorem toCTL_scoped {N : List String} : ∀ (e : TExpr) (φ : CTL), toCTL e = some φ →
    e.scoped N = true → φ.Scoped N
  | .app op args t, φ, h, hs => by
    unfold toCTL at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact hs
    · have hl : ∀ φs, toCTLList args = some φs → ∀ x ∈ φs, x.Scoped N :=
        fun φs h' => toCTLList_scoped args φs h' (by simpa [TExpr.scoped] using hs)
      simp only [TExpr.scoped] at hs
      cases op <;> rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      all_goals first
        | contradiction
        | skip
      all_goals simp only [TExpr.scopedList, Bool.and_eq_true, and_true] at hs
      all_goals first
        | (simp only [Option.map_eq_some_iff] at h
           obtain ⟨x, hx, rfl⟩ := h
           have := toCTL_scoped _ x hx hs
           simp_all [CTL.Scoped, CTL.AX, CTL.AF, CTL.AG, CTL.EF, CTL.ABF, CTL.ABG, CTL.tt,
             TExpr.tt, TExpr.scoped])
        | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
           obtain ⟨x, hx, y, hy, rfl⟩ := h
           have h1 := toCTL_scoped _ x hx hs.1
           have h2 := toCTL_scoped _ y hy hs.2
           simp_all [CTL.Scoped, CTL.implies, CTL.iff, CTL.AU, CTL.AR, CTL.ER])
        | (exact toCTL_scoped _ φ h hs)
        | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
           obtain ⟨φs, hφs, hf⟩ := h
           first
           | exact foldAnd_scoped hf (hl φs hφs)
           | exact foldOr_scoped hf (hl φs hφs))
  | .const .., φ, h, hs | .var .., φ, h, hs | .define .., φ, h, hs | .typecast .., φ, h, hs
  | .cases .., φ, h, hs => by
    unfold toCTL at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; exact hs
theorem toCTLList_scoped {N : List String} : ∀ (es : List TExpr) (φs : List CTL),
    toCTLList es = some φs → TExpr.scopedList N es = true → ∀ x ∈ φs, x.Scoped N
  | [], φs, h, _ => by simp [toCTLList] at h; subst h; simp
  | e :: es, φs, h, hs => by
    simp only [TExpr.scopedList, Bool.and_eq_true] at hs
    simp only [toCTLList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨φ, hφ, φs', hφs', rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact toCTL_scoped e x hφ hs.1
    · exact toCTLList_scoped es φs' hφs' hs.2 x hx
end

/-! ## Headline theorems -/

/-- `PROVED` is sound -/
theorem verdict_proved_sound {M : Model} {limit : Nat} {g : Graph} {p : Property}
    (hb : build M limit = .ok g) (hwf : M.WellFormed) (hsc : p.formula.scoped M.names = true)
    (hv : verdict g p = .proved) : p.Proved M := by
  obtain ⟨ds, rfl, hdl, hdd⟩ := build_ok hb
  cases hl : p.ltl
  · exact ctl_proved hdl hdd hwf hl (fun φ h => toCTL_scoped _ φ h hsc) hv
  · exact ltl_proved hdl hdd hwf hl (fun φ h => toLTL_scoped _ φ h hsc) hv

/-- `REFUTED` of a CTL property is sound -/
theorem verdict_refuted_sound {M : Model} {limit : Nat} {g : Graph} {p : Property}
    (hb : build M limit = .ok g) (hwf : M.WellFormed) (hsc : p.formula.scoped M.names = true)
    (hl : p.ltl = false) (hv : verdict g p = .refuted) : ¬ p.Proved M := by
  obtain ⟨ds, rfl, hdl, hdd⟩ := build_ok hb
  exact ctl_refuted hdl hdd hwf hl (fun φ h => toCTL_scoped _ φ h hsc) hv

/-- A counterexample to an LTL property refutes it -/
theorem counterexample_refutes {M : Model} {limit : Nat} {g : Graph} {p : Property}
    {π : Array Nat} (hb : build M limit = .ok g) (hwf : M.WellFormed) (hl : p.ltl = true)
    (hc : counterexample g p = some π) : ¬ p.Proved M := by
  obtain ⟨ds, rfl, hdl, hdd⟩ := build_ok hb
  exact ltl_counterexample hdl hdd hwf hl hc

end Smv
