/-
Module: soundness of the LTL verdicts of the product construction

For a well-formed model whose graph `build` makes, and an LTL property
whose formula reads only variables of the model (`Impl/Product.lean`):

* `ltlVerdict_proved_sound`: `PROVED` implies `Property.Proved`;
* `ltlVerdict_refuted_sound`: `REFUTED` implies that it is not proved.

The automaton is trusted only through `Ltl2tgba.translate_correct`: it
accepts exactly the words that violate the formula.  `fair` is complete
(`fair_complete`): every state from which an accepting path starts is in
it, so `PROVED` is sound.  `REFUTED` rests on the lasso that `checkLasso`
accepted (`lasso_path`), not on `fair`.
-/

import SmvFrontend.Proof.Verdict
import SmvFrontend.Impl.Product
import Ltl2tgba.Proof.Pipeline
import Ltl2tgba.Proof.AccCond

namespace Smv
open Explicit

/-! ## The formula for the translator -/

theorem apName_inj {i j : Nat} (h : apName i = apName j) : i = j := by
  have := congrArg String.length h
  simp [apName] at this
  omega

theorem valOf_lt : ∀ (bits : List Bool) (j i : Nat), i < j → valOf bits j (apName i) = false := by
  intro bits
  induction bits with
  | nil => intro j i _; simp [valOf]
  | cons b bs ih =>
    intro j i hij
    have hne : (apName j == apName i) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have := apName_inj h; omega
    simp only [valOf, hne, Bool.false_and, Bool.false_or]
    exact ih (j + 1) i (by omega)

theorem valOf_apName : ∀ (bits : List Bool) (j i : Nat),
    valOf bits j (apName (j + i)) = bits.getD i false := by
  intro bits
  induction bits with
  | nil => intro j i; simp [valOf]
  | cons b bs ih =>
    intro j i
    cases i with
    | zero => simp [valOf, valOf_lt bs (j + 1) j (by omega)]
    | succ i =>
      have hne : (apName j == apName (j + (i + 1))) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; have := apName_inj h; omega
      simp only [valOf, hne, Bool.false_and, Bool.false_or]
      rw [show j + (i + 1) = (j + 1) + i by omega, ih]
      simp

section
variable (M : Model)

/-- `toSpot` keeps the meaning of the formula, for a word that gives
proposition `apName j` the value of atom `j` -/
theorem toSpot_sat : ∀ (φ : LTL) (acc : List TExpr) (ψ : Ltl2tgba.LTL) (acc' : List TExpr),
    toSpot acc φ = some (ψ, acc') →
    (∃ ext, acc' = acc ++ ext) ∧
    ∀ (L : List TExpr) (σ : Nat → State) (w : Ltl2tgba.Word), (∃ r, L = acc' ++ r) →
      (∀ i j (hj : j < L.length), w i (apName j) = holds (Env.at1 (σ i)) L[j]) →
      ∀ i, (Ltl2tgba.Sat w i ψ ↔ LTL.Sat M σ φ i) := by
  intro φ
  induction φ with
  | atom e =>
    intro acc ψ acc' h
    simp only [toSpot, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨[e], rfl⟩, fun L σ w ⟨r, hL⟩ hw i => ?_⟩
    have hj : acc.length < L.length := by rw [hL]; simp
    have hLj : L[acc.length] = e := by simp [hL]
    simp only [Ltl2tgba.Sat, LTL.Sat, Holds, hw i acc.length hj, hLj]
  | not a ih =>
    intro acc ψ acc' h
    simp only [toSpot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨x, acc1⟩, h1, rfl, rfl⟩ := h
    obtain ⟨hext, hsat⟩ := ih acc x acc1 h1
    exact ⟨hext, fun L σ w hL hw i => by
      simp only [Ltl2tgba.Sat, LTL.Sat, hsat L σ w hL hw i]⟩
  | X a ih =>
    intro acc ψ acc' h
    simp only [toSpot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨x, acc1⟩, h1, rfl, rfl⟩ := h
    obtain ⟨hext, hsat⟩ := ih acc x acc1 h1
    exact ⟨hext, fun L σ w hL hw i => by
      simp only [Ltl2tgba.Sat, LTL.Sat, hsat L σ w hL hw (i + 1)]⟩
  | and a b iha ihb =>
    intro acc ψ acc' h
    simp only [toSpot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨x, acc1⟩, h1, ⟨y, acc2⟩, h2, rfl, rfl⟩ := h
    obtain ⟨⟨e1, rfl⟩, hs1⟩ := iha acc x _ h1
    obtain ⟨⟨e2, rfl⟩, hs2⟩ := ihb _ y _ h2
    refine ⟨⟨e1 ++ e2, by simp⟩, fun L σ w ⟨r, hL⟩ hw i => ?_⟩
    simp only [Ltl2tgba.Sat, LTL.Sat, hs1 L σ w ⟨e2 ++ r, by simp [hL]⟩ hw i,
      hs2 L σ w ⟨r, hL⟩ hw i]
  | or a b iha ihb =>
    intro acc ψ acc' h
    simp only [toSpot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨x, acc1⟩, h1, ⟨y, acc2⟩, h2, rfl, rfl⟩ := h
    obtain ⟨⟨e1, rfl⟩, hs1⟩ := iha acc x _ h1
    obtain ⟨⟨e2, rfl⟩, hs2⟩ := ihb _ y _ h2
    refine ⟨⟨e1 ++ e2, by simp⟩, fun L σ w ⟨r, hL⟩ hw i => ?_⟩
    simp only [Ltl2tgba.Sat, LTL.Sat, hs1 L σ w ⟨e2 ++ r, by simp [hL]⟩ hw i,
      hs2 L σ w ⟨r, hL⟩ hw i]
  | U a b iha ihb =>
    intro acc ψ acc' h
    simp only [toSpot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨x, acc1⟩, h1, ⟨y, acc2⟩, h2, rfl, rfl⟩ := h
    obtain ⟨⟨e1, rfl⟩, hs1⟩ := iha acc x _ h1
    obtain ⟨⟨e2, rfl⟩, hs2⟩ := ihb _ y _ h2
    refine ⟨⟨e1 ++ e2, by simp⟩, fun L σ w ⟨r, hL⟩ hw i => ?_⟩
    simp only [Ltl2tgba.Sat, LTL.Sat, hs1 L σ w ⟨e2 ++ r, by simp [hL]⟩ hw,
      hs2 L σ w ⟨r, hL⟩ hw]
  | R a b iha ihb =>
    intro acc ψ acc' h
    simp only [toSpot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨x, acc1⟩, h1, ⟨y, acc2⟩, h2, rfl, rfl⟩ := h
    obtain ⟨⟨e1, rfl⟩, hs1⟩ := iha acc x _ h1
    obtain ⟨⟨e2, rfl⟩, hs2⟩ := ihb _ y _ h2
    refine ⟨⟨e1 ++ e2, by simp⟩, fun L σ w ⟨r, hL⟩ hw i => ?_⟩
    simp only [Ltl2tgba.Sat, LTL.Sat, hs1 L σ w ⟨e2 ++ r, by simp [hL]⟩ hw,
      hs2 L σ w ⟨r, hL⟩ hw]
  | _ => intro acc ψ acc' h; simp [toSpot] at h

end

/-- the atoms that `toSpot` collects read only variables of `N` -/
theorem toSpot_scoped {N : List String} : ∀ (φ : LTL) (acc : List TExpr) (ψ : Ltl2tgba.LTL)
    (acc' : List TExpr), toSpot acc φ = some (ψ, acc') → φ.Scoped N →
    (∀ e ∈ acc, e.scoped N = true) → ∀ e ∈ acc', e.scoped N = true := by
  intro φ
  induction φ with
  | atom e =>
    intro acc ψ acc' h hs hacc
    simp only [toSpot, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hacc x hx
    · simp at hx; subst hx; exact hs
  | not a ih | X a ih =>
    intro acc ψ acc' h hs hacc
    simp only [toSpot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨x, acc1⟩, h1, rfl, rfl⟩ := h
    exact ih acc x _ h1 hs hacc
  | and a b iha ihb | or a b iha ihb | U a b iha ihb | R a b iha ihb =>
    intro acc ψ acc' h hs hacc
    simp only [toSpot, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨x, acc1⟩, h1, ⟨y, acc2⟩, h2, rfl, rfl⟩ := h
    exact ihb _ y _ h2 hs.2 (iha acc x _ h1 hs.1 hacc)
  | _ => intro acc ψ acc' h; simp [toSpot] at h

/-! ## Fair states, on any graph -/

section
variable {g : Graph}

/-- `reach` contains every state from which a path reaches `T` after at
least one step -/
theorem reach_complete (hg : g.OK) {T : Sat} :
    ∀ (m : Nat) (p : Nat → Nat), g.GPath p → 0 < m → T[p m]! = true →
      (reach g T)[p 0]! = true := by
  let F := fun y => ex g (zipWith g (· || ·) T y)
  have hF : ∀ y, ∀ v < g.states.size, (F y)[v]! = true ↔
      ∃ t ∈ (g.succ[v]!).toList, g.live[t]! = true ∧ (T[t]! = true ∨ y[t]! = true) := by
    intro y v hv
    simp only [F, ex_get hv]
    constructor
    · rintro ⟨t, ht, hl, hz⟩
      rw [zipWith_get (hg.succ_lt v hv t ht), Bool.or_eq_true] at hz
      exact ⟨t, ht, hl, hz⟩
    · rintro ⟨t, ht, hl, hz⟩
      exact ⟨t, ht, hl, by rw [zipWith_get (hg.succ_lt v hv t ht), Bool.or_eq_true]; exact hz⟩
  have hmono : Mono g.states.size F := by
    refine ⟨fun z _ => set_size g _, fun z z' _ _ hle v hv h => ?_⟩
    rw [hF z' v hv]; rw [hF z v hv] at h
    obtain ⟨t, ht, hl, hz⟩ := h
    exact ⟨t, ht, hl, hz.imp id (hle t (hg.succ_lt v hv t ht))⟩
  have hfix : F (reach g T) = reach g T :=
    iterate_up hmono _ _ (set_size g _) (fun k hk h => by rw [set_false_get hk] at h; cases h)
      (by omega)
  intro m
  induction m with
  | zero => intro p _ h; omega
  | succ m ih =>
    intro p hp _ hT
    rw [← hfix, hF _ _ (hp 0).1]
    refine ⟨p 1, (hp 0).2, path_live hg hp 1, ?_⟩
    cases m with
    | zero => exact Or.inl hT
    | succ m =>
      exact Or.inr (ih (fun i => p (i + 1)) (GPath.tail hp) (by omega) hT)

/-- `fair` contains every state from which a path visits `acc` infinitely
often -/
theorem fair_complete (hg : g.OK) {acc : Sat} {p : Nat → Nat} (hp : g.GPath p)
    (hacc : ∀ n, ∃ m, n ≤ m ∧ acc[p m]! = true) : (fair g acc)[p 0]! = true := by
  have := iterate_inv (f := fun z => reach g (zipWith g (· && ·) z acc))
    (fun z => ∀ q : Nat → Nat, g.GPath q → (∀ n, ∃ m, n ≤ m ∧ acc[q m]! = true) →
      z[q 0]! = true) (by
      intro z hz q hq hqa
      obtain ⟨m, hm, hm'⟩ := hqa 1
      refine reach_complete hg m q hq (by omega) ?_
      rw [zipWith_get (hq m).1, Bool.and_eq_true]
      refine ⟨?_, hm'⟩
      have := hz (fun i => q (m + i)) (fun i => hq (m + i)) (fun n => by
        obtain ⟨m', hm'1, hm'2⟩ := hqa (m + n)
        exact ⟨m' - m, by omega, by simpa [show m + (m' - m) = m' by omega] using hm'2⟩)
      simpa using this)
    (g.states.size + 1) (g.set fun _ => true) (fun q hq _ => set_true_get (hq 0).1)
  exact this p hp hacc

/-- the facts that `checkLasso` checks -/
theorem checkLasso_spec {acc : Sat} {path : List Nat} {l : Nat}
    (h : checkLasso g acc path l = true) :
    l + 1 < path.length ∧ path[l]! = path.getLast! ∧ g.initial[path[0]!]! = true ∧
      (∀ i, i + 1 < path.length → path[i + 1]! ∈ (g.succ[path[i]!]!).toList) ∧
      ∃ a, l ≤ a ∧ a + 1 < path.length ∧ acc[path[a]!]! = true := by
  simp only [checkLasso, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hl, hlast⟩, hinit⟩, hsucc⟩, ⟨a, ha, hla, hacc⟩⟩ := h
  refine ⟨hl, hlast, hinit, fun i hi => ?_, a, hla, by omega, hacc⟩
  have := hsucc i (by omega)
  simpa using this

/-- A lasso that `checkLasso` accepts unrolls into an infinite path from an
initial state that visits `acc` infinitely often. -/
theorem lasso_path (hg : g.OK) (hn : g.initial.size = g.states.size) {acc : Sat}
    {path : List Nat} {l : Nat} (h : checkLasso g acc path l = true) :
    ∃ p, g.GPath p ∧ p 0 = path[0]! ∧ g.initial[p 0]! = true ∧
      ∀ n, ∃ m, n ≤ m ∧ acc[p m]! = true := by
  obtain ⟨hl, hlast, hinit, hsucc, a, hla, ha, hacc⟩ := checkLasso_spec h
  -- positions on the lasso: 0 … n'-1, then back to l
  let n' := path.length - 1
  have hl' : l < n' := by omega
  let p : Nat → Nat := fun m => path[lpos n' l m]!
  have hlast' : path[n']! = path[l]! := by
    rw [hlast, List.getLast!_eq_getElem!]
  have h0 : path[0]! < g.states.size := by
    refine Classical.byContradiction fun hc => ?_
    rw [getElem!_neg g.initial _ (by omega)] at hinit
    cases hinit
  have hbound : ∀ i, i < path.length → path[i]! < g.states.size := by
    intro i hi
    induction i with
    | zero => exact h0
    | succ i ih => exact hg.succ_lt _ (ih (by omega)) _ (hsucc i hi)
  have hstep : ∀ m, p (m + 1) ∈ (g.succ[p m]!).toList := by
    intro m
    have ha' := lpos_lt hl' m
    simp only [p]
    rw [lpos_succ hl' m]
    split
    · exact hsucc _ (by omega)
    · rename_i hn'
      have : lpos n' l m + 1 = n' := by omega
      have e : path[lpos n' l m + 1]! = path[l]! := by rw [this, hlast']
      rw [← e]
      exact hsucc _ (by omega)
  refine ⟨p, fun m => ⟨hbound _ (by have := lpos_lt hl' m; omega), hstep m⟩, ?_, ?_, ?_⟩
  · simp only [p, lpos_zero hl']
  · simp only [p, lpos_zero hl']; exact hinit
  · intro N
    have h1 : 1 ≤ n' - l := by omega
    have h2 : N ≤ N * (n' - l) := Nat.le_mul_of_pos_right N h1
    refine ⟨a + N * (n' - l), by omega, ?_⟩
    simp only [p]
    have : lpos n' l (a + N * (n' - l)) = a := by
      unfold lpos
      have h1 : ¬ (a + N * (n' - l) < l) := by omega
      simp only [h1, ↓reduceIte]
      rw [show a + N * (n' - l) - l = (a - l) + N * (n' - l) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [this]; exact hacc

end

/-! ## The product graph -/

theorem ofFn_get' {α : Type} [Inhabited α] {n : Nat} {f : Fin n → α} {k : Nat} (hk : k < n) :
    (Array.ofFn f)[k]! = f ⟨k, hk⟩ := by
  simp [hk]

/-- A graph whose `live` is the greatest fixed point of "has a live
successor", and whose edges and classes stay below `n`, has the properties
the checker needs. -/
theorem ok_of_live (g : Graph) (n : Nat) (hn : g.states.size = n)
    (hsucc : ∀ k < n, ∀ t ∈ (g.succ[k]!).toList, t < n)
    (hcls : ∀ k < n, ∀ t ∈ (g.cls[k]!).toList, t < n)
    (hlive : g.live = iterate (fun z => Array.ofFn (n := n) fun k =>
      (g.succ[k.val]!).any (z[·]!)) (Array.replicate n true) (n + 1)) : g.OK := by
  subst hn
  let F : Sat → Sat := fun z => Array.ofFn (n := g.states.size) fun k =>
    (g.succ[k.val]!).any (z[·]!)
  have hF : ∀ z, ∀ k < g.states.size, (F z)[k]! = (g.succ[k]!).any (z[·]!) := by
    intro z k hk; simp only [F, ofFn_get hk]
  have hmono : Mono g.states.size F := by
    refine ⟨fun z _ => by simp [F], fun z z' _ _ hle k hk h => ?_⟩
    rw [hF z' k hk, any_iff]; rw [hF z k hk, any_iff] at h
    obtain ⟨t, ht, hzt⟩ := h
    exact ⟨t, ht, hle t (hsucc k hk t ht) hzt⟩
  refine ⟨hsucc, hcls, ?_, ?_⟩
  · intro k hk
    have hfix : F g.live = g.live := by
      rw [hlive]
      exact iterate_down hmono _ _ (by simp) (fun k hk _ => by simp [hk])
        (by have := count_le g.states.size (Array.replicate g.states.size true); omega)
    rw [← hF g.live k hk, hfix]
  · intro S hS k hSk
    have := iterate_inv (f := F) (fun z => ∀ k, S k → z[k]! = true) (by
        intro z hz k hk
        obtain ⟨hk', t, ht, hSt⟩ := hS k hk
        rw [hF z k hk', any_iff]
        exact ⟨t, ht, hz t hSt⟩)
      (g.states.size + 1) (Array.replicate g.states.size true)
      (fun k hk => by simp [(hS k hk).1])
    rw [hlive]
    exact this k hSk

section
variable (g : Graph) (L : List TExpr) (A : Ltl2tgba.Aut)
local notation "ℙ" => productGraph g L A

theorem product_size : (ℙ).states.size = g.states.size * A.numStates := by
  simp [productGraph]

theorem product_initial_size : (ℙ).initial.size = (ℙ).states.size := by
  simp [productGraph]

theorem product_initial {i : Nat} (hi : i < g.states.size * A.numStates) :
    (ℙ).initial[i]! = true ↔ g.initial[i / A.numStates]! = true ∧ i % A.numStates = A.start := by
  simp [productGraph, hi]

theorem product_div_lt {i : Nat} (hi : i < g.states.size * A.numStates) :
    i / A.numStates < g.states.size :=
  (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h => by simp [h] at hi)).mpr hi

theorem product_mod_lt {i : Nat} (hi : i < g.states.size * A.numStates) :
    i % A.numStates < A.numStates :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by simp [h] at hi)

/-- the valuation of graph state `k` -/
def stateVal (k : Nat) : Ltl2tgba.Valuation := valOf (L.map (g.atomAt k)) 0

theorem product_succ {i j : Nat} (hi : i < g.states.size * A.numStates) :
    j ∈ ((ℙ).succ[i]!).toList ↔
      ∃ t ∈ (g.succ[i / A.numStates]!).toList, ∃ e ∈ A.out (i % A.numStates),
        e.label.eval A.aps (stateVal g L (i / A.numStates)) = true ∧
        j = t * A.numStates + e.dst := by
  have hk := product_div_lt g A hi
  simp only [productGraph, ofFn_get' hi, stateVal]
  simp only [ofFn_get' hk, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, e, he, h⟩
    split at h
    · rename_i hl; simp only [Option.some.injEq] at h
      exact ⟨t, ht, e, he, hl, h.symm⟩
    · simp at h
  · rintro ⟨t, ht, e, he, hl, rfl⟩
    exact ⟨t, ht, e, he, by simp [hl]⟩

theorem product_ok (hg : g.OK) (hA : A.WellFormed) : (ℙ).OK := by
  refine ok_of_live (ℙ) (g.states.size * A.numStates) (product_size g L A) ?_ ?_ rfl
  · intro i hi j hj
    obtain ⟨t, ht, e, he, _, rfl⟩ := (product_succ g L A hi).mp hj
    have htn := hg.succ_lt _ (product_div_lt g A hi) t ht
    have hd := (hA.2.2.1 _ (product_mod_lt g A hi) e he).1
    calc t * A.numStates + e.dst < t * A.numStates + A.numStates := by omega
      _ = (t + 1) * A.numStates := by rw [Nat.succ_mul]
      _ ≤ g.states.size * A.numStates := Nat.mul_le_mul_right _ htn
  · intro i hi j hj
    simp [productGraph, hi] at hj
    omega

end

/-! ## The verdicts -/

theorem decode {k q m : Nat} (hq : q < m) : (k * m + q) / m = k ∧ (k * m + q) % m = q := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem ltlVerdict_cases {g : Graph} {p : Property} {v : Verdict} (h : ltlVerdict g p = v)
    (hv : v = .proved ∨ v = .refuted) :
    ∃ φ ψ L A, toLTL p.formula = some φ ∧ toSpot [] φ = some (ψ, L) ∧
      Ltl2tgba.translate ltlOptions ψ = .ok A ∧
      (v = .proved → ∀ i < (productGraph g L A).states.size,
        (productGraph g L A).initial[i]! = true →
        (fair (productGraph g L A) (accepting (productGraph g L A) A))[i]! = false) ∧
      (v = .refuted → ∃ path l,
        checkLasso (productGraph g L A) (accepting (productGraph g L A) A) path l = true) := by
  unfold ltlVerdict at h
  cases h1 : toLTL p.formula with
  | none => rw [h1] at h; subst h; simp at hv
  | some φ =>
    rw [h1] at h
    simp only at h
    cases h2 : toSpot [] φ with
    | none => rw [h2] at h; subst h; simp at hv
    | some r =>
      obtain ⟨ψ, L⟩ := r
      rw [h2] at h
      simp only at h
      cases h3 : Ltl2tgba.translate ltlOptions ψ with
      | error e => rw [h3] at h; subst h; simp at hv
      | ok A =>
        rw [h3] at h
        simp only at h
        refine ⟨φ, ψ, L, A, rfl, h2, h3, fun hp i hi hinit => ?_, fun hr => ?_⟩
        · subst hp
          split at h
          · rename_i hs
            refine Classical.byContradiction fun hF => ?_
            have : i ∈ (List.range (productGraph g L A).states.size).filter fun i =>
                (productGraph g L A).initial[i]! &&
                  (fair (productGraph g L A) (accepting (productGraph g L A) A))[i]! := by
              rw [List.mem_filter]
              simp only [List.mem_range, Bool.and_eq_true]
              exact ⟨hi, hinit, by simpa using hF⟩
            rw [hs] at this; cases this
          · split at h <;> (try split at h) <;> simp at h
        · subst hr
          split at h
          · simp at h
          · split at h
            · rename_i path l _
              split at h
              · rename_i hc; exact ⟨path, l, hc⟩
              · simp at h
            · simp at h

section
variable {M : Model} {ds : List (List Value)} {limit : Nat}
  (hdl : ds.length = M.vars.length)
  (hdd : ∀ i (h1 : i < M.vars.length) (h2 : i < ds.length),
    M.vars[i].2.domain limit = some ds[i])
  (hwf : M.WellFormed)
local notation "𝔾" => graphOf M ds

include hdl hdd hwf

theorem ltl_product_proved {p : Property} (hl : p.ltl = true)
    (hsc : p.formula.scoped M.names = true)
    (hv : ltlVerdict (𝔾) p = .proved) : p.Proved M := by
  obtain ⟨φ, ψ, L, A, hφ, hψ, hA, hnone, _⟩ := ltlVerdict_cases hv (Or.inl rfl)
  have hnone := hnone rfl
  obtain ⟨hWF, hlang, hsets, hsb, -, hacc, -⟩ := Ltl2tgba.translate_correct _ _ _ hA
  have hlang := hlang rfl
  have hsets := hsets rfl
  have hsb := hsb rfl
  have hacc := hacc (Or.inr rfl)
  have hm : 0 < A.numStates := by have := hWF.1; omega
  have hLsc : ∀ e ∈ L, e.scoped M.names = true :=
    toSpot_scoped φ [] ψ L hψ (toLTL_scoped _ φ hφ hsc) (by simp)
  have hg := graphOf_ok M ds
  simp only [Property.Proved, hl, ↓reduceIte]
  refine ⟨φ, hφ, fun π hπ hinit => Classical.byContradiction fun hno => ?_⟩
  obtain ⟨k, hk, hrep⟩ := graph_path hdl hdd hwf hπ
  let w : Ltl2tgba.Word := fun i => stateVal (𝔾) L (k i)
  have hw : ∀ i j (hj : j < L.length), w i (apName j) = holds (Env.at1 (π i)) L[j] := by
    intro i j hj
    simp only [w, stateVal]
    rw [show apName j = apName (0 + j) by simp, valOf_apName]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some, Graph.atomAt]
    refine holds_congr (N := M.names) (fun x hx => ?_) (hLsc _ (List.getElem_mem hj))
    have hxN : x ∈ (𝔾).names.toList := by rw [graphOf_names_toList]; exact hx
    exact ⟨((hrep i).1 x hxN).symm, rfl⟩
  have hsat := (toSpot_sat M φ [] ψ L hψ).2 L π w ⟨[], by simp⟩ hw 0
  have hmodel : Ltl2tgba.Models (ltlOptions.input ψ) w := by
    simp only [Ltl2tgba.Models, Ltl2tgba.Options.input, ltlOptions, ↓reduceIte, Ltl2tgba.Sat]
    rw [hsat]; exact hno
  obtain ⟨q, e, hrun, hrunacc⟩ := (hlang w).mpr hmodel
  have hq : ∀ i, q i < A.numStates := by
    intro i
    induction i with
    | zero => rw [hrun.1]; exact hWF.1
    | succ i ih =>
      rw [← (hrun.2 i).2.1]
      exact (hWF.2.2.1 _ ih _ (hrun.2 i).1).1
  let pp : Nat → Nat := fun i => k i * A.numStates + q i
  have hppd : ∀ i, pp i / A.numStates = k i ∧ pp i % A.numStates = q i :=
    fun i => decode (hq i)
  have hpp_lt : ∀ i, pp i < (𝔾).states.size * A.numStates := by
    intro i
    have h1 := (hk i).1
    calc k i * A.numStates + q i < k i * A.numStates + A.numStates := by have := hq i; omega
      _ = (k i + 1) * A.numStates := by rw [Nat.succ_mul]
      _ ≤ (𝔾).states.size * A.numStates := Nat.mul_le_mul_right _ h1
  have hpath : (productGraph (𝔾) L A).GPath pp := by
    intro i
    refine ⟨by rw [product_size]; exact hpp_lt i, ?_⟩
    rw [product_succ _ _ _ (hpp_lt i), (hppd i).1, (hppd i).2]
    refine ⟨k (i + 1), (hk i).2, e i, (hrun.2 i).1, (hrun.2 i).2.2, ?_⟩
    simp only [pp, (hrun.2 i).2.1]
  have hinf : ∀ n, ∃ m, n ≤ m ∧ (accepting (productGraph (𝔾) L A) A)[pp m]! = true := by
    intro n
    have := ((Ltl2tgba.Aut.acceptingRun_genBuchi A (by rw [hacc]) q e).mp hrunacc) 0
      (by rw [hsets]; omega) n
    obtain ⟨m, hnm, hmark⟩ := this
    refine ⟨m, hnm, ?_⟩
    simp only [accepting]
    rw [set_get (by rw [product_size]; exact hpp_lt m), (hppd m).2]
    rcases hmark with h | h
    · rw [(hWF.2.2.1 _ (hq m) _ (hrun.2 m).1).2.2 hsb] at h; cases h
    · simpa using h
  have hfair := fair_complete (product_ok _ _ _ hg hWF) hpath hinf
  have hinit0 : (productGraph (𝔾) L A).initial[pp 0]! = true := by
    rw [product_initial _ _ _ (hpp_lt 0), (hppd 0).1, (hppd 0).2, hrun.1]
    exact ⟨(init_iff hwf (hk 0).1 (hrep 0).1).mp hinit.2.2, rfl⟩
  have := hnone (pp 0) (by rw [product_size]; exact hpp_lt 0) hinit0
  rw [hfair] at this; cases this

theorem ltl_product_refuted {p : Property} (hl : p.ltl = true)
    (hv : ltlVerdict (𝔾) p = .refuted) : ¬ p.Proved M := by
  obtain ⟨φ, ψ, L, A, hφ, hψ, hA, _, hlasso⟩ := ltlVerdict_cases hv (Or.inr rfl)
  obtain ⟨path, l, hc⟩ := hlasso rfl
  obtain ⟨hWF, hlang, hsets, hsb, -, hacc, -⟩ := Ltl2tgba.translate_correct _ _ _ hA
  have hlang := hlang rfl
  have hsets := hsets rfl
  have hacc := hacc (Or.inr rfl)
  have hm : 0 < A.numStates := by have := hWF.1; omega
  have hg := graphOf_ok M ds
  let P := productGraph (𝔾) L A
  obtain ⟨pp, hpath, -, hinit0, hinf⟩ :=
    lasso_path (product_ok _ _ _ hg hWF) (product_initial_size _ _ _) hc
  have hPs : P.states.size = (𝔾).states.size * A.numStates := product_size _ _ _
  have hlt : ∀ i, pp i < (𝔾).states.size * A.numStates := fun i => hPs ▸ (hpath i).1
  let k : Nat → Nat := fun i => pp i / A.numStates
  let q : Nat → Nat := fun i => pp i % A.numStates
  have hstep : ∀ i, ∃ e ∈ A.out (q i),
      e.label.eval A.aps (stateVal (𝔾) L (k i)) = true ∧
      k (i + 1) ∈ ((𝔾).succ[k i]!).toList ∧ e.dst = q (i + 1) := by
    intro i
    obtain ⟨t, ht, e, he, hlab, heq⟩ := (product_succ _ _ _ (hlt i)).mp (hpath i).2
    have hd := (hWF.2.2.1 _ (product_mod_lt _ _ (hlt i)) e he).1
    have := decode (k := t) hd
    refine ⟨e, he, hlab, ?_, ?_⟩
    · simp only [k, heq, this.1]; exact ht
    · simp only [q, heq, this.2]
  let e : Nat → Ltl2tgba.Edge := fun i => Classical.choose (hstep i)
  have he : ∀ i, e i ∈ A.out (q i) ∧ (e i).label.eval A.aps (stateVal (𝔾) L (k i)) = true ∧
      k (i + 1) ∈ ((𝔾).succ[k i]!).toList ∧ (e i).dst = q (i + 1) :=
    fun i => (Classical.choose_spec (hstep i)) |> fun ⟨h1, h2⟩ => ⟨h1, h2⟩
  have hkpath : (𝔾).GPath k := fun i => ⟨product_div_lt _ _ (hlt i), (he i).2.2.1⟩
  let π : Nat → State := fun i => (𝔾).lift (fun _ => none) (k i)
  have hπ : M.Path π := model_path hdl hdd hwf _ hkpath
  have hk0 := (product_initial _ _ _ (hlt 0)).mp hinit0
  have hπ0 : M.Initial (π 0) := lift_initial hdl hdd hwf _ (hkpath 0).1 hk0.1
  let w : Ltl2tgba.Word := fun i => stateVal (𝔾) L (k i)
  have hw : ∀ i j (hj : j < L.length), w i (apName j) = holds (Env.at1 (π i)) L[j] := by
    intro i j hj
    simp only [w, π, stateVal, lift_none]
    rw [show apName j = apName (0 + j) by simp, valOf_apName]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Graph.atomAt]
  have hrun : A.IsRun w q e := ⟨hk0.2, fun i => ⟨(he i).1, (he i).2.2.2, (he i).2.1⟩⟩
  have hrunacc : A.AcceptingRun q e := by
    rw [Ltl2tgba.Aut.acceptingRun_genBuchi A (by rw [hacc]) q e]
    intro j hj n
    have hj0 : j = 0 := by omega
    subst hj0
    obtain ⟨m, hnm, hmark⟩ := hinf n
    refine ⟨m, hnm, Or.inr ?_⟩
    simp only [accepting] at hmark
    rw [set_get (by rw [hPs]; exact hlt m)] at hmark
    simpa using hmark
  have hmodel := (hlang w).mp ⟨q, e, hrun, hrunacc⟩
  simp only [Ltl2tgba.Models, Ltl2tgba.Options.input, ltlOptions, ↓reduceIte, Ltl2tgba.Sat] at hmodel
  have hsat := (toSpot_sat M φ [] ψ L hψ).2 L π w ⟨[], by simp⟩ hw 0
  simp only [Property.Proved, hl, ↓reduceIte]
  rintro ⟨φ', hφ', hall⟩
  rw [hφ] at hφ'
  injection hφ' with hφ'
  subst hφ'
  exact hmodel (hsat.mpr (hall π hπ hπ0))

end

/-! ## Headline theorems -/

/-- `PROVED` from `smv-lean` is sound, for CTL and LTL properties -/
theorem verdictOf_proved_sound {M : Model} {limit : Nat} {g : Graph} {p : Property}
    (hb : build M limit = .ok g) (hwf : M.WellFormed) (hsc : p.formula.scoped M.names = true)
    (hv : verdictOf g p = .proved) : p.Proved M := by
  cases hl : p.ltl
  · simp only [verdictOf, hl, Bool.false_eq_true, ↓reduceIte] at hv
    exact verdict_proved_sound hb hwf hsc hv
  · simp only [verdictOf, hl, ↓reduceIte] at hv
    obtain ⟨ds, rfl, hdl, hdd⟩ := build_ok hb
    exact ltl_product_proved hdl hdd hwf hl hsc hv

/-- `REFUTED` from `smv-lean` is sound, for CTL and LTL properties -/
theorem verdictOf_refuted_sound {M : Model} {limit : Nat} {g : Graph} {p : Property}
    (hb : build M limit = .ok g) (hwf : M.WellFormed) (hsc : p.formula.scoped M.names = true)
    (hv : verdictOf g p = .refuted) : ¬ p.Proved M := by
  cases hl : p.ltl
  · simp only [verdictOf, hl, Bool.false_eq_true, ↓reduceIte] at hv
    exact verdict_refuted_sound hb hwf hsc hl hv
  · simp only [verdictOf, hl, ↓reduceIte] at hv
    obtain ⟨ds, rfl, hdl, hdd⟩ := build_ok hb
    exact ltl_product_refuted hdl hdd hwf hl hv

end Smv
