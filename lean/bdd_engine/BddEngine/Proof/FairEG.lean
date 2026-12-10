/-
Module: Proofs — fair `EG` and `F G p`

`bdd_model_checkert::EG_fair`, the Emerson-Lei fixed point, computes the set of
states with an infinite path inside `f` on which every fairness set holds
infinitely often (`EGfairsym_eq_satEGfair`), whatever the transition relation:
as for `EG`, no assumption on dead ends is needed, because the semantics
quantifies over infinite paths.  Hence `bdd_enginet::FGp` computes
`A F G p` (`FGsym_eq_satAFG`).

The direction "the fixed point has such a path" builds the path from the
fixed-point equation `Z = f & AND_i EX E[f U (Z & fair_i)]`
(`exists_fair_path`): from a state of `Z`, take a step and an `f`-path to a
state of `Z & fair_i`, and continue with `fair_(i+1)`.  The construction is a
path in an extended state space, whose states carry the index of the set that
is being approached and the number of steps left to reach it.
-/

import BddEngine.Impl.Engine
import BddEngine.Proof.ModelChecker
import BddEngine.Spec.FG

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

/-! ### The step function -/

theorem foldl_inter_pre (g : StateSet S → StateSet S) (s : S) :
    ∀ (l : List (StateSet S)) (acc : StateSet S),
      (l.foldl (fun r F => r ∩ g F) acc) s ↔ acc s ∧ ∀ F ∈ l, g F s := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons q rest ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp only [StateSet.inter_apply, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem EUntil_mono (R : S → S → Prop) {p q q' : StateSet S} (h : q ⊆ q') :
    ∀ s, EUntil R p q s → EUntil R p q' s := by
  intro s hs
  induction hs with
  | base hq => exact EUntil.base (h _ hq)
  | step hp hR _ ih => exact EUntil.step hp hR ih

section Step

variable [Enumerated S] (R : S → S → Prop)

theorem tauEGfair_iff (f : StateSet S) (fair : List (StateSet S)) (z : StateSet S)
    (s : S) :
    tauEGfair R f fair z s ↔
      f s ∧ ∀ F ∈ fair, pre R (EUsym R f (z ∩ F)) s := by
  unfold tauEGfair
  exact foldl_inter_pre (fun F => pre R (EUsym R f (z ∩ F))) s fair f

theorem EUsym_mono {f q q' : StateSet S} (h : q ⊆ q') : EUsym R f q ⊆ EUsym R f q' := by
  rw [EUsym_eq_euntil, EUsym_eq_euntil]
  exact EUntil_mono R h

theorem tauEGfair_mono (f : StateSet S) (fair : List (StateSet S)) :
    Monotone (tauEGfair R f fair) := by
  intro z z' hz s hs
  rw [tauEGfair_iff] at hs ⊢
  refine ⟨hs.1, fun F hF => ?_⟩
  exact pre_mono R (EUsym_mono R (fun t ht => ⟨hz t ht.1, ht.2⟩)) s (hs.2 F hF)

theorem tauEGfair_subset (f : StateSet S) (fair : List (StateSet S)) (z : StateSet S) :
    tauEGfair R f fair z ⊆ f := fun s hs => ((tauEGfair_iff R f fair z s).1 hs).1

end Step

/-! ### A path along which `q i` is visited, for every tag -/

/-- The states from which `q j` is reached in exactly `m` steps along `f`
states, but `m = 0` means that the state is in `q j`. -/
def Wset (R : S → S → Prop) (f : StateSet S) (q : Nat → StateSet S) :
    Nat → Nat → StateSet S
  | j, 0 => q j
  | j, m + 1 => fun s => f s ∧ ∃ s', R s s' ∧ Wset R f q j m s'

theorem Wset_succ (R : S → S → Prop) (f : StateSet S) (q : Nat → StateSet S)
    (j m : Nat) (s : S) :
    Wset R f q j (m + 1) s ↔ f s ∧ ∃ s', R s s' ∧ Wset R f q j m s' := Iff.rfl

/-- The step of the extended state space `(state, tag, steps left)`: at
`steps left = 0` the tag increases, otherwise the counter decreases. -/
def fairStep (R : S → S → Prop) (a b : S × Nat × Nat) : Prop :=
  R a.1 b.1 ∧
    ((a.2.2 = 0 ∧ b.2.1 = a.2.1 + 1) ∨
      ∃ m, a.2.2 = m + 1 ∧ b.2.1 = a.2.1 ∧ b.2.2 = m)

/-- **The path of the Emerson-Lei fixed point.**  Let `Z ⊆ f` be a set in
which every state, for every tag `j`, has a successor from which `E[f U q j]`
holds, where `q j ⊆ Z`.  Then every state of `Z` starts an infinite path in
`f` that, for every residue `i` modulo `k`, reaches some `q j` with
`j ≡ i (mod k)` after every position. -/
theorem exists_fair_path (R : S → S → Prop) (f Z : StateSet S) (q : Nat → StateSet S)
    (k : Nat) (hk : 0 < k) (hf : Z ⊆ f) (hq : ∀ j, q j ⊆ Z)
    (hstep : ∀ j z, Z z → ∃ w, R z w ∧ EUntil R f (q j) w)
    (z0 : S) (hz0 : Z z0) :
    ∃ π, IsPath R π ∧ π 0 = z0 ∧ (∀ n, f (π n)) ∧
      ∀ N i, i < k → ∃ n, N ≤ n ∧ ∃ j, j % k = i ∧ q j (π n) := by
  have hW_of_EU : ∀ j s, EUntil R f (q j) s → ∃ m, Wset R f q j m s := by
    intro j s h
    induction h with
    | base hqs => exact ⟨0, hqs⟩
    | step hfs hR _ ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, (Wset_succ _ _ _ _ _ _).2 ⟨hfs, _, hR, hm⟩⟩
  have hW_f : ∀ j m s, Wset R f q j m s → f s := by
    intro j m s h
    cases m with
    | zero => exact hf _ (hq j _ h)
    | succ m => exact ((Wset_succ _ _ _ _ _ _).1 h).1
  obtain ⟨w0, hR0, hE0⟩ := hstep 0 z0 hz0
  obtain ⟨m0, hm0⟩ := hW_of_EU 0 w0 hE0
  have hW0 : Wset R f q 0 (m0 + 1) z0 :=
    (Wset_succ _ _ _ _ _ _).2 ⟨hf _ hz0, w0, hR0, hm0⟩
  let X : StateSet (S × Nat × Nat) := fun a => Wset R f q a.2.1 a.2.2 a.1
  have hclosed : X ⊆ pre (fairStep R) X := by
    rintro ⟨s, j, m⟩ hs
    cases m with
    | zero =>
      have hZ : Z s := hq j s hs
      obtain ⟨w, hRw, hE⟩ := hstep (j + 1) s hZ
      obtain ⟨m', hm'⟩ := hW_of_EU (j + 1) w hE
      exact ⟨(w, j + 1, m'), ⟨hRw, Or.inl ⟨rfl, rfl⟩⟩, hm'⟩
    | succ m =>
      obtain ⟨_, s', hRs, hs'⟩ := (Wset_succ _ _ _ _ _ _).1 hs
      exact ⟨(s', j, m), ⟨hRs, Or.inr ⟨m, rfl, rfl, rfl⟩⟩, hs'⟩
  obtain ⟨π', hπ', h0', hX⟩ := exists_path_in (fairStep R) X hclosed (z0, 0, m0 + 1) hW0
  refine ⟨fun n => (π' n).1, fun n => (hπ' n).1, by show (π' 0).1 = z0; rw [h0'], fun n => hW_f _ _ _ (hX n), ?_⟩
  -- the tag and the counter along the path
  have hL : ∀ d n, (π' n).2.2 = d →
      (π' (n + d)).2.2 = 0 ∧ (π' (n + d)).2.1 = (π' n).2.1 := by
    intro d
    induction d with
    | zero => intro n h; exact ⟨h, rfl⟩
    | succ d ih =>
      intro n h
      rcases (hπ' n).2 with ⟨h0, _⟩ | ⟨m, hm, hj, hm'⟩
      · omega
      · have hmd : m = d := by omega
        subst hmd
        have := ih (n + 1) hm'
        rw [show n + (m + 1) = n + 1 + m by omega]
        exact ⟨this.1, this.2.trans hj⟩
  have hzero : ∀ n, (π' n).2.2 = 0 → (π' (n + 1)).2.1 = (π' n).2.1 + 1 := by
    intro n h
    rcases (hπ' n).2 with ⟨_, hj⟩ | ⟨m, hm, _, _⟩
    · exact hj
    · omega
  have hP : ∀ n0 a, (π' n0).2.2 = 0 → (π' n0).2.1 = a → ∀ d,
      ∃ n', n0 ≤ n' ∧ (π' n').2.2 = 0 ∧ (π' n').2.1 = a + d := by
    intro n0 a hm0 hj0 d
    induction d with
    | zero => exact ⟨n0, Nat.le_refl _, hm0, hj0⟩
    | succ d ih =>
      obtain ⟨n', hn', hm', hj'⟩ := ih
      have h1 := hzero n' hm'
      obtain ⟨hmz, hjz⟩ := hL _ (n' + 1) rfl
      refine ⟨n' + 1 + (π' (n' + 1)).2.2, by omega, hmz, ?_⟩
      rw [hjz, h1, hj']
      omega
  intro N i hi
  obtain ⟨hm1, hj1⟩ := hL _ N rfl
  have hd : ∃ d, ((π' N).2.1 + d) % k = i := by
    refine ⟨i + k - (π' N).2.1 % k, ?_⟩
    have h1 := Nat.div_add_mod (π' N).2.1 k
    have h2 := Nat.mod_lt (π' N).2.1 hk
    have h3 : (π' N).2.1 + (i + k - (π' N).2.1 % k) = i + k * ((π' N).2.1 / k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  obtain ⟨d, hd⟩ := hd
  obtain ⟨n', hn', hm', hj'⟩ := hP (N + (π' N).2.2) (π' N).2.1 hm1 hj1 d
  refine ⟨n', by omega, (π' N).2.1 + d, hd, ?_⟩
  have hx := hX n'
  change Wset R f q (π' n').2.1 (π' n').2.2 (π' n').1 at hx
  rw [hm', hj'] at hx
  exact hx

/-! ### Fair `EG` -/

/-- The `j`-th fairness set, cyclically. -/
def fairAt (fair : List (StateSet S)) (j : Nat) : StateSet S :=
  (fair[j % fair.length]?).getD StateSet.univ

theorem fairAt_mem {fair : List (StateSet S)} (hk : 0 < fair.length) (j : Nat) :
    fairAt fair j ∈ fair := by
  have hlt : j % fair.length < fair.length := Nat.mod_lt _ hk
  simp only [fairAt, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_mem hlt

theorem fairAt_eq {fair : List (StateSet S)} {i : Nat} (hi : i < fair.length)
    {j : Nat} (hj : j % fair.length = i) : fairAt fair j = fair[i] := by
  simp only [fairAt, hj, List.getElem?_eq_getElem hi, Option.getD_some]

section FairEG

variable [Enumerated S] (R : S → S → Prop)

/-- The semantic set is a post-fixed point of the Emerson-Lei step. -/
theorem satEGfair_subset_tau (f : StateSet S) (fair : List (StateSet S)) :
    satEGfair R f fair ⊆ tauEGfair R f fair (satEGfair R f fair) := by
  intro s hs
  obtain ⟨π, hπ, h0, hf, hfair⟩ := hs
  have hX : ∀ m, satEGfair R f fair (π m) := by
    intro m
    refine ⟨shift π m, isPath_shift hπ m, by simp, fun n => hf (n + m), ?_⟩
    intro F hF N
    obtain ⟨n, hn, hFn⟩ := hfair F hF (N + m)
    refine ⟨n - m, by omega, ?_⟩
    show F (π (n - m + m))
    rwa [Nat.sub_add_cancel (by omega)]
  rw [tauEGfair_iff]
  refine ⟨by rw [← h0]; exact hf 0, fun F hF => ?_⟩
  obtain ⟨n, hn, hFn⟩ := hfair F hF 1
  refine ⟨π 1, by rw [← h0]; exact hπ 0, ?_⟩
  rw [EUsym_eq_euntil]
  have key : ∀ k i, (satEGfair R f fair ∩ F) (π (i + k)) →
      EUntil R f (satEGfair R f fair ∩ F) (π i) := by
    intro k
    induction k with
    | zero => intro i h; exact EUntil.base h
    | succ k ih =>
      intro i h
      refine EUntil.step (hf i) (hπ i) (ih (i + 1) ?_)
      rw [show i + 1 + k = i + (k + 1) by omega]
      exact h
  refine key (n - 1) 1 ?_
  rw [show 1 + (n - 1) = n by omega]
  exact ⟨hX n, hFn⟩

/-- A set `Z ⊆ f` with `Z ⊆ tauEGfair Z` consists of states that start a fair
path inside `f` (for a non-empty list of fairness sets). -/
theorem gfpPost_sound (R : S → S → Prop) (f : StateSet S)
    (fair : List (StateSet S)) (hk : 0 < fair.length) (Z : StateSet S)
    (hZf : Z ⊆ f) (hZtau : ∀ z, Z z → tauEGfair R f fair Z z) :
    Z ⊆ satEGfair R f fair := by
  intro s hs
  obtain ⟨π, hπ, h0, hf, hfa⟩ := exists_fair_path R f Z
    (fun j => Z ∩ fairAt fair j) fair.length hk hZf (fun j t ht => ht.1)
    (fun j z hz => by
      obtain ⟨_, hall⟩ := (tauEGfair_iff R f fair Z z).1 (hZtau z hz)
      obtain ⟨w, hR, hE⟩ := hall (fairAt fair j) (fairAt_mem hk j)
      rw [EUsym_eq_euntil] at hE
      exact ⟨w, hR, hE⟩) s hs
  refine ⟨π, hπ, h0, hf, fun F' hF' N => ?_⟩
  obtain ⟨i, hi, hiF⟩ := List.getElem_of_mem hF'
  obtain ⟨n, hn, j, hj, hq⟩ := hfa N i hi
  refine ⟨n, hn, ?_⟩
  have := hq.2
  rwa [fairAt_eq hi hj, hiF] at this

/-- **Correctness of `bdd_model_checkert::EG_fair`**, for every transition
relation: the Emerson-Lei fixed point is the set of states with an infinite
path inside `f` on which each fairness set holds infinitely often. -/
theorem EGfairsym_eq_satEGfair (f : StateSet S) (fair : List (StateSet S)) :
    EGfairsym R f fair = satEGfair R f fair := by
  cases fair with
  | nil =>
    simp only [EGfairsym]
    rw [EGsym_eq_satEG]
    apply StateSet.ext
    intro s
    constructor
    · rintro ⟨π, hπ, h0, hf⟩
      exact ⟨π, hπ, h0, hf, by simp⟩
    · rintro ⟨π, hπ, h0, hf, _⟩
      exact ⟨π, hπ, h0, hf⟩
  | cons F rest =>
    generalize hfair : F :: rest = fair
    have hk : 0 < fair.length := by rw [← hfair]; simp
    have hmono := tauEGfair_mono R f fair
    have hsub : tauEGfair R f fair f ⊆ f := tauEGfair_subset R f fair f
    have heq : EGfairsym R f fair = gfpPost (tauEGfair R f fair) f := by
      rw [← hfair]; rfl
    rw [heq]
    apply StateSet.subset_antisymm
    · have hZfix := gfpPost_isFixed hmono f hsub
      exact gfpPost_sound R f fair hk _ (gfpPost_subset hmono f hsub)
        (fun z hz => by rw [hZfix]; exact hz)
    · exact gfpPost_greatest hmono _ (satEGfair_subset_tau R f fair) f hsub
        (fun s hs => by
          obtain ⟨π, _, h0, hf, _⟩ := hs
          rw [← h0]; exact hf 0)

end FairEG

/-- **Correctness of `bdd_enginet::FGp`**, for every transition relation:
the complement of the fair `EG` is the set of states all of whose infinite
paths satisfy `F G p`. -/
theorem FGsym_eq_satAFG [Enumerated S] (R : S → S → Prop) (p : StateSet S) :
    FGsym R p = satAFG R p := by
  unfold FGsym
  rw [EGfairsym_eq_satEGfair]
  apply StateSet.ext
  intro s
  simp only [StateSet.compl_apply, satEGfair, satAFG]
  constructor
  · intro h π hπ h0
    apply Classical.byContradiction
    intro hne0
    have hne : ∀ N, ∃ n, N ≤ n ∧ ¬ p (π n) := fun N =>
      Classical.byContradiction fun hc =>
        hne0 ⟨N, fun n hn => Classical.byContradiction fun hpn => hc ⟨n, hn, hpn⟩⟩
    apply h
    refine ⟨π, hπ, h0, fun _ => trivial, ?_⟩
    intro F hF N
    rw [List.mem_singleton] at hF
    subst hF
    obtain ⟨n, hn, hp⟩ := hne N
    exact ⟨n, hn, hp⟩
  · rintro h ⟨π, hπ, h0, _, hfair⟩
    obtain ⟨N, hN⟩ := h π hπ h0
    obtain ⟨n, hn, hp⟩ := hfair _ (List.mem_singleton_self _) N
    exact hp (hN n hn)

end BddEngine
