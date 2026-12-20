/-
Module: Proofs — the liveness checks

Correctness of the liveness code of `Impl.Liveness` with respect to the
transition system `designR` of the netlist, in which the inputs of a state
are those of its outgoing transition (the earlier `EG_fair` followed
`netlistR`, which lets a state take the transitions of its input-variants;
`Proof.Netlist.designR_ne_netlistR`).

  * `EXinputsCode_eq_pre`: `EX_with_inputs` is the pre-image of `designR`.
  * The steps of the modes of `EG_fair`: over a relation (`tauELstate_*`,
    for `with_inputs` and for the input-free mode), and with fairness on
    transitions (`tauELtrans_*`, with the semantics `semTrans`);
    `satEGfair_netlistR_eq` relates the input-free mode to `designR` by input
    projection.
  * `reachNext_inv`, `reachNext_complete`: `reach_step` keeps the
    invariant of the reachability, and returns the reachable states.
  * `egLoop_spec`, `egStart_agree`: the loop of `EG_fair`, interleaved
    with `reach_step` in any way and with any finite pattern of abandoned
    attempts, with the early exit, returns for the domain `f` or for its
    restriction to the reachable states the greatest fixed point, or a set
    that contains it and has no state of `care`.  The key step: from an
    iterate `z` (which contains the greatest fixed point within `f`),
    `z & reachable` contains the greatest fixed point within
    `f & reachable`, and the step from there stays inside it.

The modes that do not keep the inputs need `InputEquiv` and `NextInputFree`
(M11), and the verdicts need the initial states to be closed under changing
the inputs (`IClosed`).  The mode that keeps them needs neither.
-/

import BddEngine.Impl.Liveness
import BddEngine.Proof.FairEG
import BddEngine.Proof.Frontier
import BddEngine.Proof.FGEngine

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

/-! ### `EX_with_inputs` and `depends_on_inputs` -/

/-- **`EX_with_inputs` is the pre-image of `designR`.**  Exact, without
any assumption on the netlist. -/
theorem EXinputsCode_eq_pre (N : NetlistSystem S) (f : StateSet S) :
    EXinputsCode N f = pre (designR N) f :=
  StateSet.ext fun _ =>
    ⟨fun ⟨hc, s', ht, hc', hf⟩ => ⟨s', ⟨hc, ht, hc'⟩, hf⟩,
     fun ⟨s', ⟨hc, ht, hc'⟩, hf⟩ => ⟨hc, s', ht, hc', hf⟩⟩

theorem dependsOnInputs_eq_false_iff (N : NetlistSystem S) (f : StateSet S) :
    dependsOnInputs N f = false ↔ InputInv N f := by
  rw [dependsOnInputs, decide_eq_false_iff_not, Classical.not_not]

/-! ### Input-invariant sets -/

section Inputs

variable (N : NetlistSystem S)

theorem inputInv_inter {f g : StateSet S} (hf : InputInv N f) (hg : InputInv N g) :
    InputInv N (f ∩ g) :=
  fun s t h => ⟨fun ⟨a, b⟩ => ⟨(hf s t h).1 a, (hg s t h).1 b⟩,
    fun ⟨a, b⟩ => ⟨(hf s t h).2 a, (hg s t h).2 b⟩⟩

theorem inputInv_univ : InputInv N StateSet.univ := fun _ _ _ => Iff.rfl

variable {N} (hE : InputEquiv N)

include hE

theorem netlistR_inputEq {s t s' : S} (h : N.inputEq s t) (hR : netlistR N s s') :
    netlistR N t s' := by
  obtain ⟨s₀, he, hc, ht, hc'⟩ := hR
  exact ⟨s₀, hE.trans t s s₀ (hE.symm s t h) he, hc, ht, hc'⟩

theorem inputInv_pre_netlistR (X : StateSet S) : InputInv N (pre (netlistR N) X) :=
  fun s t h => ⟨fun ⟨s', hR, hX⟩ => ⟨s', netlistR_inputEq hE h hR, hX⟩,
    fun ⟨s', hR, hX⟩ => ⟨s', netlistR_inputEq hE (hE.symm s t h) hR, hX⟩⟩

theorem inputInv_projInputs (X : StateSet S) : InputInv N (projInputs N X) :=
  fun s t h => ⟨fun ⟨s₀, he, hX⟩ => ⟨s₀, hE.trans t s s₀ (hE.symm s t h) he, hX⟩,
    fun ⟨s₀, he, hX⟩ => ⟨s₀, hE.trans s t s₀ h he, hX⟩⟩

theorem euntil_netlistR_inputEq {W T : StateSet S} (hW : InputInv N W) (hT : InputInv N T) :
    ∀ s, EUntil (netlistR N) W T s → ∀ t, N.inputEq s t → EUntil (netlistR N) W T t := by
  intro s hs
  induction hs with
  | base hq => intro t h; exact EUntil.base ((hT _ t h).1 hq)
  | step hp hR _ _ =>
    intro t h
    exact EUntil.step ((hW _ t h).1 hp) (netlistR_inputEq hE h hR) (by assumption)

theorem inputInv_euntil_netlistR {W T : StateSet S} (hW : InputInv N W) (hT : InputInv N T) :
    InputInv N (EUntil (netlistR N) W T) :=
  fun s t h => ⟨fun hs => euntil_netlistR_inputEq hE hW hT s hs t h,
    fun ht => euntil_netlistR_inputEq hE hW hT t ht s (hE.symm s t h)⟩

omit hE in
theorem iClosed_of_inputInv {f : StateSet S} (hf : InputInv N f) : IClosed N f :=
  fun s t hs h _ => (hf s t h).1 hs

omit hE in
theorem iClosed_inter {f g : StateSet S} (hf : IClosed N f) (hg : IClosed N g) :
    IClosed N (f ∩ g) :=
  fun s t hs h hc => ⟨hf s t hs.1 h hc, hg s t hs.2 h hc⟩

theorem iClosed_euntil_netlistR {W T : StateSet S} (hW : IClosed N W) (hT : IClosed N T) :
    IClosed N (EUntil (netlistR N) W T) := by
  intro s t hs
  induction hs generalizing t with
  | base hq => intro h hc; exact EUntil.base (hT _ t hq h hc)
  | step hp hR hE' _ =>
    intro h hc
    exact EUntil.step (hW _ t hp h hc) (netlistR_inputEq hE h hR) hE'

omit hE in
/-- The states reachable along `netlistR` from a set closed under changing
the inputs are closed under changing the inputs (M11). -/
theorem iClosed_reachable (hN : NextInputFree N) {I : StateSet S} (hI : IClosed N I) :
    IClosed N (Reachable (netlistR N) I) := by
  intro s t hs
  induction hs generalizing t with
  | init h => intro he hc; exact Reachable.init (hI _ t h he hc)
  | step hu hR _ =>
    intro he hc
    obtain ⟨u₀, hu₀, hc₀, htr, _⟩ := hR
    exact Reachable.step hu ⟨u₀, hu₀, hc₀, hN _ _ t htr he, hc⟩

end Inputs

/-! ### Paths -/

section Paths

variable (R : S → S → Prop)

/-- Prepend a state to a fair path. -/
theorem satEGfair_cons {f : StateSet S} {fair : List (StateSet S)} {s t : S}
    (hf : f s) (hR : R s t) (ht : satEGfair R f fair t) : satEGfair R f fair s := by
  obtain ⟨π, hπ, h0, hfπ, hfair⟩ := ht
  refine ⟨fun n => if n = 0 then s else π (n - 1), ?_, by simp, ?_, ?_⟩
  · intro n
    cases n with
    | zero => simp only [ite_true, show 0 + 1 ≠ 0 by omega, ite_false]; rw [h0]; exact hR
    | succ n =>
      simp only [show n + 1 ≠ 0 by omega, show n + 1 + 1 ≠ 0 by omega, ite_false]
      exact hπ n
  · intro n
    cases n with
    | zero => simpa using hf
    | succ n => simpa using hfπ n
  · intro F hF M
    obtain ⟨n, hn, hFn⟩ := hfair F hF M
    exact ⟨n + 1, by omega, by simpa using hFn⟩

/-- A state from which `E[f U T]` holds, with `T` inside the fair `EG`,
is in the fair `EG`. -/
theorem satEGfair_of_euntil {f T : StateSet S} {fair : List (StateSet S)}
    (hT : T ⊆ satEGfair R f fair) :
    ∀ s, EUntil R f T s → satEGfair R f fair s := by
  intro s hs
  induction hs with
  | base hq => exact hT _ hq
  | step hp hR _ ih => exact satEGfair_cons R hp hR ih

/-- Every state of a fair path is in the fair `EG`. -/
theorem satEGfair_along {f : StateSet S} {fair : List (StateSet S)} {π : Nat → S}
    (hπ : IsPath R π) (hf : ∀ n, f (π n))
    (hfair : ∀ F ∈ fair, ∀ M, ∃ n, M ≤ n ∧ F (π n)) (m : Nat) :
    satEGfair R f fair (π m) := by
  refine ⟨shift π m, isPath_shift hπ m, by simp [shift], fun n => hf (n + m), ?_⟩
  intro F hF M
  obtain ⟨n, hn, hFn⟩ := hfair F hF (M + m)
  refine ⟨n - m, by omega, ?_⟩
  show F (π (n - m + m))
  rwa [Nat.sub_add_cancel (by omega)]

theorem satEGfair_subset (f : StateSet S) (fair : List (StateSet S)) :
    satEGfair R f fair ⊆ f := by
  rintro s ⟨π, _, h0, hf, _⟩
  rw [← h0]
  exact hf 0

theorem EUntil_mono2 {p p' q q' : StateSet S} (hp : p ⊆ p') (hq : q ⊆ q') :
    ∀ s, EUntil R p q s → EUntil R p' q' s := by
  intro s hs
  induction hs with
  | base h => exact EUntil.base (hq _ h)
  | step h hR _ ih => exact EUntil.step (hp _ h) hR ih

/-- A fair path inside a forward-closed domain `D` from a state of `D` is a
fair path, and conversely. -/
theorem satEGfair_domain {D : StateSet S} (hD : ForwardClosed R D) (fair : List (StateSet S))
    {s : S} (hs : D s) :
    satEGfair R D fair s ↔ satEGfair R StateSet.univ fair s := by
  constructor
  · rintro ⟨π, hπ, h0, _, hfair⟩
    exact ⟨π, hπ, h0, fun _ => trivial, hfair⟩
  · rintro ⟨π, hπ, h0, _, hfair⟩
    exact ⟨π, hπ, h0, path_stays hD hπ (by rw [h0]; exact hs), hfair⟩

/-- The path argument of `exists_fair_path`, for target sets `q j` that are
inside the `j`-th fairness set (cyclically). -/
theorem fair_path_of_targets (f Z : StateSet S) (fair : List (StateSet S))
    (hk : 0 < fair.length) (q : Nat → StateSet S) (hZf : Z ⊆ f) (hqZ : ∀ j, q j ⊆ Z)
    (hqF : ∀ j, q j ⊆ fairAt fair j)
    (hstep : ∀ j z, Z z → ∃ w, R z w ∧ EUntil R f (q j) w) :
    Z ⊆ satEGfair R f fair := by
  intro s hs
  obtain ⟨π, hπ, h0, hf, hfa⟩ :=
    exists_fair_path R f Z q fair.length hk hZf hqZ hstep s hs
  refine ⟨π, hπ, h0, hf, fun F' hF' M => ?_⟩
  obtain ⟨i, hi, hiF⟩ := List.getElem_of_mem hF'
  obtain ⟨n, hn, j, hj, hq⟩ := hfa M i hi
  refine ⟨n, hn, ?_⟩
  have := hqF j _ hq
  rwa [fairAt_eq hi hj, hiF] at this

end Paths

/-! ### The input-free mode and `designR` -/

section InputFree

variable {N : NetlistSystem S} (hE : InputEquiv N) (hN : NextInputFree N)

theorem satEGfair_constraint {f : StateSet S} {fair : List (StateSet S)} {s : S}
    (h : satEGfair (designR N) f fair s) : N.constraint s := by
  obtain ⟨π, hπ, h0, _, _⟩ := h
  rw [← h0]
  exact (hπ 0).1

/-- The `netlistR` path that starts in `s` and continues along a `designR`
path from an input-variant of `s`. -/
theorem netlistR_path_of_designR {σ : Nat → S} (hσ : IsPath (designR N) σ) {s : S}
    (h : N.inputEq s (σ 0)) :
    IsPath (netlistR N) (fun n => if n = 0 then s else σ n) ∧
      ∀ n, N.inputEq (if n = 0 then s else σ n) (σ n) := by
  constructor
  · intro n
    cases n with
    | zero =>
      simp only [ite_true, show 0 + 1 ≠ 0 by omega, ite_false]
      exact (netlistR_iff_designR N _ _).2 ⟨σ 0, h, hσ 0⟩
    | succ n =>
      simp only [show n + 1 ≠ 0 by omega, show n + 1 + 1 ≠ 0 by omega, ite_false]
      exact designR_le_netlistR N (hσ (n + 1))
  · intro n
    cases n with
    | zero => simpa using h
    | succ n => simpa using N.inputEq_refl (σ (n + 1))

include hN in
/-- **The input-free mode agrees with `designR` up to input projection.**
For input-invariant `f` and fairness sets, a state has a fair `netlistR`
path iff some input-variant of it has a fair `designR` path. -/
theorem satEGfair_netlistR_eq (f : StateSet S) (fair : List (StateSet S))
    (hf : InputInv N f) (hfair : ∀ F ∈ fair, InputInv N F) :
    satEGfair (netlistR N) f fair = projInputs N (satEGfair (designR N) f fair) := by
  apply StateSet.ext
  intro s
  constructor
  · rintro ⟨π, hπ, h0, hfπ, hfa⟩
    let σ : Nat → S := fun i => Classical.choose (hπ i)
    have hσ : ∀ i, N.inputEq (π i) (σ i) ∧ N.constraint (σ i) ∧ N.trans (σ i) (π (i + 1)) ∧
        N.constraint (π (i + 1)) := fun i => Classical.choose_spec (hπ i)
    refine ⟨σ 0, by rw [← h0]; exact (hσ 0).1, σ, ?_, rfl, ?_, ?_⟩
    · intro i
      exact ⟨(hσ i).2.1, hN _ _ _ (hσ i).2.2.1 (hσ (i + 1)).1, (hσ (i + 1)).2.1⟩
    · intro i
      exact (hf _ _ (hσ i).1).1 (hfπ i)
    · intro F hF M
      obtain ⟨n, hn, hFn⟩ := hfa F hF M
      exact ⟨n, hn, (hfair F hF _ _ (hσ n).1).1 hFn⟩
  · rintro ⟨s₀, h, σ, hσ, h0, hfσ, hfa⟩
    have h' : N.inputEq s (σ 0) := by rw [h0]; exact h
    obtain ⟨hπ, heq⟩ := netlistR_path_of_designR hσ h'
    refine ⟨_, hπ, by simp, fun n => (hf _ _ (heq n)).2 (hfσ n), ?_⟩
    intro F hF M
    obtain ⟨n, hn, hFn⟩ := hfa F hF (M + 1)
    exact ⟨n, by omega, by simp only [show n ≠ 0 by omega, ite_false]; exact hFn⟩

end InputFree

/-! ### The steps of `EG_fair` -/

theorem acc_iff {S : Type} (fair : List (StateSet S)) (f e : StateSet S) (s : S) :
    (if fair.isEmpty then f ∩ e else f) s ↔ f s ∧ (fair = [] → e s) := by
  cases fair with
  | nil => exact ⟨fun ⟨a, b⟩ => ⟨a, fun _ => b⟩, fun ⟨a, b⟩ => ⟨a, b rfl⟩⟩
  | cons F rest =>
    show f s ↔ _
    exact ⟨fun a => ⟨a, fun h => by cases h⟩, fun h => h.1⟩

theorem withinSet_subset (iterate : Bool) {f z : StateSet S} (h : z ⊆ f) :
    withinSet iterate f z ⊆ f := by
  unfold withinSet
  cases iterate
  · exact StateSet.subset_refl f
  · exact h

theorem withinSet_mono (iterate : Bool) (f : StateSet S) {z z' : StateSet S} (h : z ⊆ z') :
    withinSet iterate f z ⊆ withinSet iterate f z' := by
  unfold withinSet
  cases iterate
  · exact StateSet.subset_refl f
  · exact h

theorem withinSet_mono2 (iterate : Bool) {f f' z z' : StateSet S} (hf : f' ⊆ f)
    (hz : z' ⊆ z) : withinSet iterate f' z' ⊆ withinSet iterate f z := by
  unfold withinSet
  cases iterate
  · exact hf
  · exact hz

theorem satEGfair_mono_f (R : S → S → Prop) {f f' : StateSet S} (h : f' ⊆ f)
    (fair : List (StateSet S)) : satEGfair R f' fair ⊆ satEGfair R f fair :=
  fun _ ⟨π, hπ, h0, hf, hfa⟩ => ⟨π, hπ, h0, fun n => h _ (hf n), hfa⟩

/-- Within a domain `D` that is forward-closed, restricting `f` to `D` does
not change the fair `EG` on `D`. -/
theorem satEGfair_inter_domain (R : S → S → Prop) {D : StateSet S} (hD : ForwardClosed R D)
    (f : StateSet S) (fair : List (StateSet S)) {s : S} (hs : D s) :
    satEGfair R (f ∩ D) fair s ↔ satEGfair R f fair s := by
  constructor
  · exact satEGfair_mono_f R (fun _ h => h.1) fair s
  · rintro ⟨π, hπ, h0, hf, hfair⟩
    exact ⟨π, hπ, h0, fun n => ⟨hf n, path_stays hD hπ (by rw [h0]; exact hs) n⟩, hfair⟩

section Steps

variable [Enumerated S] (R : S → S → Prop) (o : LivenessOptions S)
  (f : StateSet S) (fair : List (StateSet S))

theorem tauELstate_iff (z : StateSet S) (s : S) :
    tauELstate R o f fair z s ↔
      (f s ∧ (fair = [] → pre R z s)) ∧
        ∀ F ∈ fair, pre R (EUntil R (withinSet o.iterate f z) (z ∩ F)) s := by
  unfold tauELstate
  simp only [backwardLfp_eq_EUsym, EUsym_eq_euntil]
  rw [foldl_inter_pre (fun F => pre R (EUntil R (withinSet o.iterate f z) (z ∩ F))) s fair,
    acc_iff]

theorem tauELstate_mono2 {f' z z' : StateSet S} (hf : f' ⊆ f) (hz : z' ⊆ z) :
    tauELstate R o f' fair z' ⊆ tauELstate R o f fair z := by
  intro s hs
  rw [tauELstate_iff] at hs ⊢
  refine ⟨⟨hf s hs.1.1, fun h => pre_mono R hz s (hs.1.2 h)⟩, fun F hF => ?_⟩
  exact pre_mono R (EUntil_mono2 R (withinSet_mono2 o.iterate hf hz)
    (fun t ht => ⟨hz t ht.1, ht.2⟩)) s (hs.2 F hF)

theorem tauELstate_subset (z : StateSet S) : tauELstate R o f fair z ⊆ f :=
  fun s hs => ((tauELstate_iff R o f fair z s).1 hs).1.1

/-- The fair `EG` is a post-fixed point of the step, for either `within`. -/
theorem satEGfair_subset_tauELstate :
    satEGfair R f fair ⊆ tauELstate R o f fair (satEGfair R f fair) := by
  intro s hs
  have hs' := hs
  obtain ⟨π, hπ, h0, hfπ, hfair⟩ := hs'
  have hX := satEGfair_along R hπ hfπ hfair
  have hW : ∀ n, withinSet o.iterate f (satEGfair R f fair) (π n) := by
    intro n
    unfold withinSet
    cases o.iterate
    · exact hfπ n
    · exact hX n
  rw [tauELstate_iff]
  refine ⟨⟨by rw [← h0]; exact hfπ 0, fun _ => ⟨π 1, by rw [← h0]; exact hπ 0, hX 1⟩⟩,
    fun F hF => ?_⟩
  obtain ⟨n, hn, hFn⟩ := hfair F hF 1
  refine ⟨π 1, by rw [← h0]; exact hπ 0, ?_⟩
  have := euntil_of_path R (n - 1) (shift π 1) (withinSet o.iterate f (satEGfair R f fair))
    (satEGfair R f fair ∩ F) (isPath_shift hπ 1)
    (by
      show (satEGfair R f fair ∩ F) (π (n - 1 + 1))
      rw [Nat.sub_add_cancel hn]
      exact ⟨hX n, hFn⟩)
    (fun i _ => hW (i + 1))
  simpa [shift] using this

/-- A fixed point of the step has fair paths. -/
theorem tauELstate_fix_subset (Z : StateSet S) (hZ : tauELstate R o f fair Z = Z) :
    Z ⊆ satEGfair R f fair := by
  have hZf : Z ⊆ f := by rw [← hZ]; exact tauELstate_subset R o f fair Z
  have hZτ : ∀ z, Z z → tauELstate R o f fair Z z := fun z hz => by rw [hZ]; exact hz
  cases hfair : fair with
  | nil =>
    intro s hs
    have hclosed : Z ⊆ pre R Z := fun z hz =>
      ((tauELstate_iff R o f fair Z z).1 (hZτ z hz)).1.2 hfair
    obtain ⟨π, hπ, h0, hZπ⟩ := exists_path_in R Z hclosed s hs
    exact ⟨π, hπ, h0, fun n => hZf _ (hZπ n), fun F hF => by simp at hF⟩
  | cons F rest =>
    rw [← hfair]
    have hk : 0 < fair.length := by rw [hfair]; simp
    refine gfpPost_sound R f fair hk Z hZf (fun z hz => ?_)
    rw [tauEGfair_iff]
    obtain ⟨⟨hfz, _⟩, hall⟩ := (tauELstate_iff R o f fair Z z).1 (hZτ z hz)
    refine ⟨hfz, fun F' hF' => ?_⟩
    rw [EUsym_eq_euntil]
    exact pre_mono R (EUntil_mono2 R (withinSet_subset o.iterate hZf)
      (StateSet.subset_refl _)) z (hall F' hF')

end Steps

/-! ### Fairness on transitions -/

section Transitions

variable [Enumerated S] {N : NetlistSystem S} (o : LivenessOptions S)
  (fair : List (StateSet S))

theorem tauELtrans_iff (f z : StateSet S) (s : S) :
    tauELtrans N o f fair z s ↔
      (f s ∧ (fair = [] → pre (netlistR N) z s)) ∧
        ∀ F ∈ fair, EUntil (netlistR N) (withinSet o.iterate f z) (z ∩ fairInto N z F) s := by
  unfold tauELtrans
  simp only [backwardLfp_eq_EUsym, EUsym_eq_euntil]
  rw [foldl_inter_pre (fun F => EUntil (netlistR N) (withinSet o.iterate f z)
    (z ∩ fairInto N z F)) s fair, acc_iff]

omit [Enumerated S] in
theorem fairInto_mono {z z' : StateSet S} (h : z ⊆ z') (F : StateSet S) :
    fairInto N z F ⊆ fairInto N z' F := by
  rintro s ⟨s₀, he, hp, hF⟩
  exact ⟨s₀, he, pre_mono (designR N) h s₀ hp, hF⟩

theorem tauELtrans_mono2 {f f' z z' : StateSet S} (hf : f' ⊆ f) (hz : z' ⊆ z) :
    tauELtrans N o f' fair z' ⊆ tauELtrans N o f fair z := by
  intro s hs
  rw [tauELtrans_iff] at hs ⊢
  refine ⟨⟨hf s hs.1.1, fun h => pre_mono _ hz s (hs.1.2 h)⟩, fun F hF => ?_⟩
  exact EUntil_mono2 _ (withinSet_mono2 o.iterate hf hz)
    (fun t ht => ⟨hz t ht.1, fairInto_mono hz F t ht.2⟩) s (hs.2 F hF)

theorem tauELtrans_subset (f z : StateSet S) : tauELtrans N o f fair z ⊆ f :=
  fun s hs => ((tauELtrans_iff o fair f z s).1 hs).1.1

/-- What the transition step computes, within `f`: the states of `f` some
input-variant of which has a fair `designR` path inside `f`. -/
def semTrans (N : NetlistSystem S) (f : StateSet S) (fair : List (StateSet S)) : StateSet S :=
  f ∩ projInputs N (satEGfair (designR N) f fair)

omit [Enumerated S] in
theorem semTrans_mono {f f' : StateSet S} (h : f' ⊆ f) :
    semTrans N f' fair ⊆ semTrans N f fair :=
  fun _ ⟨hf, s₀, he, hs⟩ => ⟨h _ hf, s₀, he, satEGfair_mono_f _ h fair s₀ hs⟩

theorem iClosed_tauELtrans (hE : InputEquiv N) {f z : StateSet S} (hf : IClosed N f)
    (hz : IClosed N z) : IClosed N (tauELtrans N o f fair z) := by
  have hW : IClosed N (withinSet o.iterate f z) := by
    unfold withinSet; cases o.iterate
    · exact hf
    · exact hz
  have hT : ∀ F, IClosed N (EUntil (netlistR N) (withinSet o.iterate f z)
      (z ∩ fairInto N z F)) := fun F =>
    iClosed_euntil_netlistR hE hW
      (iClosed_inter hz (iClosed_of_inputInv (inputInv_projInputs hE _)))
  intro s t hs h hc
  rw [tauELtrans_iff] at hs ⊢
  obtain ⟨⟨a, b⟩, c⟩ := hs
  exact ⟨⟨hf s t a h hc, fun e => (inputInv_pre_netlistR hE z s t h).1 (b e)⟩,
    fun F hF => hT F s t (c F hF) h hc⟩

/-- `semTrans` is a post-fixed point of the transition step. -/
theorem semTrans_subset_tauELtrans (f : StateSet S) :
    semTrans N f fair ⊆ tauELtrans N o f fair (semTrans N f fair) := by
  intro s hs
  obtain ⟨hfs, s₀, h, hsem⟩ := hs
  have hsem' := hsem
  obtain ⟨σ, hσ, h0, hfσ, hfa⟩ := hsem'
  have h' : N.inputEq s (σ 0) := by rw [h0]; exact h
  obtain ⟨hπ, heq⟩ := netlistR_path_of_designR hσ h'
  let π : Nat → S := fun n => if n = 0 then s else σ n
  have hX := satEGfair_along (designR N) hσ hfσ hfa
  have hPf : ∀ n, f (π n) := by
    intro n
    cases n with
    | zero => simpa [π] using hfs
    | succ n => simpa [π] using hfσ (n + 1)
  have hPX : ∀ n, semTrans N f fair (π n) := fun n => ⟨hPf n, σ n, heq n, hX n⟩
  have hW : ∀ n, withinSet o.iterate f (semTrans N f fair) (π n) := by
    intro n
    unfold withinSet
    cases o.iterate
    · exact hPf n
    · exact hPX n
  rw [tauELtrans_iff]
  refine ⟨⟨hfs, fun _ => ⟨σ 1, (netlistR_iff_designR N _ _).2 ⟨σ 0, h', hσ 0⟩,
    ⟨hfσ 1, σ 1, N.inputEq_refl _, hX 1⟩⟩⟩, fun F hF => ?_⟩
  obtain ⟨n, _, hFn⟩ := hfa F hF 0
  have := euntil_of_path (netlistR N) n π _
    (semTrans N f fair ∩ fairInto N (semTrans N f fair) F) hπ
    (⟨hPX n, σ n, heq n, ⟨σ (n + 1), hσ n, ⟨hfσ (n + 1), σ (n + 1), N.inputEq_refl _,
      hX (n + 1)⟩⟩, hFn⟩ :
      (semTrans N f fair ∩ fairInto N (semTrans N f fair) F) (π n))
    (fun i _ => hW i)
  simpa [π] using this

omit [Enumerated S] in
/-- A `designR` path that follows `E[f U ...]` from `designR`-successors
satisfies the constraints at its first state. -/
theorem euntil_designR_constraint {f q : StateSet S} (hq : ∀ y, q y → N.constraint y) :
    ∀ x, EUntil (designR N) f q x → N.constraint x := by
  intro x hx
  cases hx with
  | base h => exact hq _ h
  | step _ hR _ => exact hR.1

omit [Enumerated S] in
/-- A set closed under changing the inputs (within the constraints) on
which every state has a `netlistR`-successor carries, from an
input-variant of each of its states, a `designR` path inside it. -/
theorem designR_path_in (hN : NextInputFree N) {Z : StateSet S} (hZ : IClosed N Z)
    (hclosed : Z ⊆ pre (netlistR N) Z) {z : S} (hz : Z z) :
    ∃ σ, IsPath (designR N) σ ∧ N.inputEq z (σ 0) ∧ ∀ i, Z (σ i) := by
  obtain ⟨π, hπ, h0, hZπ⟩ := exists_path_in (netlistR N) Z hclosed z hz
  let σ : Nat → S := fun i => Classical.choose (hπ i)
  have hσ : ∀ i, N.inputEq (π i) (σ i) ∧ N.constraint (σ i) ∧ N.trans (σ i) (π (i + 1)) ∧
      N.constraint (π (i + 1)) := fun i => Classical.choose_spec (hπ i)
  refine ⟨σ, fun i => ⟨(hσ i).2.1, hN _ _ _ (hσ i).2.2.1 (hσ (i + 1)).1, (hσ (i + 1)).2.1⟩,
    by rw [← h0]; exact (hσ 0).1, fun i => hZ _ _ (hZπ i) (hσ i).1 (hσ i).2.1⟩

/-- A fixed point of the transition step, closed under changing the
inputs, is inside `semTrans`. -/
theorem tauELtrans_fix_subset (hN : NextInputFree N) {f : StateSet S} (hf : IClosed N f)
    (Z : StateSet S) (hZinv : IClosed N Z) (hZ : tauELtrans N o f fair Z = Z) :
    Z ⊆ semTrans N f fair := by
  have hZf : Z ⊆ f := by rw [← hZ]; exact tauELtrans_subset o fair f Z
  have hZτ : ∀ z, Z z → tauELtrans N o f fair Z z := fun z hz => by rw [hZ]; exact hz
  have hWf : withinSet o.iterate f Z ⊆ f := withinSet_subset o.iterate hZf
  cases hfair : fair with
  | nil =>
    have hclosed : Z ⊆ pre (netlistR N) Z := fun z hz =>
      ((tauELtrans_iff o fair f Z z).1 (hZτ z hz)).1.2 hfair
    intro z hz
    obtain ⟨σ, hσ, he, hZσ⟩ := designR_path_in hN hZinv hclosed hz
    exact ⟨hZf z hz, σ 0, he, σ, hσ, rfl, fun n => hZf _ (hZσ n), fun F hF => by simp at hF⟩
  | cons F0 rest =>
    rw [← hfair]
    have hk : 0 < fair.length := by rw [hfair]; simp
    -- the fair states of `Z` with a transition into `Z`, and the states of `Z`
    -- with a transition into `Z`
    let q : Nat → StateSet S := fun j s₀ =>
      Z s₀ ∧ fairAt fair j s₀ ∧ pre (designR N) Z s₀
    let Zd : StateSet S := fun s₀ => Z s₀ ∧ pre (designR N) Z s₀
    have hqc : ∀ j y, q j y → N.constraint y := fun j y ⟨_, _, _, hR, _⟩ => hR.1
    -- from `E[W U (Z & g_j)]` over `netlistR` to `E[f U q j]` over `designR`
    have hL : ∀ j t, EUntil (netlistR N) (withinSet o.iterate f Z)
        (Z ∩ fairInto N Z (fairAt fair j)) t →
        ∃ t₀, N.inputEq t t₀ ∧ EUntil (designR N) f (q j) t₀ := by
      intro j t ht
      induction ht with
      | base hq =>
        obtain ⟨hZt, t₀, he, hp, hF⟩ := hq
        have hc0 : N.constraint t₀ := by obtain ⟨_, hR, _⟩ := hp; exact hR.1
        exact ⟨t₀, he, EUntil.base ⟨hZinv _ _ hZt he hc0, hF, hp⟩⟩
      | step hp hR _ ih =>
        obtain ⟨u₀, hu, hEu⟩ := ih
        obtain ⟨t₀, he, hc, htr, _⟩ := hR
        refine ⟨t₀, he, EUntil.step (hf _ _ (hWf _ hp) he hc) ⟨hc, hN _ _ _ htr hu,
          euntil_designR_constraint (hqc j) u₀ hEu⟩ hEu⟩
    have hstep : ∀ j z, Zd z → ∃ w, designR N z w ∧ EUntil (designR N) f (q j) w := by
      intro j z ⟨_, t, hzt, hZt⟩
      obtain ⟨_, hall⟩ := (tauELtrans_iff o fair f Z t).1 (hZτ t hZt)
      obtain ⟨t₀, he, hEt⟩ := hL j t (hall _ (fairAt_mem hk j))
      exact ⟨t₀, ⟨hzt.1, hN _ _ _ hzt.2.1 he, euntil_designR_constraint (hqc j) t₀ hEt⟩, hEt⟩
    have hZd : Zd ⊆ satEGfair (designR N) f fair :=
      fair_path_of_targets (designR N) f Zd fair hk q (fun z hz => hZf _ hz.1)
        (fun j y ⟨hZy, _, hp⟩ => ⟨hZy, hp⟩) (fun j y hy => hy.2.1) hstep
    intro z hz
    obtain ⟨_, hall⟩ := (tauELtrans_iff o fair f Z z).1 (hZτ z hz)
    obtain ⟨z₀, he, hEz⟩ := hL 0 z (hall _ (fairAt_mem hk 0))
    exact ⟨hZf z hz, z₀, he, satEGfair_of_euntil (designR N)
      (fun y hy => hZd y ⟨hy.1, hy.2.2⟩) z₀ hEz⟩

end Transitions

/-! ### The reachability state -/

section Reach

variable (R : S → S → Prop) (restrict : Bool) (rc : RestrictCare S) (I : StateSet S)

/-- The invariant of the state `(reach_reached, reach_frontier)`. -/
def ReachInv (x fr : StateSet S) : Prop :=
  I ⊆ x ∧ fr ⊆ x ∧ x ⊆ Reachable R I ∧ post R (x ∩ fr.compl) ⊆ x

/-- The state after initialisation, `(init, init)`. -/
theorem reachInv_start : ReachInv R I I I :=
  ⟨StateSet.subset_refl I, StateSet.subset_refl I, fun _ h => Reachable.init h,
    fun _ ⟨_, ⟨h, hn⟩, _⟩ => absurd h hn⟩

theorem reachInv_step {x fr : StateSet S} (h : ReachInv R I x fr) :
    ReachInv R I (x ∪ agpFrontier (post R) restrict rc fr x)
      (agpFrontier (post R) restrict rc fr x) := by
  obtain ⟨hIx, hfx, hxR, hpost⟩ := h
  obtain ⟨hff, hfrom⟩ := fromSet_between restrict rc hfx
  refine ⟨fun s hs => Or.inl (hIx s hs), fun s hs => Or.inr hs, ?_, ?_⟩
  · rintro s (hs | ⟨⟨t, ht, hR⟩, _⟩)
    · exact hxR s hs
    · exact Reachable.step (hxR t (hfrom t ht)) hR
  · rintro s' ⟨t, ⟨htx, htn⟩, hR⟩
    have htx' : x t := by
      rcases htx with h | h
      · exact h
      · exact absurd h htn
    by_cases hs' : x s'
    · exact Or.inl hs'
    · by_cases htf : fr t
      · exact Or.inr ⟨⟨t, hff t htf, hR⟩, hs'⟩
      · exact Or.inl (hpost s' ⟨t, ⟨htx', htf⟩, hR⟩)

theorem reachInv_exit {x : StateSet S} (h : ReachInv R I x StateSet.empty) :
    x = Reachable R I := by
  obtain ⟨hIx, _, hxR, hpost⟩ := h
  apply StateSet.subset_antisymm hxR
  intro s hs
  induction hs with
  | init h => exact hIx _ h
  | step _ hR ih => exact hpost _ ⟨_, ⟨ih, fun h => h⟩, hR⟩

/-- **`reach_step` keeps the invariant**, and returns the reachable states:
when the new frontier is empty, the reached states are exactly
`Reachable R I`.  An abandoned call leaves the state unchanged, which
trivially keeps the invariant (A12). -/
theorem reachNext_inv {x fr : StateSet S} (h : ReachInv R I x fr) :
    ReachInv R I (reachNext R restrict rc x fr).1 (reachNext R restrict rc x fr).2 := by
  unfold reachNext
  by_cases hf : fr = StateSet.empty
  · rw [ite_yes hf]; exact h
  · rw [ite_no hf]; exact reachInv_step R restrict rc I h

theorem reachNext_complete {x fr : StateSet S} (h : ReachInv R I x fr)
    (he : (reachNext R restrict rc x fr).2 = StateSet.empty) :
    (reachNext R restrict rc x fr).1 = Reachable R I := by
  have := reachNext_inv R restrict rc I h
  rw [he] at this
  exact reachInv_exit R I this

/-- The reachable states of `netlistR` contain `I` and are closed under the
transitions of `designR` and of `netlistR`. -/
theorem reachable_netlistR_closed (N : NetlistSystem S) (I : StateSet S) :
    I ⊆ Reachable (netlistR N) I ∧ ForwardClosed (netlistR N) (Reachable (netlistR N) I) ∧
      ForwardClosed (designR N) (Reachable (netlistR N) I) :=
  ⟨fun _ h => Reachable.init h, fun _ _ hs hR => Reachable.step hs hR,
    fun _ _ hs hR => Reachable.step hs (designR_le_netlistR N hR)⟩

end Reach

/-! ### The loop of `EG_fair` -/

/-- `X` agrees with `Y` on every state of the care set (on every state, if
there is no care set). -/
def CareAgree (care : Option (StateSet S)) (X Y : StateSet S) : Prop :=
  ∀ s, (∀ c, care = some c → c s) → (X s ↔ Y s)

section EGLoop

variable [Enumerated S] (τ : StateSet S → StateSet S → StateSet S) (care : Option (StateSet S))
  (R : S → S → Prop) (restrict : Bool) (rc : RestrictCare S) (ch : EGChoices)
  (I f₀ : StateSet S) (Sem : StateSet S → StateSet S) (Inv : StateSet S → Prop) (b : Bool)

/-- The sets `f` the loop runs with: the `f` passed in, and, if there is a
`reach_step` (`b`), its restriction to the reachable states. -/
def EGGood (g : StateSet S) : Prop := g = f₀ ∨ (b = true ∧ g = f₀ ∩ Reachable R I)

/-- What the loop of `EG_fair` needs of a mode: a step that is monotone in
`f` and `z` and stays inside `f`; a semantics `Sem g` for each domain that
is a post-fixed point, contains every fixed point satisfying `Inv`, and
shrinks with the domain; and an invariant `Inv` that the step and the
restriction keep. -/
structure EGHyps : Prop where
  mono : ∀ f f' z z', f' ⊆ f → z' ⊆ z → τ f' z' ⊆ τ f z
  sub : ∀ f z, τ f z ⊆ f
  sem : ∀ g, EGGood R I f₀ b g → Sem g ⊆ τ g (Sem g)
  semSub : ∀ g, EGGood R I f₀ b g → Sem g ⊆ g
  semMono : b = true → Sem (f₀ ∩ Reachable R I) ⊆ Sem f₀
  fix : ∀ g, EGGood R I f₀ b g → ∀ Z, Inv Z → τ g Z = Z → Z ⊆ Sem g
  inv : ∀ g z, EGGood R I f₀ b g → Inv z → Inv (τ g z)
  invD : b = true → ∀ z, Inv z → Inv (z ∩ Reachable R I)

/-- The invariant of the loop. -/
def EGInv (f z reached frontier : StateSet S) (restricted : Bool) : Prop :=
  EGGood R I f₀ b f ∧ Inv z ∧ Sem f ⊆ z ∧ τ f z ⊆ z ∧
    (restricted = false → f = f₀ ∧ b = true ∧ ReachInv R I reached frontier)

/-- **The loop of `EG_fair`**, for every interleaving of reachability
steps and iterations and every pattern of abandoned attempts (A12): it
returns, for one of its domains `g` (the `f` passed in, or its restriction
to the reachable states), a set that contains `Sem g` and is either `Sem g`
or has no state of the care set. -/
theorem egLoop_spec (h : EGHyps τ R I f₀ Sem Inv b) :
    ∀ m n f z reached frontier restricted a,
      card z + (if restricted = true then 0 else card reached.compl + 2) < m →
      EGInv τ R I f₀ Sem Inv b f z reached frontier restricted →
      ∃ g, EGGood R I f₀ b g ∧
        Sem g ⊆ egLoop τ care R restrict rc ch n f z reached frontier restricted a ∧
        (egLoop τ care R restrict rc ch n f z reached frontier restricted a = Sem g ∨
          careStop care (egLoop τ care R restrict rc ch n f z reached frontier restricted a)) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ hm; omega
  | succ m ih =>
    intro n f z reached frontier restricted a hm hinv
    induction a with
    | succ a iha =>
      rw [egLoop.eq_def]
      exact iha
    | zero =>
      obtain ⟨hgood, hzinv, hSz, hτz, hre⟩ := hinv
      rw [egLoop.eq_def]
      dsimp only
      by_cases hr : restricted = false ∧ ch.reachFirst n = true
      · rw [dite_pos hr]
        obtain ⟨hf, hb, hreach⟩ := hre hr.1
        subst hf
        rw [hr.1] at hm
        simp only [Bool.false_eq_true, ite_false] at hm
        have hinv' := reachNext_inv R restrict rc I hreach
        by_cases hn : (reachNext R restrict rc reached frontier).2 = StateSet.empty
        · rw [dite_pos hn]
          have hD := reachNext_complete R restrict rc I hreach hn
          rw [hD]
          have hgood' : EGGood R I f b (f ∩ Reachable R I) := Or.inr ⟨hb, rfl⟩
          refine ih (n + 1) _ _ _ _ true _ ?_ ⟨hgood', h.invD hb z hzinv, ?_, ?_, ?_⟩
          · have := card_mono (fun s (hs : (z ∩ Reachable R I) s) => hs.1)
            simp only [ite_true]
            omega
          · intro s hs
            exact ⟨hSz s (h.semMono hb s hs), (h.semSub _ hgood' s hs).2⟩
          · intro s hs
            exact ⟨hτz s (h.mono f _ z _ (fun _ h => h.1) (fun _ h => h.1) s hs),
              (h.sub _ _ s hs).2⟩
          · intro hc; cases hc
        · rw [dite_neg hn]
          refine ih (n + 1) _ _ _ _ false _ ?_ ⟨hgood, hzinv, hSz, hτz, fun _ => ⟨rfl, hb, hinv'⟩⟩
          simp only [Bool.false_eq_true, ite_false]
          have hfr : ¬ frontier = StateSet.empty := by
            intro he
            apply hn
            simp only [reachNext, ite_yes he]
            exact he
          have hne : ¬ agpFrontier (post R) restrict rc frontier reached = StateSet.empty := by
            intro he
            apply hn
            simp only [reachNext, ite_no hfr]
            exact he
          obtain ⟨s, hs⟩ := StateSet.ne_empty_iff.1 hne
          have := card_compl_union_lt (x := reached) hs hs.2
          simp only [reachNext, ite_no hfr]
          omega
      · rw [dite_neg hr, dite_pos hτz]
        have hgf : EGGood R I f₀ b f := hgood
        by_cases h' : τ f z = z
        · rw [dite_pos h']
          exact ⟨f, hgf, hSz, Or.inl (StateSet.subset_antisymm (h.fix f hgf z hzinv h') hSz)⟩
        · rw [dite_neg h']
          have hS' : Sem f ⊆ τ f z :=
            StateSet.subset_trans (h.sem f hgf) (h.mono f f z _ (StateSet.subset_refl _) hSz)
          by_cases hc : careStop care (τ f z)
          · rw [ite_yes hc]
            exact ⟨f, hgf, hS', Or.inr hc⟩
          · rw [ite_no hc]
            have hlt : card (τ f z) < card z := by
              obtain ⟨s, hs, hns⟩ := StateSet.exists_mem_diff hτz (fun he => h' he.symm)
              exact card_lt_card hτz hs hns
            refine ih (n + 1) _ _ _ _ restricted _ ?_
              ⟨hgf, h.inv f z hgf hzinv, hS', h.mono f f z _ (StateSet.subset_refl _) hτz, hre⟩
            omega

/-- **`EG_fair` from its start**: with no `reach_step` (`reach = none`,
`b = false`), or with one whose state satisfies the invariant, the result
agrees on the care set with `Sem g` for one of the domains `g`. -/
theorem egStart_agree (h : EGHyps τ R I f₀ Sem Inv b) (hinv : Inv f₀)
    (reach : Option (StateSet S × StateSet S))
    (hb : reach.isSome = b)
    (hreach : ∀ r fr, reach = some (r, fr) → ReachInv R I r fr) :
    ∃ g, EGGood R I f₀ b g ∧ CareAgree care (egStart τ care R restrict rc ch f₀ reach) (Sem g) := by
  have hstart : ∀ restricted r fr, (restricted = false → b = true ∧ ReachInv R I r fr) →
      ∃ g, EGGood R I f₀ b g ∧ Sem g ⊆ egLoop τ care R restrict rc ch 0 f₀ f₀ r fr restricted
          (ch.abandons 0) ∧
        (egLoop τ care R restrict rc ch 0 f₀ f₀ r fr restricted (ch.abandons 0) = Sem g ∨
          careStop care (egLoop τ care R restrict rc ch 0 f₀ f₀ r fr restricted (ch.abandons 0))) := by
    intro restricted r fr hr
    have hg : EGGood R I f₀ b f₀ := Or.inl rfl
    exact egLoop_spec τ care R restrict rc ch I f₀ Sem Inv b h _ 0 f₀ f₀ r fr restricted _
      (Nat.lt_succ_self _)
      ⟨hg, hinv, h.semSub f₀ hg, h.sub f₀ f₀, fun hf => ⟨rfl, (hr hf).1, (hr hf).2⟩⟩
  have hres : ∃ g, EGGood R I f₀ b g ∧ Sem g ⊆ egStart τ care R restrict rc ch f₀ reach ∧
      (egStart τ care R restrict rc ch f₀ reach = Sem g ∨
        careStop care (egStart τ care R restrict rc ch f₀ reach)) := by
    cases reach with
    | none => exact hstart true _ _ (fun h => by cases h)
    | some p =>
      obtain ⟨r, fr⟩ := p
      exact hstart false r fr (fun _ => ⟨hb.symm, hreach r fr rfl⟩)
  obtain ⟨g, hg, hsub, hres⟩ := hres
  refine ⟨g, hg, fun s hcare => ?_⟩
  rcases hres with he | hstop
  · rw [he]
  · refine ⟨fun hX => ?_, fun h => hsub s h⟩
    exfalso
    revert hstop hX
    generalize egStart τ care R restrict rc ch f₀ reach = X
    intro hstop hX
    cases care with
    | none => exact hstop
    | some c => exact StateSet.eq_empty_iff.1 hstop s ⟨hX, hcare c rfl⟩

end EGLoop

end BddEngine
