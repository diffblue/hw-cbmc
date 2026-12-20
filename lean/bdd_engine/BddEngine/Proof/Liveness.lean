/-
Module: Proofs — fair `EG` and `F G p` with conditions on inputs

Correctness of `Impl.Liveness` with respect to the transition system
`designR` of the netlist, in which the inputs of a state are those of its
outgoing transition.  (`EG_fair` used to follow `netlistR` only, which lets
a state take the transitions of its input-variants; on a fairness condition
that reads an input this pairs the input that satisfies the condition with a
transition that takes a different input.)

  * `EXonCode_nil`, `fairInto_eq_EXonCode`: `EX(f, on_transition)`;
    `BddEX.EXon_eq_projInputs` in `Proof.EX` shows this for the model over
    BDD variables.
  * `EGfairCode_inputFree`: when no fairness condition depends on the
    inputs, `EG_fair` is the unchanged Emerson-Lei loop, whose result is
    the fair `EG` of `netlistR` (`Proof.FairEG.EGfairsym_eq_satEGfair`);
    `satEGfair_netlistR_eq` relates that to `designR` by input projection.
  * `EGfairCode_trans`: when some fairness condition depends on the inputs,
    the transition-based Emerson-Lei loop computes `semTrans`, the input
    projection of the fair `EG` of `designR`.
  * `EGfairCode_eq_projInputs`: both together.
  * `FGcode_holds_iff`, `netlist_engineFGnet_proved_iff`: `FGp` and
    `check_FGp_conjunction` decide `F G p` over `designR`, also for a `p`
    that reads the inputs; `FGcode_eq_FGsym`: for an input-free `p`, `FGp`
    is the old `FGsym (netlistR N)`.

The relation to `designR` needs `InputEquiv` and `NextInputFree` (M11), and
the verdicts need the constrained initial states to be closed under
changing the inputs (`IClosed`).  The section `BddEX` discharges these for
the netlist of a transition relation.
-/

import BddEngine.Impl.Liveness
import BddEngine.Proof.FGEngine
import BddEngine.Proof.EX

namespace BddEngine

attribute [local instance] Classical.propDecidable

variable {S : Type}

/-! ### `EX` with `on_transition` and `depends_on_inputs` -/

/-- Without conditions on the transition, `EX(f, on_transition)` is
`EX` for the transitions of `designR`: the input projection of the
pre-image of `designR`. -/
theorem EXonCode_nil (N : NetlistSystem S) (f : StateSet S) :
    EXonCode N f [] = projInputs N (pre (designR N) f) :=
  StateSet.ext fun _ =>
    ⟨fun ⟨s₀, hin, h, _⟩ => ⟨s₀, hin, h⟩,
     fun ⟨s₀, hin, h⟩ => ⟨s₀, hin, h, fun _ hp => nomatch hp⟩⟩

/-- **`g` in `EG_fair`**, `EX(z, {fair})`, is `fairInto`. -/
theorem fairInto_eq_EXonCode (N : NetlistSystem S) (z F : StateSet S) :
    fairInto N z F = EXonCode N z [F] :=
  StateSet.ext fun _ =>
    ⟨fun ⟨s₀, hin, h, hF⟩ => ⟨s₀, hin, h, fun p hp => by
        rw [List.mem_singleton.1 hp]; exact hF⟩,
     fun ⟨s₀, hin, h, hF⟩ => ⟨s₀, hin, h, hF F List.mem_cons_self⟩⟩

theorem dependsOnInputs_eq_false_iff (N : NetlistSystem S) (f : StateSet S) :
    dependsOnInputs N f = false ↔ InputInv N f := by
  rw [dependsOnInputs, decide_eq_false_iff_not, Classical.not_not]

/-! ### Input-invariant sets -/

section Inputs

variable {N : NetlistSystem S} (hE : InputEquiv N)

theorem iClosed_of_inputInv {f : StateSet S} (hf : InputInv N f) : IClosed N f :=
  fun s t hs h _ => (hf s t h).1 hs

theorem iClosed_inter {f g : StateSet S} (hf : IClosed N f) (hg : IClosed N g) :
    IClosed N (f ∩ g) :=
  fun s t hs h hc => ⟨hf s t hs.1 h hc, hg s t hs.2 h hc⟩

include hE

theorem netlistR_inputEq {s t s' : S} (h : N.inputEq s t) (hR : netlistR N s s') :
    netlistR N t s' := by
  obtain ⟨s₀, he, hc, ht, hc'⟩ := hR
  exact ⟨s₀, hE.trans t s s₀ (hE.symm s t h) he, hc, ht, hc'⟩

theorem inputInv_projInputs (X : StateSet S) : InputInv N (projInputs N X) :=
  fun s t h => ⟨fun ⟨s₀, he, hX⟩ => ⟨s₀, hE.trans t s s₀ (hE.symm s t h) he, hX⟩,
    fun ⟨s₀, he, hX⟩ => ⟨s₀, hE.trans s t s₀ h he, hX⟩⟩

theorem iClosed_euntil_netlistR {W T : StateSet S} (hW : IClosed N W) (hT : IClosed N T) :
    IClosed N (EUntil (netlistR N) W T) := by
  intro s t hs
  induction hs generalizing t with
  | base hq => intro h hc; exact EUntil.base (hT _ t hq h hc)
  | step hp hR hE' _ =>
    intro h hc
    exact EUntil.step (hW _ t hp h hc) (netlistR_inputEq hE h hR) hE'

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

variable {N : NetlistSystem S}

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

/-- **The input-free mode agrees with `designR` up to input projection**
(given M11).  For input-invariant `f` and fairness sets, a state has a fair
`netlistR` path iff some input-variant of it has a fair `designR` path. -/
theorem satEGfair_netlistR_eq (hN : NextInputFree N) (f : StateSet S)
    (fair : List (StateSet S)) (hf : InputInv N f) (hfair : ∀ F ∈ fair, InputInv N F) :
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

/-! ### Fairness on transitions -/

section Transitions

variable [Enumerated S] {N : NetlistSystem S} (fair : List (StateSet S))

theorem tauEGfairTrans_iff (f z : StateSet S) (s : S) :
    tauEGfairTrans N f fair z s ↔
      f s ∧ ∀ F ∈ fair, EUntil (netlistR N) f (z ∩ fairInto N z F) s := by
  unfold tauEGfairTrans
  rw [foldl_inter_pre (fun F => EUsym (netlistR N) f (z ∩ fairInto N z F)) s fair f]
  simp only [EUsym_eq_euntil]

omit [Enumerated S] in
theorem fairInto_mono {z z' : StateSet S} (h : z ⊆ z') (F : StateSet S) :
    fairInto N z F ⊆ fairInto N z' F := by
  rintro s ⟨s₀, he, hp, hF⟩
  exact ⟨s₀, he, pre_mono (designR N) h s₀ hp, hF⟩

theorem tauEGfairTrans_mono (f : StateSet S) : Monotone (tauEGfairTrans N f fair) := by
  intro z z' hz s hs
  rw [tauEGfairTrans_iff] at hs ⊢
  refine ⟨hs.1, fun F hF => ?_⟩
  exact EUntil_mono (netlistR N) (fun t ht => ⟨hz t ht.1, fairInto_mono hz F t ht.2⟩) s
    (hs.2 F hF)

theorem tauEGfairTrans_subset (f z : StateSet S) : tauEGfairTrans N f fair z ⊆ f :=
  fun s hs => ((tauEGfairTrans_iff fair f z s).1 hs).1

/-- What the transition-based loop computes, within `f`: the states of `f`
some input-variant of which has a fair `designR` path inside `f`. -/
def semTrans (N : NetlistSystem S) (f : StateSet S) (fair : List (StateSet S)) :
    StateSet S :=
  f ∩ projInputs N (satEGfair (designR N) f fair)

/-- The step keeps sets that are closed under changing the inputs. -/
theorem iClosed_tauEGfairTrans (hE : InputEquiv N) {f z : StateSet S} (hf : IClosed N f)
    (hz : IClosed N z) : IClosed N (tauEGfairTrans N f fair z) := by
  have hT : ∀ F, IClosed N (EUntil (netlistR N) f (z ∩ fairInto N z F)) := fun F =>
    iClosed_euntil_netlistR hE hf
      (iClosed_inter hz (iClosed_of_inputInv (inputInv_projInputs hE _)))
  intro s t hs h hc
  rw [tauEGfairTrans_iff] at hs ⊢
  exact ⟨hf s t hs.1 h hc, fun F hF => hT F s t (hs.2 F hF) h hc⟩

/-- `semTrans` is a post-fixed point of the step. -/
theorem semTrans_subset_tauEGfairTrans (f : StateSet S) :
    semTrans N f fair ⊆ tauEGfairTrans N f fair (semTrans N f fair) := by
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
  rw [tauEGfairTrans_iff]
  refine ⟨hfs, fun F hF => ?_⟩
  obtain ⟨n, _, hFn⟩ := hfa F hF 0
  have := euntil_of_path (netlistR N) n π f
    (semTrans N f fair ∩ fairInto N (semTrans N f fair) F) hπ
    (⟨hPX n, σ n, heq n, ⟨σ (n + 1), hσ n, ⟨hfσ (n + 1), σ (n + 1), N.inputEq_refl _,
      hX (n + 1)⟩⟩, hFn⟩ :
      (semTrans N f fair ∩ fairInto N (semTrans N f fair) F) (π n))
    (fun i _ => hPf i)
  simpa [π] using this

omit [Enumerated S] in
/-- A `designR` path that follows `E[f U q]` satisfies the constraints at
its first state, if `q` does. -/
theorem euntil_designR_constraint {f q : StateSet S} (hq : ∀ y, q y → N.constraint y) :
    ∀ x, EUntil (designR N) f q x → N.constraint x := by
  intro x hx
  cases hx with
  | base h => exact hq _ h
  | step _ hR _ => exact hR.1

/-- A fixed point of the step that is closed under changing the inputs is
inside `semTrans` (given M11). -/
theorem tauEGfairTrans_fix_subset (hN : NextInputFree N) (hk : 0 < fair.length)
    {f : StateSet S} (hf : IClosed N f) (Z : StateSet S) (hZinv : IClosed N Z)
    (hZ : tauEGfairTrans N f fair Z = Z) :
    Z ⊆ semTrans N f fair := by
  have hZf : Z ⊆ f := by rw [← hZ]; exact tauEGfairTrans_subset fair f Z
  have hZτ : ∀ z, Z z → tauEGfairTrans N f fair Z z := fun z hz => by rw [hZ]; exact hz
  -- the fair states of `Z` with a transition into `Z`, and the states of `Z`
  -- with a transition into `Z`
  let q : Nat → StateSet S := fun j s₀ =>
    Z s₀ ∧ fairAt fair j s₀ ∧ pre (designR N) Z s₀
  let Zd : StateSet S := fun s₀ => Z s₀ ∧ pre (designR N) Z s₀
  have hqc : ∀ j y, q j y → N.constraint y := fun j y ⟨_, _, _, hR, _⟩ => hR.1
  -- from `E[f U (Z & g_j)]` over `netlistR` to `E[f U q j]` over `designR`
  have hL : ∀ j t, EUntil (netlistR N) f (Z ∩ fairInto N Z (fairAt fair j)) t →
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
      exact ⟨t₀, he, EUntil.step (hf _ _ hp he hc) ⟨hc, hN _ _ _ htr hu,
        euntil_designR_constraint (hqc j) u₀ hEu⟩ hEu⟩
  have hstep : ∀ j z, Zd z → ∃ w, designR N z w ∧ EUntil (designR N) f (q j) w := by
    intro j z ⟨_, t, hzt, hZt⟩
    obtain ⟨_, hall⟩ := (tauEGfairTrans_iff fair f Z t).1 (hZτ t hZt)
    obtain ⟨t₀, he, hEt⟩ := hL j t (hall _ (fairAt_mem hk j))
    exact ⟨t₀, ⟨hzt.1, hN _ _ _ hzt.2.1 he, euntil_designR_constraint (hqc j) t₀ hEt⟩, hEt⟩
  have hZd : Zd ⊆ satEGfair (designR N) f fair :=
    fair_path_of_targets (designR N) f Zd fair hk q (fun z hz => hZf _ hz.1)
      (fun j y ⟨hZy, _, hp⟩ => ⟨hZy, hp⟩) (fun j y hy => hy.2.1) hstep
  intro z hz
  obtain ⟨_, hall⟩ := (tauEGfairTrans_iff fair f Z z).1 (hZτ z hz)
  obtain ⟨z₀, he, hEz⟩ := hL 0 z (hall _ (fairAt_mem hk 0))
  exact ⟨hZf z hz, z₀, he, satEGfair_of_euntil (designR N)
    (fun y hy => hZd y ⟨hy.1, hy.2.2⟩) z₀ hEz⟩

/-- **The transition-based Emerson-Lei loop computes `semTrans`** (given
M11), for `f` closed under changing the inputs and a non-empty list of
fairness sets, which may depend on the inputs. -/
theorem gfpPost_tauEGfairTrans (hE : InputEquiv N) (hN : NextInputFree N)
    (hk : 0 < fair.length) {f : StateSet S} (hf : IClosed N f) :
    gfpPost (tauEGfairTrans N f fair) f = semTrans N f fair := by
  have hmono := tauEGfairTrans_mono (N := N) fair f
  have hsub := tauEGfairTrans_subset (N := N) fair f f
  have hfix := gfpPost_isFixed hmono f hsub
  have hinv : IClosed N (gfpPost (tauEGfairTrans N f fair) f) :=
    gfpPost_inv (IClosed N) (fun z hz => iClosed_tauEGfairTrans fair hE hf hz) f hf
  apply StateSet.subset_antisymm
  · exact tauEGfairTrans_fix_subset fair hN hk hf _ hinv hfix
  · exact gfpPost_greatest hmono _ (semTrans_subset_tauEGfairTrans fair f) f hsub
      (fun _ h => h.1)

end Transitions

/-! ### `EG_fair` -/

section EGfair

variable [Enumerated S] {N : NetlistSystem S} (f : StateSet S) (fair : List (StateSet S))

/-- **Without fairness conditions on the inputs, `EG_fair` is unchanged**:
the Emerson-Lei loop `EGfairsym` over `netlistR`, which computes the fair
`EG` of `netlistR` (`EGfairsym_eq_satEGfair`); no assumption. -/
theorem EGfairCode_inputFree (h : fair.any (dependsOnInputs N) = false) :
    EGfairCode N f fair = EGfairsym (netlistR N) f fair := by
  cases fair with
  | nil => rfl
  | cons F rest =>
    show (if (F :: rest).any (dependsOnInputs N) then _ else _) = _
    rw [h]
    rfl

/-- **With a fairness condition on the inputs, `EG_fair` computes the input
projection of the fair `EG` of `designR`** within `f` (`semTrans`), given
M11 and the precondition that `f` does not depend on the inputs. -/
theorem EGfairCode_trans (hE : InputEquiv N) (hN : NextInputFree N) (hf : InputInv N f)
    (h : fair.any (dependsOnInputs N) = true) :
    EGfairCode N f fair = semTrans N f fair := by
  cases fair with
  | nil => cases h
  | cons F rest =>
    show (if (F :: rest).any (dependsOnInputs N) then _ else _) = _
    rw [h, ite_yes rfl]
    exact gfpPost_tauEGfairTrans _ hE hN (by simp) (iClosed_of_inputInv hf)

omit [Enumerated S] in
/-- For an input-invariant `f`, `semTrans` is the input projection of the
fair `EG` of `designR`. -/
theorem semTrans_eq_projInputs (hf : InputInv N f) :
    semTrans N f fair = projInputs N (satEGfair (designR N) f fair) := by
  apply StateSet.ext
  intro s
  constructor
  · exact fun h => h.2
  · rintro ⟨s₀, he, hs⟩
    exact ⟨(hf s s₀ he).2 (satEGfair_subset _ f fair s₀ hs), s₀, he, hs⟩

/-- **`EG_fair` on the netlist**, in both modes: for `f` that does not depend
on the inputs (the precondition), the result is the set of states some
input-variant of which starts an infinite `designR` path inside `f` on which
each fairness set holds infinitely often (given M11). -/
theorem EGfairCode_eq_projInputs (hE : InputEquiv N) (hN : NextInputFree N)
    (hf : InputInv N f) :
    EGfairCode N f fair = projInputs N (satEGfair (designR N) f fair) := by
  cases h : fair.any (dependsOnInputs N) with
  | true => rw [EGfairCode_trans f fair hE hN hf h, semTrans_eq_projInputs f fair hf]
  | false =>
    have hfair : ∀ F ∈ fair, InputInv N F := fun F hF =>
      (dependsOnInputs_eq_false_iff N F).1
        (Bool.eq_false_iff.2 fun hd => by
          have : fair.any (dependsOnInputs N) = true := List.any_eq_true.2 ⟨F, hF, hd⟩
          rw [h] at this
          cases this)
    rw [EGfairCode_inputFree f fair h, EGfairsym_eq_satEGfair,
      satEGfair_netlistR_eq hN f fair hf hfair]

end EGfair

/-! ### `FGp` -/

theorem satAFG_eq_compl [Enumerated S] (R : S → S → Prop) (p : StateSet S) :
    satAFG R p = (satEGfair R StateSet.univ [p.compl]).compl := by
  rw [← FGsym_eq_satAFG, FGsym, EGfairsym_eq_satEGfair]

section FG

variable [Enumerated S] {N : NetlistSystem S} (p : StateSet S)

/-- **For an input-free `p`, `FGp` is the old `FGsym (netlistR N)`**:
`EG_fair` runs the unchanged loop.  So `engineFG` with `R = netlistR N`
(`Proof.FGEngine`) models `check_FGp_conjunction` when no `F G p` operand
reads an input.  No assumption. -/
theorem FGcode_eq_FGsym (hp : InputInv N p) : FGcode N p = FGsym (netlistR N) p := by
  have hpc : dependsOnInputs N p.compl = false :=
    (dependsOnInputs_eq_false_iff N _).2 fun s t h => not_congr (hp s t h)
  unfold FGcode FGsym
  rw [EGfairCode_inputFree StateSet.univ [p.compl] (by simp [hpc])]

variable (hE : InputEquiv N) (hN : NextInputFree N)

include hE hN

/-- `FGp` is the set of states no input-variant of which starts an infinite
`designR` path on which `!p` holds infinitely often (given M11). -/
theorem FGcode_eq (p : StateSet S) :
    FGcode N p = (projInputs N (satEGfair (designR N) StateSet.univ [p.compl])).compl := by
  unfold FGcode
  rw [EGfairCode_eq_projInputs StateSet.univ [p.compl] hE hN (fun _ _ _ => Iff.rfl)]

/-- **`FGp` decides `A F G p` over `designR`**, also for `p` that depends on
the inputs: `F G p` holds in every state of `I` according to `FGp` iff
every infinite `designR` path from a state of `I` satisfies `F G p`.  `I`
is closed under changing the inputs (given M11). -/
theorem FGcode_holds_iff (I : StateSet S) (hI : IClosed N I) :
    (∀ s, I s → FGcode N p s) ↔ ∀ s, I s → satAFG (designR N) p s := by
  rw [FGcode_eq hE hN p, satAFG_eq_compl]
  constructor
  · intro h s hs hsem
    exact h s hs ⟨s, N.inputEq_refl s, hsem⟩
  · rintro h s hs ⟨s₀, he, hsem⟩
    exact h s₀ (hI s s₀ hs he (satEGfair_constraint hsem)) hsem

end FG

/-! ### `check_FGp_conjunction` on a netlist -/

section NetlistEngine

variable {A : Type} [Enumerated S] {N : NetlistSystem S} (L : A → StateSet S)
  (initial constraints : List (StateSet S)) (items : List (FGItem A))

omit [Enumerated S] in
/-- `check_states` of a conjunction holds iff every conjunct holds in every
constrained initial state. -/
theorem checkStates_conjunction_proved_iff (Fs : List (StateSet S)) :
    checkStates initial constraints (conjunction Fs) = Verdict.proved ↔
      ∀ F ∈ Fs, ∀ s, StateSet.allOf (initial ++ constraints) s → F s := by
  rw [checkStates_proved_iff, conjunction_eq_allOf]
  exact ⟨fun h F hF s hs => h s hs F hF, fun h s hs F hF => h F hF s hs⟩

variable (hE : InputEquiv N) (hN : NextInputFree N)
  (hC : ∀ s, StateSet.allOf constraints s → N.constraint s)
  (hI : IClosed N (StateSet.allOf (initial ++ constraints)))

include hE hN hC hI

/-- **The engine on an `F G p` conjunction of a netlist**, `proved`, with
`FGp` as the C++ now computes it: unless the engine fails, it reports
`proved` iff every constrained initial state satisfies every conjunct, the
`F G p` conjuncts over `designR` (also when `p` reads an input) and the CTL
conjuncts over `netlistR` (M7).  Given M11, and that the constrained initial
states are closed under changing the inputs. -/
theorem netlist_engineFGnet_proved_iff (hok : ∀ it ∈ items, it.WellFormed)
    (hv : engineFGnet N L initial constraints items ≠ Verdict.failure) :
    engineFGnet N L initial constraints items = Verdict.proved ↔
      HoldsFGdesign N (netlistR N) L (StateSet.allOf (initial ++ constraints)) items := by
  have hc : ¬ (needsLeftTotalItems items = true ∧
      deadEndReachableCode (netlistR N) (validCode N) initial constraints) :=
    fun hc => hv (by rw [engineFGnet, ite_yes hc])
  have hv' : engineFG (netlistR N) L initial constraints (validCode N) items ≠
      Verdict.failure := by
    rw [engineFG, ite_no hc]
    exact checkStates_ne_failure _ _ _
  have hagree := engineFG_agree (netlistR N) L initial constraints (validCode N) items
    (validCode_init N initial constraints hC) (validCode_succ N) hok hv'
  -- each conjunct separately
  have hitem : ∀ it ∈ items,
      (∀ s, StateSet.allOf (initial ++ constraints) s → evalItemNet N L it s) ↔
        ∀ s, StateSet.allOf (initial ++ constraints) s → it.satDesign N (netlistR N) L s := by
    intro it hit
    cases it with
    | fg p =>
      have hp : eval (netlistR N) L p = sat (netlistR N) L p :=
        eval_eq_sat_of_needsRec (netlistR N) L p (needsRec_of_temporalFree p (hok _ hit))
      show (∀ s, _ → FGcode N (eval (netlistR N) L p) s) ↔
        ∀ s, _ → satAFG (designR N) (sat (netlistR N) L p) s
      rw [hp]
      exact FGcode_holds_iff _ hE hN _ hI
    | ctl f =>
      exact ⟨fun h s hs => (hagree s hs _ hit).1 (h s hs),
        fun h s hs => (hagree s hs _ hit).2 (h s hs)⟩
  rw [engineFGnet, ite_no hc, checkStates_conjunction_proved_iff]
  constructor
  · intro h s hs it hit
    exact (hitem it hit).1 (h _ (List.mem_map_of_mem hit)) s hs
  · intro h P hP
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hP
    exact (hitem it hit).2 fun s hs => h s hs it hit

/-- **The engine on an `F G p` conjunction of a netlist**, `refuted`. -/
theorem netlist_engineFGnet_refuted_iff (hok : ∀ it ∈ items, it.WellFormed)
    (hv : engineFGnet N L initial constraints items ≠ Verdict.failure) :
    engineFGnet N L initial constraints items = Verdict.refuted ↔
      ¬ HoldsFGdesign N (netlistR N) L (StateSet.allOf (initial ++ constraints)) items := by
  have hc : ¬ (needsLeftTotalItems items = true ∧
      deadEndReachableCode (netlistR N) (validCode N) initial constraints) :=
    fun hc => hv (by rw [engineFGnet, ite_yes hc])
  have h := netlist_engineFGnet_proved_iff L initial constraints items hE hN hC hI hok hv
  rw [engineFGnet, ite_no hc] at h ⊢
  rw [checkStates_refuted_iff]
  exact not_congr h

end NetlistEngine

/-! ### The hypotheses for the netlist of a transition relation -/

namespace BddEX

open EarlyQuant

/-- A BDD that does not depend on the variables in `vs`. -/
def FreeOf (vs : List Nat) (c : StateSet Valuation) : Prop :=
  ∀ σ τ, (∀ w, w ∉ vs → σ w = τ w) → (c σ ↔ c τ)

/-- `depends_on_inputs` looks for the current-state input variables in the
support (M1, M3): a BDD is input-invariant for the netlist of a transition
relation iff it does not depend on them. -/
theorem toNetlist_inputInv_iff (tr : TransitionRelation) (initial : List (StateSet Valuation))
    (c : StateSet Valuation) :
    InputInv (toNetlist tr initial) c ↔ FreeOf (inputCurs tr.variables) c :=
  Iff.rfl

/-- `inputEq` of `toNetlist` is an equivalence. -/
theorem toNetlist_inputEquiv (tr : TransitionRelation) (initial : List (StateSet Valuation)) :
    InputEquiv (toNetlist tr initial) where
  symm := fun _ _ h w hw => (h w hw).symm
  trans := fun _ _ _ h₁ h₂ w hw => (h₁ w hw).trans (h₂ w hw)

/-- **M11 for the netlist of a transition relation**: it holds when no
transition conjunct depends on the next-state variable of an input.  The
conjuncts that `bdd_enginet` builds for the latches are over current-state
variables and latch next-state variables; for the `TRANS` conjuncts this is
the condition that `TRANS` does not refer to the next value of an input. -/
theorem toNetlist_nextInputFree (tr : TransitionRelation) (initial : List (StateSet Valuation))
    (hwf : WF tr.variables)
    (hT : ∀ c ∈ tr.transitionConjuncts, FreeOf (inputNxts tr.variables) c) :
    NextInputFree (toNetlist tr initial) := by
  intro s s' s'' ht he c hc
  have hagree : ∀ w, w ∉ inputNxts tr.variables →
      combine tr.variables s s' w = combine tr.variables s s'' w := by
    intro w hw
    by_cases hn : w ∈ tr.variables.map VarPair.nxt
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hn
      rw [combine_nxt _ hwf _ _ v hv, combine_nxt _ hwf _ _ v hv]
      apply he
      intro hi
      obtain ⟨u, hu, hcu⟩ := List.mem_map.1 hi
      have hu' := List.mem_filter.1 hu
      exact hw (List.mem_map.2 ⟨u, hu, hwf.cur_nxt u hu'.1 v hv hcu⟩)
    · rw [combine_other _ _ _ w hn, combine_other _ _ _ w hn]
  exact (hT c hc _ _ hagree).1 (ht c hc)

/-- The constrained initial states of the netlist of a transition relation
are closed under changing the inputs when no initial-state conjunct
depends on the current-state variable of an input. -/
theorem toNetlist_iClosed (tr : TransitionRelation) (initial : List (StateSet Valuation))
    (hinit : ∀ c ∈ initial, FreeOf (inputCurs tr.variables) c) :
    IClosed (toNetlist tr initial) (StateSet.allOf (initial ++ tr.constraintConjuncts)) := by
  intro s t hs he hc p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact (hinit p hp s t he).1 (hs p (List.mem_append.2 (Or.inl hp)))
  · exact hc p hp

end BddEX

end BddEngine
