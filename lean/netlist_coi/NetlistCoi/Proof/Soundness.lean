/-
Module: Proof — soundness of the cone of influence reduction

The restriction to the cone is a functional bisimulation between the
netlist and the reduced system, and, if the dropped initial-state conjuncts
are satisfiable, the initial states of the reduced system are exactly the
restrictions of the initial states of the netlist.  Hence a CTL formula
whose atomic propositions read the cone only holds in the netlist if and
only if it holds in the reduced system (`coi_sound`).

If the dropped conjuncts are unsatisfiable, the netlist has no initial state,
and `cone_of_influence` makes the initial-state constraint of the result
false. This case is not modelled.
-/

import NetlistCoi.Impl.Netlist
import NetlistCoi.Proof.Bisim

namespace NetlistCoi

variable {V : Type} {n : Netlist V} (c : Cone n)

theorem ext_agrees (t : c.State) (d : V → Bool) :
    ∀ v, c.K v = true → c.ext t d v = c.ext t (fun _ => false) v := by
  intro v hv
  simp only [Cone.ext, hv, ↓reduceDIte]

theorem ext_proj (s : V → Bool) :
    ∀ v, c.K v = true → s v = c.ext (c.proj s) (fun _ => false) v := by
  intro v hv
  simp only [Cone.ext, Cone.proj, hv, ↓reduceDIte]

theorem proj_ext (t : c.State) (d : V → Bool) : c.proj (c.ext t d) = t := by
  funext v
  simp only [Cone.proj, Cone.ext, v.2, ↓reduceDIte]

/-- the restriction to the cone is a functional bisimulation -/
theorem bisim : Bisim n.system c.system c.proj where
  forth s s' := by
    intro ⟨hc, ht, hl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact c.constraint_reads _ _ (ext_proj c s) ▸ hc
    · exact (c.transition_reads _ _ _ _ (ext_proj c s) (ext_proj c s')).1 ht
    · intro v hv hlv
      simp only [Cone.proj]
      rw [hl v hlv]
      exact c.next_reads v hv hlv _ _ (ext_proj c s)
  back s t' := by
    intro ⟨hc, ht, hl⟩
    -- the latches outside of the cone take their next value, the inputs
    -- outside of the cone are arbitrary
    let d : V → Bool := fun v => if n.latch v = true then n.next s v else false
    refine ⟨c.ext t' d, ⟨?_, ?_, ?_⟩, proj_ext c t' d⟩
    · exact c.constraint_reads _ _ (ext_proj c s) ▸ hc
    · exact (c.transition_reads _ _ _ _ (ext_proj c s) (ext_agrees c t' d)).2 ht
    · intro v hlv
      by_cases hv : c.K v = true
      · simp only [Cone.ext, hv, ↓reduceDIte]
        rw [hl v hv hlv]
        exact (c.next_reads v hv hlv _ _ (ext_proj c s)).symm
      · simp only [Cone.ext, hv, d, hlv, ↓reduceIte]
        rfl

theorem init_forth (s : V → Bool) :
    n.system.init s → c.system.init (c.proj s) := by
  intro h i hi
  have := h i ((c.partition i).2 (Or.inl hi))
  exact c.kept_reads i hi _ _ (ext_proj c s) ▸ this

theorem init_back (hsat : ∃ w : V → Bool, ∀ i, i ∈ c.dropped → i w)
    (t : c.State) :
    c.system.init t → ∃ s, n.system.init s ∧ c.proj s = t := by
  intro h
  have ⟨w, hw⟩ := hsat
  refine ⟨c.ext t w, fun i hi => ?_, proj_ext c t w⟩
  cases (c.partition i).1 hi with
  | inl hk =>
    exact (c.kept_reads i hk _ _ (ext_agrees c t w)) ▸ h i hk
  | inr hd =>
    have hagree : ∀ v, (!c.K v) = true → w v = c.ext t w v := by
      intro v hv
      have : c.K v = false := by simpa using hv
      simp only [Cone.ext, this]
      rfl
    exact (c.dropped_reads i hd _ _ hagree) ▸ hw i hd

/-- Headline: if the dropped initial-state conjuncts are satisfiable, a CTL
formula whose atomic propositions read the cone only holds in the netlist
if and only if it holds in the reduced system. -/
theorem coi_sound {A : Type} (view : c.State → A)
    (hsat : ∃ w : V → Bool, ∀ i, i ∈ c.dropped → i w) (φ : Formula A) :
    Holds n.system (view ∘ c.proj) φ ↔ Holds c.system view φ :=
  holds_iff (bisim c) view (init_forth c) (init_back c hsat) φ

end NetlistCoi
