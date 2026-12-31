/-
Module: Proof — the HOA printer is correct

The HOA text the executable prints for an automaton (`Aut.hoaText`,
`Front/Print.lean`) means that automaton, as the reader of `Spec/Hoa.lean`
reads HOA:

* `read_hoaText` (`Proof/HoaRead.lean`): the reader reads the text of a
  well-formed `A` as the file with the printed version and name, the
  printed properties, and the automaton `A.reread`, which is `A` with
  each label and the acceptance condition replaced by what the reader
  reads from their printed form;
* `Aut.reread_accepts`, `Aut.reread_wellFormed`, `Aut.reread_complete`,
  `Aut.reread_colored`, `Aut.reread_deterministic`: `A.reread` accepts the
  same words as `A` and has the same structure;
* `printedProps_hold`: every property on the `properties:` lines holds of
  the automaton read (`Hoa.PropHolds`), for well-formed automata printed
  with `complete` only when complete and `colored` only when colored;
* `printed_correct`: the text the executable prints for a formula is read
  as a well-formed automaton whose language is the one the contract
  promises, whose properties hold, and which is `A.reread` for the
  automaton `A` the verified translation returns.
-/

import Ltl2tgba.Proof.HoaRead
import Ltl2tgba.Proof.Pipeline

namespace Ltl2tgba

/-! ## The automaton read back -/

namespace Aut

theorem reread_out (A : Aut) (q : Nat) : A.reread.out q = (A.out q).map Edge.reread := by
  simp only [Aut.out, Aut.reread, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases A.edges[q]? <;> rfl

theorem reread_numStates (A : Aut) : A.reread.numStates = A.numStates := by
  simp [Aut.reread, Aut.numStates]

theorem reread_marksOf (A : Aut) (q : Nat) : A.reread.marksOf q = A.marksOf q := rfl

/-- The automaton read back accepts the words `A` accepts. -/
theorem reread_accepts (A : Aut) (w : Word) : A.reread.Accepts w ↔ A.Accepts w := by
  constructor
  · rintro ⟨q, e', ⟨h0, hrun⟩, hacc⟩
    have hex : ∀ i, ∃ e, e ∈ A.out (q i) ∧ e.reread = e' i := by
      intro i
      have := (hrun i).1
      rw [reread_out] at this
      exact List.mem_map.mp this
    let e i := Classical.choose (hex i)
    have he : ∀ i, e i ∈ A.out (q i) ∧ (e i).reread = e' i := fun i => Classical.choose_spec (hex i)
    refine ⟨q, e, ⟨h0, fun i => ⟨(he i).1, ?_, ?_⟩⟩, ?_⟩
    · have := (hrun i).2.1
      rw [← (he i).2] at this
      exact this
    · have := (hrun i).2.2
      rw [← (he i).2] at this
      simpa [Edge.reread, Label.eval_reread, Aut.reread] using this
    · unfold AcceptingRun at hacc ⊢
      have hm : ∀ i, (e' i).marks = (e i).marks := fun i => by rw [← (he i).2]; rfl
      simp only [hm] at hacc
      exact (AccCond.holds_reread _ _).mp hacc
  · rintro ⟨q, e, ⟨h0, hrun⟩, hacc⟩
    refine ⟨q, fun i => (e i).reread, ⟨h0, fun i => ⟨?_, (hrun i).2.1, ?_⟩⟩, ?_⟩
    · rw [reread_out]; exact List.mem_map_of_mem (hrun i).1
    · simpa [Edge.reread, Label.eval_reread, Aut.reread] using (hrun i).2.2
    · exact (AccCond.holds_reread _ _).mpr hacc

theorem reread_wellFormed (A : Aut) (hA : A.WellFormed) : A.reread.WellFormed := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reread_numStates]; exact h1
  · rw [reread_numStates]; exact h2
  · intro q hq e he
    rw [reread_numStates] at hq ⊢
    rw [reread_out] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact h3 q hq e₀ he₀
  · intro q hq m hm
    rw [reread_numStates] at hq
    exact h4 q hq m hm
  · exact h5
  · intro i hi
    exact AccCond.sets_reread A.acc A.numSets h6 i hi

theorem reread_complete (A : Aut) (h : A.Complete) : A.reread.Complete := by
  intro q hq v
  rw [reread_numStates] at hq
  obtain ⟨e, he, hv⟩ := h q hq v
  refine ⟨e.reread, ?_, ?_⟩
  · rw [reread_out]; exact List.mem_map_of_mem he
  · simpa [Edge.reread, Label.eval_reread, Aut.reread] using hv

theorem reread_colored (A : Aut) (h : A.Colored) : A.reread.Colored := by
  intro q hq
  rw [reread_numStates] at hq
  obtain ⟨h1, h2⟩ := h q hq
  refine ⟨h1, fun hsb e he => ?_⟩
  rw [reread_out] at he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  exact h2 hsb e₀ he₀

theorem reread_deterministic (A : Aut) (h : A.Deterministic) : A.reread.Deterministic := by
  intro q
  rw [reread_out, List.pairwise_map]
  refine (h q).imp fun {e e'} hee v => ?_
  simpa [Edge.reread, Label.eval_reread, Aut.reread] using hee v

end Aut

namespace Hoa

/-! ## The properties -/

theorem mem_propWords {p : String} {e : String} (h : p ∈ propWords e) :
    (e = "trans-labels explicit-labels" ∧ (p = "trans-labels" ∨ p = "explicit-labels")) ∨
      (e ≠ "trans-labels explicit-labels" ∧ p = e) := by
  unfold propWords at h
  split at h
  · left; simp at h; exact ⟨‹_›, h⟩
  · right; simp at h; exact ⟨‹_›, h⟩

/-- Every property the printer lists holds of the automaton read back,
when `complete` is set only for complete automata and `colored` only for
colored ones. -/
theorem printedProps_hold (A : Aut) (hA : A.WellFormed) (complete colored : Bool)
    (hc : complete = true → A.Complete) (hcol : colored = true → A.Colored) :
    ∀ p ∈ (printedProps A complete colored).flatMap propWords, PropHolds A.reread p := by
  intro p hp
  obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
  rcases mem_propWords hpe with ⟨rfl, rfl | rfl⟩ | ⟨hne, rfl⟩
  · trivial
  · trivial
  simp only [printedProps, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with (((rfl | h) | h) | h) | h
  · exact absurd rfl hne
  · split at h <;> subst h
    · rename_i hsb
      show ∀ q, q < A.reread.numStates → ∀ e, e ∈ A.reread.out q → e.marks = []
      intro q hq e he
      rw [Aut.reread_numStates] at hq
      rw [Aut.reread_out] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      exact (hA.2.2.1 q hq e₀ he₀).2.2 hsb
    · rename_i hsb
      show ∀ q, q < A.reread.numStates → A.reread.marksOf q = []
      intro q _
      exact hA.2.2.2.2.1 (by simpa using hsb) q
  · split at h
    · simp at h; subst h; exact Aut.reread_colored A (hcol ‹_›)
    · simp at h
  · split at h
    · simp at h; subst h; exact Aut.reread_complete A (hc ‹_›)
    · simp at h
  · split at h
    · simp at h; subst h; exact Aut.reread_deterministic A (Aut.isDetB_spec A ‹_›)
    · simp at h

/-! ## The executable's output -/

/-- The text the executable prints for `φ` (with any name, HOA version
and line layout) is read by `Hoa.read` as a well-formed automaton that
accepts exactly the models of the (possibly negated) formula, or with
`-M` their safety closure; every property it lists holds; and the
automaton is `A.reread` for the automaton `A` that the verified
translation returns, which fulfils the contract. -/
theorem printed_correct (t : Tuning) (o : Options) (φ : LTL) (A : Aut)
    (h : translateWith t o φ = .ok A) (name : String) (v11 oneLine : Bool) :
    ∃ F, read (A.hoaText name v11 o.complete oneLine (o.parityOut && o.colored)) = some F ∧
      F.version = (if v11 then "v1.1" else "v1") ∧ F.name = some name ∧
      F.aut = A.reread ∧ Fulfils o φ A ∧
      F.aut.WellFormed ∧
      (o.monitor = false → ∀ w, F.aut.Accepts w ↔ Models (o.input φ) w) ∧
      (o.monitor = true → ∀ w, F.aut.Accepts w ↔ SafetyClosure (Models (o.input φ)) w) ∧
      ∀ p ∈ F.properties, PropHolds F.aut p := by
  have hf := translateWith_correct t o φ A h
  have hA := hf.1
  refine ⟨_, read_hoaText A hA name v11 o.complete oneLine (o.parityOut && o.colored), rfl, rfl,
    rfl, hf, Aut.reread_wellFormed A hA, ?_, ?_, ?_⟩
  · intro hm w
    rw [Aut.reread_accepts]
    exact hf.2.1 hm w
  · intro hm w
    rw [Aut.reread_accepts]
    exact (hf.2.2.2.2.2.2.2.2.2 hm).1 w
  · refine printedProps_hold A hA _ _ hf.2.2.2.2.1 ?_
    intro hc
    simp only [Bool.and_eq_true] at hc
    exact hf.2.2.2.2.2.2.2.1 hc.1 hc.2

end Hoa
end Ltl2tgba
