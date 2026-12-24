/-
Module: Proofs — `toHoa` meets the assumptions of lean/buechi

For an automaton `A` of `ltl2tgba` with Büchi acceptance on states
(`Aut.WellFormed`, one acceptance set, state-based marks, acceptance
`Inf(0)`), the HOA automaton `toHoa A`, read by `Buechi.Hoa.toAutomaton`
with the atoms `atomOf A.aps val`, accepts a model path exactly when `A`
accepts its word of valuations (`accepts_toHoa_iff`).  It has distinct
state numbers (`wellFormed_toHoa`), and it is complete in the sense of
`Buechi.Hoa.Complete` when `A` is (`complete_toHoa`).
-/

import Ltl2tgbaBuechi.Spec.Atoms
import Ltl2tgbaBuechi.Impl.ToHoa

namespace Ltl2tgbaBuechi

open Ltl2tgba (Aut Valuation)

variable {S : Type}

/-- Labels mean the same on both sides. -/
theorem eval_toHoaLabel (aps : List String) (val : S → Valuation) (s : S) :
    ∀ l : Ltl2tgba.Label,
      (toHoaLabel l).eval (atomOf aps val) s ↔ l.eval aps (val s) = true
  | .tt => by simp [toHoaLabel, Buechi.Hoa.Label.eval, Ltl2tgba.Label.eval]
  | .ff => by simp [toHoaLabel, Buechi.Hoa.Label.eval, Ltl2tgba.Label.eval]
  | .ap i => by
      simp only [toHoaLabel, Buechi.Hoa.Label.eval, Ltl2tgba.Label.eval, atomOf]
      cases aps[i]? <;> simp
  | .not a => by
      simp [toHoaLabel, Buechi.Hoa.Label.eval, Ltl2tgba.Label.eval,
        eval_toHoaLabel aps val s a]
  | .and a b => by
      simp [toHoaLabel, Buechi.Hoa.Label.eval, Ltl2tgba.Label.eval,
        eval_toHoaLabel aps val s a, eval_toHoaLabel aps val s b]
  | .or a b => by
      simp [toHoaLabel, Buechi.Hoa.Label.eval, Ltl2tgba.Label.eval,
        eval_toHoaLabel aps val s a, eval_toHoaLabel aps val s b]

/-- A state with an edge exists. -/
theorem lt_of_mem_out {A : Aut} {q : Nat} {e : Ltl2tgba.Edge}
    (h : e ∈ A.out q) : q < A.numStates := by
  apply Classical.byContradiction
  intro hq
  have hnil : A.out q = [] := by
    simp only [Aut.out, Aut.numStates] at hq ⊢
    simp [List.getD_eq_getElem?_getD, hq]
  rw [hnil] at h
  exact absurd h List.not_mem_nil

/-- The states of `toHoa A`. -/
theorem mem_body_toHoa {A : Aut} {st : Buechi.Hoa.State} :
    st ∈ (toHoa A).body ↔ ∃ q, q < A.numStates ∧ toHoaState A q = st := by
  simp [toHoa]

/-- The numbers of the states of `toHoa A` are `0 … numStates-1`. -/
theorem isState_toHoa {A : Aut} {q : Nat} :
    Buechi.Hoa.IsState (toHoa A) q ↔ q < A.numStates := by
  constructor
  · rintro ⟨st, hst, rfl⟩
    obtain ⟨q', hq', rfl⟩ := mem_body_toHoa.1 hst
    exact hq'
  · intro hq
    exact ⟨toHoaState A q, mem_body_toHoa.2 ⟨q, hq, rfl⟩, rfl⟩

/-- **Distinct state numbers.** -/
theorem wellFormed_toHoa (A : Aut) : Buechi.Hoa.WellFormed (toHoa A) := by
  intro a ha b hb hab
  obtain ⟨i, _, rfl⟩ := mem_body_toHoa.1 ha
  obtain ⟨j, _, rfl⟩ := mem_body_toHoa.1 hb
  have : i = j := hab
  rw [this]

/-- The `Start:` list is not empty. -/
theorem start_toHoa_ne_nil (A : Aut) : (toHoa A).start ≠ [] := by
  simp [toHoa]

/-- A transition of the HOA automaton is an edge of `A` that reads the
valuation of the current model state. -/
theorem step_toHoa_iff (A : Aut) (val : S → Valuation) (q : Nat) (s : S)
    (q' : Nat) :
    (Buechi.Hoa.toAutomaton (toHoa A) (atomOf A.aps val)).step q s q' ↔
      ∃ e, e ∈ A.out q ∧ e.dst = q' ∧ e.label.eval A.aps (val s) = true := by
  constructor
  · rintro ⟨st, hst, hnum, e, he, hlab, hdest⟩
    obtain ⟨q₀, _, rfl⟩ := mem_body_toHoa.1 hst
    have hq : q₀ = q := hnum
    subst hq
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ⟨e', he', hdest, (eval_toHoaLabel A.aps val s e'.label).1 hlab⟩
  · rintro ⟨e, he, hdst, hlab⟩
    refine ⟨toHoaState A q, mem_body_toHoa.2 ⟨q, lt_of_mem_out he, rfl⟩, rfl,
      toHoaEdge e, List.mem_map.2 ⟨e, he, rfl⟩, ?_, hdst⟩
    exact (eval_toHoaLabel A.aps val s e.label).2 hlab

/-- With one acceptance set, a HOA state is accepting exactly when it
carries mark 0. -/
theorem accepting_toHoa_iff (A : Aut) (atom : Nat → S → Prop)
    (hwf : A.WellFormed) (h1 : A.numSets = 1) (q : Nat) :
    (Buechi.Hoa.toAutomaton (toHoa A) atom).accepting q ↔ 0 ∈ A.marksOf q := by
  constructor
  · rintro ⟨st, hst, hnum, hacc⟩
    obtain ⟨q₀, hq₀, rfl⟩ := mem_body_toHoa.1 hst
    have hq : q₀ = q := hnum
    subst hq
    cases hm : A.marksOf q₀ with
    | nil => simp [toHoaState, hm] at hacc
    | cons m ms =>
      have hlt := hwf.2.2.2.1 q₀ hq₀ m (by simp [hm])
      have hm0 : m = 0 := by omega
      simp [hm0]
  · intro h0
    have hq : q < A.numStates := by
      apply Classical.byContradiction
      intro hq
      have hnil : A.marksOf q = [] := by
        have hq' : ¬ q < A.stateMarks.length := by rw [hwf.2.1]; exact hq
        simp [Aut.marksOf, List.getD_eq_getElem?_getD, hq']
      rw [hnil] at h0
      exact absurd h0 List.not_mem_nil
    refine ⟨toHoaState A q, mem_body_toHoa.2 ⟨q, hq, rfl⟩, rfl, ?_⟩
    cases hm : A.marksOf q with
    | nil => rw [hm] at h0; exact absurd h0 List.not_mem_nil
    | cons _ _ => simp [toHoaState, hm]

/-- With acceptance `Inf(0)` on states, a run of `A` is accepting exactly
when it visits a state with mark 0 infinitely often. -/
theorem acceptingRun_iff (A : Aut) (hwf : A.WellFormed) (h1 : A.numSets = 1)
    (hsb : A.stateBased = true) (hacc : A.acc = .genBuchi A.numSets)
    (w : Ltl2tgba.Word) (q : Nat → Nat) (e : Nat → Ltl2tgba.Edge)
    (hrun : A.IsRun w q e) :
    A.AcceptingRun q e ↔
      Ltl2tgba.InfinitelyOften (fun i => 0 ∈ A.marksOf (q i)) := by
  have hnone : ∀ i, (e i).marks = [] := fun i =>
    (hwf.2.2.1 (q i) (lt_of_mem_out (hrun.2 i).1) (e i) (hrun.2 i).1).2.2 hsb
  have hg : Ltl2tgba.AccCond.genBuchi 1 = .inf 0 := rfl
  simp only [Aut.AcceptingRun, hacc, h1, hg, Ltl2tgba.AccCond.Holds, hnone,
    List.not_mem_nil, false_or]

/-- **The languages agree.**  The HOA automaton accepts a model path
exactly when `A` accepts the word of its valuations. -/
theorem accepts_toHoa_iff (A : Aut) (val : S → Valuation)
    (hwf : A.WellFormed) (h1 : A.numSets = 1) (hsb : A.stateBased = true)
    (hacc : A.acc = .genBuchi A.numSets) (word : Buechi.Path S) :
    Buechi.Accepts (Buechi.Hoa.toAutomaton (toHoa A) (atomOf A.aps val)) word ↔
      A.Accepts (fun n => val (word n)) := by
  constructor
  · rintro ⟨r, ⟨hinit, hstep⟩, hinf⟩
    have hedge : ∀ i, ∃ e, e ∈ A.out (r i) ∧ e.dst = r (i + 1) ∧
        e.label.eval A.aps (val (word i)) = true :=
      fun i => (step_toHoa_iff A val (r i) (word i) (r (i + 1))).1 (hstep i)
    let e := fun i => Classical.choose (hedge i)
    have he : ∀ i, e i ∈ A.out (r i) ∧ (e i).dst = r (i + 1) ∧
        (e i).label.eval A.aps (val (word i)) = true :=
      fun i => Classical.choose_spec (hedge i)
    have h0 : r 0 = A.start := by simpa [Buechi.Hoa.toAutomaton, toHoa] using hinit
    have hrun : A.IsRun (fun n => val (word n)) r e := ⟨h0, he⟩
    refine ⟨r, e, hrun, ?_⟩
    rw [acceptingRun_iff A hwf h1 hsb hacc _ r e hrun]
    intro n
    obtain ⟨m, hm, hacc'⟩ := hinf n
    exact ⟨m, hm, (accepting_toHoa_iff A _ hwf h1 (r m)).1 hacc'⟩
  · rintro ⟨q, e, hrun, hacc'⟩
    refine ⟨q, ⟨?_, fun i => ?_⟩, ?_⟩
    · simp [Buechi.Hoa.toAutomaton, toHoa, hrun.1]
    · exact (step_toHoa_iff A val (q i) (word i) (q (i + 1))).2
        ⟨e i, (hrun.2 i).1, (hrun.2 i).2.1, (hrun.2 i).2.2⟩
    · rw [acceptingRun_iff A hwf h1 hsb hacc _ q e hrun] at hacc'
      intro n
      obtain ⟨m, hm, h0⟩ := hacc' n
      exact ⟨m, hm, (accepting_toHoa_iff A _ hwf h1 (q m)).2 h0⟩

/-- **Completeness.**  `ltl2tgba --complete` gives `Buechi.Hoa.Complete`:
the start state and all destinations are states, and every state has an
enabled edge for every model state. -/
theorem complete_toHoa (A : Aut) (val : S → Valuation) (hwf : A.WellFormed)
    (hc : A.Complete) : Buechi.Hoa.Complete (toHoa A) (atomOf A.aps val) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    have : q = A.start := by simpa [toHoa] using hq
    exact isState_toHoa.2 (this ▸ hwf.1)
  · intro st hst
    obtain ⟨q, hq, rfl⟩ := mem_body_toHoa.1 hst
    refine ⟨?_, fun s => ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact isState_toHoa.2 (hwf.2.2.1 q hq e' he').1
    · obtain ⟨e, he, hlab⟩ := hc q hq (val s)
      exact ⟨toHoaEdge e, List.mem_map.2 ⟨e, he, rfl⟩,
        (eval_toHoaLabel A.aps val s e.label).2 hlab⟩

end Ltl2tgbaBuechi
