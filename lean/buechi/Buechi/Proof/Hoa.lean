/-
Module: Proofs — from the HOA automaton to the product

The signals that `ltl_to_buechi` builds have the meaning that
`Impl.Encoding` gives them, `is_error_state` establishes `ErrorStatesSound`,
and `buechi_acceptance_cleanup` does not change the language of the
automaton.  Together with `Proof.Encoding` this gives
`instrumentation_correct_hoa`: under the Spot contract for the automaton that
`ltl2tgba` prints, the property is valid iff the path condition that
`instrument_buechi` emits holds on every path of the product.
-/

import Buechi.Impl.Hoa
import Buechi.Proof.Encoding

namespace Buechi
namespace Hoa

variable (h : Automaton) (atom : Nat → S → Prop)

/-! ### The signals -/

/-- **`is_error_state` is sound**: no assumption on the automaton. -/
theorem errorStatesSound :
    ErrorStatesSound (toAutomaton h atom) (ErrorNumber h) := by
  intro q ⟨st, hm, hn, hacc, e, he, hlab, hdest⟩
  refine ⟨⟨st, hm, hn, hacc⟩, fun s => ⟨st, hm, hn, e, he, ?_, hdest.trans hn⟩⟩
  rw [hlab]
  exact True.intro

theorem needsLiveness_iff (hwf : WellFormed h) :
    NeedsLiveness (toAutomaton h atom) (ErrorNumber h) ↔ ¬ IsSafetyOnly h := by
  constructor
  · intro ⟨q, ⟨st, hm, hn, hacc⟩, hne⟩ hsafe
    exact hne ⟨st, hm, hn, hsafe st hm hacc⟩
  · intro hns
    apply Classical.byContradiction
    intro hno
    apply hns
    intro st hm hacc
    apply Classical.byContradiction
    intro hnerr
    apply hno
    refine ⟨st.number, ⟨st, hm, rfl, hacc⟩, ?_⟩
    intro ⟨st', hm', hn', herr'⟩
    rw [hwf st' hm' st hm hn'] at herr'
    exact hnerr herr'

/-- **The liveness signal** denotes `Live`. -/
theorem livenessSignal_iff (hwf : WellFormed h) (q : Nat) :
    livenessSignal h q ↔ Live (toAutomaton h atom) (ErrorNumber h) q := by
  constructor
  · intro ⟨hns, st, hm, hacc, hn⟩
    exact ⟨(needsLiveness_iff h atom hwf).2 hns, st, hm, hn, hacc⟩
  · intro ⟨hneeds, st, hm, hn, hacc⟩
    exact ⟨(needsLiveness_iff h atom hwf).1 hneeds, st, hm, hacc, hn⟩

/-- **The error signal** denotes `CanEnterError`. -/
theorem errorSignal_iff (q : Nat) (s : S) :
    errorSignal h atom q s ↔ CanEnterError (toAutomaton h atom) (ErrorNumber h) q s := by
  constructor
  · intro ⟨st, hm, hn, e, he, hev, herr⟩
    exact ⟨e.dest, ⟨st, hm, hn, e, he, hev, rfl⟩, herr⟩
  · intro ⟨next, ⟨st, hm, hn, e, he, hev, hd⟩, herr⟩
    refine ⟨st, hm, hn, e, he, hev, ?_⟩
    rw [hd]
    exact herr

theorem encodedPath_iff (hwf : WellFormed h) (path : Path (S × Nat)) :
    EncodedPath h atom path ↔
      Buechi.EncodedPath (toAutomaton h atom) (ErrorNumber h) path := by
  constructor
  · intro ⟨⟨n, hlive⟩, herr⟩
    exact ⟨⟨n, fun m hm hl => hlive m hm ((livenessSignal_iff h atom hwf _).2 hl)⟩,
      fun k hc => herr k ((errorSignal_iff h atom _ _).2 hc)⟩
  · intro ⟨⟨n, hlive⟩, herr⟩
    exact ⟨⟨n, fun m hm hl => hlive m hm ((livenessSignal_iff h atom hwf _).1 hl)⟩,
      fun k hc => herr k ((errorSignal_iff h atom _ _).1 hc)⟩

/-! ### `buechi_acceptance_cleanup` -/

theorem cleanup_init (q : Nat) :
    (toAutomaton (cleanup h) atom).init q ↔ (toAutomaton h atom).init q :=
  Iff.rfl

theorem cleanup_step (q : Nat) (s : S) (q' : Nat) :
    (toAutomaton (cleanup h) atom).step q s q' ↔ (toAutomaton h atom).step q s q' := by
  constructor
  · intro ⟨st', hm', hn, rest⟩
    obtain ⟨st, hm, rfl⟩ := List.mem_map.1 hm'
    exact ⟨st, hm, hn, rest⟩
  · intro ⟨st, hm, hn, rest⟩
    exact ⟨_, List.mem_map.2 ⟨st, hm, rfl⟩, hn, rest⟩

theorem cleanup_accepting (q : Nat) :
    (toAutomaton (cleanup h) atom).accepting q ↔
      (toAutomaton h atom).accepting q ∧ OnCycle h q := by
  constructor
  · intro ⟨st', hm', hn, hacc⟩
    obtain ⟨st, hm, rfl⟩ := List.mem_map.1 hm'
    simp only [Bool.and_eq_true, decide_eq_true_iff] at hacc
    exact ⟨⟨st, hm, hn, hacc.1⟩, hn ▸ hacc.2⟩
  · intro ⟨⟨st, hm, hn, hacc⟩, hcyc⟩
    refine ⟨_, List.mem_map.2 ⟨st, hm, rfl⟩, hn, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨hacc, hn ▸ hcyc⟩

theorem cleanup_isRun (word : Path S) (run : Path Nat) :
    IsRun (toAutomaton (cleanup h) atom) word run ↔
      IsRun (toAutomaton h atom) word run := by
  constructor
  · intro ⟨hi, hs⟩
    exact ⟨hi, fun n => (cleanup_step h atom _ _ _).1 (hs n)⟩
  · intro ⟨hi, hs⟩
    exact ⟨hi, fun n => (cleanup_step h atom _ _ _).2 (hs n)⟩

/-- A run moves along the edges of `hoat::graph()`. -/
theorem graphPath_of_run {word : Path S} {run : Path Nat}
    (hrun : IsRun (toAutomaton h atom) word run) :
    ∀ d i, GraphPath h (run i) (run (i + d + 1)) := by
  have hedge : ∀ i, GraphEdge h (run i) (run (i + 1)) := by
    intro i
    obtain ⟨st, hm, hn, e, he, _, hd⟩ := hrun.2 i
    exact ⟨st, hm, hn, e, he, hd⟩
  intro d
  induction d with
  | zero => intro i; exact GraphPath.edge (hedge i)
  | succ d ih =>
    intro i
    have e : i + 1 + d + 1 = i + (d + 1) + 1 := by omega
    have := ih (i + 1)
    rw [e] at this
    exact GraphPath.step (hedge i) this

/-- Pigeonhole: a sequence that is infinitely often in a finite list is
infinitely often equal to one of its elements. -/
theorem infinitelyOften_mem (p : Nat → Nat) (L : List Nat) :
    InfinitelyOften (fun n => p n ∈ L) →
      ∃ q ∈ L, InfinitelyOften (fun n => p n = q) := by
  induction L with
  | nil =>
    intro hio
    obtain ⟨_, _, hm⟩ := hio 0
    exact absurd hm List.not_mem_nil
  | cons a rest ih =>
    intro hio
    by_cases ha : InfinitelyOften (fun n => p n = a)
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨N, hN⟩ := (not_infinitelyOften_iff_eventuallyAlways_not _).1 ha
      obtain ⟨q, hq, hioq⟩ := ih (fun n => by
        obtain ⟨m, hm, hmem⟩ := hio (n + N)
        refine ⟨m, by omega, ?_⟩
        rcases List.mem_cons.1 hmem with h | h
        · exact absurd h (hN m (by omega))
        · exact h)
      exact ⟨q, List.mem_cons_of_mem a hq, hioq⟩

/-- **`buechi_acceptance_cleanup` preserves the language**, given that
`shortest_loop` finds a loop exactly when there is one. -/
theorem cleanup_accepts_iff (word : Path S) :
    Accepts (toAutomaton (cleanup h) atom) word ↔ Accepts (toAutomaton h atom) word := by
  constructor
  · intro ⟨run, hrun, hio⟩
    exact ⟨run, (cleanup_isRun h atom word run).1 hrun,
      infinitelyOften_mono hio (fun n hn => ((cleanup_accepting h atom _).1 hn).1)⟩
  · intro ⟨run, hrun, hio⟩
    let L := (h.body.filter (fun st => st.accepting)).map State.number
    have hioL : InfinitelyOften (fun n => run n ∈ L) :=
      infinitelyOften_mono hio (fun n ⟨st, hm, hn, hacc⟩ =>
        List.mem_map.2 ⟨st, List.mem_filter.2 ⟨hm, hacc⟩, hn⟩)
    obtain ⟨q, hqL, hioq⟩ := infinitelyOften_mem run L hioL
    obtain ⟨st, hst, hnq⟩ := List.mem_map.1 hqL
    have ⟨hm, hacc⟩ := List.mem_filter.1 hst
    have hcyc : OnCycle h q := by
      obtain ⟨i, _, hi⟩ := hioq 0
      obtain ⟨j, hij, hj⟩ := hioq (i + 1)
      have hp := graphPath_of_run h atom hrun (j - i - 1) i
      have e : i + (j - i - 1) + 1 = j := by omega
      rw [e, hi, hj] at hp
      exact hp
    refine ⟨run, (cleanup_isRun h atom word run).2 hrun,
      infinitelyOften_mono hioq (fun n hn => ?_)⟩
    rw [hn]
    exact (cleanup_accepting h atom q).2 ⟨⟨st, hm, hnq, hacc⟩, hcyc⟩

theorem wellFormed_cleanup (hwf : WellFormed h) : WellFormed (cleanup h) := by
  intro a' ha' b' hb' hn
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
  rw [hwf a ha b hb hn]

/-! ### The whole instrumentation -/

/-! ### Completeness -/

/-- The HOA automaton is complete in the sense of `Buechi.Complete` when
`Hoa.Complete` holds: its states are the numbers of the body. -/
theorem toAutomaton_complete (hc : Complete h atom) :
    Buechi.Complete (toAutomaton h atom) := by
  refine ⟨IsState h, fun q hq => hc.1 q hq, ?_⟩
  rintro q ⟨st, hm, rfl⟩ s
  obtain ⟨hdest, hen⟩ := hc.2 st hm
  obtain ⟨e, he, hlab⟩ := hen s
  exact ⟨e.dest, hdest e he, st, hm, rfl, e, he, hlab, rfl⟩

/-- A `Start:` header gives the HOA automaton an initial state. -/
theorem toAutomaton_hasInitial (hs : h.start ≠ []) :
    HasInitial (toAutomaton h atom) := by
  cases hh : h.start with
  | nil => exact absurd hh hs
  | cons q _ => exact ⟨q, by simp [toAutomaton, hh]⟩

/-- `buechi_acceptance_cleanup` changes only acceptance, so it keeps
`Hoa.Complete`. -/
theorem complete_cleanup (hc : Complete h atom) : Complete (cleanup h) atom := by
  have hstate : ∀ n, IsState h n → IsState (cleanup h) n := by
    rintro n ⟨st, hm, hn⟩
    exact ⟨_, List.mem_map.2 ⟨st, hm, rfl⟩, hn⟩
  refine ⟨fun q hq => hstate q (hc.1 q hq), ?_⟩
  intro st' hm'
  obtain ⟨st, hm, rfl⟩ := List.mem_map.1 hm'
  obtain ⟨hdest, hen⟩ := hc.2 st hm
  exact ⟨fun e he => hstate _ (hdest e he), hen⟩

/-- **Successive instrumentation (assumption 3)**: for the cleaned-up HOA
automaton of a property, with a start state and `Hoa.Complete`, the product
keeps the validity of every property of the original model path, so the
next property can be instrumented on the product. -/
theorem valid_lift_hoa_product_iff (system : TransitionSystem S)
    (hs : h.start ≠ []) (hc : Complete h atom) (property : Path S → Prop) :
    Valid (product system (toAutomaton (cleanup h) atom))
        (fun path => property (systemPath path)) ↔
      Valid system property :=
  valid_lift_complete_product_iff system _
    (toAutomaton_hasInitial (cleanup h) atom hs)
    (toAutomaton_complete (cleanup h) atom (complete_cleanup h atom hc))
    property

/-- **`ltl_to_buechi` and `instrument_buechi` are correct**, given the Spot
contract for the automaton that `ltl2tgba` prints and distinct HOA state
numbers: the property is valid iff the emitted path condition holds on every
path of the product with the cleaned-up automaton. -/
theorem instrumentation_correct_hoa (system : TransitionSystem S)
    (property : Path S → Prop) (hwf : WellFormed h)
    (hspot : Spot.RecognizesNegation system (toAutomaton h atom) property) :
    Valid system property ↔
      ∀ path, IsPath (product system (toAutomaton (cleanup h) atom)) path →
        EncodedPath (cleanup h) atom path := by
  have hspot' : Spot.RecognizesNegation system (toAutomaton (cleanup h) atom) property :=
    fun w hw => (cleanup_accepts_iff h atom w).trans (hspot w hw)
  rw [instrumentation_correct system _ _ property hspot' (errorStatesSound (cleanup h) atom)]
  constructor
  · intro hc path hpath
    exact (encodedPath_iff (cleanup h) atom (wellFormed_cleanup h hwf) path).2 (hc path hpath)
  · intro hc path hpath
    exact (encodedPath_iff (cleanup h) atom (wellFormed_cleanup h hwf) path).1 (hc path hpath)

end Hoa
end Buechi
