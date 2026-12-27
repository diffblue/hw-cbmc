/-
Module: Proofs — anti-vacuity checks for the Büchi encoding

This module is kept separate from the general definitions, specification, and
implementation proof.  Nothing in the correctness theorem depends on it.

The central check records the boundary found by the code audit:
`instrument_buechi.cpp` used to emit `AF AG !live` (it emits `F G !live`
since #2547).  Path-based BMC treats those operators as `F G !live`, which
is the condition proved correct in `Proof.Encoding`; a branching-time CTL
engine does not.  The paths below
all contain at most one accepting visit.  Every individual path therefore
satisfies `F G !live`, but along the all-false path every prefix still has an
alternative continuation with one later accepting visit, so CTL-style
`AF AG !live` fails.
-/

import Buechi.Proof.Encoding
import Buechi.Proof.Hoa

namespace Buechi
namespace Sanity

/-! ## The error-state assumptions are inhabited -/

/-- A one-state transition system with an infinite self-loop. -/
def unitSystem : TransitionSystem Unit where
  init _ := True
  step _ _ := True

/-- A one-state accepting automaton with an unconditional self-loop. -/
def acceptingLoop : Automaton Unit Unit where
  init _ := True
  step _ _ _ := True
  accepting _ := True

/-- Its only state is classified as an error state. -/
def allError (_ : Unit) : Prop := True

/-- The implementation assumption is satisfiable by the canonical accepting
sink used for safety properties. -/
theorem acceptingLoop_errorStatesSound :
    ErrorStatesSound acceptingLoop allError := by
  intro state _
  exact ⟨True.intro, fun _ => True.intro⟩

/-- The accepting sink is rejected by the implementation condition, showing
that the error obligation is not vacuous. -/
theorem acceptingLoop_is_rejected :
    ¬ ImplementationCondition unitSystem acceptingLoop allError := by
  intro hCondition
  let path : Path (Unit × Unit) := fun _ => ((), ())
  have hPath : IsPath (product unitSystem acceptingLoop) path := by
    exact ⟨⟨True.intro, True.intro⟩, fun _ => ⟨True.intro, True.intro⟩⟩
  have hEncoded := hCondition path hPath
  apply hEncoded.2 0
  exact ⟨(), True.intro, True.intro⟩

/-! ## Path semantics versus branching-time semantics -/

/-- A path contains at most one `true` position. -/
def AtMostOne (path : Path Bool) : Prop :=
  ∀ i j, path i = true → path j = true → i = j

/-- Two paths have the same prefix through position `n`. -/
def SamePrefixThrough (left right : Path Bool) (n : Nat) : Prop :=
  ∀ k, k ≤ n → left k = right k

/-- Every path in the branching family eventually remains outside `live`. -/
def PathFGNotLive : Prop :=
  ∀ path, AtMostOne path →
    EventuallyAlways (fun n => path n = false)

/-- CTL-style `AF AG !live`: every path eventually reaches a prefix from which
all continuations in the branching family remain outside `live`. -/
def BranchingAFAGNotLive : Prop :=
  ∀ path, AtMostOne path →
    ∃ n, ∀ continuation, AtMostOne continuation →
      SamePrefixThrough path continuation n →
        ∀ m, n ≤ m → continuation m = false

/-- Every path with at most one live position satisfies `F G !live`. -/
theorem pathFGNotLive_holds : PathFGNotLive := by
  intro path hAtMostOne
  classical
  by_cases hLive : ∃ k, path k = true
  · obtain ⟨k, hk⟩ := hLive
    refine ⟨k + 1, ?_⟩
    intro m hkm
    cases hValue : path m with
    | false => rfl
    | true =>
      have hEq := hAtMostOne k m hk hValue
      omega
  · refine ⟨0, ?_⟩
    intro m _
    cases hValue : path m with
    | false => rfl
    | true => exact False.elim (hLive ⟨m, hValue⟩)

/-- The path that never visits a live state. -/
def neverLive : Path Bool := fun _ => false

/-- A continuation with one live state immediately after position `n`. -/
def liveAfter (n : Nat) : Path Bool :=
  fun k => if k = n + 1 then true else false

/-- The all-false path belongs to the branching family. -/
theorem neverLive_atMostOne : AtMostOne neverLive := by
  intro i _ hi
  simp [neverLive] at hi

/-- `liveAfter n` belongs to the branching family. -/
theorem liveAfter_atMostOne (n : Nat) : AtMostOne (liveAfter n) := by
  intro i j hi hj
  simp [liveAfter] at hi hj
  omega

/-- The delayed-live continuation shares the all-false prefix through `n`. -/
theorem liveAfter_samePrefix (n : Nat) :
    SamePrefixThrough neverLive (liveAfter n) n := by
  intro k hkn
  have hNe : k ≠ n + 1 := by omega
  simp [neverLive, liveAfter, hNe]

/-- CTL-style `AF AG !live` fails on the same branching family. -/
theorem branchingAFAGNotLive_fails : ¬ BranchingAFAGNotLive := by
  intro hAFAG
  obtain ⟨n, hAG⟩ := hAFAG neverLive neverLive_atMostOne
  have hAfter := hAG (liveAfter n) (liveAfter_atMostOne n)
    (liveAfter_samePrefix n) (n + 1) (by omega)
  simp [liveAfter] at hAfter

/-- **Anti-vacuity boundary.** The path condition proved correct for the Büchi
product does not imply the CTL formula that `instrument_buechi` emitted
before #2547. -/
theorem path_FG_does_not_imply_branching_AFAG :
    PathFGNotLive ∧ ¬ BranchingAFAGNotLive :=
  ⟨pathFGNotLive_holds, branchingAFAGNotLive_fails⟩

/-! ## Completeness of the HOA automaton -/

/-- A one-state HOA automaton: an accepting state with a `t` self-loop, as
`ltl2tgba --sba --complete` prints for a formula equivalent to `true`. -/
def loopHoa : Hoa.Automaton where
  start := [0]
  body := [{ number := 0, accepting := true, edges := [{ label := .t, dest := 0 }] }]

/-- No proposition is read. -/
def noAtoms (_ : Nat) (_ : Unit) : Prop := True

/-- `Hoa.Complete` is inhabited. -/
theorem loopHoa_complete : Hoa.Complete loopHoa noAtoms := by
  refine ⟨?_, ?_⟩
  · intro q hq
    exact ⟨_, List.mem_singleton.2 rfl, (List.mem_singleton.1 hq).symm⟩
  · intro st hm
    rw [List.mem_singleton.1 hm]
    exact ⟨fun e he => ⟨_, List.mem_singleton.2 rfl,
        by rw [List.mem_singleton.1 he]⟩,
      fun _ => ⟨_, List.mem_singleton.2 rfl, True.intro⟩⟩

/-- Completeness over every number cannot hold for a HOA automaton: the
number 1 is not a state of `loopHoa` and has no successor.  This is why
`Buechi.Complete` only asks for successors of the states that a
completeness witness names. -/
theorem loopHoa_not_complete_on_all_numbers :
    ¬ ∀ q letter, ∃ next, (Hoa.toAutomaton loopHoa noAtoms).step q letter next := by
  intro hall
  obtain ⟨_, st, hm, hn, _⟩ := hall 1 ()
  rw [List.mem_singleton.1 hm] at hn
  exact absurd hn (by decide)

/-- With the restricted definition, `loopHoa` is complete. -/
theorem loopHoa_toAutomaton_complete :
    Complete (Hoa.toAutomaton loopHoa noAtoms) :=
  Hoa.toAutomaton_complete loopHoa noAtoms loopHoa_complete

end Sanity
end Buechi
