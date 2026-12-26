/-
Module: Anti-vacuity checks

The theorems of `Proof/` would be worthless if their hypotheses could never
be met, or if they could be met without the conclusion being interesting.
This module shows that

* the interpolant computation returns an interpolant on a concrete proof;
* both verdicts are reached on concrete netlists;
* the exclusion property of the interpolant (`ItpAnswer.excl`) cannot be
  dropped: without it, an unsafe netlist would be `PROVED`.
-/

import Interpolation.Proof.McMillan
import Interpolation.Proof.Imc

namespace Interpolation.Sanity

/-! ## A concrete interpolant

`A = x1 ∧ (¬x1 ∨ x2)`, `B = ¬x2`.  The refutation derives the empty clause
with the chain `1, 2, 3`, as CaDiCaL reports it: `x1` is a unit, which makes
`x2` a unit, which falsifies `¬x2`.  The interpolant is `x2`. -/

def cA : Cnf := [[⟨1, true⟩], [⟨1, false⟩, ⟨2, true⟩]]
def cB : Cnf := [[⟨2, false⟩]]

def labels : Labels where
  inA v := v == 1 || v == 2
  inB v := v == 2

def proof : List (Nat × Step) :=
  [(1, .original .A [⟨1, true⟩]),
   (2, .original .A [⟨1, false⟩, ⟨2, true⟩]),
   (3, .original .B [⟨2, false⟩]),
   (4, .derived [] [1, 2, 3])]

/-- The chains as CaDiCaL reports them, without trimming. -/
def asReported : Pick := fun _ _ _ chain => chain

theorem interpolant_example : interpolant labels asReported proof 4 = some (.leaf 2) := by
  decide

/-! ## A colored lemma

If A alone is unsatisfiable, the empty clause is derived from A clauses only.
It is colored A, and its interpolant is `shared_literals` of the empty
clause, i.e., `false`, without replaying the chain. -/

def proofA : List (Nat × Step) :=
  [(1, .original .A [⟨1, true⟩]),
   (2, .original .A [⟨1, false⟩]),
   (3, .original .B [⟨2, false⟩]),
   (4, .derived [] [1, 2])]

theorem interpolant_colored : interpolant labels asReported proofA 4 = some (.const false) := by
  decide

/-- A chain that is not a derivation is rejected, whatever the trimming
picks. -/
theorem interpolant_bad_chain :
    interpolant labels (fun _ _ _ _ => [1, 3]) proofA 4 = none := by
  decide

theorem interpolant_example_sound : IsInterpolant cA cB (fun σ => σ 2) := by
  have h := interpolant_sound (L := labels) (A := cA) (B := cB) (pick := asReported)
    (proof := proof) (emptyId := 4)
    (by
      intro id k c h
      simp only [proof, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> cases h <;> simp [cA, cB])
    (by
      intro v
      constructor
      · intro h
        simp only [labels, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with rfl | rfl
        · exact ⟨[⟨1, true⟩], by simp [cA], ⟨1, true⟩, by simp, rfl⟩
        · exact ⟨[⟨1, false⟩, ⟨2, true⟩], by simp [cA], ⟨2, true⟩, by simp, rfl⟩
      · rintro ⟨c, hc, l, hl, rfl⟩
        simp only [cA, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl
        · simp only [List.mem_singleton] at hl
          subst hl
          decide
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with rfl | rfl <;> decide)
    (by
      intro v
      constructor
      · intro h
        simp only [labels, beq_iff_eq] at h
        subst h
        exact ⟨[⟨2, false⟩], by simp [cB], ⟨2, false⟩, by simp, rfl⟩
      · rintro ⟨c, hc, l, hl, rfl⟩
        simp only [cB, List.mem_singleton] at hc
        subst hc
        simp only [List.mem_singleton] at hl
        subst hl
        decide)
    interpolant_example
  simpa [Formula.eval] using h

/-! ## `PROVED` on a netlist that stays in its initial state -/

/-- One latch that keeps its value, initially `false`; the property is that
it is `false`. -/
def stuck : Netlist where
  S := Bool
  I := Unit
  next s _ := s
  init s _ := s = false
  con _ _ := True
  tc _ _ := True
  prop s _ := s = false

theorem stuck_safe : Safe stuck :=
  safe_of_proved stuck
    { k := 1
      reach := []
      J := fun s => s = false
      initial := fun _ _ h _ => h
      pos := Nat.le_refl _
      iterates := .nil
      answer :=
        { img := by
            rintro s i ⟨hr, -, -, hs1⟩
            rcases hr with h | ⟨_, h, _⟩
            · show s 1 = false
              rw [hs1]
              exact h
            · cases h
          excl := by
            rintro s i ⟨-, hb⟩ hJ
            obtain ⟨t, h1, h2, -, -, hp⟩ := (badLoop_snd stuck s i 1).1 hb
            have : t = 1 := by omega
            subst this
            exact hp hJ }
      contained := fun _ _ h => Or.inl h }

/-! ## `REFUTED` on a netlist that leaves its initial state -/

/-- One latch that is `false` initially and `true` afterwards; the property
is that it is `false`. -/
def flip : Netlist where
  S := Bool
  I := Unit
  next _ _ := true
  init s _ := s = false
  con _ _ := True
  tc _ _ := True
  prop s _ := s = false

theorem flip_querySat : QuerySat flip [] 1 := by
  refine ⟨fun t => if t = 0 then false else true, fun _ => (), ⟨Or.inl rfl, trivial, trivial, rfl⟩,
    fun t h1 h2 => by omega, ?_⟩
  exact (badLoop_snd flip _ _ 1).2 ⟨1, Nat.le_refl _, Nat.le_refl _,
    fun j h1 h2 => by omega, trivial, by simp [flip]⟩

theorem flip_refuted : ∃ t, 1 ≤ t ∧ t ≤ 1 ∧ Counterexample flip t :=
  counterexample_of_querySat flip flip_querySat

theorem flip_unsafe : ¬ Safe flip := by
  obtain ⟨t, -, -, h⟩ := flip_refuted
  exact not_safe_of_counterexample flip h

/-! ## The exclusion property is needed

With `J = True`, the image property and the containment check hold, and the
initial state is not bad, but `flip` is not safe.  A `ProvedRun` without
`excl` would prove it. -/

theorem excl_is_needed :
    InitialOk flip ∧
    (∀ s i, QueryA flip [fun _ => True] s i → True) ∧
    Contained flip [fun _ => True] (fun _ => True) ∧
    ¬ Safe flip :=
  ⟨fun _ _ h _ => h, fun _ _ _ => trivial,
    fun _ _ _ => Or.inr ⟨_, List.mem_singleton.2 rfl, trivial⟩, flip_unsafe⟩

end Interpolation.Sanity
