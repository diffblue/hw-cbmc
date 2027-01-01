/-
  What is proved about the constraint solver of `randomize`.

  A problem is a circuit with hard and soft constraints, which are
  literals of it.  `Problem.Feasible p env`: the hard constraints of `p`
  hold for the inputs `env`; `Problem.Solution p vals`: the values `vals`
  of the variables satisfy the hard constraints, and a soft constraint
  only fails if it has to (`Problem.SoftOk`).

  The theorems hold for the function that `Random.lean` calls, for every
  problem and every state of the random number generator.  They do not
  say that the solver does not give up (`unknown`), or anything about the
  distribution of the values.
-/

import simulation.Solve

namespace SV.Sim.Rand

/-- The values that `solve` returns are a solution. -/
theorem solve_sat (p : Problem) (rng : UInt64) {vals : Array Int} {cycles : Array Nat}
    (h : ((solve p).run rng).1 = .sat vals cycles) : p.Solution vals := by
  have : ((solve p).run rng).1 = (((solveWithProof p).run rng).1).outcome := rfl
  rw [this] at h
  cases ha : ((solveWithProof p).run rng).1 with
  | sat v c hs => rw [ha] at h; cases h; exact hs
  | unsat _ => rw [ha] at h; cases h
  | unknown => rw [ha] at h; cases h

/-- If `solve` says so, the hard constraints have no solution. -/
theorem solve_unsat (p : Problem) (rng : UInt64) (h : ((solve p).run rng).1 = .unsat) :
    ¬ ∃ env, p.Feasible env := by
  have : ((solve p).run rng).1 = (((solveWithProof p).run rng).1).outcome := rfl
  rw [this] at h
  cases ha : ((solveWithProof p).run rng).1 with
  | sat v c hs => rw [ha] at h; cases h
  | unsat hu => exact hu
  | unknown => rw [ha] at h; cases h

/-- So the two answers exclude each other, whatever the random numbers. -/
theorem solve_agree (p : Problem) (r₁ r₂ : UInt64) {vals : Array Int} {cycles : Array Nat}
    (h₁ : ((solve p).run r₁).1 = .sat vals cycles) : ((solve p).run r₂).1 ≠ .unsat := fun h₂ =>
  have ⟨env, _, hf, _⟩ := solve_sat p r₁ h₁
  solve_unsat p r₂ h₂ ⟨env, hf⟩

end SV.Sim.Rand
