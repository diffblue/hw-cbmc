/-
Module: counterexample traces are counterexamples

* `Lasso.path_isPath`: a lasso whose steps are transitions is an infinite
  path; `Lasso.idx_eq`: up to its last state, it visits the states in the
  order of the list, so the printed states are the first states of the
  path;
* `refutes_AG`, `refutes_G`: a counterexample (`Refutes`) for `e` refutes
  the property `AG e`, or `G e`, in the sense of `Property.Proved`;
* `checkRefutes_sound`: the check that `smv-lean` applies to every trace
  it prints accepts only counterexamples.
-/

import SmvFrontend.Spec.Trace
import SmvFrontend.Impl.Trace

namespace Smv

namespace Lasso

theorem next_lt {l : Lasso} (j : Nat) (h : l.loop < l.states.length) :
    l.next j < l.states.length := by
  unfold next
  split
  · assumption
  · exact h

theorem idx_lt {l : Lasso} (h : l.loop < l.states.length) :
    ∀ i, l.idx i < l.states.length
  | 0 => by simp only [idx]; omega
  | i + 1 => next_lt _ h

/-- before the end of the list, the path follows the list -/
theorem idx_eq {l : Lasso} : ∀ i, i < l.states.length → l.idx i = i
  | 0, _ => rfl
  | i + 1, hi => by
    have ih := idx_eq (l := l) i (by omega)
    simp only [idx, ih, next, hi, ite_true]

theorem path_isPath {M : Model} {l : Lasso} (h : l.Steps M) :
    M.Path l.path := by
  intro i
  exact h.2 _ (idx_lt h.1 i)

end Lasso

theorem holds_true (ρ : Env) (t : Ty) : Holds ρ (.const (.bool true) t) := by
  simp [Holds, holds, eval]

theorem not_holds_false (ρ : Env) (t : Ty) :
    ¬ Holds ρ (.const (.bool false) t) := by
  simp [Holds, holds, eval]

/-- A counterexample refutes `AG e`.  `CTL.AG` is `¬ E[TRUE U ¬e]`; the
type annotation of the constant `TRUE` does not matter. -/
theorem refutes_AG {M : Model} {p : Property} {e : TExpr} {t : Ty}
    {l : Lasso} {k : Nat} (hp : p.ltl = false)
    (hf : toCTL p.formula = some (.not (.EU (.atom (.const (.bool true) t))
      (.not (.atom e)))))
    (r : Refutes M l e k) : ¬ p.Proved M := by
  intro hproved
  simp only [Property.Proved, hp] at hproved
  obtain ⟨φ, hφ, hall⟩ := hproved
  rw [hf] at hφ
  cases hφ
  have hpath := Lasso.path_isPath r.steps
  have hsat := hall (l.path 0) r.initial ⟨l.path, hpath, fun _ _ => rfl⟩
  apply hsat
  exact ⟨l.path, hpath, fun _ _ => rfl, k, r.fails,
    fun _ _ => holds_true _ _⟩

/-- A counterexample refutes `G e`.  `LTL.G` is `FALSE R e`. -/
theorem refutes_G {M : Model} {p : Property} {e : TExpr} {t : Ty}
    {l : Lasso} {k : Nat} (hp : p.ltl = true)
    (hf : toLTL p.formula = some (.R (.atom (.const (.bool false) t))
      (.atom e)))
    (r : Refutes M l e k) : ¬ p.Proved M := by
  intro hproved
  simp only [Property.Proved, hp, ite_true] at hproved
  obtain ⟨φ, hφ, hall⟩ := hproved
  rw [hf] at hφ
  cases hφ
  have hsat := hall l.path (Lasso.path_isPath r.steps) r.initial
  rcases hsat k (Nat.zero_le k) with h | ⟨j, _, _, hj⟩
  · exact r.fails h
  · exact not_holds_false _ _ hj

theorem checkValid_sound {M : Model} {s : State} (h : checkValid M s = true) :
    M.Valid s := by
  intro x t hx
  have h' := List.all_eq_true.mp h (x, t) hx
  simp only at h'
  revert h'
  cases s x with
  | none => simp
  | some v => intro hv; exact ⟨v, rfl, hv⟩

theorem checkInvar_sound {M : Model} {s : State} (h : checkInvar M s = true) :
    M.Invar s :=
  fun c hc => List.all_eq_true.mp h c hc

theorem checkInitial_sound {M : Model} {s : State}
    (h : checkInitial M s = true) : M.Initial s := by
  simp only [checkInitial, Bool.and_eq_true] at h
  exact ⟨checkValid_sound h.1.1, checkInvar_sound h.1.2,
    fun c hc => List.all_eq_true.mp h.2 c hc⟩

theorem checkTrans_sound {M : Model} {s s' : State}
    (h : checkTrans M s s' = true) : M.Trans s s' := by
  simp only [checkTrans, Bool.and_eq_true] at h
  exact ⟨checkValid_sound h.1.1.1.1, checkValid_sound h.1.1.1.2,
    checkInvar_sound h.1.1.2, checkInvar_sound h.1.2,
    fun c hc => List.all_eq_true.mp h.2 c hc⟩

theorem checkRefutes_sound {M : Model} {l : Lasso} {e : TExpr} {k : Nat}
    (h : checkRefutes M l e k = true) : Refutes M l e k := by
  simp only [checkRefutes, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hloop, hsteps⟩, hinit⟩, hfails⟩ := h
  refine ⟨⟨hloop, fun j hj => ?_⟩, checkInitial_sound hinit, ?_⟩
  · exact checkTrans_sound
      (List.all_eq_true.mp hsteps j (List.mem_range.mpr hj))
  · simp [Holds, hfails]

end Smv
