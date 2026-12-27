/-
Module: Proofs — edge labels

The `Bdd` operations compute the Boolean functions they are named after.
-/

import Ltl2tgba.Impl.Bdd

namespace Ltl2tgba
namespace Bdd

theorem eval_mk (f : Nat → Bool) (v : Nat) (lo hi : Bdd) :
    (mk v lo hi).eval f = if f v then hi.eval f else lo.eval f := by
  unfold mk
  by_cases h : lo = hi
  · subst h; simp
  · simp [h, eval]

theorem eval_lit (f : Nat → Bool) (p : Nat) (b : Bool) :
    (lit p b).eval f = (f p == b) := by
  cases b <;> cases h : f p <;> simp [lit, eval, h]

theorem eval_not (f : Nat → Bool) : ∀ a : Bdd, a.not.eval f = !(a.eval f)
  | .tt => rfl
  | .ff => rfl
  | .node v lo hi => by
      simp only [Bdd.not, eval, eval_not f lo, eval_not f hi]
      split <;> rfl

theorem eval_and (f : Nat → Bool) (a b : Bdd) :
    (a.and b).eval f = (a.eval f && b.eval f) := by
  fun_induction Bdd.and a b <;> simp_all [eval, eval_mk] <;> (try split <;> simp_all)

theorem eval_or (f : Nat → Bool) (a b : Bdd) :
    (a.or b).eval f = (a.eval f || b.eval f) := by
  fun_induction Bdd.or a b <;> simp_all [eval, eval_mk] <;> (try split <;> simp_all)

theorem eval_andNot (f : Nat → Bool) (a b : Bdd) :
    (a.andNot b).eval f = (a.eval f && !(b.eval f)) := by
  fun_induction Bdd.andNot a b <;> simp_all [eval, eval_mk, eval_not] <;> (try split <;> simp_all)

/-- A label holds exactly when one of its cubes does. -/
theorem eval_iff_cubes (f : Nat → Bool) :
    ∀ a : Bdd, a.eval f = true ↔ ∃ c, c ∈ a.cubes ∧ ∀ x, x ∈ c → f x.1 = x.2
  | .tt => by simp [eval, cubes]
  | .ff => by simp [eval, cubes]
  | .node v lo hi => by
      have ihl := eval_iff_cubes f lo
      have ihh := eval_iff_cubes f hi
      cases hv : f v
      · simp only [eval, hv, cubes, List.mem_append, List.mem_map]
        constructor
        · intro h
          obtain ⟨c, hc, hall⟩ := ihl.mp (by simpa using h)
          refine ⟨(v, false) :: c, Or.inl ⟨c, hc, rfl⟩, ?_⟩
          intro x hx
          cases hx with
          | head => exact hv
          | tail _ hx => exact hall x hx
        · rintro ⟨c, hc | hc, hall⟩
          · obtain ⟨c', hc', rfl⟩ := hc
            simp only [Bool.false_eq_true, ite_false]
            exact ihl.mpr ⟨c', hc', fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
          · obtain ⟨c', _, rfl⟩ := hc
            have := hall (v, true) (List.mem_cons_self ..)
            simp [hv] at this
      · simp only [eval, hv, cubes, List.mem_append, List.mem_map]
        constructor
        · intro h
          obtain ⟨c, hc, hall⟩ := ihh.mp (by simpa using h)
          refine ⟨(v, true) :: c, Or.inr ⟨c, hc, rfl⟩, ?_⟩
          intro x hx
          cases hx with
          | head => exact hv
          | tail _ hx => exact hall x hx
        · rintro ⟨c, hc | hc, hall⟩
          · obtain ⟨c', _, rfl⟩ := hc
            have := hall (v, false) (List.mem_cons_self ..)
            simp [hv] at this
          · obtain ⟨c', hc', rfl⟩ := hc
            simp only [ite_true]
            exact ihh.mpr ⟨c', hc', fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩

end Bdd
end Ltl2tgba
