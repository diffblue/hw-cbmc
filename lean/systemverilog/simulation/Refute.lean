/-
  A checker for the refutations of the SAT solver.

  `Db F` is a set of clauses with a proof that they hold in every
  assignment that satisfies `F`.  A clause is added with such a proof
  (`Db.add`), or by unit propagation (`Db.learn`): the solver says which
  clauses to use, in an order in which each of them has at most one
  literal that is not false.  `Db.refute` shows in the same way that
  assumptions cannot hold together with `F`.

  So the heuristics of the solver need no proof: what it concludes is
  checked, in time linear in the size of the clauses that it used.
-/

import simulation.Circuit

namespace SV.Sim.Rand

abbrev Clause := Array Lit

/-- An assignment satisfies a clause. -/
def Holds (τ : Nat → Bool) (c : Clause) : Prop := ∃ l, l ∈ c ∧ litv τ l = true

/-! ## Unit propagation -/

/-- The literals of a clause that are not false. -/
inductive Scan where
  | none
  | one (l : Nat)
  | many

@[specialize] def scan (known : Nat → Bool) (c : Clause) : Scan :=
  c.foldl (fun st l =>
    if known (lnot l) then st else
    match st with
    | .none => .one l
    | .one m => if m == l then st else .many
    | .many => .many) .none

theorem scan_sound {known : Nat → Bool} {τ : Nat → Bool} (hk : ∀ l, known l = true → litv τ l = true)
    {c : Clause} (hc : Holds τ c) :
    match scan known c with
    | .none => False
    | .one l => litv τ l = true
    | .many => True := by
  obtain ⟨l, hl, ht⟩ := hc
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hl
  have := Array.foldl_induction (as := c) (init := Scan.none)
    (f := fun st l =>
      if known (lnot l) then st else
      match st with
      | .none => .one l
      | .one m => if m == l then st else .many
      | .many => .many)
    (motive := fun j st => i < j → match st with
      | .none => False
      | .one l => l = c[i]
      | .many => True)
    (by intro h; omega) (by
      intro j st ih hij
      by_cases hk' : known (lnot c[j]) = true
      · have h1 := hk _ hk'
        rw [litv_lnot] at h1
        have : i ≠ j.val := by
          intro e
          have : litv τ c[j] = true := by
            have e' : c[j] = c[i] := by simp [e]
            rw [e']; exact ht
          rw [this] at h1; cases h1
        simp only [hk', ite_true]
        exact ih (by omega)
      · simp only [hk', Bool.false_eq_true, ite_false]
        by_cases e : i = j.val
        · subst e
          cases st with
          | none => rfl
          | one m =>
            by_cases hm : m = c[j.val]
            · simp [hm]
            · simp [hm]
          | many => trivial
        · have := ih (by omega)
          cases st with
          | none => exact this.elim
          | one m =>
            by_cases hm : m = c[j.val]
            · simp [hm] at this ⊢; exact this
            · simp [hm]
          | many => trivial) hi
  unfold scan
  split at this <;> rename_i heq <;> rw [heq]
  · exact this
  · simp only at this ⊢; rw [this]; exact ht
  · trivial

/-! ## Clauses with their proofs -/

/-- Clauses that hold in all assignments that satisfy `F`. -/
structure Db (F : (Nat → Bool) → Prop) where
  clauses : Array Clause := #[]
  /-- literals that hold in all these assignments -/
  fixed   : Array Bool
  /-- `mark[l] = stamp`: `l` follows from the current assumptions -/
  mark    : Array Nat
  stamp   : Nat := 0
  /-- no assignment satisfies `F` -/
  refuted : Bool := false
  clauses_ok : ∀ c, c ∈ clauses → ∀ τ, F τ → Holds τ c
  fixed_ok   : ∀ l : Nat, fixed[l]! = true → ∀ τ, F τ → litv τ l = true
  mark_ok    : ∀ l : Nat, mark[l]! ≤ stamp
  refuted_ok : refuted = true → ∀ τ, ¬ F τ

namespace Db

variable {F : (Nat → Bool) → Prop}

/-- No clauses, for the variables below `n`. -/
def empty (F : (Nat → Bool) → Prop) (n : Nat) : Db F where
  fixed := Array.replicate (2 * n) false
  mark := Array.replicate (2 * n) 0
  clauses_ok := by intro c h; simp at h
  fixed_ok := by
    intro l h
    simp only [getElem!_def, Array.getElem?_replicate] at h
    split at h
    · rename_i e; split at e <;> simp_all
    · cases h
  mark_ok := by
    intro l
    simp only [getElem!_def, Array.getElem?_replicate]
    split
    · rename_i e; split at e <;> simp_all
    · exact Nat.le_refl _
  refuted_ok := by intro h; cases h

instance : Inhabited (Db F) := ⟨empty F 0⟩

def add (db : Db F) (c : Clause) (h : ∀ τ, F τ → Holds τ c) : Db F :=
  { db with
    clauses := db.clauses.push c
    clauses_ok := by
      intro d hd
      rcases Array.mem_push.1 hd with hd | rfl
      · exact db.clauses_ok d hd
      · exact h }

theorem get_ok (db : Db F) (i : Nat) (hi : i < db.clauses.size) (τ : Nat → Bool) (h : F τ) :
    Holds τ db.clauses[i] := db.clauses_ok _ (Array.getElem_mem hi) τ h

theorem set_getD {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (x : α) :
    (a.set! i x)[j]! = x ∧ i = j ∨ (a.set! i x)[j]! = a[j]! := by
  simp only [getElem!_def, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h' : i < a.size
    · left; simp [h']
    · right; simp [h']
  · right; simp [h]

/-- Record a literal that the clause `i` implies with the literals that
are fixed. -/
def fix (db : Db F) (i : Nat) : Db F :=
  if hi : i < db.clauses.size then
    match h : scan (fun l => db.fixed[l]!) db.clauses[i] with
    | .one l =>
      { db with
        fixed := db.fixed.set! l true
        fixed_ok := by
          intro m hm τ hτ
          rcases set_getD db.fixed l m true with ⟨_, rfl⟩ | e
          · have := scan_sound (known := fun l => db.fixed[l]!) (fun l hl => db.fixed_ok l hl τ hτ)
              (db.get_ok i hi τ hτ)
            rw [h] at this; exact this
          · rw [e] at hm; exact db.fixed_ok m hm τ hτ }
    | .none =>
      { db with
        refuted := true
        refuted_ok := by
          intro _ τ hτ
          have := scan_sound (known := fun l => db.fixed[l]!) (fun l hl => db.fixed_ok l hl τ hτ)
            (db.get_ok i hi τ hτ)
          rw [h] at this; exact this }
    | .many => db
  else db

/-! ### Refutation -/

/-- What follows from the assumptions `as`. -/
structure Marks (F : (Nat → Bool) → Prop) (as : Array Lit) (stamp : Nat) where
  mark : Array Nat
  le   : ∀ l : Nat, mark[l]! ≤ stamp
  ok   : ∀ l : Nat, mark[l]! = stamp → ∀ τ, F τ → (∀ a, a ∈ as → litv τ a = true) → litv τ l = true

def Marks.set {as : Array Lit} {st : Nat} (m : Marks F as st) (l : Nat)
    (h : ∀ τ, F τ → (∀ a, a ∈ as → litv τ a = true) → litv τ l = true) : Marks F as st where
  mark := m.mark.set! l st
  le := by
    intro k
    rcases set_getD m.mark l k st with ⟨e, _⟩ | e <;> rw [e]
    · exact Nat.le_refl _
    · exact m.le k
  ok := by
    intro k hk
    rcases set_getD m.mark l k st with ⟨_, rfl⟩ | e
    · exact h
    · rw [e] at hk; exact m.ok k hk

/-- The assumptions `as` cannot hold together with `F`. -/
def Refuted (F : (Nat → Bool) → Prop) (as : Array Lit) : Prop :=
  ∀ τ, F τ → ¬ ∀ a, a ∈ as → litv τ a = true

/-- Mark the assumptions from the `i`-th on. -/
def assume (as : Array Lit) (st : Nat) (i : Nat) (m : Marks F as st) : Marks F as st :=
  if h : i < as.size then
    assume as st (i + 1) (m.set as[i] fun _ _ ha => ha _ (Array.getElem_mem h))
  else m
termination_by as.size - i

/-- Is there an assumption whose negation is known? -/
theorem false_assumption {as : Array Lit} {fixed : Array Bool}
    (hf : ∀ l : Nat, fixed[l]! = true → ∀ τ, F τ → litv τ l = true)
    (h : (as.any fun a => fixed[lnot a]!) = true) : Refuted F as := by
  intro τ hτ ha
  obtain ⟨a, hm, hb⟩ := Array.any_eq_true'.1 h
  have := hf _ hb τ hτ
  rw [litv_lnot, ha a hm] at this
  cases this

/-- Unit propagation with the clauses `hints`. -/
def propagate (clauses : Array Clause) (fixed : Array Bool)
    (hc : ∀ c, c ∈ clauses → ∀ τ, F τ → Holds τ c)
    (hf : ∀ l : Nat, fixed[l]! = true → ∀ τ, F τ → litv τ l = true)
    (as : Array Lit) (st : Nat) :
    List Nat → Marks F as st → {b : Bool // b = true → Refuted F as} × Marks F as st
  | [], m => (⟨false, by intro h; cases h⟩, m)
  | i :: hints, m =>
    if hi : i < clauses.size then
      have hk : ∀ τ, F τ → (∀ a, a ∈ as → litv τ a = true) → ∀ l,
          (m.mark[l]! == st || fixed[l]!) = true → litv τ l = true := by
        intro τ hτ ha l hl
        rcases Bool.or_eq_true_iff.1 hl with h | h
        · exact m.ok l (by simpa using h) τ hτ ha
        · exact hf l h τ hτ
      match h : scan (fun l => m.mark[l]! == st || fixed[l]!) clauses[i] with
      | .none => (⟨true, fun _ τ hτ ha => by
          have := scan_sound (hk τ hτ ha) (hc _ (Array.getElem_mem hi) τ hτ)
          rw [h] at this; exact this⟩, m)
      | .one l => propagate clauses fixed hc hf as st hints (m.set l fun τ hτ ha => by
          have := scan_sound (hk τ hτ ha) (hc _ (Array.getElem_mem hi) τ hτ)
          rw [h] at this; exact this)
      | .many => propagate clauses fixed hc hf as st hints m
    else propagate clauses fixed hc hf as st hints m

/-- Do the clauses `hints` refute the assumptions `as`? -/
def refute (db : Db F) (as : Array Lit) (hints : List Nat) :
    {b : Bool // b = true → Refuted F as} × Db F :=
  match db with
  | { clauses, fixed, mark, stamp, refuted, clauses_ok, fixed_ok, mark_ok, refuted_ok } =>
    if hr : refuted = true then
      (⟨true, fun _ τ hτ => (refuted_ok hr τ hτ).elim⟩,
        { clauses, fixed, mark, stamp, refuted, clauses_ok, fixed_ok, mark_ok, refuted_ok })
    else if ha : (as.any fun a => fixed[lnot a]!) = true then
      (⟨true, fun _ => false_assumption fixed_ok ha⟩,
        { clauses, fixed, mark, stamp, refuted, clauses_ok, fixed_ok, mark_ok, refuted_ok })
    else
      let m : Marks F as (stamp + 1) :=
        { mark, le := fun l => Nat.le_succ_of_le (mark_ok l),
          ok := fun l h => by have := mark_ok l; omega }
      let (r, m) := propagate clauses fixed clauses_ok fixed_ok as (stamp + 1) hints (assume as _ 0 m)
      (r, { clauses, fixed, mark := m.mark, stamp := stamp + 1, refuted,
            clauses_ok, fixed_ok, mark_ok := m.le, refuted_ok })

theorem holds_of_refuted {c : Clause} (h : Refuted F (c.map lnot)) (τ : Nat → Bool) (hτ : F τ) :
    Holds τ c := by
  apply Classical.byContradiction
  intro hn
  refine h τ hτ fun a ha => ?_
  obtain ⟨l, hl, rfl⟩ := Array.mem_map.1 ha
  rw [litv_lnot]
  cases hv : litv τ l
  · rfl
  · exact (hn ⟨l, hl, hv⟩).elim

/-- Add the clause `c` if the clauses `hints` imply it. -/
def learn (db : Db F) (c : Clause) (hints : List Nat) : Bool × Db F :=
  let (r, db) := db.refute (c.map lnot) hints
  if h : r.1 = true then (true, db.add c (holds_of_refuted (r.2 h))) else (false, db)

end Db
end SV.Sim.Rand
