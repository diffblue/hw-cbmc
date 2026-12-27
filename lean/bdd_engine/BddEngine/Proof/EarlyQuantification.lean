/-
Module: Proofs — early quantification

`conjoin_and_quantify` computes the monolithic `∃ vars. (c₀ ∧ … ∧ cₙ)`
whenever the schedule satisfies `ScheduleOK`, i.e. `EX` and `EX_monolithic`
agree.

Not proved: that the `last_use` computation in the C++ produces a schedule
with `ScheduleOK`.  That quantifying the variables that occur in no conjunct
(which the C++ skips) would not change the result is
`Proof.EX.existsVars_eq_of_subset`.
-/

import BddEngine.Impl.EarlyQuantification

namespace BddEngine

namespace EarlyQuant

theorem existsVars_append (vs ws : List Nat) (p : StateSet Valuation) :
    existsVars (vs ++ ws) p = existsVars ws (existsVars vs p) := by
  induction vs generalizing p with
  | nil => rfl
  | cons v rest ih => exact ih (existsVar v p)

/-- **The exchange law.**  A conjunct that does not mention `v` can be moved
out of `∃ v`. -/
theorem existsVar_inter (v : Nat) (p q : StateSet Valuation) (h : Indep v q) :
    existsVar v (p ∩ q) = existsVar v p ∩ q := by
  apply StateSet.ext
  intro σ
  constructor
  · intro ⟨b, hp, hq⟩
    exact ⟨⟨b, hp⟩, (h σ b).2 hq⟩
  · intro ⟨⟨b, hp⟩, hq⟩
    exact ⟨b, hp, (h σ b).1 hq⟩

theorem existsVars_inter (vs : List Nat) (p q : StateSet Valuation)
    (h : ∀ v ∈ vs, Indep v q) :
    existsVars vs (p ∩ q) = existsVars vs p ∩ q := by
  induction vs generalizing p with
  | nil => rfl
  | cons v rest ih =>
    show existsVars rest (existsVar v (p ∩ q)) = _
    rw [existsVar_inter v p q (h v (List.mem_cons.2 (Or.inl rfl)))]
    exact ih (existsVar v p) (fun w hw => h w (List.mem_cons.2 (Or.inr hw)))

theorem indep_allOf (v : Nat) (l : List (StateSet Valuation))
    (h : ∀ c ∈ l, Indep v c) : Indep v (StateSet.allOf l) := by
  intro σ b
  constructor
  · intro hall c hc
    exact (h c hc σ b).1 (hall c hc)
  · intro hall c hc
    exact (h c hc σ b).2 (hall c hc)

theorem inter_univ (p : StateSet Valuation) : p ∩ StateSet.univ = p := by
  apply StateSet.ext
  intro _
  exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

theorem inter_assoc (p q r : StateSet Valuation) : (p ∩ q) ∩ r = p ∩ (q ∩ r) := by
  apply StateSet.ext
  intro _
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem allOf_cons (c : StateSet Valuation) (l : List (StateSet Valuation)) :
    StateSet.allOf (c :: l) = c ∩ StateSet.allOf l := by
  apply StateSet.ext
  intro σ
  constructor
  · intro hall
    exact ⟨hall c (List.mem_cons.2 (Or.inl rfl)),
      fun q hq => hall q (List.mem_cons.2 (Or.inr hq))⟩
  · intro ⟨hc, hrest⟩ q hq
    rcases List.mem_cons.1 hq with heq | hmem
    · rw [heq]; exact hc
    · exact hrest q hmem

/-- **Early quantification is sound.**  Interleaving the quantifications with
the conjunctions, following a schedule in which every quantified variable is
absent from all later conjuncts, computes the same set as conjoining
everything and quantifying at the end. -/
theorem run_eq (l : List Entry) :
    ∀ (acc : StateSet Valuation), ScheduleOK l →
      run acc l =
        existsVars (allVars l) (acc ∩ StateSet.allOf (l.map Prod.fst)) := by
  induction l with
  | nil =>
    intro acc _
    show acc = existsVars [] (acc ∩ StateSet.allOf [])
    have : StateSet.allOf ([] : List (StateSet Valuation)) = StateSet.univ :=
      StateSet.ext fun _ => ⟨fun _ => trivial, fun _ _ h => by simp at h⟩
    rw [this, inter_univ]
    rfl
  | cons e rest ih =>
    intro acc hok
    obtain ⟨c, vs⟩ := e
    obtain ⟨hindep, hrest⟩ := hok
    show run (existsVars vs (acc ∩ c)) rest = _
    rw [ih (existsVars vs (acc ∩ c)) hrest]
    show _ = existsVars (vs ++ allVars rest)
      (acc ∩ StateSet.allOf (c :: rest.map Prod.fst))
    rw [existsVars_append, allOf_cons, ← inter_assoc]
    exact congrArg (existsVars (allVars rest))
      (existsVars_inter vs (acc ∩ c) (StateSet.allOf (rest.map Prod.fst))
        (fun v hv => indep_allOf v _ (fun q hq => hindep v hv q hq))).symm

/-- **`EX` agrees with `EX_monolithic`**, for a schedule with
`ScheduleOK`. -/
theorem conjoinAndQuantify_eq (c : StateSet Valuation) (vs : List Nat)
    (rest : List Entry) (hok : ScheduleOK ((c, vs) :: rest)) :
    conjoinAndQuantify ((c, vs) :: rest) = monolithic ((c, vs) :: rest) := by
  have h := run_eq ((c, vs) :: rest) StateSet.univ hok
  have e : (StateSet.univ : StateSet Valuation) ∩ c = c := by
    apply StateSet.ext
    intro _
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  show run (existsVars vs c) rest = _
  rw [show run (existsVars vs c) rest
      = run (existsVars vs (StateSet.univ ∩ c)) rest from by rw [e]]
  show run StateSet.univ ((c, vs) :: rest) = _
  rw [h]
  exact congrArg (existsVars (allVars ((c, vs) :: rest)))
    (by apply StateSet.ext; intro _;
        exact ⟨fun hx => hx.2, fun hx => ⟨trivial, hx⟩⟩)

end EarlyQuant

end BddEngine
