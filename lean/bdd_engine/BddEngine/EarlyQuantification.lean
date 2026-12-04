/-
Module: Early quantification

Models `bdd_model_checkert::conjoin_and_quantify`:

    mini_bddt result = conjuncts.front();
    for(std::size_t i = 0; i < conjuncts.size(); i++)
    {
      if(i != 0)
        result = result & conjuncts[i];
      for(auto var : quantify_after[i])
        result = exists(result, var);
    }

where `quantify_after[i]` holds the quantified variables whose *last*
occurrence (by `support()`) is in conjunct `i`.  The claim to prove is that
interleaving the quantifications with the conjunctions gives the same result
as building the monolithic conjunction first and quantifying at the end,
i.e. that `EX` and `EX_monolithic` agree.

Here a state is a valuation of the BDD variables, and "`v` does not occur in
the support of `c`" is modelled by `Indep v c`.  See assumption M3 in
README.md.
-/

import BddEngine.Engine

namespace BddEngine

namespace EarlyQuant

/-- A state is a valuation of the BDD variables. -/
abbrev Valuation := Nat → Bool

/-- Change the value of one variable. -/
def update (σ : Valuation) (v : Nat) (b : Bool) : Valuation :=
  fun w => if w = v then b else σ w

/-- `exists(bdd, var)` of miniBDD. -/
def existsVar (v : Nat) (p : StateSet Valuation) : StateSet Valuation :=
  fun σ => ∃ b, p (update σ v b)

/-- Quantify a list of variables, in order. -/
def existsVars : List Nat → StateSet Valuation → StateSet Valuation
  | [], p => p
  | v :: vs, p => existsVars vs (existsVar v p)

/-- `p` does not depend on `v`.  This is what "`v` is not in the support of
`p`" gives us. -/
def Indep (v : Nat) (p : StateSet Valuation) : Prop :=
  ∀ σ b, p σ ↔ p (update σ v b)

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

theorem indep_conjunction (v : Nat) (l : List (StateSet Valuation))
    (h : ∀ c ∈ l, Indep v c) : Indep v (conjunction l) := by
  intro σ b
  rw [conjunction_spec, conjunction_spec]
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

/-! ### The scheduled computation -/

/-- A conjunct together with the variables quantified immediately after it,
i.e. one entry of the C++ loop. -/
abbrev Entry := StateSet Valuation × List Nat

/-- The loop body of `conjoin_and_quantify`, from an accumulator. -/
def run (acc : StateSet Valuation) : List Entry → StateSet Valuation
  | [] => acc
  | (c, vs) :: rest => run (existsVars vs (acc ∩ c)) rest

/-- All variables quantified by the schedule, in the order the loop does it. -/
def allVars : List Entry → List Nat
  | [] => []
  | (_, vs) :: rest => vs ++ allVars rest

/-- The monolithic conjunction. -/
def allConj (l : List Entry) : StateSet Valuation :=
  conjunction (l.map Prod.fst)

/-- The property `last_use` establishes: a variable quantified after conjunct
`i` does not occur in any later conjunct. -/
def ScheduleOK : List Entry → Prop
  | [] => True
  | (_, vs) :: rest =>
      (∀ v ∈ vs, ∀ c ∈ rest.map Prod.fst, Indep v c) ∧ ScheduleOK rest

/-- **Early quantification is sound.**  Interleaving the quantifications with
the conjunctions, following a schedule in which every quantified variable is
absent from all later conjuncts, computes the same set as conjoining
everything and quantifying at the end. -/
theorem run_eq (l : List Entry) :
    ∀ (acc : StateSet Valuation), ScheduleOK l →
      run acc l = existsVars (allVars l) (acc ∩ allConj l) := by
  induction l with
  | nil =>
    intro acc _
    show acc = existsVars [] (acc ∩ conjunction [])
    rw [show conjunction ([] : List (StateSet Valuation)) = StateSet.univ from rfl,
      inter_univ]
    rfl
  | cons e rest ih =>
    intro acc hok
    obtain ⟨c, vs⟩ := e
    obtain ⟨hindep, hrest⟩ := hok
    show run (existsVars vs (acc ∩ c)) rest = _
    rw [ih (existsVars vs (acc ∩ c)) hrest]
    show _ = existsVars (vs ++ allVars rest) (acc ∩ allConj ((c, vs) :: rest))
    rw [existsVars_append]
    have hAC : allConj ((c, vs) :: rest) = c ∩ allConj rest := by
      apply StateSet.ext
      intro σ
      simp only [allConj, List.map_cons]
      constructor
      · intro hall
        have hall' := (conjunction_spec _ σ).1 hall
        refine ⟨hall' c (List.mem_cons.2 (Or.inl rfl)), ?_⟩
        exact (conjunction_spec _ σ).2
          (fun q hq => hall' q (List.mem_cons.2 (Or.inr hq)))
      · intro ⟨hc, hrest'⟩
        refine (conjunction_spec _ σ).2 ?_
        intro q hq
        rcases List.mem_cons.1 hq with heq | hmem
        · rw [heq]; exact hc
        · exact (conjunction_spec _ σ).1 hrest' q hmem
    rw [hAC, ← inter_assoc]
    exact congrArg (existsVars (allVars rest))
      (existsVars_inter vs (acc ∩ c) (allConj rest)
        (fun v hv => indep_conjunction v _ (fun q hq => hindep v hv q hq))).symm

/-- `conjoin_and_quantify(conjuncts, quantified_vars)` itself: the first
conjunct seeds the accumulator (the C++ `result = conjuncts.front()` with the
`i != 0` guard), and the remaining entries are folded. -/
def conjoinAndQuantify : List Entry → StateSet Valuation
  | [] => StateSet.univ -- excluded by PRECONDITION(!conjuncts.empty())
  | (c, vs) :: rest => run (existsVars vs c) rest

/-- **`EX` agrees with `EX_monolithic`.** -/
theorem conjoinAndQuantify_eq (c : StateSet Valuation) (vs : List Nat)
    (rest : List Entry) (hok : ScheduleOK ((c, vs) :: rest)) :
    conjoinAndQuantify ((c, vs) :: rest) =
      existsVars (allVars ((c, vs) :: rest)) (allConj ((c, vs) :: rest)) := by
  have h := run_eq ((c, vs) :: rest) StateSet.univ hok
  show run (existsVars vs c) rest = _
  have e : (StateSet.univ : StateSet Valuation) ∩ c = c := by
    apply StateSet.ext
    intro _
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  rw [show run (existsVars vs c) rest
      = run (existsVars vs (StateSet.univ ∩ c)) rest from by rw [e]]
  show run StateSet.univ ((c, vs) :: rest) = _
  rw [h]
  exact congrArg (existsVars (allVars ((c, vs) :: rest)))
    (by apply StateSet.ext; intro _;
        exact ⟨fun hx => hx.2, fun hx => ⟨trivial, hx⟩⟩)

end EarlyQuant

end BddEngine
