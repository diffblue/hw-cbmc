/-
Module: The domain-restricting SAT solver

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_domain_sat.{h,cpp}

`ic3_domain_satt`, the SAT solver that `--ic3-sat-solver domain` selects for the
frame and lifting solvers of `ic3_solvert`, restricts each query to a
*domain* `D`: the cone of influence, through the gates, of the permanent
non-gate clauses and of the temporary clauses and gate assumptions of the
query (`perm_add`, `build_domain`).  It decides the leaves of `D` only, and
above decision level 0 it skips every watcher whose blocker or other
watched literal is outside `D`:

    if(val[b] == 1 || (!all && !in_domain(var(b))))
    ...
    if(!all && !in_domain(var(first)))

So, unlike in `IC3.Domain`, propagation is *not* done on every clause when
the solver answers "satisfiable" — only on the clauses inside `D`.  This
module proves the soundness argument of the comment in
`ic3_domain_sat.h`:

    The domain is closed under fan-in. Let A be an assignment of the
    domain that satisfies the clauses inside the domain. Assign the leaves
    outside the domain their level-0 value, or the value they are assumed
    to have, or an arbitrary value, and evaluate the gates outside the
    domain bottom-up. This satisfies the clauses (a) of the gates outside
    the domain, and all other clauses (a)-(c) are inside the domain.

* `val_eq_eval_of_dom`: the solver gives every variable of `D` the value
  of its function, under every completion.
* `completion_is_model` / `exists_model`: "satisfiable" is genuine.
* `free_assumption_holds`: a leaf assumption outside `D`, which
  `build_domain` does not pass to the search but records in `free_value`,
  holds in the model, which is what `model_value` reports for it.
* `level0_holds`: a value fixed at level 0 outside `D` (propagation at level
  0 is complete) holds in the model, too.
* `unsat_of_core`, `core_of_complementary`: "unsatisfiable" with a final
  conflict.  `core_must_contain_both` is the bug fixed in `analyze_final`:
  the conflict of two complementary assumptions must contain both.
* Section `Sanity`: closure under fan-in, and non-gate clauses inside `D`,
  are both needed.

Not modelled, as in `IC3.Domain`: the CDCL search itself (the solver's
answer is the hypothesis), learnt clauses (implied by the others, hence
satisfied by every model of the others), and `ic3_gatest::analyze`, which
admits a gate only when its clauses are exactly the three clauses of an AND
gate up to the polarity of the output variable.
-/

import IC3.Domain

namespace IC3.DomainSat

open IC3.Domain

variable {c : Circuit} {α : Nat → Option Bool} {σ : Nat → Bool}
  {D : Nat → Prop}

/-! ## The domain -/

/-- The domain is closed under fan-in: `perm_add` and `build_domain` push
the fan-in of every gate they add. -/
def FaninClosed (c : Circuit) (D : Nat → Prop) : Prop :=
  ∀ v a b, c.gate v = some (a, b) → D v → D a.var ∧ D b.var

/-- All variables of the clause are in the domain. -/
def Inside (D : Nat → Prop) (C : Clause) : Prop := ∀ l ∈ C, D l.var

/-- The final state of the search when it answers "satisfiable": every leaf
of the domain is assigned (the decision heaps are empty), and propagation is
done on every clause inside the domain, gate clause or not.  Nothing is
assumed about the clauses with a variable outside the domain. -/
structure DomainSat (c : Circuit) (α : Nat → Option Bool) (D : Nat → Prop)
    (E : Clause → Prop) : Prop where
  closed_fanin : FaninClosed c D
  /-- `pick_branch` found no unassigned leaf of the domain. -/
  leaves_assigned : ∀ v, D v → c.gate v = none → ∃ x, α v = some x
  /-- Propagation is done on the gate clauses inside the domain. -/
  gate_closed : ∀ C, IsGateClause c C → Inside D C → Closed α C
  /-- The other clauses, `E`, are inside the domain, and not empty, and
  propagation is done on them.  These are the permanent non-gate clauses
  (`perm_add` on `add_clause`), the live temporary clauses with their
  activation literal (`add_root` in `build_domain`), and the assumptions
  inside the domain as unit clauses. -/
  other : ∀ C, E C → C ≠ [] ∧ Inside D C ∧ Closed α C

/-- The clauses of a gate whose output is in the domain are inside it. -/
theorem gate_clauses_inside (hcl : FaninClosed c D) {v : Nat} {a b : Lit}
    (hg : c.gate v = some (a, b)) (hv : D v) :
    Inside D [(Lit.pos v).not, a] ∧ Inside D [(Lit.pos v).not, b] ∧
      Inside D [Lit.pos v, a.not, b.not] := by
  have hab := hcl v a b hg hv
  refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  · rcases hl with rfl | rfl
    · exact hv
    · exact hab.1
  · rcases hl with rfl | rfl
    · exact hv
    · exact hab.2
  · rcases hl with rfl | rfl | rfl
    · exact hv
    · exact hab.1
    · exact hab.2

/-! ## The argument -/

/-- **The solver gives every variable of the domain the value of its
function**, under every completion of its assignment: a leaf of the domain
is assigned, and a gate of the domain has its fan-in in the domain, which is
closed under fan-in, and its three clauses inside the domain, on which
propagation is done.  By induction on the variable number, which decreases
towards the fan-in. -/
theorem val_eq_eval_of_dom {E : Clause → Prop} (hs : DomainSat c α D E)
    (hext : Extends c σ α) (v : Nat) (hv : D v) :
    α v = some (eval c σ v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    cases hg : c.gate v with
    | none =>
      obtain ⟨x, hx⟩ := hs.leaves_assigned v hv hg
      rw [eval_leaf hg, hext _ hg _ hx]
      exact hx
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨hda, hdb⟩ := hs.closed_fanin v a b hg hv
      obtain ⟨hwa, hwb⟩ := c.wf v a b hg
      obtain ⟨hil, hir, hio⟩ := gate_clauses_inside hs.closed_fanin hg hv
      have iha := ih a.var hwa hda
      have ihb := ih b.var hwb hdb
      rw [eval_gate hg]
      have hva : a.val α = some (a.eval (eval c σ)) := Lit.val_of_var iha
      have hvb : b.val α = some (b.eval (eval c σ)) := Lit.val_of_var ihb
      cases ha : a.eval (eval c σ) with
      | false =>
        rw [ha] at hva
        exact var_of_val_true ((hs.gate_closed _ (.left hg) hil).head
          (List.forall_mem_singleton.2 hva))
      | true =>
        cases hb : b.eval (eval c σ) with
        | false =>
          rw [hb] at hvb
          exact var_of_val_true ((hs.gate_closed _ (.right hg) hir).head
            (List.forall_mem_singleton.2 hvb))
        | true =>
          rw [ha] at hva
          rw [hb] at hvb
          exact var_of_val_true ((hs.gate_closed _ (.out hg) hio).head
            (List.forall_mem_cons.2 ⟨Lit.val_not_of_true hva,
              List.forall_mem_singleton.2 (Lit.val_not_of_true hvb)⟩))

/-- A clause inside the domain on which propagation is done holds in the
evaluation of every completion. -/
theorem sat_of_inside {E : Clause → Prop} (hs : DomainSat c α D E)
    (hext : Extends c σ α) {C : Clause} (hne : C ≠ []) (hin : Inside D C)
    (hclosed : Closed α C) : Sat (eval c σ) C := by
  have hval : ∀ l ∈ C, l.val α = some (l.eval (eval c σ)) := fun l hl =>
    Lit.val_of_var (val_eq_eval_of_dom hs hext l.var (hin l hl))
  obtain ⟨l, hl, htrue⟩ :=
    exists_true_of_closed hne (fun l hl => ⟨_, hval l hl⟩) hclosed
  rw [hval l hl] at htrue
  exact ⟨l, hl, (Option.some.inj htrue)⟩

/-- **Every completion of the solver's assignment is a model.**  The
evaluation of the circuit under any completion `σ` satisfies the clauses of
every gate — inside the domain or not — and every other clause, and agrees
with the solver on the domain.  The clauses of the gates outside the domain
were never propagated: they hold because the gates are evaluated. -/
theorem completion_is_model {E : Clause → Prop} (hs : DomainSat c α D E)
    (hext : Extends c σ α) :
    (∀ C, IsGateClause c C → Sat (eval c σ) C) ∧
    (∀ C, E C → Sat (eval c σ) C) ∧
    ∀ v, D v → α v = some (eval c σ v) := by
  refine ⟨fun C hC => eval_satisfies_gate_clauses hC, fun C hC => ?_,
    val_eq_eval_of_dom hs hext⟩
  obtain ⟨hne, hin, hclosed⟩ := hs.other C hC
  exact sat_of_inside hs hext hne hin hclosed

/-- **The answer "satisfiable" is genuine.** -/
theorem exists_model {E : Clause → Prop} (hs : DomainSat c α D E) :
    ∃ τ : Nat → Bool, (∀ C, IsGateClause c C → Sat τ C) ∧
      (∀ C, E C → Sat τ C) ∧ ∀ v, D v → α v = some (τ v) :=
  ⟨_, completion_is_model hs (complete_extends c α)⟩

/-- **A leaf assumption outside the domain holds in the model.**
`build_domain` drops such an assumption from the search and records the
assumed value (`free_stamp`, `free_value`); here the solver's assignment
`α` includes these values.  As the variable is a leaf, the completion takes
the value, and so does the evaluation.  No clause of `E` mentions it (they
are inside the domain), so the hypotheses do not involve it. -/
theorem free_assumption_holds (hext : Extends c σ α) {l : Lit}
    (hleaf : c.gate l.var = none) (htrue : l.val α = some true) :
    l.eval (eval c σ) = true := by
  have hv := var_of_val_true htrue
  show (eval c σ l.var != l.neg) = true
  rw [eval_leaf hleaf, hext _ hleaf _ hv]
  cases l.neg <;> rfl

/-- **A value fixed at decision level 0 holds in the model**, whether or
not its variable is in the domain.  At level 0 propagation is complete
(`all = full || decision_level() == 0`) and has no decisions, so the trail
of level 0 is `Implied` by the clauses with nothing given. -/
theorem level0_holds {E : Clause → Prop} (hs : DomainSat c α D E)
    (hext : Extends c σ α) {l : Lit}
    (h : Implied (fun C => IsGateClause c C ∨ E C) (fun _ => False) l) :
    l.eval (eval c σ) = true := by
  obtain ⟨hg, hE, _⟩ := completion_is_model hs hext
  exact implied_sound (fun C hC => hC.elim (hg C) (hE C))
    (fun _ h => h.elim) h

/-! ## Unsatisfiable answers and the final conflict -/

/-- The assumptions as unit clauses. -/
def Assume (τ : Nat → Bool) (A : List Lit) : Prop := ∀ l ∈ A, l.eval τ = true

/-- The final conflict `core` of a query with the assumptions `A` is
correct when the clauses `K` and the assumptions of the core have no model.
Then neither do the clauses and all assumptions: what `ic3_solvert` reads
with `failed` (the core of `relative_induction`, the lifted cube of `lift`)
is justified by the core alone. -/
theorem unsat_of_core {K : Clause → Prop} {A core : List Lit}
    (hsub : ∀ l ∈ core, l ∈ A)
    (hcore : ∀ τ : Nat → Bool, (∀ C, K C → Sat τ C) → ¬ Assume τ core) :
    ∀ τ : Nat → Bool, (∀ C, K C → Sat τ C) → ¬ Assume τ A :=
  fun τ hK hA => hcore τ hK fun l hl => hA l (hsub l hl)

/-- Two complementary assumptions form a correct final conflict. -/
theorem core_of_complementary {K : Clause → Prop} (l : Lit) :
    ∀ τ : Nat → Bool, (∀ C, K C → Sat τ C) → ¬ Assume τ [l, l.not] := by
  intro τ _ h
  have h1 := h l List.mem_cons_self
  have h2 := h l.not (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [Lit.eval_not, h1] at h2
  cases h2

/-- **The conflict of two complementary assumptions must contain both.**
Before the fix of `analyze_final`, a query with the assumptions `x` and `¬x`
reported the core `{x}` only (the decision on the variable of `p` was
skipped), which is satisfiable: `ic3_solvert::lift` then returned a cube
that was too small, and the engine reported a wrong proof on HWMCC'17
6s216rb0. -/
theorem core_must_contain_both :
    ∃ τ : Nat → Bool, Assume τ [Lit.pos 0] := by
  refine ⟨fun _ => true, ?_⟩
  intro l hl
  rw [List.mem_singleton.1 hl, Lit.eval_pos]

/-! ## Sanity: the hypotheses are needed -/

section Sanity

/-- A circuit without gates. -/
def leaves : Circuit where
  gate := fun _ => none
  wf := by intro v a b h; cases h

/-- **Non-gate clauses must be inside the domain.**  With the clauses `x`
and `¬x` outside the empty domain, every other hypothesis of `DomainSat`
holds for the empty assignment, but there is no model.  This is why
`add_clause` calls `perm_add` on the variables of every non-gate clause. -/
theorem other_clauses_must_be_inside :
    let E : Clause → Prop := fun C => C = [Lit.pos 0] ∨ C = [(Lit.pos 0).not]
    FaninClosed leaves (fun _ => False) ∧
    (∀ v, (fun _ => False) v → leaves.gate v = none →
      ∃ x, (fun _ => none : Nat → Option Bool) v = some x) ∧
    (∀ C, IsGateClause leaves C → Inside (fun _ => False) C →
      Closed (fun _ => none) C) ∧
    ¬ ∃ τ : Nat → Bool, ∀ C, E C → Sat τ C := by
  intro E
  refine ⟨fun _ _ _ _ h => h.elim, fun _ h => h.elim, ?_, ?_⟩
  · intro C hC
    cases hC with
    | left h => cases h
    | right h => cases h
    | out h => cases h
  · intro ⟨τ, h⟩
    have h1 := sat_unit.1 (h _ (.inl rfl))
    have h2 := sat_unit.1 (h _ (.inr rfl))
    rw [Lit.eval_not, h1] at h2
    cases h2

/-- The fan-in of `andGate`: `2 = 0 ∧ 1`. -/
def andGateFn (v : Nat) : Option (Lit × Lit) :=
  if v = 2 then some (Lit.pos 0, Lit.pos 1) else none

theorem andGateFn_inv {v : Nat} {a b : Lit} (h : andGateFn v = some (a, b)) :
    v = 2 ∧ a = Lit.pos 0 ∧ b = Lit.pos 1 := by
  by_cases hv : v = 2
  · simp [andGateFn, hv] at h
    exact ⟨hv, h.1.symm, h.2.symm⟩
  · simp [andGateFn, hv] at h

/-- The leaves 0 and 1 and the gate `2 = 0 ∧ 1`. -/
def andGate : Circuit where
  gate := andGateFn
  wf := by
    intro v a b h
    obtain ⟨rfl, rfl, rfl⟩ := andGateFn_inv h
    exact ⟨by decide, by decide⟩

/-- The domain `{2}`, which is not closed under fan-in. -/
abbrev D2 : Nat → Prop := fun v => v = 2

/-- The assignment that makes the gate true and leaves its fan-in open. -/
def α2 : Nat → Option Bool := fun v => if v = 2 then some true else none

/-- **The domain must be closed under fan-in.**  With the domain `{2}`,
the assignment `2 := true` and the unit clauses `2` and `¬0`, every leaf of
the domain is assigned (there is none), propagation is done on the gate
clauses inside the domain (there are none) and on the other clauses — but
`0 ∧ 1` and `¬0` have no common model. -/
theorem domain_must_be_closed :
    let E : Clause → Prop := fun C => C = [Lit.pos 2] ∨ C = [(Lit.pos 0).not]
    (∀ v, D2 v → andGate.gate v = none → ∃ x, α2 v = some x) ∧
    (∀ C, IsGateClause andGate C → Inside D2 C → Closed α2 C) ∧
    ¬ (∃ τ : Nat → Bool, (∀ C, IsGateClause andGate C → Sat τ C) ∧
        ∀ C, E C → Sat τ C) ∧
    ¬ FaninClosed andGate D2 := by
  intro E
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv hg
    rw [show v = 2 from hv] at hg
    cases hg
  · intro C hC hin
    cases hC with
    | left h =>
      obtain ⟨rfl, rfl, rfl⟩ := andGateFn_inv h
      exact absurd (hin (Lit.pos 0) (List.mem_cons_of_mem _ List.mem_cons_self))
        (by decide)
    | right h =>
      obtain ⟨rfl, rfl, rfl⟩ := andGateFn_inv h
      exact absurd (hin (Lit.pos 1) (List.mem_cons_of_mem _ List.mem_cons_self))
        (by decide)
    | out h =>
      obtain ⟨rfl, rfl, rfl⟩ := andGateFn_inv h
      exact absurd (hin (Lit.pos 0).not
        (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide)
  · intro ⟨τ, hg, hE⟩
    have h2 := sat_unit.1 (hE _ (.inl rfl))
    have h0 := sat_unit.1 (hE _ (.inr rfl))
    -- the clause ¬2 ∨ 0 of the gate
    obtain ⟨l, hl, hlt⟩ := hg _ (.left (v := 2) (a := Lit.pos 0)
      (b := Lit.pos 1) rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [Lit.eval_not, h2] at hlt; cases hlt
    · rw [Lit.eval_not, hlt] at h0; cases h0
  · intro h
    have := (h 2 (Lit.pos 0) (Lit.pos 1) rfl rfl).1
    exact absurd this (by decide)

/-- The hypotheses can be met: the domain `{0, 1, 2}` of `andGate` with
`0 := true`, `1 := true`, `2 := true`. -/
theorem domainSat_andGate :
    DomainSat andGate (fun v => if v ≤ 2 then some true else none)
      (fun v => v ≤ 2) (fun C => C = [Lit.pos 2]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v a b h hv
    obtain ⟨rfl, rfl, rfl⟩ := andGateFn_inv h
    exact ⟨by decide, by decide⟩
  · intro v hv _
    exact ⟨true, by simp [hv]⟩
  · intro C hC _
    cases hC with
    | left h => obtain ⟨rfl, rfl, rfl⟩ := andGateFn_inv h; decide
    | right h => obtain ⟨rfl, rfl, rfl⟩ := andGateFn_inv h; decide
    | out h => obtain ⟨rfl, rfl, rfl⟩ := andGateFn_inv h; decide
  · intro C hC
    subst hC
    refine ⟨by simp, ?_, by decide⟩
    intro l hl
    rw [List.mem_singleton.1 hl]
    show 2 ≤ 2
    decide

end Sanity

end IC3.DomainSat
