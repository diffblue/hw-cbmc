/-
Module: Per-query restriction of the decision variables

Author: generated for diffblue/hw-cbmc, src/ic3/ic3_solver.cpp

A frame solver of `ic3_solvert` branches only on the latches and inputs that
its query and its clauses depend on (`prepare_query`, #2700), so its
assignment `A` is not total when it answers "satisfiable".  This module
proves the argument of the comment on `prepare_query` that the answer is
genuine nevertheless:

    Let M assign the leaves and the activation literals as A does
    where A assigns them and arbitrarily otherwise, and the gates by
    evaluating them. M is a model of all clauses of the solver:
     1. The clauses that define the gates hold in M by construction.
     2. If all leaves of the cone of a literal are assigned in A, then A
        gives the literal the value of its function: every gate has the
        full three-clause encoding, hence propagation assigns the output
        of a gate once its inputs are assigned. [...]
     3. The variables of the frame clauses and of ¬cube are latches, which
        are assigned in A by (d) and (b). A does not falsify a clause, so
        it satisfies these, and M agrees with A on the latches.

The base CNF is the Tseitin encoding of an AIG (`Circuit`, `IsGateClause`);
`set_fanin` records the gates (`fanin[o.var_no()] = {a, b};`), and a variable
without fan-in is a leaf.  `cone_add` collects the leaves that a literal is
a function of, and its callers make them decision variables: `get_solver`
those of the constraint literal and, at frame 0, of the initial-state units,

    for(auto v : perm_init)
      if(fs->value(v) == IctMinisat::l_Undef && !st.perm[v])

`add_lemma_to_solver` the latches of a frame clause, and `prepare_query`
those of the cube and of the assumptions (`for(auto v : cone_leaves)`).
`Det` is "every leaf of the cone is assigned".  All that is assumed about
the final state of the solver is `Closed`, for every clause.

* `val_eq_eval_of_det` is step 2, `completion_is_model` the claim, and
  `exists_model` "the answer is genuine".
* `implied_holds_in_completion` is the last paragraph of the comment, "a
  value that A gives to any other variable was derived by propagation".
  That does not follow from `Closed` (`init_gate_counterexample`); it needs
  the trail, which `Implied` models.
* Section `Sanity`: the cone of a non-gate clause must be decided, which is
  what `perm_init` is for; the fixpoint is needed; and the condition is
  sufficient only.

Not modelled: constant literals, which `add_minisat_clause` removes; learnt
clauses, which the other clauses imply; and the gate of `cnft::lor`, which
is an AND gate up to the polarity of its output variable.  An activation
literal is a leaf.
-/

namespace IC3.Domain

/-! ## Syntax -/

/-- A literal, as `literalt`: a variable with a sign. -/
structure Lit where
  /-- The variable, `literalt::var_no()`. -/
  var : Nat
  /-- The sign, `literalt::sign()`: `true` for the negated variable. -/
  neg : Bool
  deriving DecidableEq

/-- The negation of a literal. -/
def Lit.not (l : Lit) : Lit := ⟨l.var, !l.neg⟩

/-- The positive literal of a variable. -/
def Lit.pos (v : Nat) : Lit := ⟨v, false⟩

/-- An AIG, as `fanin`/`has_fanin` record it.  `gate v = some (a, b)` says
that `v` is the output of an AND gate with the fan-in `a` and `b`; a variable
with `gate v = none` is a leaf: a latch, an input or an activation literal. -/
structure Circuit where
  /-- The fan-in of a variable, if it is the output of a gate. -/
  gate : Nat → Option (Lit × Lit)
  /-- The fan-in of a gate has smaller variable numbers: no cycles. -/
  wf : ∀ v a b, gate v = some (a, b) → a.var < v ∧ b.var < v

/-- A clause is a list of literals. -/
abbrev Clause := List Lit

/-- The clauses of the base CNF: the three Tseitin clauses of a gate
`v = a ∧ b`. -/
inductive IsGateClause (c : Circuit) : Clause → Prop
  /-- `¬v ∨ a` -/
  | left {v : Nat} {a b : Lit} (h : c.gate v = some (a, b)) :
      IsGateClause c [(Lit.pos v).not, a]
  /-- `¬v ∨ b` -/
  | right {v : Nat} {a b : Lit} (h : c.gate v = some (a, b)) :
      IsGateClause c [(Lit.pos v).not, b]
  /-- `v ∨ ¬a ∨ ¬b` -/
  | out {v : Nat} {a b : Lit} (h : c.gate v = some (a, b)) :
      IsGateClause c [Lit.pos v, a.not, b.not]

/-! ## Assignments -/

/-- The value of a literal under a total assignment. -/
def Lit.eval (σ : Nat → Bool) (l : Lit) : Bool := σ l.var != l.neg

/-- A total assignment satisfies a clause: some literal is true. -/
def Sat (σ : Nat → Bool) (C : Clause) : Prop := ∃ l ∈ C, l.eval σ = true

/-- The value of a literal under the assignment of the solver, which need
not assign the variable. -/
def Lit.val (α : Nat → Option Bool) (l : Lit) : Option Bool :=
  (α l.var).map (· != l.neg)

/-- Unit propagation has nothing left to do on the clause `C`, and `C` is
not falsified: if all other literals are false, then this one is true.  It
is neither unassigned, which would make the clause unit, nor false, which
would be a conflict.

This is the only thing assumed about the final state of the solver, for the
gate clauses and for the other clauses alike. -/
def Closed (α : Nat → Option Bool) (C : Clause) : Prop :=
  ∀ l ∈ C, (∀ l' ∈ C, l' ≠ l → l'.val α = some false) → l.val α = some true

/-- `Closed` is decidable, a clause being a finite list. -/
instance (α : Nat → Option Bool) (C : Clause) : Decidable (Closed α C) :=
  inferInstanceAs (Decidable (∀ l ∈ C,
    (∀ l' ∈ C, l' ≠ l → l'.val α = some false) → l.val α = some true))

/-- `σ` is a completion of `α`: a total valuation of the leaves that agrees
with `α` on the leaves that `α` assigns.  Nothing is asked of `σ` on the
gates, which `eval` computes. -/
def Extends (c : Circuit) (σ : Nat → Bool) (α : Nat → Option Bool) : Prop :=
  ∀ v, c.gate v = none → ∀ b, α v = some b → σ v = b

variable {c : Circuit} {α : Nat → Option Bool} {σ : Nat → Bool}

/-- The value of a positive literal is that of its variable. -/
theorem Lit.eval_pos (σ : Nat → Bool) (v : Nat) : (Lit.pos v).eval σ = σ v := by
  show (σ v != false) = σ v
  cases σ v <;> rfl

/-- A negated literal has the negated value. -/
theorem Lit.eval_not (σ : Nat → Bool) (l : Lit) : l.not.eval σ = !l.eval σ := by
  show (σ l.var != !l.neg) = !(σ l.var != l.neg)
  cases σ l.var <;> cases l.neg <;> rfl

/-- A literal whose variable is assigned has a value. -/
theorem Lit.val_of_var {l : Lit} {x : Bool} (h : α l.var = some x) :
    l.val α = some (x != l.neg) := by
  show (α l.var).map (· != l.neg) = _
  rw [h]
  rfl

/-- The variable of a true literal has the value that makes it true. -/
theorem var_of_val_true {l : Lit} (h : l.val α = some true) :
    α l.var = some (!l.neg) := by
  have h' : (α l.var).map (· != l.neg) = some true := h
  cases hv : α l.var with
  | none => rw [hv] at h'; cases h'
  | some x =>
    rw [hv] at h'
    cases x <;> cases hn : l.neg <;> rw [hn] at h' <;> first | rfl | cases h'

/-- The negation of a true literal is false. -/
theorem Lit.val_not_of_true {l : Lit} (h : l.val α = some true) :
    l.not.val α = some false := by
  have hv : α l.var = some (!l.neg) := var_of_val_true h
  rw [Lit.val_of_var (l := l.not) hv]
  show some ((!l.neg) != (!l.neg)) = some false
  cases l.neg <;> rfl

/-- Unit propagation: the first literal of a clause is true if all literals
after it are false, wherever else it occurs in the clause. -/
theorem Closed.head {l : Lit} {C : Clause} (h : Closed α (l :: C))
    (hC : ∀ l' ∈ C, l'.val α = some false) : l.val α = some true :=
  h l List.mem_cons_self fun l' hl' hne =>
    (List.mem_cons.1 hl').elim (fun heq => absurd heq hne) (hC l')

/-- A clause is satisfied if its first literal is true. -/
theorem Sat.head {l : Lit} {C : Clause} (h : l.eval σ = true) :
    Sat σ (l :: C) :=
  ⟨l, List.mem_cons_self, h⟩

/-- A clause is satisfied if its tail is. -/
theorem Sat.tail {l : Lit} {C : Clause} (h : Sat σ C) : Sat σ (l :: C) :=
  let ⟨l', hmem, hl'⟩ := h
  ⟨l', List.mem_cons_of_mem _ hmem, hl'⟩

/-- A unit clause is satisfied exactly when its literal is true. -/
theorem sat_unit {l : Lit} : Sat σ [l] ↔ l.eval σ = true :=
  ⟨fun ⟨_, hl, h⟩ => List.mem_singleton.1 hl ▸ h, .head⟩

/-! ## Evaluation -/

/-- The value of a variable in the circuit under a valuation `σ` of the
leaves: a leaf has the value `σ` gives it, a gate the conjunction of the
values of its fan-in.  This is `M` of the comment on `prepare_query`. -/
def eval (c : Circuit) (σ : Nat → Bool) (v : Nat) : Bool :=
  match h : c.gate v with
  | none => σ v
  | some (a, b) =>
    have : a.var < v := (c.wf v a b h).1
    have : b.var < v := (c.wf v a b h).2
    (eval c σ a.var != a.neg) && (eval c σ b.var != b.neg)
termination_by v

/-- A leaf has the value that the valuation gives it. -/
theorem eval_leaf {v : Nat} (h : c.gate v = none) : eval c σ v = σ v := by
  rw [eval]
  split
  · rfl
  · next h' => rw [h] at h'; cases h'

/-- A gate has the conjunction of the values of its fan-in. -/
theorem eval_gate {v : Nat} {a b : Lit} (h : c.gate v = some (a, b)) :
    eval c σ v = (a.eval (eval c σ) && b.eval (eval c σ)) := by
  rw [eval]
  split
  · next h' => rw [h] at h'; cases h'
  · next h' => rw [h] at h'; cases h'; rfl

/-- **Step 1 of the comment**: the evaluation satisfies the three clauses of
every gate, whatever the valuation of the leaves. -/
theorem eval_satisfies_gate_clauses {C : Clause} (hC : IsGateClause c C) :
    Sat (eval c σ) C := by
  cases hC with
  | @left v a b h =>
    cases ha : a.eval (eval c σ) with
    | true => exact .tail (.head ha)
    | false =>
      exact .head (by rw [Lit.eval_not, Lit.eval_pos, eval_gate h, ha]; rfl)
  | @right v a b h =>
    cases hb : b.eval (eval c σ) with
    | true => exact .tail (.head hb)
    | false =>
      refine .head ?_
      rw [Lit.eval_not, Lit.eval_pos, eval_gate h, hb, Bool.and_false]; rfl
  | @out v a b h =>
    cases ha : a.eval (eval c σ) with
    | false => exact .tail (.head (by rw [Lit.eval_not, ha]; rfl))
    | true =>
      cases hb : b.eval (eval c σ) with
      | false => exact .tail (.tail (.head (by rw [Lit.eval_not, hb]; rfl)))
      | true => exact .head (by rw [Lit.eval_pos, eval_gate h, ha, hb]; rfl)

/-! ## Cones -/

/-- `Det c α v`: the variable `v` is determined, i.e., every leaf in the cone
of `v` is assigned.  `cone_add` computes these leaves, and its callers make
them decision variables, so that the solver assigns them. -/
inductive Det (c : Circuit) (α : Nat → Option Bool) : Nat → Prop
  /-- A leaf is determined when it is assigned. -/
  | leaf {v : Nat} {x : Bool} (hg : c.gate v = none) (hv : α v = some x) :
      Det c α v
  /-- A gate is determined when both variables of its fan-in are. -/
  | gate {v : Nat} {a b : Lit} (hg : c.gate v = some (a, b))
      (ha : Det c α a.var) (hb : Det c α b.var) : Det c α v

/-- A leaf is determined exactly when it is assigned. -/
theorem det_leaf_iff {v : Nat} (hg : c.gate v = none) :
    Det c α v ↔ ∃ x, α v = some x := by
  refine ⟨fun h => ?_, fun ⟨_, hv⟩ => .leaf hg hv⟩
  cases h with
  | leaf _ hv => exact ⟨_, hv⟩
  | gate hg' _ _ => rw [hg] at hg'; cases hg'

/-- A gate is determined exactly when both variables of its fan-in are. -/
theorem det_gate_iff {v : Nat} {a b : Lit} (hg : c.gate v = some (a, b)) :
    Det c α v ↔ Det c α a.var ∧ Det c α b.var := by
  refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => .gate hg ha hb⟩
  cases h with
  | leaf hg' _ => rw [hg] at hg'; cases hg'
  | gate hg' ha hb => rw [hg] at hg'; cases hg'; exact ⟨ha, hb⟩

/-! ## The argument -/

/-- **Step 2 of the comment.**  The solver gives a determined variable the
value of its function, under every completion: propagation assigns the
output of a gate once its fan-in is assigned.

The gate case uses the three clauses as unit propagation does: `¬v ∨ a` or
`¬v ∨ b` when a fan-in literal is false, `v ∨ ¬a ∨ ¬b` when both are true.
The fan-in literals may share a variable: `v ∨ ¬a ∨ ¬b` is then `v ∨ ¬a`
with a repeated literal, or a tautology, and then `a` or `b` is false. -/
theorem val_eq_eval_of_det (hgate : ∀ C, IsGateClause c C → Closed α C)
    (hext : Extends c σ α) {v : Nat} (hdet : Det c α v) :
    α v = some (eval c σ v) := by
  induction hdet with
  | leaf hg hv => rw [eval_leaf hg, hext _ hg _ hv]; exact hv
  | @gate v a b hg _ _ iha ihb =>
    rw [eval_gate hg]
    have hva : a.val α = some (a.eval (eval c σ)) := Lit.val_of_var iha
    have hvb : b.val α = some (b.eval (eval c σ)) := Lit.val_of_var ihb
    cases ha : a.eval (eval c σ) with
    | false =>
      rw [ha] at hva
      exact var_of_val_true
        ((hgate _ (.left hg)).head (List.forall_mem_singleton.2 hva))
    | true =>
      cases hb : b.eval (eval c σ) with
      | false =>
        rw [hb] at hvb
        exact var_of_val_true
          ((hgate _ (.right hg)).head (List.forall_mem_singleton.2 hvb))
      | true =>
        rw [ha] at hva
        rw [hb] at hvb
        exact var_of_val_true ((hgate _ (.out hg)).head
          (List.forall_mem_cons.2 ⟨Lit.val_not_of_true hva,
            List.forall_mem_singleton.2 (Lit.val_not_of_true hvb)⟩))

/-- A literal that the solver makes true and whose variable is determined is
true under every completion.  One such literal is all that a clause needs:
this covers the clause `¬cube ∨ ¬act` of an earlier query, whose latches
need not be assigned any more, by its released activation literal. -/
theorem eval_of_true_det (hgate : ∀ C, IsGateClause c C → Closed α C)
    (hext : Extends c σ α) {l : Lit} (htrue : l.val α = some true)
    (hdet : Det c α l.var) : l.eval (eval c σ) = true := by
  have h := Lit.val_of_var (l := l) (val_eq_eval_of_det hgate hext hdet)
  rw [htrue] at h
  exact (Option.some.inj h).symm

/-- A clause that is not empty, all of whose literals have a value, and on
which propagation is done, has a true literal. -/
theorem exists_true_of_closed {C : Clause} (hne : C ≠ [])
    (hassigned : ∀ l ∈ C, ∃ x, l.val α = some x)
    (hclosed : Closed α C) : ∃ l ∈ C, l.val α = some true := by
  by_cases h : ∃ l ∈ C, l.val α = some true
  · exact h
  · cases C with
    | nil => exact absurd rfl hne
    | cons l C' =>
      refine ⟨l, List.mem_cons_self, hclosed l List.mem_cons_self ?_⟩
      intro l' hl' _
      obtain ⟨x, hx⟩ := hassigned l' hl'
      cases x with
      | false => exact hx
      | true => exact absurd ⟨l', hl', hx⟩ h

/-- **Every completion of the solver's assignment is a model.**

`α` is the assignment of the solver when it answers "satisfiable", and `E`
the clauses other than the gate clauses: the frame clauses, `¬cube`, the
unit clause of the constraint literal, the initial-state units at frame 0,
and the assumptions, each as a unit clause.  Suppose that propagation is
done on every clause, and that every variable of a clause of `E` is
determined.  Then, for every completion `σ` of the unassigned leaves, the
evaluation of the circuit satisfies all clauses and agrees with `α` on the
determined variables.  So the assignment stands for a set of states and
inputs, all of which satisfy the query. -/
theorem completion_is_model {E : Clause → Prop}
    (hgate : ∀ C, IsGateClause c C → Closed α C)
    (hE : ∀ C, E C → C ≠ [] ∧ Closed α C ∧ ∀ l ∈ C, Det c α l.var)
    (hext : Extends c σ α) :
    (∀ C, IsGateClause c C → Sat (eval c σ) C) ∧
    (∀ C, E C → Sat (eval c σ) C) ∧
    ∀ v, Det c α v → α v = some (eval c σ v) := by
  refine ⟨fun C hC => eval_satisfies_gate_clauses hC, ?_,
    fun v hv => val_eq_eval_of_det hgate hext hv⟩
  intro C hC
  obtain ⟨hne, hclosed, hdet⟩ := hE C hC
  obtain ⟨l, hl, htrue⟩ := exists_true_of_closed hne
    (fun l hl =>
      ⟨_, Lit.val_of_var (val_eq_eval_of_det hgate hext (hdet l hl))⟩)
    hclosed
  exact ⟨l, hl, eval_of_true_det hgate hext htrue (hdet l hl)⟩

/-- The completion that gives every unassigned leaf the value `false`. -/
def complete (α : Nat → Option Bool) : Nat → Bool := fun v => (α v).getD false

/-- `complete α` is a completion of `α`. -/
theorem complete_extends (c : Circuit) (α : Nat → Option Bool) :
    Extends c (complete α) α := by
  intro v _ x hx
  show (α v).getD false = x
  rw [hx]; rfl

/-- **The answer "satisfiable" is genuine**: under the hypotheses of
`completion_is_model` there is a total assignment that satisfies all
clauses, and that agrees with the solver on the determined variables. -/
theorem exists_model {E : Clause → Prop}
    (hgate : ∀ C, IsGateClause c C → Closed α C)
    (hE : ∀ C, E C → C ≠ [] ∧ Closed α C ∧ ∀ l ∈ C, Det c α l.var) :
    ∃ τ : Nat → Bool, (∀ C, IsGateClause c C → Sat τ C) ∧
      (∀ C, E C → Sat τ C) ∧ ∀ v, Det c α v → α v = some (τ v) :=
  ⟨_, completion_is_model hgate hE (complete_extends c α)⟩

/-! ## Values that propagation derives -/

/-- `Implied K D l`: the literal `l` is on the trail of the solver.  It is a
decision or an assumption (`D`), or it is propagated by a clause of `K` all
of whose other literals are false on the trail. -/
inductive Implied (K : Clause → Prop) (D : Lit → Prop) : Lit → Prop
  /-- A decision or an assumption. -/
  | given {l : Lit} (h : D l) : Implied K D l
  /-- Unit propagation with the clause `C`. -/
  | unit {C : Clause} {l : Lit} (hC : K C) (hl : l ∈ C)
      (hrest : ∀ l' ∈ C, l' ≠ l → Implied K D l'.not) : Implied K D l

/-- A literal on the trail is true in every total assignment that satisfies
the clauses and makes the decisions and assumptions true. -/
theorem implied_sound {K : Clause → Prop} {D : Lit → Prop} {τ : Nat → Bool}
    (hK : ∀ C, K C → Sat τ C) (hD : ∀ l, D l → l.eval τ = true) {l : Lit}
    (h : Implied K D l) : l.eval τ = true := by
  induction h with
  | given h => exact hD _ h
  | @unit C l hC _ _ ih =>
    obtain ⟨l', hl', htrue⟩ := hK C hC
    by_cases heq : l' = l
    · rw [← heq]; exact htrue
    · have hfalse := ih l' hl' heq
      rw [Lit.eval_not, htrue] at hfalse
      cases hfalse

/-- **The last paragraph of the comment.**  Under the hypotheses of
`completion_is_model`, a literal that propagation derives from the clauses
and from the true literals with a determined variable (the decisions, which
are leaves, and the assumptions) is true under every completion, whether or
not its own variable is determined.  `pool_insert` stores such values for
the next-state literals. -/
theorem implied_holds_in_completion {E : Clause → Prop}
    (hgate : ∀ C, IsGateClause c C → Closed α C)
    (hE : ∀ C, E C → C ≠ [] ∧ Closed α C ∧ ∀ l ∈ C, Det c α l.var)
    (hext : Extends c σ α) {l : Lit}
    (h : Implied (fun C => IsGateClause c C ∨ E C)
      (fun l => l.val α = some true ∧ Det c α l.var) l) :
    l.eval (eval c σ) = true := by
  obtain ⟨hmgate, hmE, _⟩ := completion_is_model hgate hE hext
  refine implied_sound (fun C hC => hC.elim (hmgate C) (hmE C)) ?_ h
  intro l' hl'
  exact eval_of_true_det hgate hext hl'.1 hl'.2

/-! ## Sanity: the hypotheses are needed, and can be met -/

section Sanity

/-- The fan-in of `orGate`. -/
def orGateFn (v : Nat) : Option (Lit × Lit) :=
  if v = 2 then some (⟨0, true⟩, ⟨1, true⟩) else none

/-- `orGateFn` has one gate. -/
theorem orGateFn_inv {v : Nat} {a b : Lit} (h : orGateFn v = some (a, b)) :
    v = 2 ∧ a = ⟨0, true⟩ ∧ b = ⟨1, true⟩ := by
  by_cases hv : v = 2
  · simp [orGateFn, hv] at h
    exact ⟨hv, h.1.symm, h.2.symm⟩
  · simp [orGateFn, hv] at h

/-- The leaves 0 (`x`) and 1 (`y`), and the gate `2 = ¬x ∧ ¬y`; every other
variable is a leaf.  `¬2` is `x ∨ y`, which is how an initial-state
constraint `INIT x | y` of an SMV model reaches the engine: as a gate, and
the unit clause `[¬2]` in `init_units`. -/
def orGate : Circuit where
  gate := orGateFn
  wf := by
    intro v a b h
    obtain ⟨rfl, rfl, rfl⟩ := orGateFn_inv h
    exact ⟨by decide, by decide⟩

/-- Propagation is done on the gate clauses of `orGate` if it is done on the
three clauses of its gate. -/
theorem orGate_closed
    (h : Closed α [⟨2, true⟩, ⟨0, true⟩] ∧ Closed α [⟨2, true⟩, ⟨1, true⟩] ∧
      Closed α [⟨2, false⟩, ⟨0, false⟩, ⟨1, false⟩])
    {C : Clause} (hC : IsGateClause orGate C) : Closed α C := by
  cases hC with
  | left hg => obtain ⟨rfl, rfl, rfl⟩ := orGateFn_inv hg; exact h.1
  | right hg => obtain ⟨rfl, rfl, rfl⟩ := orGateFn_inv hg; exact h.2.1
  | out hg => obtain ⟨rfl, rfl, rfl⟩ := orGateFn_inv hg; exact h.2.2

/-- The value of the gate of `orGate`. -/
theorem eval_orGate (σ : Nat → Bool) : eval orGate σ 2 = (!σ 0 && !σ 1) := by
  rw [eval_gate (c := orGate) (v := 2) (a := ⟨0, true⟩) (b := ⟨1, true⟩) rfl]
  show ((eval orGate σ 0 != true) && (eval orGate σ 1 != true)) = _
  rw [eval_leaf (c := orGate) (v := 0) rfl,
    eval_leaf (c := orGate) (v := 1) rfl]
  cases σ 0 <;> cases σ 1 <;> rfl

/-- The gate of `orGate` is determined exactly when `x` and `y` are
assigned. -/
theorem det_orGate_iff :
    Det orGate α 2 ↔ (∃ x, α 0 = some x) ∧ ∃ y, α 1 = some y := by
  rw [det_gate_iff (a := ⟨0, true⟩) (b := ⟨1, true⟩) rfl,
    det_leaf_iff (v := 0) rfl, det_leaf_iff (v := 1) rfl]

/-- The unit clause `[¬2]` holds under a completion exactly when `x ∨ y`. -/
theorem sat_init_iff (σ : Nat → Bool) :
    Sat (eval orGate σ) [(Lit.pos 2).not] ↔ (!(!σ 0 && !σ 1)) = true := by
  rw [sat_unit, Lit.eval_not, Lit.eval_pos, eval_orGate]

/-- The solver has propagated the unit clause `[¬2]` and has not decided `x`
or `y`: only the gate is assigned. -/
def αInit : Nat → Option Bool := fun v => if v = 2 then some false else none

/-- **The cone of a clause of `E` must be decided.**  With `E = {[¬2]}`,
i.e., `INIT x | y`, the assignment `αInit` is a final state of the solver:
propagation is done on the gate clauses and on the unit clause, and the unit
clause is true.  But `x` and `y` are not assigned, so the gate is not
determined, and the completion `x = y = false` does not satisfy the unit
clause: it is not an initial state.  Nor is the value of the gate that of
its function, which is why the last paragraph of the comment needs the trail
(`implied_holds_in_completion`) and does not follow from `Closed`.

This is the case that made the prototype of #2700 answer "satisfiable" at
frame 0 without an initial state behind it, and why `get_solver` makes the
leaves in `perm_init` decision variables. -/
theorem init_gate_counterexample :
    (∀ C, IsGateClause orGate C → Closed αInit C) ∧
    Closed αInit [(Lit.pos 2).not] ∧
    (Lit.pos 2).not.val αInit = some true ∧
    ¬ Det orGate αInit 2 ∧
    Extends orGate (fun _ => false) αInit ∧
    ¬ Sat (eval orGate (fun _ => false)) [(Lit.pos 2).not] ∧
    αInit 2 ≠ some (eval orGate (fun _ => false) 2) := by
  refine ⟨fun _ => orGate_closed (by decide), by decide, by decide, ?_, ?_,
    ?_, ?_⟩
  · intro h
    obtain ⟨⟨x, hx⟩, _⟩ := det_orGate_iff.1 h
    cases hx
  · intro v hg x hx
    by_cases hv : v = 2
    · rw [hv] at hg; cases hg
    · simp [αInit, hv] at hx
  · rw [sat_init_iff]; decide
  · rw [eval_orGate]; decide

/-- A final state on which the hypotheses hold: `x := true` and
`y := false` are decisions, and the gate is false by propagation.  All other
leaves, e.g., the variable 3, are unassigned. -/
def αPos : Nat → Option Bool := fun v =>
  if v = 0 then some true else if v = 1 ∨ v = 2 then some false else none

/-- **The theorem applies** to `αPos` and `E = {[¬2]}`: every completion
satisfies the gate clauses and the unit clause. -/
theorem init_gate_positive {σ : Nat → Bool} (hext : Extends orGate σ αPos) :
    (∀ C, IsGateClause orGate C → Sat (eval orGate σ) C) ∧
    Sat (eval orGate σ) [(Lit.pos 2).not] := by
  have h := completion_is_model (E := fun C => C = [(Lit.pos 2).not])
    (fun _ => orGate_closed (by decide))
    (fun C hC => by
      subst hC
      refine ⟨by decide, by decide, fun l hl => ?_⟩
      rw [List.mem_singleton.1 hl]
      exact det_orGate_iff.2 ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩)
    hext
  exact ⟨h.1, h.2.1 _ rfl⟩

/-- `init_gate_positive` is not vacuous: `αPos` has a completion for either
value `z` of the unassigned leaf 3. -/
theorem init_gate_positive_completions (z : Bool) :
    Extends orGate (fun v => if v = 3 then z else decide (v = 0)) αPos := by
  intro v _ x hx
  by_cases h0 : v = 0
  · subst h0; cases hx; rfl
  · by_cases h12 : v = 1 ∨ v = 2
    · rcases h12 with rfl | rfl <;> cases hx <;> rfl
    · simp [αPos, h0, h12] at hx

/-- `x := true` is a decision, the gate is false by propagation, and `y` is
not assigned. -/
def αX : Nat → Option Bool := fun v =>
  if v = 0 then some true else if v = 2 then some false else none

/-- **The condition is sufficient, not necessary.**  Under `αX` the gate is
not determined, as `y` is not assigned, so `completion_is_model` does not
apply to `E = {[¬2]}`.  Still, propagation is done, and both completions of
`y` satisfy the unit clause: `x` alone decides the gate.  `get_solver` makes
`y` a decision variable nevertheless. -/
theorem det_is_not_necessary :
    (∀ C, IsGateClause orGate C → Closed αX C) ∧
    Closed αX [(Lit.pos 2).not] ∧
    ¬ Det orGate αX 2 ∧
    ∀ σ, Extends orGate σ αX → Sat (eval orGate σ) [(Lit.pos 2).not] := by
  refine ⟨fun _ => orGate_closed (by decide), by decide, ?_, ?_⟩
  · intro h
    obtain ⟨_, ⟨y, hy⟩⟩ := det_orGate_iff.1 h
    cases hy
  · intro σ hext
    rw [sat_init_iff, hext 0 rfl true rfl]
    rfl

/-- `x` and `y` are false, and so is the gate, which the clause `2 ∨ x ∨ y`
contradicts: propagation has not been done on that clause. -/
def αStale : Nat → Option Bool := fun _ => some false

/-- **Propagation must be done on the gate clauses.**  Under `αStale` the
gate is determined, and its value is `true` under the one completion, but
that is not the value the solver has: `val_eq_eval_of_det` fails without
`Closed` for the clause `2 ∨ x ∨ y`. -/
theorem closed_is_needed :
    Det orGate αStale 2 ∧
    Extends orGate (fun _ => false) αStale ∧
    αStale 2 ≠ some (eval orGate (fun _ => false) 2) ∧
    ¬ Closed αStale [⟨2, false⟩, ⟨0, false⟩, ⟨1, false⟩] := by
  refine ⟨det_orGate_iff.2 ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩,
    fun _ _ _ hx => Option.some.inj hx, ?_, by decide⟩
  rw [eval_orGate]; decide

end Sanity

end IC3.Domain
