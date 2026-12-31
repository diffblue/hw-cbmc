/-
Module: Proof — the HOA reader's expression parser on printed expressions

`pDisj`, `pConj` and `pAtom` (`Spec/Hoa.lean`) read the expressions our
printer writes for labels and acceptance conditions.  The printers have
the same shape (`Label.toHoa`, `AccCond.toHoa` in `Front/Print.lean`):
operands of `&` that are disjunctions and operands of `!` that are binary
are put in parentheses, nothing else is.  This file proves, once for both
kinds, that the reader reads such text back as an expression with the
same meaning, possibly associated differently (`&` and `|` chains are
read as right-nested):

* `Tree` is an expression whose atoms are token lists with their values,
  `Tree.toks` the tokens of its printed form;
* `ExprSem` is a meaning of the read expressions in which `&` and `|` are
  associative;
* `parseExpr_toks`: `parseExpr` reads the tokens of a tree as an
  expression with the meaning of the tree.
-/

import Ltl2tgba.Spec.Hoa

namespace Ltl2tgba
namespace Hoa

/-! ## Printed expressions -/

/-- An expression as the printer writes it: atoms (their tokens and the
value they are read as), negation, conjunction, disjunction. -/
inductive Tree (α : Type) where
  | leaf (tk : List Token) (v : α)
  | not (t : Tree α)
  | and (t u : Tree α)
  | or (t u : Tree α)

namespace Tree
variable {α : Type}

/-- A disjunction. -/
def isOr : Tree α → Bool
  | .or .. => true
  | _ => false

/-- A conjunction or disjunction. -/
def isAndOr : Tree α → Bool
  | .and .. | .or .. => true
  | _ => false

end Tree

/-- Tokens in parentheses. -/
def parenT (ts : List Token) : List Token := .lparen :: ts ++ [.rparen]

namespace Tree
variable {α : Type}

/-- The tokens of the printed form. -/
def toks : Tree α → List Token
  | .leaf tk _ => tk
  | .not t => .not :: (if t.isAndOr then parenT t.toks else t.toks)
  | .and t u => (if t.isOr then parenT t.toks else t.toks) ++
      .and :: (if u.isOr then parenT u.toks else u.toks)
  | .or t u => t.toks ++ .or :: u.toks

/-- The number of nodes. -/
def size : Tree α → Nat
  | .leaf .. => 1
  | .not t => t.size + 1
  | .and t u | .or t u => t.size + u.size + 1

/-- The operands of nested conjunctions. -/
def andAtoms : Tree α → List (Tree α)
  | .and t u => t.andAtoms ++ u.andAtoms
  | t => [t]

/-- The operands of nested disjunctions. -/
def orItems : Tree α → List (Tree α)
  | .or t u => t.orItems ++ u.orItems
  | t => [t]

/-- The tokens of an operand of `&`. -/
def atomToks (t : Tree α) : List Token := if t.isOr then parenT t.toks else t.toks

/-- Atoms read as their values, and negation only where the syntax has
it. -/
def Ok (S : ExprSyntax α) : Tree α → Prop
  | .leaf tk v => (∃ t tk', tk = t :: tk' ∧ t ≠ .lparen ∧ t ≠ .not) ∧
      ∀ rest, S.atom (tk ++ rest) = some (v, rest)
  | .not t => S.neg.isSome ∧ t.Ok S
  | .and t u | .or t u => t.Ok S ∧ u.Ok S

end Tree

/-! ## Chains -/

/-- Two lists related elementwise. -/
inductive Forall2 {A B : Type} (R : A → B → Prop) : List A → List B → Prop
  | nil : Forall2 R [] []
  | cons {a b as bs} : R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

theorem forall2_cons {A B : Type} {R : A → B → Prop} {a b as bs} :
    Forall2 R (a :: as) (b :: bs) ↔ R a b ∧ Forall2 R as bs :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .cons h.1 h.2⟩

theorem Forall2.imp {A B : Type} {R R' : A → B → Prop} (h : ∀ a b, R a b → R' a b) :
    ∀ {as bs}, Forall2 R as bs → Forall2 R' as bs
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (h _ _ h1) (Forall2.imp h h2)

/-- Token lists separated by `sep`. -/
def chain (sep : Token) : List Token → List (List Token) → List Token
  | x, [] => x
  | x, y :: ys => x ++ sep :: chain sep y ys

/-- A right-nested combination. -/
def fold1 {γ : Type} (op : γ → γ → γ) : γ → List γ → γ
  | a, [] => a
  | a, b :: bs => op a (fold1 op b bs)

theorem chain_append (sep : Token) (x : List Token) (xs : List (List Token)) (y : List Token)
    (ys : List (List Token)) :
    chain sep x (xs ++ y :: ys) = chain sep x xs ++ sep :: chain sep y ys := by
  induction xs generalizing x with
  | nil => simp [chain]
  | cons z zs ih => simp [chain, ih]

theorem fold1_append {γ : Type} (op : γ → γ → γ)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z)) (a : γ) (as : List γ) (b : γ)
    (bs : List γ) : fold1 op a (as ++ b :: bs) = op (fold1 op a as) (fold1 op b bs) := by
  induction as generalizing a with
  | nil => simp [fold1]
  | cons c cs ih => simp [fold1, ih, assoc]

theorem chain_length (sep : Token) (x : List Token) (xs : List (List Token)) :
    x.length ≤ (chain sep x xs).length := by
  cases xs <;> simp [chain]

theorem chain_cons_length (sep : Token) (x y : List Token) (ys : List (List Token)) :
    (chain sep x (y :: ys)).length = x.length + 1 + (chain sep y ys).length := by
  simp [chain]; omega

namespace Tree
variable {α : Type}

theorem andAtoms_cons (t : Tree α) : ∃ x xs, t.andAtoms = x :: xs := by
  induction t with
  | and t u iht _ =>
    obtain ⟨x, xs, h⟩ := iht
    exact ⟨x, xs ++ u.andAtoms, by simp [andAtoms, h]⟩
  | _ => exact ⟨_, [], rfl⟩

theorem orItems_cons (t : Tree α) : ∃ x xs, t.orItems = x :: xs := by
  induction t with
  | or t u iht _ =>
    obtain ⟨x, xs, h⟩ := iht
    exact ⟨x, xs ++ u.orItems, by simp [orItems, h]⟩
  | _ => exact ⟨_, [], rfl⟩

/-- The printed form of a conjunction is the chain of its atoms. -/
theorem toks_and (t : Tree α) (ht : t.isOr = false) (x : Tree α) (xs : List (Tree α))
    (h : t.andAtoms = x :: xs) : t.toks = chain .and x.atomToks (xs.map atomToks) := by
  induction t generalizing x xs with
  | and t u iht ihu =>
    obtain ⟨y, ys, hy⟩ := andAtoms_cons t
    obtain ⟨z, zs, hz⟩ := andAtoms_cons u
    simp only [andAtoms, hy, hz, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ht' : (if t.isOr then parenT t.toks else t.toks) = chain .and y.atomToks (ys.map atomToks) := by
      cases hto : t.isOr
      · simp only [Bool.false_eq_true, ite_false]; exact iht hto y ys hy
      · cases t <;> simp [isOr] at hto
        simp [andAtoms] at hy; obtain ⟨rfl, rfl⟩ := hy; simp [chain, atomToks, isOr]
    have hu' : (if u.isOr then parenT u.toks else u.toks) = chain .and z.atomToks (zs.map atomToks) := by
      cases huo : u.isOr
      · simp only [Bool.false_eq_true, ite_false]; exact ihu huo z zs hz
      · cases u <;> simp [isOr] at huo
        simp [andAtoms] at hz; obtain ⟨rfl, rfl⟩ := hz; simp [chain, atomToks, isOr]
    simp only [toks, ht', hu', List.map_append, List.map_cons, chain_append]
  | or => simp [isOr] at ht
  | leaf => simp [andAtoms] at h; obtain ⟨rfl, rfl⟩ := h; simp [chain, atomToks, isOr]
  | not => simp [andAtoms] at h; obtain ⟨rfl, rfl⟩ := h; simp [chain, atomToks, isOr]

/-- The printed form of a disjunction is the chain of its operands. -/
theorem toks_or (t : Tree α) (x : Tree α) (xs : List (Tree α))
    (h : t.orItems = x :: xs) : t.toks = chain .or x.toks (xs.map toks) := by
  induction t generalizing x xs with
  | or t u iht ihu =>
    obtain ⟨y, ys, hy⟩ := orItems_cons t
    obtain ⟨z, zs, hz⟩ := orItems_cons u
    simp only [orItems, hy, hz, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [toks, iht y ys hy, ihu z zs hz, List.map_append, List.map_cons, chain_append]
  | _ => simp [orItems] at h; obtain ⟨rfl, rfl⟩ := h; simp [chain]

/-- A conjunction. -/
def isAnd : Tree α → Bool
  | .and .. => true
  | _ => false

theorem mem_andAtoms {t x : Tree α} (h : x ∈ t.andAtoms) :
    x.size ≤ t.size ∧ (t.isAnd = true → x.size < t.size) ∧ x.isAnd = false := by
  induction t with
  | and t u iht ihu =>
    simp only [andAtoms, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, -, h3⟩ := iht h; simp only [size]; exact ⟨by omega, fun _ => by omega, h3⟩
    · obtain ⟨h1, -, h3⟩ := ihu h; simp only [size]; exact ⟨by omega, fun _ => by omega, h3⟩
  | _ => simp [andAtoms] at h; subst h; simp [isAnd]

theorem mem_orItems {t x : Tree α} (h : x ∈ t.orItems) :
    x.size ≤ t.size ∧ (t.isOr = true → x.size < t.size) ∧ x.isOr = false := by
  induction t with
  | or t u iht ihu =>
    simp only [orItems, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, -, h3⟩ := iht h; simp only [size]; exact ⟨by omega, fun _ => by omega, h3⟩
    · obtain ⟨h1, -, h3⟩ := ihu h; simp only [size]; exact ⟨by omega, fun _ => by omega, h3⟩
  | _ => simp [orItems] at h; subst h; simp [isOr]

theorem ok_of_mem_andAtoms {S : ExprSyntax α} {t x : Tree α} (ht : t.Ok S)
    (h : x ∈ t.andAtoms) : x.Ok S := by
  induction t with
  | and t u iht ihu =>
    simp only [andAtoms, List.mem_append] at h
    rcases h with h | h
    · exact iht ht.1 h
    · exact ihu ht.2 h
  | _ => simp [andAtoms] at h; subst h; exact ht

theorem ok_of_mem_orItems {S : ExprSyntax α} {t x : Tree α} (ht : t.Ok S)
    (h : x ∈ t.orItems) : x.Ok S := by
  induction t with
  | or t u iht ihu =>
    simp only [orItems, List.mem_append] at h
    rcases h with h | h
    · exact iht ht.1 h
    · exact ihu ht.2 h
  | _ => simp [orItems] at h; subst h; exact ht

end Tree

/-! ## Meanings -/

/-- A meaning of read expressions in which `&` and `|` are associative. -/
structure ExprSem {α : Type} (S : ExprSyntax α) (β : Type) where
  sem : α → β
  andB : β → β → β
  orB : β → β → β
  notB : β → β
  sem_and : ∀ x y, sem (S.and x y) = andB (sem x) (sem y)
  sem_or : ∀ x y, sem (S.or x y) = orB (sem x) (sem y)
  sem_neg : ∀ f, S.neg = some f → ∀ x, sem (f x) = notB (sem x)
  and_assoc : ∀ x y z, andB (andB x y) z = andB x (andB y z)
  or_assoc : ∀ x y z, orB (orB x y) z = orB x (orB y z)

namespace Tree
variable {α β : Type} {S : ExprSyntax α} (M : ExprSem S β)

/-- The meaning of a tree. -/
def sem : Tree α → β
  | .leaf _ v => M.sem v
  | .not t => M.notB t.sem
  | .and t u => M.andB t.sem u.sem
  | .or t u => M.orB t.sem u.sem

theorem sem_andAtoms (t : Tree α) (x : Tree α) (xs : List (Tree α)) (h : t.andAtoms = x :: xs) :
    t.sem M = fold1 M.andB (x.sem M) (xs.map (sem M)) := by
  induction t generalizing x xs with
  | and t u iht ihu =>
    obtain ⟨y, ys, hy⟩ := andAtoms_cons t
    obtain ⟨z, zs, hz⟩ := andAtoms_cons u
    simp only [andAtoms, hy, hz, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [sem, iht y ys hy, ihu z zs hz, List.map_append, List.map_cons,
      fold1_append _ M.and_assoc]
  | _ => simp [andAtoms] at h; obtain ⟨rfl, rfl⟩ := h; simp [fold1]

theorem sem_orItems (t : Tree α) (x : Tree α) (xs : List (Tree α)) (h : t.orItems = x :: xs) :
    t.sem M = fold1 M.orB (x.sem M) (xs.map (sem M)) := by
  induction t generalizing x xs with
  | or t u iht ihu =>
    obtain ⟨y, ys, hy⟩ := orItems_cons t
    obtain ⟨z, zs, hz⟩ := orItems_cons u
    simp only [orItems, hy, hz, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [sem, iht y ys hy, ihu z zs hz, List.map_append, List.map_cons,
      fold1_append _ M.or_assoc]
  | _ => simp [orItems] at h; obtain ⟨rfl, rfl⟩ := h; simp [fold1]

end Tree

/-! ## Reading -/

section
variable {α : Type} (S : ExprSyntax α)

/-- `tk` is read by `pAtom` as `e`, with any fuel from `n` on. -/
def AtomOK (n : Nat) (tk : List Token) (e : α) : Prop :=
  ∀ m, n ≤ m → ∀ rest, pAtom S m (tk ++ rest) = some (e, rest)

/-- `tk` is read by `pConj` as `e`, when not followed by `&`. -/
def ConjOK (n : Nat) (tk : List Token) (e : α) : Prop :=
  ∀ m, n ≤ m → ∀ rest, rest.head? ≠ some .and → pConj S m (tk ++ rest) = some (e, rest)

/-- Not followed by `&` or `|`. -/
def NotAO (rest : List Token) : Prop := rest.head? ≠ some .and ∧ rest.head? ≠ some .or

/-- `tk` is read by `pDisj` as `e`, when not followed by `&` or `|`. -/
def DisjOK (n : Nat) (tk : List Token) (e : α) : Prop :=
  ∀ m, n ≤ m → ∀ rest, NotAO rest → pDisj S m (tk ++ rest) = some (e, rest)

theorem pConj_succ (n : Nat) (ts : List Token) : pConj S (n + 1) ts =
    match pAtom S n ts with
    | some (e, .and :: r) => (pConj S n r).map fun (f, r') => (S.and e f, r')
    | some (e, r) => some (e, r)
    | none => none := rfl

theorem pDisj_succ (n : Nat) (ts : List Token) : pDisj S (n + 1) ts =
    match pConj S n ts with
    | some (e, .or :: r) => (pDisj S n r).map fun (f, r') => (S.or e f, r')
    | some (e, r) => some (e, r)
    | none => none := rfl

theorem conjOK_of_atomOK {n tk e} (h : AtomOK S n tk e) : ConjOK S (n + 1) tk e := by
  intro m hm rest hr
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pConj_succ, h m (by omega) rest]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t <;> first | rfl | simp at hr

theorem disjOK_of_conjOK {n tk e} (h : ConjOK S n tk e) : DisjOK S (n + 1) tk e := by
  intro m hm rest hr
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pDisj_succ, h m (by omega) rest hr.1]
  cases rest with
  | nil => rfl
  | cons t r =>
    cases t <;> first | rfl | simp [NotAO] at hr

/-- A chain of atoms separated by `&` is read as their right-nested
conjunction. -/
theorem conj_chain : ∀ (tk : List Token) (tks : List (List Token)) (e : α) (es : List α),
    Forall2 (fun tk e => AtomOK S (3 * tk.length) tk e) (tk :: tks) (e :: es) →
    ConjOK S (3 * (chain .and tk tks).length + 1) (chain .and tk tks) (fold1 S.and e es)
  | tk, [], e, [], h => by
    have := (forall2_cons.mp h).1
    exact conjOK_of_atomOK S this
  | tk, tk' :: tks, e, e' :: es, h => by
    obtain ⟨h1, h2⟩ := forall2_cons.mp h
    have ih := conj_chain tk' tks e' es h2
    intro m hm rest hr
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [chain_cons_length] at hm
    simp only [chain, List.append_assoc, List.cons_append]
    rw [pConj_succ, h1 m (by omega) _]
    simp only [ih m (by omega) rest hr, Option.map_some]
    rfl
  | _, [], _, _ :: _, h => by cases h with | cons _ h' => cases h'
  | _, _ :: _, _, [], h => by cases h with | cons _ h' => cases h'

/-- A chain of conjunctions separated by `|` is read as their
right-nested disjunction. -/
theorem disj_chain : ∀ (tk : List Token) (tks : List (List Token)) (e : α) (es : List α),
    Forall2 (fun tk e => ConjOK S (3 * tk.length + 1) tk e) (tk :: tks) (e :: es) →
    DisjOK S (3 * (chain .or tk tks).length + 2) (chain .or tk tks) (fold1 S.or e es)
  | tk, [], e, [], h => by
    have := (forall2_cons.mp h).1
    exact disjOK_of_conjOK S this
  | tk, tk' :: tks, e, e' :: es, h => by
    obtain ⟨h1, h2⟩ := forall2_cons.mp h
    have ih := disj_chain tk' tks e' es h2
    intro m hm rest hr
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [chain_cons_length] at hm
    simp only [chain, List.append_assoc, List.cons_append]
    rw [pDisj_succ, h1 m (by omega) _ (by simp)]
    simp only [ih m (by omega) rest hr, Option.map_some]
    rfl
  | _, [], _, _ :: _, h => by cases h with | cons _ h' => cases h'
  | _, _ :: _, _, [], h => by cases h with | cons _ h' => cases h'

/-- A parenthesized expression is an atom. -/
theorem atomOK_paren {n tk e} (h : DisjOK S n tk e) :
    AtomOK S (max (n + 1) (3 * (parenT tk).length)) (parenT tk) e := by
  intro m hm rest
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [parenT, List.cons_append, List.append_assoc, List.nil_append]
  rw [pAtom, h m (by omega) _ (by simp [NotAO])]

/-- A negated atom is an atom. -/
theorem atomOK_not {n tk e f} (hf : S.neg = some f) (h : AtomOK S n tk e) :
    AtomOK S (n + 1) (.not :: tk) (f e) := by
  intro m hm rest
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [List.cons_append, pAtom, hf]
  simp only [h m (by omega) rest, Option.map_some]

/-- An atom of the syntax. -/
theorem atomOK_leaf {t : Token} {tk : List Token} {v : α} (h1 : t ≠ .lparen) (h2 : t ≠ .not)
    (h : ∀ rest, S.atom (t :: tk ++ rest) = some (v, rest)) : AtomOK S 1 (t :: tk) v := by
  intro m hm rest
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← h rest, List.cons_append]
  cases t <;> first | (exact absurd rfl h1) | (exact absurd rfl h2) | rfl

end

theorem exists_forall₂ {A B : Type} {R : A → B → Prop} :
    ∀ {xs : List A}, (∀ x ∈ xs, ∃ y, R x y) → ∃ ys, Forall2 R xs ys
  | [], _ => ⟨[], .nil⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := exists_forall₂ (xs := xs) fun z hz => h z (by simp [hz])
    exact ⟨y :: ys, .cons hy hys⟩

theorem forall₂_map_left {A B C : Type} {R : C → B → Prop} {f : A → C} :
    ∀ {xs : List A} {ys : List B}, Forall2 (fun x y => R (f x) y) xs ys →
      Forall2 R (xs.map f) ys
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
    obtain ⟨h1, h2⟩ := forall2_cons.mp h
    exact .cons h1 (forall₂_map_left h2)

theorem forall₂_map_sem {A B C : Type} {R : A → B → Prop} {f : A → C} {g : B → C}
    (hR : ∀ x y, R x y → g y = f x) :
    ∀ {xs : List A} {ys : List B}, Forall2 R xs ys → ys.map g = xs.map f
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    obtain ⟨h1, h2⟩ := forall2_cons.mp h
    simp [hR _ _ h1, forall₂_map_sem hR h2]

section
variable {α β : Type} {S : ExprSyntax α} (M : ExprSem S β)

theorem fold1_sem (op : α → α → α) (opB : β → β → β)
    (hop : ∀ x y, M.sem (op x y) = opB (M.sem x) (M.sem y)) :
    ∀ (e : α) (es : List α), M.sem (fold1 op e es) = fold1 opB (M.sem e) (es.map M.sem)
  | e, [] => rfl
  | e, e' :: es => by simp [fold1, hop, fold1_sem op opB hop e' es]

/-- What the reader makes of a tree. -/
def Reads (t : Tree α) (e : α) : Prop :=
  M.sem e = t.sem M ∧ DisjOK S (3 * t.toks.length + 2) t.toks e ∧
    (t.isAndOr = false → AtomOK S (3 * t.toks.length) t.toks e)

/-- The conjunction level of a tree that is not a disjunction. -/
theorem conj_level (c : Tree α) (hc : c.isOr = false) (hok : c.Ok S)
    (ih : ∀ y : Tree α, y.size < c.size → y.Ok S → ∃ e, Reads M y e)
    (hat : c.isAndOr = false → ∃ e, M.sem e = c.sem M ∧ AtomOK S (3 * c.toks.length) c.toks e) :
    ∃ e, M.sem e = c.sem M ∧ ConjOK S (3 * c.toks.length + 1) c.toks e := by
  cases hca : c.isAndOr
  · obtain ⟨e, h1, h2⟩ := hat hca
    exact ⟨e, h1, conjOK_of_atomOK S h2⟩
  · -- a conjunction: read its atoms
    have hand : c.isAnd = true := by
      revert hca hc; cases c <;> simp [Tree.isAndOr, Tree.isOr, Tree.isAnd]
    obtain ⟨x, xs, hx⟩ := Tree.andAtoms_cons c
    have hatoms : ∀ y ∈ x :: xs, ∃ e, M.sem e = y.sem M ∧
        AtomOK S (3 * y.atomToks.length) y.atomToks e := by
      intro y hy
      rw [← hx] at hy
      obtain ⟨_, hlt, hnand⟩ := Tree.mem_andAtoms hy
      obtain ⟨e, he1, he2, he3⟩ := ih y (hlt hand) (Tree.ok_of_mem_andAtoms hok hy)
      cases hyo : y.isOr
      · have : y.isAndOr = false := by
          revert hyo hnand; cases y <;> simp [Tree.isAndOr, Tree.isOr, Tree.isAnd]
        refine ⟨e, he1, ?_⟩
        simp only [Tree.atomToks, hyo, Bool.false_eq_true, ite_false]
        exact he3 this
      · refine ⟨e, he1, ?_⟩
        simp only [Tree.atomToks, hyo, ite_true]
        have := atomOK_paren S he2
        intro m hm rest
        exact this m (by simp [parenT] at hm ⊢; omega) rest
    obtain ⟨es, hes⟩ := exists_forall₂ hatoms
    cases es with
    | nil => cases hes
    | cons e es =>
      have hch := conj_chain S x.atomToks (xs.map Tree.atomToks) e es
        (forall₂_map_left (R := fun tk e => AtomOK S (3 * tk.length) tk e)
          (f := Tree.atomToks) (Forall2.imp (fun _ _ h => h.2) hes))
      rw [← Tree.toks_and c hc x xs hx] at hch
      refine ⟨fold1 S.and e es, ?_, hch⟩
      rw [fold1_sem M S.and M.andB M.sem_and, Tree.sem_andAtoms M c x xs hx]
      obtain ⟨h1, h2⟩ := forall2_cons.mp hes
      rw [h1.1, forall₂_map_sem (fun _ _ h => h.1) h2]

/-- Every printed tree is read with its meaning. -/
theorem reads_tree : ∀ (n : Nat) (t : Tree α), t.size ≤ n → t.Ok S → ∃ e, Reads M t e
  | 0, t, h, _ => by cases t <;> simp [Tree.size] at h
  | n + 1, t, hn, hok => by
    have ih : ∀ y : Tree α, y.size < t.size → y.Ok S → ∃ e, Reads M y e :=
      fun y hy hyok => reads_tree n y (by omega) hyok
    cases t with
    | leaf tk v =>
      obtain ⟨⟨t, tk', rfl, h1, h2⟩, h⟩ := hok
      have := atomOK_leaf S h1 h2 h
      refine ⟨v, rfl, ?_, fun _ m hm rest => this m (by simp [Tree.toks] at hm ⊢; omega) rest⟩
      have := disjOK_of_conjOK S (conjOK_of_atomOK S this)
      intro m hm rest hr
      exact this m (by simp [Tree.toks] at hm ⊢; omega) rest hr
    | not u =>
      obtain ⟨hneg, huok⟩ := hok
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hneg
      obtain ⟨e, he1, he2, he3⟩ := ih u (by simp [Tree.size]) huok
      have hat : AtomOK S (3 * (Tree.not u).toks.length) (Tree.not u).toks (f e) := by
        cases hu : u.isAndOr
        · have := atomOK_not S hf (he3 hu)
          intro m hm rest
          have h' := this m (by simp [Tree.toks, hu] at hm ⊢; omega) rest
          simpa [Tree.toks, hu] using h'
        · have := atomOK_not S hf (atomOK_paren S he2)
          intro m hm rest
          have h' := this m (by simp [Tree.toks, hu, parenT] at hm ⊢; omega) rest
          simpa [Tree.toks, hu] using h'
      refine ⟨f e, ?_, ?_, fun _ => hat⟩
      · rw [M.sem_neg f hf, he1]; rfl
      · have := disjOK_of_conjOK S (conjOK_of_atomOK S hat)
        intro m hm rest hr
        exact this m (by omega) rest hr
    | and u w =>
      obtain ⟨e, he1, he2⟩ := conj_level M (.and u w) rfl hok ih (by simp [Tree.isAndOr])
      refine ⟨e, he1, ?_, by simp [Tree.isAndOr]⟩
      have := disjOK_of_conjOK S he2
      intro m hm rest hr
      exact this m (by omega) rest hr
    | or u w =>
      obtain ⟨x, xs, hx⟩ := Tree.orItems_cons (.or u w)
      have hitems : ∀ y ∈ x :: xs, ∃ e, M.sem e = y.sem M ∧
          ConjOK S (3 * y.toks.length + 1) y.toks e := by
        intro y hy
        rw [← hx] at hy
        obtain ⟨_, hlt, hyo⟩ := Tree.mem_orItems hy
        have hlt := hlt rfl
        have hyok := Tree.ok_of_mem_orItems hok hy
        refine conj_level M y hyo hyok (fun z hz hzok => ih z (by omega) hzok) fun hyao => ?_
        obtain ⟨e, he1, _, he3⟩ := ih y hlt hyok
        exact ⟨e, he1, he3 hyao⟩
      obtain ⟨es, hes⟩ := exists_forall₂ hitems
      cases es with
      | nil => cases hes
      | cons e es =>
        have hch := disj_chain S x.toks (xs.map Tree.toks) e es
          (forall₂_map_left (R := fun tk e => ConjOK S (3 * tk.length + 1) tk e)
            (f := Tree.toks) (Forall2.imp (fun _ _ h => h.2) hes))
        rw [← Tree.toks_or _ x xs hx] at hch
        refine ⟨fold1 S.or e es, ?_, hch, by simp [Tree.isAndOr]⟩
        rw [fold1_sem M S.or M.orB M.sem_or, Tree.sem_orItems M _ x xs hx]
        obtain ⟨h1, h2⟩ := forall2_cons.mp hes
        rw [h1.1, forall₂_map_sem (fun _ _ h => h.1) h2]

/-- `parseExpr` reads the printed tokens of a tree as an expression with
the tree's meaning. -/
theorem parseExpr_toks (t : Tree α) (hok : t.Ok S) :
    ∃ e, parseExpr S t.toks = some e ∧ M.sem e = t.sem M := by
  obtain ⟨e, he1, he2, _⟩ := reads_tree M t.size t (Nat.le_refl _) hok
  refine ⟨e, ?_, he1⟩
  have := he2 _ (Nat.le_refl _) [] (by simp [NotAO])
  rw [List.append_nil] at this
  simp [parseExpr, this]

end

end Hoa
end Ltl2tgba
