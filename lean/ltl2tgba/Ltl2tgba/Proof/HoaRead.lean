/-
Module: Proof — reading the printed HOA text back

`read_hoaText`: for every well-formed automaton `A`, every name, HOA
version and line layout, and with or without the `complete` and `colored`
properties, `Hoa.read` (`Spec/Hoa.lean`) reads the text `Aut.hoaText`
prints as the file with that version and name, the properties the
printer lists, and the automaton `A.reread`: `A` with every label and the
acceptance condition replaced by what the reader reads from their
printed form.  Those have the same truth values (`Label.eval_reread`,
`AccCond.holds_reread`); the reader associates chains of `&` and `|` to
the right, so they need not be equal to the printed ones.
-/

import Ltl2tgba.Proof.HoaText

namespace Ltl2tgba

/-- An edge with its label replaced by what the HOA reader reads back. -/
def Edge.reread (e : Edge) : Edge := { e with label := e.label.reread }

/-- The automaton the HOA reader reads from the printed form of `A`: its
labels and acceptance condition are replaced by what the reader reads
from their printed form. -/
def Aut.reread (A : Aut) : Aut :=
  { A with edges := A.edges.map (·.map Edge.reread), acc := A.acc.reread }

namespace Hoa

/-! ## Token classes -/

/-- The tokens of labels and acceptance conditions. -/
def ExprTok (t : Token) : Prop :=
  t = .lparen ∨ t = .rparen ∨ t = .not ∨ t = .and ∨ t = .or ∨ (∃ b, t = .bool b) ∨
    (∃ i, t = .int i) ∨ (∃ s, t = .ident s)

/-- The tokens of the leaves of a tree. -/
def Tree.leafToks {α : Type} : Tree α → List Token
  | .leaf tk _ => tk
  | .not t => t.leafToks
  | .and t u | .or t u => t.leafToks ++ u.leafToks

theorem Tree.mem_toks {α : Type} {t : Tree α} {x : Token} (h : x ∈ t.toks) :
    ExprTok x ∨ x ∈ t.leafToks := by
  induction t with
  | leaf tk v => exact Or.inr h
  | not t ih =>
    simp only [Tree.toks, List.mem_cons] at h
    rcases h with rfl | h
    · left; simp [ExprTok]
    · split at h
      · simp only [parenT, List.cons_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
          at h
        rcases h with rfl | h | rfl
        · left; simp [ExprTok]
        · exact (ih h).imp id id
        · left; simp [ExprTok]
      · exact (ih h).imp id id
  | and t u iht ihu =>
    simp only [Tree.toks, List.mem_append, List.mem_cons] at h
    have pt : ∀ (w : Tree α), (x ∈ w.toks → ExprTok x ∨ x ∈ w.leafToks) →
        x ∈ (if w.isOr then parenT w.toks else w.toks) → ExprTok x ∨ x ∈ w.leafToks := by
      intro w ihw hw
      split at hw
      · simp only [parenT, List.cons_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
          at hw
        rcases hw with rfl | hw | rfl
        · left; simp [ExprTok]
        · exact ihw hw
        · left; simp [ExprTok]
      · exact ihw hw
    rcases h with h | rfl | h
    · exact (pt t iht h).imp id (fun h => by simp [Tree.leafToks, h])
    · left; simp [ExprTok]
    · exact (pt u ihu h).imp id (fun h => by simp [Tree.leafToks, h])
  | or t u iht ihu =>
    simp only [Tree.toks, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact (iht h).imp id (fun h => by simp [Tree.leafToks, h])
    · left; simp [ExprTok]
    · exact (ihu h).imp id (fun h => by simp [Tree.leafToks, h])

theorem _root_.Ltl2tgba.Label.leaf_exprTok (a : Label) : ∀ x ∈ a.tree.leafToks, ExprTok x := by
  induction a with
  | tt | ff | ap => intro x h; simp [Label.tree, Tree.leafToks] at h; subst h; simp [ExprTok]
  | not a ih => exact ih
  | and a b iha ihb | or a b iha ihb =>
    intro x h
    simp only [Label.tree, Tree.leafToks, List.mem_append] at h
    exact h.elim (iha x) (ihb x)

theorem _root_.Ltl2tgba.AccCond.leaf_exprTok (a : AccCond) :
    ∀ x ∈ a.tree.leafToks, ExprTok x := by
  induction a with
  | t | f => intro x h; simp [AccCond.tree, Tree.leafToks] at h; subst h; simp [ExprTok]
  | inf i | fin i =>
    intro x h
    simp [AccCond.tree, Tree.leafToks, termToks] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [ExprTok]
  | and a b iha ihb | or a b iha ihb =>
    intro x h
    simp only [AccCond.tree, Tree.leafToks, List.mem_append] at h
    exact h.elim (iha x) (ihb x)

theorem _root_.Ltl2tgba.Label.exprTok (a : Label) : ∀ x ∈ a.tree.toks, ExprTok x :=
  fun _ hx => (Tree.mem_toks hx).elim id (a.leaf_exprTok _)

theorem _root_.Ltl2tgba.AccCond.exprTok (a : AccCond) : ∀ x ∈ a.tree.toks, ExprTok x :=
  fun _ hx => (Tree.mem_toks hx).elim id (a.leaf_exprTok _)

/-! ## Lists -/

theorem takeWhile_append_of {α : Type} {p : α → Bool} {xs ys : List α}
    (hx : ∀ x ∈ xs, p x = true) (hy : ∀ y ∈ ys.head?, p y = false) :
    (xs ++ ys).takeWhile p = xs := by
  induction xs with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hy; simp [hy]
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hx
    simp [hx.1, ih hx.2]

theorem dropWhile_append_of {α : Type} {p : α → Bool} {xs ys : List α}
    (hx : ∀ x ∈ xs, p x = true) (hy : ∀ y ∈ ys.head?, p y = false) :
    (xs ++ ys).dropWhile p = ys := by
  induction xs with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hy; simp [hy]
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hx
    simp [hx.1, ih hx.2]

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ (l : List α), (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x (by simp), mapM_some f g l fun y hy => h y (by simp [hy])]
    rfl

/-- Groups: tokens not satisfying `p`, then groups that start with a token
satisfying `p`, followed by tokens that do not. -/
theorem groups_flatten (p : Token → Bool) (G : List (List Token))
    (hG : ∀ g ∈ G, ∃ t args, g = t :: args ∧ p t = true ∧ ∀ x ∈ args, p x = false) :
    ∀ (pre : List Token), (∀ x ∈ pre, p x = false) → groups p (pre ++ G.flatten) = (pre, G) := by
  induction G with
  | nil =>
    intro pre hpre
    induction pre with
    | nil => rfl
    | cons x pre ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hpre
      simp only [List.flatten_nil, List.append_nil] at ih ⊢
      simp [groups, ih hpre.2, hpre.1]
  | cons g G ih =>
    intro pre hpre
    induction pre with
    | nil =>
      obtain ⟨t, args, rfl, ht, hargs⟩ := hG g (by simp)
      have := ih (fun g' hg' => hG g' (by simp [hg'])) args hargs
      simp only [List.flatten_cons, List.nil_append, List.cons_append]
      simp [groups, this, ht]
    | cons x pre ihp =>
      simp only [List.mem_cons, forall_eq_or_imp] at hpre
      have := ihp hpre.2
      simp only [List.cons_append, groups, this, hpre.1]
      rfl

theorem items_itemToks (its : List (String × List Token))
    (h : ∀ it ∈ its, ∀ x ∈ it.2, x.isHeader = false) : items (itemToks its) = some its := by
  have hg := groups_flatten Token.isHeader (its.map fun it => .header it.1 :: it.2)
    (by
      intro g hg
      simp only [List.mem_map] at hg
      obtain ⟨it, hit, rfl⟩ := hg
      exact ⟨_, _, rfl, rfl, h it hit⟩) [] (by simp)
  have : itemToks its = [] ++ (its.map fun it => .header it.1 :: it.2).flatten := by
    simp [itemToks, List.flatMap]
  rw [items, this, hg]
  simp only [List.mapM_map]
  refine (mapM_some _ id its (fun _ _ => rfl)).trans ?_
  simp

@[simp] theorem mapM_some_id {α : Type} (l : List α) : l.mapM (fun x => some x) = some l := by
  have := mapM_some (fun x => some x) id l (fun _ _ => rfl)
  simpa using this

theorem filter_false' {α : Type} (l : List α) : l.filter (fun _ => false) = [] :=
  List.filter_eq_nil_iff.mpr (by simp)

theorem filter_true' {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem option_guard (p : Prop) [Decidable p] :
    (guard p : Option Unit) = if p then some () else none := rfl

/-! ## The header -/

/-- A token that is neither a header name nor `--BODY--`, `--END--`,
`--ABORT--`. -/
def Token.plain : Token → Bool
  | .header _ | .body | .end | .abort => false
  | _ => true

theorem plain_not_header {x : Token} (h : x.plain = true) : x.isHeader = false := by
  cases x <;> first | rfl | cases h

theorem exprTok_plain {x : Token} (h : ExprTok x) : x.plain = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem nameToks_args {nts : List Token} (h : NameToks nts) :
    ∀ x ∈ nts, ∃ s, x = .ident s ∨ ∃ i, x = .int i ∨ ∃ b, x = .bool b := by
  unfold NameToks accNameOk at h
  split at h
  · rename_i s ps
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨s, Or.inl rfl⟩
    · have := List.all_eq_true.mp h x hx
      split at this
      · rename_i s'; exact ⟨s', Or.inl rfl⟩
      · rename_i i; exact ⟨"", Or.inr ⟨i, Or.inl rfl⟩⟩
      · rename_i b; exact ⟨"", Or.inr ⟨0, Or.inr ⟨b, rfl⟩⟩⟩
      · cases this
  · cases h

/-- What the header of the printed text says. -/
def printedHeader (A : Aut) (name : String) (v11 complete colored : Bool) : Header :=
  { version := if v11 then "v1.1" else "v1", name := some name, numStates := A.numStates,
    start := A.start, aps := A.aps, numSets := A.numSets, acc := A.acc.reread,
    properties := (printedProps A complete colored).flatMap propWords }

theorem hdrItems_args (A : Aut) (name : String) (v11 : Bool) (accItems : List (String × List Token))
    (chunks : List (List String))
    (hacc : accItems = [] ∨ ∃ nts, accItems = [("acc-name", nts)] ∧ NameToks nts) :
    ∀ it ∈ hdrItems A name v11 accItems chunks, ∀ x ∈ it.2, x.plain = true := by
  intro it hit x hx
  simp only [hdrItems, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_map] at hit
  rcases hit with ((((rfl | rfl | rfl | rfl | rfl) | hit) | rfl) | ⟨c, _, rfl⟩)
  · simp at hx; subst hx; rfl
  · simp at hx; subst hx; rfl
  · simp at hx; subst hx; rfl
  · simp at hx; subst hx; rfl
  · simp at hx
    rcases hx with rfl | ⟨_, _, rfl⟩ <;> rfl
  · rcases hacc with rfl | ⟨nts, rfl, hn⟩
    · simp at hit
    · simp at hit; subst hit
      obtain ⟨s, h | ⟨i, h | ⟨b, h⟩⟩⟩ := nameToks_args hn x hx <;> (subst h; rfl)
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact exprTok_plain (A.acc.exprTok x hx)
  · simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, _, _, _, rfl⟩ := hx
    rfl

theorem parseHeader_hdr (A : Aut) (name : String) (v11 complete colored : Bool)
    (accItems : List (String × List Token)) (chunks : List (List String))
    (hacc : accItems = [] ∨ ∃ nts, accItems = [("acc-name", nts)] ∧ NameToks nts)
    (hch : chunks.flatten = printedProps A complete colored) :
    parseHeader (itemToks (hdrItems A name v11 accItems chunks)) =
      some (printedHeader A name v11 complete colored) := by
  rw [parseHeader, items_itemToks _ fun it hit x hx =>
    plain_not_header (hdrItems_args A name v11 accItems chunks hacc it hit x hx)]
  have hL : List.flatMap (fun x => x.snd) (List.map (fun c => ("properties",
      List.flatMap (fun p => List.map Token.ident (propWords p)) c)) chunks) =
      ((printedProps A complete colored).flatMap propWords).map Token.ident := by
    rw [← hch]
    clear hch hacc
    induction chunks with
    | nil => rfl
    | cons c cs ih => simp [List.flatMap_cons, List.map_flatMap, List.flatMap_append, ih]
  rcases hacc with rfl | ⟨nts, rfl, hn⟩
  · simp [hdrItems, theItem, theInt, itemOk, known, AccCond.parse_toks, printedHeader,
      List.filter_map, Function.comp_def, List.mapM_map, option_guard, filter_false',
      filter_true', hL]
  · simp [hdrItems, theItem, theInt, itemOk, known, AccCond.parse_toks, printedHeader,
      List.filter_map, Function.comp_def, List.mapM_map, option_guard, filter_false',
      filter_true', hL, show accNameOk nts = true from hn]

/-! ## The body -/

theorem accSig_marksToks (ms : List Nat) : accSig (marksToks ms) = some ms := by
  cases ms with
  | nil => rfl
  | cons m ms =>
    simp [marksToks, accSig, List.mapM_map, Function.comp_def]

theorem marksToks_mem {ms : List Nat} {x : Token} (h : x ∈ marksToks ms) :
    x = .lbrace ∨ x = .rbrace ∨ ∃ i, x = .int i := by
  unfold marksToks at h
  split at h
  · simp at h
  · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_nil_iff, or_false] at h
    rcases h with h | ⟨i, _, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨i, h.symm⟩)
    · exact Or.inr (Or.inl h)

theorem edge_edgeToks (e : Edge) : edge (edgeToks e) = some e.reread := by
  have hx : ∀ x ∈ e.label.tree.toks, (x != Token.rbrack) = true := by
    intro x hx
    rcases e.label.exprTok x hx with rfl | rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rfl
  have hy : ∀ y ∈ (Token.rbrack :: Token.int e.dst :: marksToks e.marks).head?,
      (y != Token.rbrack) = false := by simp
  unfold edge edgeToks
  simp only [List.cons_append]
  rw [dropWhile_append_of hx hy, takeWhile_append_of hx hy]
  split
  · rename_i d sig heq
    cases heq
    rw [Label.parse_toks, accSig_marksToks]; rfl
  · rename_i hne; exact absurd rfl (hne _ _)

theorem stateItem_stateArgs (A : Aut) (q : Nat) :
    stateItem (stateArgs A q) = some (q, A.marksOf q, (A.out q).map Edge.reread) := by
  have hpre : ∀ x ∈ Token.int q :: marksToks (A.marksOf q), (x == Token.lbrack) = false := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · rcases marksToks_mem hx with rfl | rfl | ⟨_, rfl⟩ <;> rfl
  have hG : ∀ g ∈ (A.out q).map edgeToks, ∃ t args, g = t :: args ∧ (t == Token.lbrack) = true ∧
      ∀ x ∈ args, (x == Token.lbrack) = false := by
    intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨e, _, rfl⟩ := hg
    refine ⟨.lbrack, e.label.tree.toks ++ .rbrack :: .int e.dst :: marksToks e.marks, rfl, rfl, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | rfl | hx
    · rcases e.label.exprTok x hx with rfl | rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, rfl⟩ <;> rfl
    · rfl
    · rfl
    · rcases marksToks_mem hx with rfl | rfl | ⟨_, rfl⟩ <;> rfl
  have hgr := groups_flatten (· == Token.lbrack) _ hG _ hpre
  have heq : stateArgs A q = (Token.int q :: marksToks (A.marksOf q)) ++
      ((A.out q).map edgeToks).flatten := by
    simp [stateArgs, List.flatMap]
  rw [stateItem, heq, hgr]
  dsimp only
  have hm : marksToks (A.marksOf q) = [] ∨ ∃ r, marksToks (A.marksOf q) = .lbrace :: r := by
    unfold marksToks; split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  have hacc := accSig_marksToks (A.marksOf q)
  rcases hm with hm | ⟨r, hm⟩ <;> rw [hm] at hacc ⊢ <;> dsimp only <;> rw [hacc] <;>
    simp only [Option.bind_eq_bind] <;>
    rw [List.mapM_map, mapM_some (edge ∘ edgeToks) Edge.reread _ (fun e _ => edge_edgeToks e)] <;>
    rfl

/-- The states the reader reads from the printed body. -/
def printedStates (A : Aut) : List (Nat × List Nat × List Edge) :=
  (List.range A.numStates).map fun q => (q, A.marksOf q, (A.out q).map Edge.reread)

theorem bodyItems_eq (A : Aut) :
    bodyToks A = itemToks ((List.range A.numStates).map fun q => ("State", stateArgs A q)) := by
  simp [bodyToks, itemToks, List.flatMap_map]

theorem bodyItems_plain (A : Aut) : ∀ it ∈ (List.range A.numStates).map (fun q => ("State", stateArgs A q)),
    ∀ x ∈ it.2, x.plain = true := by
  intro it hit x hx
  simp only [List.mem_map] at hit
  obtain ⟨q, _, rfl⟩ := hit
  simp only [stateArgs, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap] at hx
  rcases hx with rfl | hx | ⟨e, _, hx⟩
  · rfl
  · rcases marksToks_mem hx with rfl | rfl | ⟨_, rfl⟩ <;> rfl
  · simp only [edgeToks, List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | rfl | rfl | hx
    · rfl
    · exact exprTok_plain (e.label.exprTok x hx)
    · rfl
    · rfl
    · rcases marksToks_mem hx with rfl | rfl | ⟨_, rfl⟩ <;> rfl

theorem parseBody_bodyToks (A : Aut) : parseBody (bodyToks A) = some (printedStates A) := by
  have heq := bodyItems_eq A
  have hargs : ∀ it ∈ (List.range A.numStates).map (fun q => ("State", stateArgs A q)),
      ∀ x ∈ it.2, x.isHeader = false :=
    fun it hit x hx => plain_not_header (bodyItems_plain A it hit x hx)
  rw [parseBody, heq, items_itemToks _ hargs]
  simp only [Option.bind_eq_bind, Option.bind_some, option_guard, List.all_map,
    Function.comp_def]
  have hall : ((List.range A.numStates).all fun _ => "State" == "State") = true := by simp
  rw [hall]
  simp only [↓reduceIte, Option.bind_some]
  rw [List.mapM_map]
  exact (mapM_some _ _ _ (fun q _ => stateItem_stateArgs A q)).trans rfl

/-! ## The automaton -/

theorem find?_range {q n : Nat} (h : q < n) : (List.range n).find? (fun i => i == q) = some q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    by_cases hq : q < n
    · rw [ih hq]; rfl
    · have hqn : q = n := by omega
      subst hqn
      have : (List.range q).find? (fun i => i == q) = none := by
        rw [List.find?_eq_none]
        intro x hx
        simp only [List.mem_range] at hx
        simp; omega
      rw [this]; simp

theorem find?_printedStates (A : Aut) {q : Nat} (h : q < A.numStates) :
    (printedStates A).find? (·.1 == q) = some (q, A.marksOf q, (A.out q).map Edge.reread) := by
  simp only [printedStates, List.find?_map]
  have : ((fun x : Nat × List Nat × List Edge => x.1 == q) ∘
      fun q => (q, A.marksOf q, (A.out q).map Edge.reread)) = fun i => i == q := rfl
  rw [this, find?_range h]
  rfl

theorem map_range_getD {β : Type} (l : List β) (d : β) :
    (List.range l.length).map (fun q => l.getD q d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem toAut_printed (A : Aut) (hA : A.WellFormed) (name : String) (v11 complete colored : Bool) :
    toAut (printedHeader A name v11 complete colored) (printedStates A) = A.reread := by
  have hsb : ((printedProps A complete colored).flatMap propWords).contains "state-acc" =
      A.stateBased := by
    unfold printedProps
    generalize A.stateBased = a
    generalize A.isDetB = d
    cases a <;> cases d <;> cases complete <;> cases colored <;> decide
  have hedges : (List.range A.numStates).map (fun q =>
      (((printedStates A).find? (·.1 == q)).map (·.2.2)).getD []) =
      A.edges.map (·.map Edge.reread) := by
    have : ∀ q ∈ List.range A.numStates, (((printedStates A).find? (·.1 == q)).map (·.2.2)).getD [] =
        (A.out q).map Edge.reread := by
      intro q hq
      rw [find?_printedStates A (List.mem_range.mp hq)]; rfl
    rw [List.map_congr_left this]
    conv => rhs; rw [← map_range_getD A.edges []]
    rw [List.map_map]; rfl
  have hmarks : (List.range A.numStates).map (fun q =>
      (((printedStates A).find? (·.1 == q)).map (·.2.1)).getD []) = A.stateMarks := by
    have : ∀ q ∈ List.range A.numStates, (((printedStates A).find? (·.1 == q)).map (·.2.1)).getD [] =
        A.marksOf q := by
      intro q hq
      rw [find?_printedStates A (List.mem_range.mp hq)]; rfl
    rw [List.map_congr_left this]
    conv => rhs; rw [← map_range_getD A.stateMarks []]
    rw [hA.2.1]
    rfl
  simp only [toAut, printedHeader, Aut.reread]
  rw [hedges, hmarks, hsb]

theorem boundsOk_reread (A : Aut) (hA : A.WellFormed) : boundsOk A.reread = true := by
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := hA
  have hn : A.reread.numStates = A.numStates := by simp [Aut.reread, Aut.numStates]
  simp only [boundsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hn]; exact h1
  · intro es hes e he
    simp only [Aut.reread, List.mem_map] at hes
    obtain ⟨es₀, hes₀, rfl⟩ := hes
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp hes₀
    have hout : e₀ ∈ A.out q := by
      simp only [Aut.out, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, hqe,
        Option.getD_some]
      exact he₀
    obtain ⟨hd, hm, _⟩ := h3 q hq e₀ hout
    refine ⟨?_, ?_⟩
    · rw [hn]; exact hd
    · intro m hmem; simpa [Aut.reread, Edge.reread] using hm m hmem
  · intro ms hms m hm
    simp only [Aut.reread] at hms
    obtain ⟨q, hq, hqm⟩ := List.mem_iff_getElem.mp hms
    have hq' : q < A.numStates := h2 ▸ hq
    have : m ∈ A.marksOf q := by
      simp only [Aut.marksOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, hqm,
        Option.getD_some]
      exact hm
    simpa [Aut.reread] using h4 q hq' m this
  · intro i hi
    simpa [Aut.reread] using A.acc.sets_reread A.numSets h6 i hi

/-! ## The whole text -/

theorem itemToks_mem {its : List (String × List Token)} (h : ∀ it ∈ its, ∀ x ∈ it.2, x.plain = true)
    {x : Token} (hx : x ∈ itemToks its) : x ≠ .body ∧ x ≠ .end ∧ x ≠ .abort := by
  simp only [itemToks, List.mem_flatMap, List.mem_cons] at hx
  obtain ⟨it, hit, rfl | hx⟩ := hx
  · simp
  · have := h it hit x hx
    refine ⟨?_, ?_, ?_⟩ <;> (intro h'; subst h'; cases this)

/-- `Hoa.read` reads the printed text of a well-formed automaton as the
file with the printed version, name and properties, and the automaton
`A.reread`. -/
theorem read_hoaText (A : Aut) (hA : A.WellFormed) (name : String)
    (v11 complete oneLine colored : Bool) :
    read (A.hoaText name v11 complete oneLine colored) =
      some { version := if v11 then "v1.1" else "v1", name := some name,
             properties := (printedProps A complete colored).flatMap propWords,
             aut := A.reread } := by
  obtain ⟨accItems, chunks, hacc, hch, hlex⟩ := lex_hoaText A name v11 complete oneLine colored
  rw [read, hlex]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hh := fun x hx => itemToks_mem (hdrItems_args A name v11 accItems chunks hacc) (x := x) hx
  have hb := fun x hx => itemToks_mem (bodyItems_plain A) (x := x) hx
  rw [← bodyItems_eq] at hb
  generalize hH : itemToks (hdrItems A name v11 accItems chunks) = H at hh
  have hts : H ++ Token.body :: bodyToks A ++ [Token.end] =
      H ++ Token.body :: (bodyToks A ++ [Token.end]) := by simp
  have hab : (H ++ Token.body :: bodyToks A ++ [Token.end]).contains .abort = false := by
    cases hc : (H ++ Token.body :: bodyToks A ++ [Token.end]).contains .abort
    · rfl
    · exfalso
      have := List.contains_iff_mem.mp hc
      rw [hts] at this
      simp only [List.mem_append, List.mem_cons] at this
      rcases this with h | h | h | h | h <;>
        first | exact (hh _ h).2.2 rfl | exact (hb _ h).2.2 rfl | cases h
  have hd1 : (H ++ Token.body :: (bodyToks A ++ [Token.end])).dropWhile (· != Token.body) =
      Token.body :: (bodyToks A ++ [Token.end]) :=
    dropWhile_append_of (fun x hx => by simpa using (hh x hx).1) (by simp)
  have ht1 : (H ++ Token.body :: (bodyToks A ++ [Token.end])).takeWhile (· != Token.body) = H :=
    takeWhile_append_of (fun x hx => by simpa using (hh x hx).1) (by simp)
  have hd2 : (bodyToks A ++ [Token.end]).dropWhile (· != Token.end) = [Token.end] :=
    dropWhile_append_of (fun x hx => by simpa using (hb x hx).2.1) (by simp)
  have ht2 : (bodyToks A ++ [Token.end]).takeWhile (· != Token.end) = bodyToks A :=
    takeWhile_append_of (fun x hx => by simpa using (hb x hx).2.1) (by simp)
  have hhdr : parseHeader H = some (printedHeader A name v11 complete colored) := by
    rw [← hH]; exact parseHeader_hdr A name v11 complete colored accItems chunks hacc hch
  have hall : (printedStates A).all (·.1 < (printedHeader A name v11 complete colored).numStates) =
      true := by
    simp only [printedStates, printedHeader, List.all_map, Function.comp_def, List.all_eq_true,
      List.mem_range]
    exact fun _ h => decide_eq_true h
  have hnd : ((printedStates A).map (·.1)).Nodup := by
    have : (printedStates A).map (·.1) = List.range A.numStates := by
      simp [printedStates, Function.comp_def]
    rw [this]; exact List.nodup_range
  rw [parse, hab, hts, hd1, ht1]
  simp only [Bool.not_false, option_guard, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
  rw [hd2, ht2, hhdr, parseBody_bodyToks]
  simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, hall, hnd,
    toAut_printed A hA name v11 complete colored, boundsOk_reread A hA]
  rfl

end Hoa
end Ltl2tgba
