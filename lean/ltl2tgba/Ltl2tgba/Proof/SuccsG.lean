/-
Module: Proofs — the generic successor computation

`Impl/SuccsG.lean` computes `succsRaw` step by step with labels in any
representation.  A `LabelOk` instance says what a representation
guarantees: an invariant `Inv` of the state, a progress relation `Step`
between states, a weak validity `W` of labels that the operations keep
whatever the labels stand for, and a relation `R` between labels and the
trees they stand for, which the operations respect.  Decisions on labels
(`isFF`) and the final conversion (`toBdd`) are only exact in `Good`
states, and goodness of a later state implies goodness of every earlier
one.

Each function of `Impl/SuccsG.lean` is proved to keep `Inv`, to make
progress and to produce weakly valid labels for any input, and, when the
final state is good and the inputs stand for the arguments of the `Bdd`
function, to produce labels that stand for its result, with the same
obligation sets in the same order.  `hsuccsRaw_eq` concludes that
`hsuccsRaw` equals `succsRaw` when its final state is good.
-/

import Ltl2tgba.Impl.SuccsG
import Ltl2tgba.Proof.Succs

namespace Ltl2tgba

/-- What a label representation guarantees. -/
class LabelOk (S : Type) (L : outParam Type) [LabelAlg S L] where
  Inv : S → Prop
  Good : S → Prop
  Step : S → S → Prop
  W : S → L → Prop
  R : S → L → Bdd → Prop
  step_refl : ∀ s, Step s s
  step_trans : ∀ {s1 s2 s3}, Step s1 s2 → Step s2 s3 → Step s1 s3
  W_mono : ∀ {s s' l}, Step s s' → W s l → W s' l
  R_mono : ∀ {s s' l t}, Step s s' → R s l t → R s' l t
  good_back : ∀ {s s'}, Step s s' → Good s' → Good s
  R_W : ∀ {s l t}, R s l t → W s l
  tt_W : ∀ {s}, Inv s → W s (LabelAlg.tt (S := S))
  tt_R : ∀ {s}, Inv s → R s (LabelAlg.tt (S := S)) .tt
  ff_W : ∀ {s}, Inv s → W s (LabelAlg.ff (S := S))
  ff_R : ∀ {s}, Inv s → R s (LabelAlg.ff (S := S)) .ff
  and_W : ∀ {s x y}, Inv s → W s x → W s y →
    Inv (LabelAlg.and s x y).2 ∧ Step s (LabelAlg.and s x y).2 ∧
      W (LabelAlg.and s x y).2 (LabelAlg.and s x y).1
  and_R : ∀ {s x y tx ty}, Inv s → R s x tx → R s y ty →
    R (LabelAlg.and s x y).2 (LabelAlg.and s x y).1 (tx.and ty)
  or_W : ∀ {s x y}, Inv s → W s x → W s y →
    Inv (LabelAlg.or s x y).2 ∧ Step s (LabelAlg.or s x y).2 ∧
      W (LabelAlg.or s x y).2 (LabelAlg.or s x y).1
  or_R : ∀ {s x y tx ty}, Inv s → R s x tx → R s y ty →
    R (LabelAlg.or s x y).2 (LabelAlg.or s x y).1 (tx.or ty)
  andNot_W : ∀ {s x y}, Inv s → W s x → W s y →
    Inv (LabelAlg.andNot s x y).2 ∧ Step s (LabelAlg.andNot s x y).2 ∧
      W (LabelAlg.andNot s x y).2 (LabelAlg.andNot s x y).1
  andNot_R : ∀ {s x y tx ty}, Inv s → R s x tx → R s y ty →
    R (LabelAlg.andNot s x y).2 (LabelAlg.andNot s x y).1 (tx.andNot ty)
  ofBdd_W : ∀ {s b}, Inv s →
    Inv (LabelAlg.ofBdd s b).2 ∧ Step s (LabelAlg.ofBdd s b).2 ∧
      W (LabelAlg.ofBdd s b).2 (LabelAlg.ofBdd s b).1
  ofBdd_R : ∀ {s b}, Inv s → R (LabelAlg.ofBdd s b).2 (LabelAlg.ofBdd s b).1 b
  check_W : ∀ {s l}, Inv s → Inv (LabelAlg.check s l) ∧ Step s (LabelAlg.check s l)
  isFF_R : ∀ {s l t}, Inv s → Good s → R s l t → (LabelAlg.isFF (S := S) l = true ↔ t = .ff)
  toBdd_R : ∀ {s l t}, Inv s → Good s → R s l t → LabelAlg.toBdd s l = t

section Generic

variable {S L : Type} [LabelAlg S L] [LabelOk S L]

open LabelOk

/-- A choice stands for an `IChoice`. -/
def CR (s : S) (h : HChoice L) (i : IChoice) : Prop :=
  R s h.label i.label ∧ h.next = i.next ∧ h.pending = i.pending

/-- The choices of a list stand for those of another, in order. -/
inductive LR (s : S) : List (HChoice L) → List IChoice → Prop
  | nil : LR s [] []
  | cons {h i hs is} : CR s h i → LR s hs is → LR s (h :: hs) (i :: is)

/-- Every label of a list is weakly valid. -/
def AllW (s : S) (l : List (HChoice L)) : Prop := ∀ c, c ∈ l → W s c.label

theorem CR.mono {s s' : S} {h : HChoice L} {i : IChoice} (hs : Step s s') (hc : CR s h i) :
    CR s' h i := ⟨R_mono hs hc.1, hc.2⟩

theorem LR.mono {s s' : S} (hs : Step s s') :
    ∀ {hs' : List (HChoice L)} {is : List IChoice}, LR s hs' is → LR s' hs' is
  | _, _, .nil => .nil
  | _, _, .cons hc hl => .cons (hc.mono hs) (hl.mono hs)

theorem LR.append {s : S} : ∀ {h1 : List (HChoice L)} {i1 h2 i2}, LR s h1 i1 → LR s h2 i2 →
    LR s (h1 ++ h2) (i1 ++ i2)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hc hl, h => .cons hc (hl.append h)

theorem LR.length_eq {s : S} : ∀ {hs : List (HChoice L)} {is : List IChoice}, LR s hs is →
    hs.length = is.length
  | _, _, .nil => rfl
  | _, _, .cons _ hl => by simp [hl.length_eq]

theorem AllW.mono {s s' : S} (hs : Step s s') {l : List (HChoice L)} (h : AllW s l) :
    AllW s' l := fun c hc => W_mono hs (h c hc)

theorem AllW.nil (s : S) : AllW s ([] : List (HChoice L)) := fun _ h => absurd h List.not_mem_nil

theorem AllW.cons {s : S} {c : HChoice L} {l : List (HChoice L)} (hc : W s c.label)
    (hl : AllW s l) : AllW s (c :: l) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hc
  · exact hl d hd

theorem AllW.tail {s : S} {c : HChoice L} {l : List (HChoice L)} (h : AllW s (c :: l)) :
    AllW s l := fun d hd => h d (List.mem_cons_of_mem _ hd)

theorem AllW.head {s : S} {c : HChoice L} {l : List (HChoice L)} (h : AllW s (c :: l)) :
    W s c.label := h c (List.mem_cons_self ..)

theorem AllW.append {s : S} {l1 l2 : List (HChoice L)} (h1 : AllW s l1) (h2 : AllW s l2) :
    AllW s (l1 ++ l2) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h1 c hc
  · exact h2 c hc

theorem good_mid {s1 s2 : S} (h : Step s1 s2) (hg : Good s2) : Good s1 := good_back h hg

/-! ## Meets and products -/

theorem conj_W {s : S} (hI : Inv s) {c d : HChoice L} (hc : W s c.label) (hd : W s d.label) :
    Inv (c.conj s d).2 ∧ Step s (c.conj s d).2 ∧ W (c.conj s d).2 (c.conj s d).1.label := by
  obtain ⟨h1, h2, h3⟩ := and_W hI hc hd
  obtain ⟨h4, h5⟩ := check_W (l := (LabelAlg.and s c.label d.label).1) h1
  exact ⟨h4, step_trans h2 h5, W_mono h5 h3⟩

theorem conj_R {s : S} (hI : Inv s) {c d : HChoice L} {ci di : IChoice} (hc : CR s c ci)
    (hd : CR s d di) : CR (c.conj s d).2 (c.conj s d).1 (ci.conj di) := by
  obtain ⟨h1, _, _⟩ := and_W (s := s) (x := c.label) (y := d.label) hI (R_W hc.1) (R_W hd.1)
  refine ⟨?_, ?_, ?_⟩
  · have := and_R hI hc.1 hd.1
    exact R_mono (check_W (l := (LabelAlg.and s c.label d.label).1) h1).2 this
  · show c.next.union d.next = ci.next.union di.next
    rw [hc.2.1, hd.2.1]
  · show c.pending.union d.pending = ci.pending.union di.pending
    rw [hc.2.2, hd.2.2]

omit [LabelOk S L] in
theorem hconjRow_cons (c : HChoice L) (s : S) (d : HChoice L) (ds : List (HChoice L)) :
    hconjRow c s (d :: ds) =
      ((if LabelAlg.isFF (S := S) (c.conj s d).1.label then (hconjRow c (c.conj s d).2 ds).1
        else (c.conj s d).1 :: (hconjRow c (c.conj s d).2 ds).1),
        (hconjRow c (c.conj s d).2 ds).2) := by
  simp only [hconjRow]

theorem hconjRow_spec (c : HChoice L) (ci : IChoice) :
    ∀ (l : List (HChoice L)) (li : List IChoice) (s : S), Inv s → W s c.label → AllW s l →
      Inv (hconjRow c s l).2 ∧ Step s (hconjRow c s l).2 ∧
      AllW (hconjRow c s l).2 (hconjRow c s l).1 ∧
      (Good (hconjRow c s l).2 → CR s c ci → LR s l li →
        LR (hconjRow c s l).2 (hconjRow c s l).1 ((li.map ci.conj).filter fun d => d.label ≠ .ff))
  | [], li, s, hI, _, _ => by
      refine ⟨hI, step_refl s, AllW.nil s, fun _ _ hl => ?_⟩
      cases hl; exact .nil
  | d :: ds, li, s, hI, hc, hl => by
      obtain ⟨h1, h2, h3⟩ := conj_W hI hc hl.head
      obtain ⟨i1, i2, i3, i4⟩ := hconjRow_spec c ci ds li.tail _ h1 (W_mono h2 hc) (hl.tail.mono h2)
      rw [hconjRow_cons]
      refine ⟨i1, step_trans h2 i2, ?_, fun hg hcr hlr => ?_⟩
      · split
        · exact i3
        · exact AllW.cons (W_mono i2 h3) i3
      · cases hlr with
        | cons hd hds =>
          rename_i di dis
          have he := conj_R hI hcr hd
          have hff := isFF_R h1 (good_back i2 hg) he.1
          have ih := i4 hg (hcr.mono h2) (hds.mono h2)
          simp only [List.tail_cons] at ih
          simp only [List.map_cons, List.filter_cons]
          by_cases hf : (ci.conj di).label = .ff
          · have : LabelAlg.isFF (S := S) (c.conj s d).1.label = true := hff.mpr hf
            simp only [this, ↓reduceIte, hf, ne_eq, not_true_eq_false, decide_false]
            exact ih
          · have : LabelAlg.isFF (S := S) (c.conj s d).1.label = false := by
              cases h : LabelAlg.isFF (S := S) (c.conj s d).1.label
              · rfl
              · exact absurd (hff.mp h) hf
            simp only [this, Bool.false_eq_true, ↓reduceIte, hf, ne_eq, not_false_eq_true,
              decide_true]
            exact .cons (he.mono i2) ih

omit [LabelOk S L] in
theorem hiproduct_cons (l2 : List (HChoice L)) (s : S) (c : HChoice L) (cs : List (HChoice L)) :
    hiproduct l2 s (c :: cs) =
      ((hconjRow c s l2).1 ++ (hiproduct l2 (hconjRow c s l2).2 cs).1,
        (hiproduct l2 (hconjRow c s l2).2 cs).2) := by
  simp only [hiproduct]

theorem iproduct_cons (c : IChoice) (cs l2 : List IChoice) :
    iproduct (c :: cs) l2 = ((l2.map c.conj).filter fun d => d.label ≠ .ff) ++ iproduct cs l2 := by
  simp [iproduct, List.flatMap_cons]

theorem hiproduct_spec (l2 : List (HChoice L)) (li2 : List IChoice) :
    ∀ (l1 : List (HChoice L)) (li1 : List IChoice) (s : S), Inv s → AllW s l2 → AllW s l1 →
      Inv (hiproduct l2 s l1).2 ∧ Step s (hiproduct l2 s l1).2 ∧
      AllW (hiproduct l2 s l1).2 (hiproduct l2 s l1).1 ∧
      (Good (hiproduct l2 s l1).2 → LR s l2 li2 → LR s l1 li1 →
        LR (hiproduct l2 s l1).2 (hiproduct l2 s l1).1 (iproduct li1 li2))
  | [], li1, s, hI, _, _ => by
      refine ⟨hI, step_refl s, AllW.nil s, fun _ _ hl => ?_⟩
      cases hl; exact .nil
  | c :: cs, li1, s, hI, hw2, hw1 => by
      obtain ⟨h1, h2, h3, h4⟩ := hconjRow_spec c (li1.headD default) l2 li2 s hI hw1.head hw2
      obtain ⟨i1, i2, i3, i4⟩ := hiproduct_spec l2 li2 cs li1.tail _ h1 (hw2.mono h2)
        (hw1.tail.mono h2)
      rw [hiproduct_cons]
      refine ⟨i1, step_trans h2 i2, AllW.append (h3.mono i2) i3, fun hg hl2 hl1 => ?_⟩
      cases hl1 with
      | cons hc hcs =>
        rename_i ci cis
        rw [iproduct_cons]
        exact LR.append ((h4 (good_back i2 hg) hc hl2).mono i2)
          (i4 hg (hl2.mono h2) (hcs.mono h2))

omit [LabelOk S L] in
theorem hcconjRow_cons (ctx : L) (c : HChoice L) (s : S) (d : HChoice L) (ds : List (HChoice L)) :
    hcconjRow ctx c s (d :: ds) =
      let e := c.conj s d
      let t := LabelAlg.and e.2 e.1.label ctx
      ((if LabelAlg.isFF (S := S) t.1 then (hcconjRow ctx c t.2 ds).1
        else e.1 :: (hcconjRow ctx c t.2 ds).1), (hcconjRow ctx c t.2 ds).2) := by
  simp only [hcconjRow]

/-- The filter of `cproduct` and `restrict`. -/
def ctxOk (ctx : Bdd) (d : IChoice) : Bool := d.label.and ctx ≠ .ff

theorem hcconjRow_spec (ctx : L) (ctxt : Bdd) (c : HChoice L) (ci : IChoice) :
    ∀ (l : List (HChoice L)) (li : List IChoice) (s : S), Inv s → W s ctx → W s c.label →
      AllW s l →
      Inv (hcconjRow ctx c s l).2 ∧ Step s (hcconjRow ctx c s l).2 ∧
      AllW (hcconjRow ctx c s l).2 (hcconjRow ctx c s l).1 ∧
      (Good (hcconjRow ctx c s l).2 → R s ctx ctxt → CR s c ci → LR s l li →
        LR (hcconjRow ctx c s l).2 (hcconjRow ctx c s l).1 ((li.map ci.conj).filter (ctxOk ctxt)))
  | [], li, s, hI, _, _, _ => by
      refine ⟨hI, step_refl s, AllW.nil s, fun _ _ _ hl => ?_⟩
      cases hl; exact .nil
  | d :: ds, li, s, hI, hx, hc, hl => by
      obtain ⟨h1, h2, h3⟩ := conj_W hI hc hl.head
      obtain ⟨j1, j2, j3⟩ := and_W h1 h3 (W_mono h2 hx)
      obtain ⟨i1, i2, i3, i4⟩ := hcconjRow_spec ctx ctxt c ci ds li.tail _ j1
        (W_mono (step_trans h2 j2) hx) (W_mono (step_trans h2 j2) hc)
        (hl.tail.mono (step_trans h2 j2))
      rw [hcconjRow_cons]
      refine ⟨i1, step_trans h2 (step_trans j2 i2), ?_, fun hg hctx hcr hlr => ?_⟩
      · dsimp only
        split
        · exact i3
        · exact AllW.cons (W_mono (step_trans j2 i2) h3) i3
      · cases hlr with
        | cons hd hds =>
          rename_i di dis
          have he := conj_R hI hcr hd
          have ht := and_R h1 he.1 (R_mono h2 hctx)
          have hff := isFF_R j1 (good_back i2 hg) ht
          have st := step_trans h2 j2
          have ih := i4 hg (R_mono st hctx) (hcr.mono st) (hds.mono st)
          simp only [List.tail_cons] at ih
          simp only [List.map_cons, List.filter_cons]
          by_cases hf : (ci.conj di).label.and ctxt = .ff
          · have : LabelAlg.isFF (S := S) (LabelAlg.and (c.conj s d).2 (c.conj s d).1.label ctx).1
                = true := hff.mpr hf
            simp only [this, ↓reduceIte, ctxOk, hf, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true]
            exact ih
          · have : LabelAlg.isFF (S := S) (LabelAlg.and (c.conj s d).2 (c.conj s d).1.label ctx).1
                = false := by
              cases h : LabelAlg.isFF (S := S)
                  (LabelAlg.and (c.conj s d).2 (c.conj s d).1.label ctx).1
              · rfl
              · exact absurd (hff.mp h) hf
            simp only [this, Bool.false_eq_true, ↓reduceIte, ctxOk, hf, ne_eq, not_false_eq_true,
              decide_true]
            exact .cons (he.mono (step_trans j2 i2)) ih

omit [LabelOk S L] in
theorem hcproduct_cons (ctx : L) (l2 : List (HChoice L)) (s : S) (c : HChoice L)
    (cs : List (HChoice L)) :
    hcproduct ctx l2 s (c :: cs) =
      ((hcconjRow ctx c s l2).1 ++ (hcproduct ctx l2 (hcconjRow ctx c s l2).2 cs).1,
        (hcproduct ctx l2 (hcconjRow ctx c s l2).2 cs).2) := by
  simp only [hcproduct]

theorem cproduct_cons (ctx : Bdd) (c : IChoice) (cs l2 : List IChoice) :
    cproduct ctx (c :: cs) l2 = ((l2.map c.conj).filter (ctxOk ctx)) ++ cproduct ctx cs l2 := by
  simp only [cproduct, List.flatMap_cons]; rfl

theorem hcproduct_spec (ctx : L) (ctxt : Bdd) (l2 : List (HChoice L)) (li2 : List IChoice) :
    ∀ (l1 : List (HChoice L)) (li1 : List IChoice) (s : S), Inv s → W s ctx → AllW s l2 →
      AllW s l1 →
      Inv (hcproduct ctx l2 s l1).2 ∧ Step s (hcproduct ctx l2 s l1).2 ∧
      AllW (hcproduct ctx l2 s l1).2 (hcproduct ctx l2 s l1).1 ∧
      (Good (hcproduct ctx l2 s l1).2 → R s ctx ctxt → LR s l2 li2 → LR s l1 li1 →
        LR (hcproduct ctx l2 s l1).2 (hcproduct ctx l2 s l1).1 (cproduct ctxt li1 li2))
  | [], li1, s, hI, _, _, _ => by
      refine ⟨hI, step_refl s, AllW.nil s, fun _ _ _ hl => ?_⟩
      cases hl; exact .nil
  | c :: cs, li1, s, hI, hx, hw2, hw1 => by
      obtain ⟨h1, h2, h3, h4⟩ :=
        hcconjRow_spec ctx ctxt c (li1.headD default) l2 li2 s hI hx hw1.head hw2
      obtain ⟨i1, i2, i3, i4⟩ := hcproduct_spec ctx ctxt l2 li2 cs li1.tail _ h1 (W_mono h2 hx)
        (hw2.mono h2) (hw1.tail.mono h2)
      rw [hcproduct_cons]
      refine ⟨i1, step_trans h2 i2, AllW.append (h3.mono i2) i3, fun hg hctx hl2 hl1 => ?_⟩
      cases hl1 with
      | cons hc hcs =>
        rw [cproduct_cons]
        exact LR.append ((h4 (good_back i2 hg) hctx hc hl2).mono i2)
          (i4 hg (R_mono h2 hctx) (hl2.mono h2) (hcs.mono h2))

omit [LabelOk S L] in
theorem hrestrict_cons (ctx : L) (s : S) (c : HChoice L) (cs : List (HChoice L)) :
    hrestrict ctx s (c :: cs) =
      ((if LabelAlg.isFF (S := S) (LabelAlg.and s c.label ctx).1
        then (hrestrict ctx (LabelAlg.and s c.label ctx).2 cs).1
        else c :: (hrestrict ctx (LabelAlg.and s c.label ctx).2 cs).1),
        (hrestrict ctx (LabelAlg.and s c.label ctx).2 cs).2) := by
  simp only [hrestrict]

theorem hrestrict_spec (ctx : L) (ctxt : Bdd) :
    ∀ (l : List (HChoice L)) (li : List IChoice) (s : S), Inv s → W s ctx → AllW s l →
      Inv (hrestrict ctx s l).2 ∧ Step s (hrestrict ctx s l).2 ∧
      AllW (hrestrict ctx s l).2 (hrestrict ctx s l).1 ∧
      (Good (hrestrict ctx s l).2 → R s ctx ctxt → LR s l li →
        LR (hrestrict ctx s l).2 (hrestrict ctx s l).1 (restrict ctxt li))
  | [], li, s, hI, _, _ => by
      refine ⟨hI, step_refl s, AllW.nil s, fun _ _ hl => ?_⟩
      cases hl; exact .nil
  | c :: cs, li, s, hI, hx, hl => by
      obtain ⟨j1, j2, _⟩ := and_W hI hl.head hx
      obtain ⟨i1, i2, i3, i4⟩ := hrestrict_spec ctx ctxt cs li.tail _ j1 (W_mono j2 hx)
        (hl.tail.mono j2)
      rw [hrestrict_cons]
      refine ⟨i1, step_trans j2 i2, ?_, fun hg hctx hlr => ?_⟩
      · split
        · exact i3
        · exact AllW.cons (W_mono (step_trans j2 i2) hl.head) i3
      · cases hlr with
        | cons hd hds =>
          rename_i di dis
          have ht := and_R hI hd.1 hctx
          have hff := isFF_R j1 (good_back i2 hg) ht
          have ih := i4 hg (R_mono j2 hctx) (hds.mono j2)
          simp only [List.tail_cons] at ih
          simp only [restrict, List.filter_cons] at ih ⊢
          by_cases hf : di.label.and ctxt = .ff
          · have : LabelAlg.isFF (S := S) (LabelAlg.and s c.label ctx).1 = true := hff.mpr hf
            simp only [this, ↓reduceIte, hf, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true]
            exact ih
          · have : LabelAlg.isFF (S := S) (LabelAlg.and s c.label ctx).1 = false := by
              cases h : LabelAlg.isFF (S := S) (LabelAlg.and s c.label ctx).1
              · rfl
              · exact absurd (hff.mp h) hf
            simp only [this, Bool.false_eq_true, ↓reduceIte, hf, ne_eq, not_false_eq_true,
              decide_true]
            exact .cons (hd.mono (step_trans j2 i2)) ih

/-! ## Subsumption -/

theorem CR.le_eq {s : S} {c d : HChoice L} {ci di : IChoice} (hc : CR s c ci) (hd : CR s d di) :
    c.le d = ci.le di := by
  simp only [HChoice.le, IChoice.le, hc.2.1, hc.2.2, hd.2.1, hd.2.2]

theorem CR.weight_eq {s : S} {c : HChoice L} {ci : IChoice} (hc : CR s c ci) :
    c.weight = ci.weight := by
  simp only [HChoice.weight, IChoice.weight, hc.2.1, hc.2.2]

omit [LabelOk S L] in
theorem hinsertKey_cons (d : HChoice L) (s : S) (c : HChoice L) (cs : List (HChoice L)) :
    hinsertKey d s (c :: cs) =
      if c.le d && d.le c then
        (⟨(LabelAlg.or s c.label d.label).1, c.next, c.pending⟩ :: cs,
          (LabelAlg.or s c.label d.label).2)
      else ((c :: (hinsertKey d s cs).1), (hinsertKey d s cs).2) := by
  simp only [hinsertKey]

theorem hinsertKey_spec (d : HChoice L) (di : IChoice) :
    ∀ (l : List (HChoice L)) (li : List IChoice) (s : S), Inv s → W s d.label → AllW s l →
      Inv (hinsertKey d s l).2 ∧ Step s (hinsertKey d s l).2 ∧
      AllW (hinsertKey d s l).2 (hinsertKey d s l).1 ∧
      (CR s d di → LR s l li → LR (hinsertKey d s l).2 (hinsertKey d s l).1 (insertKey di li))
  | [], li, s, hI, hd, _ => by
      refine ⟨hI, step_refl s, AllW.cons hd (AllW.nil s), fun hcr hl => ?_⟩
      cases hl; exact .cons hcr .nil
  | c :: cs, li, s, hI, hd, hl => by
      rw [hinsertKey_cons]
      split
      · rename_i hle
        obtain ⟨j1, j2, j3⟩ := or_W hI hl.head hd
        refine ⟨j1, j2, AllW.cons j3 (hl.tail.mono j2), fun hcr hlr => ?_⟩
        cases hlr with
        | cons hc hcs =>
          rename_i ci cis
          have hle' : (ci.le di && di.le ci) = true := by rwa [hc.le_eq hcr, hcr.le_eq hc] at hle
          simp only [insertKey, hle', ↓reduceIte]
          exact .cons ⟨or_R hI hc.1 hcr.1, hc.2⟩ (hcs.mono j2)
      · rename_i hle
        obtain ⟨i1, i2, i3, i4⟩ := hinsertKey_spec d di cs li.tail s hI hd hl.tail
        refine ⟨i1, i2, AllW.cons (W_mono i2 hl.head) i3, fun hcr hlr => ?_⟩
        cases hlr with
        | cons hc hcs =>
          rename_i ci cis
          have hle' : (ci.le di && di.le ci) = false := by
            rw [hc.le_eq hcr, hcr.le_eq hc] at hle; simpa using hle
          simp only [insertKey, hle', Bool.false_eq_true, ↓reduceIte]
          exact .cons (hc.mono i2) (i4 hcr hcs)

/-- One step of `hnarrowAll`. -/
def hnarrow1 (d : HChoice L) (s : S) (lab : L) (c : HChoice L) : L × S :=
  if LabelAlg.isFF (S := S) lab then ((LabelAlg.ff (S := S)), s)
  else if c.le d then LabelAlg.andNot s lab c.label else (lab, s)

omit [LabelOk S L] in
theorem hnarrowAll_cons (d : HChoice L) (s : S) (lab : L) (c : HChoice L)
    (cs : List (HChoice L)) :
    hnarrowAll d s lab (c :: cs) =
      hnarrowAll d (hnarrow1 d s lab c).2 (hnarrow1 d s lab c).1 cs := by
  simp only [hnarrowAll, hnarrow1]

theorem hnarrow1_W {d : HChoice L} {s : S} {lab : L} {c : HChoice L} (hI : Inv s)
    (hl : W s lab) (hc : W s c.label) :
    Inv (hnarrow1 d s lab c).2 ∧ Step s (hnarrow1 d s lab c).2 ∧
      W (hnarrow1 d s lab c).2 (hnarrow1 d s lab c).1 := by
  unfold hnarrow1
  split
  · exact ⟨hI, step_refl s, ff_W hI⟩
  · split
    · exact andNot_W hI hl hc
    · exact ⟨hI, step_refl s, hl⟩

theorem hnarrow1_R {d : HChoice L} {di : IChoice} {s : S} {lab : L} {labt : Bdd}
    {c : HChoice L} {ci : IChoice} (hI : Inv s) (hg : Good s) (hd : CR s d di)
    (hl : R s lab labt) (hc : CR s c ci) :
    R (hnarrow1 d s lab c).2 (hnarrow1 d s lab c).1 (narrow di labt ci) := by
  have hff := isFF_R hI hg hl
  unfold hnarrow1 narrow
  by_cases hf : labt = .ff
  · simp only [hff.mpr hf, ↓reduceIte, hf]; exact ff_R hI
  · have : LabelAlg.isFF (S := S) lab = false := by
      cases h : LabelAlg.isFF (S := S) lab
      · rfl
      · exact absurd (hff.mp h) hf
    simp only [this, Bool.false_eq_true, ↓reduceIte, hf, hc.le_eq hd]
    split
    · exact andNot_R hI hl hc.1
    · exact hl

theorem hnarrowAll_spec (d : HChoice L) (di : IChoice) :
    ∀ (l : List (HChoice L)) (li : List IChoice) (s : S) (lab : L) (labt : Bdd), Inv s →
      W s lab → AllW s l →
      Inv (hnarrowAll d s lab l).2 ∧ Step s (hnarrowAll d s lab l).2 ∧
      W (hnarrowAll d s lab l).2 (hnarrowAll d s lab l).1 ∧
      (Good (hnarrowAll d s lab l).2 → CR s d di → R s lab labt → LR s l li →
        R (hnarrowAll d s lab l).2 (hnarrowAll d s lab l).1 (li.foldl (narrow di) labt))
  | [], li, s, lab, labt, hI, hl, _ => by
      refine ⟨hI, step_refl s, hl, fun _ _ hr hlr => ?_⟩
      cases hlr; exact hr
  | c :: cs, li, s, lab, labt, hI, hl, hw => by
      obtain ⟨h1, h2, h3⟩ := hnarrow1_W (d := d) hI hl hw.head
      obtain ⟨i1, i2, i3, i4⟩ := hnarrowAll_spec d di cs li.tail _ _ (narrow di labt
        (li.headD default)) h1 h3 (hw.tail.mono h2)
      rw [hnarrowAll_cons]
      refine ⟨i1, step_trans h2 i2, i3, fun hg hd hr hlr => ?_⟩
      cases hlr with
      | cons hc hcs =>
        exact i4 hg (hd.mono h2) (hnarrow1_R hI (good_back (step_trans h2 i2) hg) hd hr hc)
          (hcs.mono h2)

theorem hsubsumeStep_spec (d : HChoice L) (di : IChoice) (kept : List (HChoice L))
    (keptI : List IChoice) (s : S) (hI : Inv s) (hd : W s d.label) (hk : AllW s kept) :
    Inv (hsubsumeStep s kept d).2 ∧ Step s (hsubsumeStep s kept d).2 ∧
      AllW (hsubsumeStep s kept d).2 (hsubsumeStep s kept d).1 ∧
      (Good (hsubsumeStep s kept d).2 → CR s d di → LR s kept keptI →
        LR (hsubsumeStep s kept d).2 (hsubsumeStep s kept d).1 (subsumeStep keptI di)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hnarrowAll_spec d di kept keptI s d.label di.label hI hd hk
  obtain ⟨c1, c2⟩ := check_W (l := (hnarrowAll d s d.label kept).1) h1
  have st := step_trans h2 c2
  simp only [hsubsumeStep]
  split
  · rename_i hff
    refine ⟨c1, st, hk.mono st, fun hg hcr hlr => ?_⟩
    have hr := h4 (good_back c2 hg) hcr hcr.1 hlr
    have hf := (isFF_R h1 (good_back c2 hg) hr).mp hff
    simp only [subsumeStep, hf, ↓reduceIte]
    exact hlr.mono st
  · rename_i hff
    obtain ⟨i1, i2, i3, i4⟩ := hinsertKey_spec ⟨(hnarrowAll d s d.label kept).1, d.next, d.pending⟩
      ⟨keptI.foldl (narrow di) di.label, di.next, di.pending⟩ kept keptI _ c1 (W_mono c2 h3)
      (hk.mono st)
    refine ⟨i1, step_trans st i2, i3, fun hg hcr hlr => ?_⟩
    have hr := h4 (good_back (step_trans c2 i2) hg) hcr hcr.1 hlr
    have hf : ¬ keptI.foldl (narrow di) di.label = .ff := fun h =>
      hff ((isFF_R h1 (good_back (step_trans c2 i2) hg) hr).mpr h)
    simp only [subsumeStep, hf, ↓reduceIte]
    exact i4 ⟨R_mono c2 hr, hcr.2⟩ (hlr.mono st)

omit [LabelOk S L] in
theorem hsubsumeFold_cons (s : S) (kept : List (HChoice L)) (d : HChoice L)
    (ds : List (HChoice L)) :
    hsubsumeFold s kept (d :: ds) =
      hsubsumeFold (hsubsumeStep s kept d).2 (hsubsumeStep s kept d).1 ds := by
  simp only [hsubsumeFold]

theorem hsubsumeFold_spec :
    ∀ (l : List (HChoice L)) (li : List IChoice) (kept : List (HChoice L)) (keptI : List IChoice)
      (s : S), Inv s → AllW s kept → AllW s l →
      Inv (hsubsumeFold s kept l).2 ∧ Step s (hsubsumeFold s kept l).2 ∧
      AllW (hsubsumeFold s kept l).2 (hsubsumeFold s kept l).1 ∧
      (Good (hsubsumeFold s kept l).2 → LR s kept keptI → LR s l li →
        LR (hsubsumeFold s kept l).2 (hsubsumeFold s kept l).1 (li.foldl subsumeStep keptI))
  | [], li, kept, keptI, s, hI, hk, _ => by
      refine ⟨hI, step_refl s, hk, fun _ hk' hl => ?_⟩
      cases hl; exact hk'
  | d :: ds, li, kept, keptI, s, hI, hk, hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hsubsumeStep_spec d (li.headD default) kept keptI s hI hw.head hk
      obtain ⟨i1, i2, i3, i4⟩ := hsubsumeFold_spec ds li.tail _
        (subsumeStep keptI (li.headD default))
        _ h1 h3 (hw.tail.mono h2)
      rw [hsubsumeFold_cons]
      refine ⟨i1, step_trans h2 i2, i3, fun hg hk' hl => ?_⟩
      cases hl with
      | cons hc hcs =>
        exact i4 hg (h4 (good_back i2 hg) hc hk') (hcs.mono h2)

/-- `LR` as a list of pairs. -/
theorem LR.of_pairs {s : S} : ∀ (ps : List (HChoice L × IChoice)), (∀ p, p ∈ ps → CR s p.1 p.2) →
    LR s (ps.map Prod.fst) (ps.map Prod.snd)
  | [], _ => .nil
  | p :: ps, h => .cons (h p (List.mem_cons_self ..))
      (LR.of_pairs ps fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem LR.to_pairs {s : S} : ∀ {hs : List (HChoice L)} {is : List IChoice}, LR s hs is →
    ∃ ps : List (HChoice L × IChoice), hs = ps.map Prod.fst ∧ is = ps.map Prod.snd ∧
      ∀ p, p ∈ ps → CR s p.1 p.2
  | _, _, .nil => ⟨[], rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | _, _, .cons (h := h) (i := i) hc hl => by
      obtain ⟨ps, h1, h2, h3⟩ := hl.to_pairs
      refine ⟨(h, i) :: ps, by simp [h1], by simp [h2], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hc
      · exact h3 p hp

theorem LR.mergeSort {s : S} {hs : List (HChoice L)} {is : List IChoice} (h : LR s hs is) :
    LR s (hs.mergeSort fun c d => c.weight ≤ d.weight)
      (is.mergeSort fun c d => c.weight ≤ d.weight) := by
  obtain ⟨ps, rfl, rfl, hps⟩ := h.to_pairs
  let r : HChoice L × IChoice → HChoice L × IChoice → Bool := fun p q => p.1.weight ≤ q.1.weight
  have e1 := List.map_mergeSort (r := r) (s := fun c d : HChoice L => decide (c.weight ≤ d.weight))
    (f := Prod.fst) (l := ps) (fun _ _ _ _ => rfl)
  have e2 := List.map_mergeSort (r := r) (s := fun c d : IChoice => decide (c.weight ≤ d.weight))
    (f := Prod.snd) (l := ps) (fun p hp q hq => by
      simp only [r, (hps p hp).weight_eq, (hps q hq).weight_eq])
  rw [← e1, ← e2]
  exact LR.of_pairs _ fun p hp => hps p ((List.mergeSort_perm ps r).mem_iff.mp hp)

theorem AllW.perm {s : S} {l l' : List (HChoice L)} (hp : List.Perm l' l) (h : AllW s l) :
    AllW s l' :=
  fun c hc => h c (hp.mem_iff.mp hc)

theorem hsubsume_spec (l : List (HChoice L)) (li : List IChoice) (s : S) (hI : Inv s)
    (hw : AllW s l) :
    Inv (hsubsume s l).2 ∧ Step s (hsubsume s l).2 ∧ AllW (hsubsume s l).2 (hsubsume s l).1 ∧
      (Good (hsubsume s l).2 → LR s l li → LR (hsubsume s l).2 (hsubsume s l).1 (subsume li)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hsubsumeFold_spec (l.mergeSort fun c d => c.weight ≤ d.weight)
    (li.mergeSort fun c d => c.weight ≤ d.weight) [] [] s hI (AllW.nil s)
    (AllW.perm (List.mergeSort_perm _ _) hw)
  exact ⟨h1, h2, h3, fun hg hl => h4 hg .nil hl.mergeSort⟩

/-! ## Expansion -/

omit [LabelOk S L] in
theorem hofIChoices_cons (s : S) (c : IChoice) (cs : List IChoice) :
    hofIChoices s (c :: cs) =
      (⟨(LabelAlg.ofBdd s c.label).1, c.next, c.pending⟩ ::
          (hofIChoices (LabelAlg.ofBdd s c.label).2 cs).1,
        (hofIChoices (LabelAlg.ofBdd s c.label).2 cs).2) := by
  simp only [hofIChoices]

theorem hofIChoices_spec : ∀ (l : List IChoice) (s : S), Inv s →
    Inv (hofIChoices s l).2 ∧ Step s (hofIChoices s l).2 ∧
      AllW (hofIChoices s l).2 (hofIChoices s l).1 ∧ LR (hofIChoices s l).2 (hofIChoices s l).1 l
  | [], s, hI => ⟨hI, step_refl s, AllW.nil s, .nil⟩
  | c :: cs, s, hI => by
      obtain ⟨h1, h2, h3⟩ := ofBdd_W (b := c.label) hI
      obtain ⟨i1, i2, i3, i4⟩ := hofIChoices_spec cs _ h1
      rw [hofIChoices_cons]
      exact ⟨i1, step_trans h2 i2, AllW.cons (W_mono i2 h3) i3,
        .cons ⟨R_mono i2 (ofBdd_R hI), rfl, rfl⟩ i4⟩

/-- A one-choice list with label true. -/
theorem single_tt {s : S} (hI : Inv s) (n p : Key) :
    AllW s [(⟨LabelAlg.tt (S := S), n, p⟩ : HChoice L)] ∧
      LR s [(⟨LabelAlg.tt (S := S), n, p⟩ : HChoice L)] [⟨.tt, n, p⟩] :=
  ⟨AllW.cons (tt_W hI) (AllW.nil s), .cons ⟨tt_R hI, rfl, rfl⟩ .nil⟩

/-- Adding an until to the obligation sets of every choice. -/
def addUntil (tbl : List Nnf) (φ : Nnf) {M : Type} (c : HChoice M) : HChoice M :=
  ⟨c.label, c.next.add tbl φ, c.pending.add tbl φ⟩

theorem LR.addUntil {s : S} (tbl : List Nnf) (φ : Nnf) :
    ∀ {l : List (HChoice L)} {li : List IChoice},
    LR s l li → LR s (l.map (addUntil tbl φ))
      (li.map fun c => ⟨c.label, c.next.add tbl φ, c.pending.add tbl φ⟩)
  | _, _, .nil => .nil
  | _, _, .cons hc hl =>
      .cons ⟨hc.1, by simp [Ltl2tgba.addUntil, hc.2.1], by simp [Ltl2tgba.addUntil, hc.2.2]⟩
        (hl.addUntil tbl φ)

theorem AllW.addUntil {s : S} (tbl : List Nnf) (φ : Nnf) {l : List (HChoice L)} (h : AllW s l) :
    AllW s (l.map (addUntil tbl φ)) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact h d hd

/-- What `hfexpand` promises. -/
def ExpSpec (tbl : List Nnf) (live : NSere → Bool) (ma : Bool) (ctx : L) (ctxt : Bdd) (ψ : Nnf)
    (s : S) : Prop :=
  Inv (hfexpand tbl live ma ctx s ψ).2 ∧ Step s (hfexpand tbl live ma ctx s ψ).2 ∧
    AllW (hfexpand tbl live ma ctx s ψ).2 (hfexpand tbl live ma ctx s ψ).1 ∧
    (Good (hfexpand tbl live ma ctx s ψ).2 → R s ctx ctxt →
      LR (hfexpand tbl live ma ctx s ψ).2 (hfexpand tbl live ma ctx s ψ).1
        (fexpand tbl live ma ctxt ψ))

/-- The SERE operators and the other leaves that `fexpand` passes to
`expand`. -/
theorem hfexpand_leaf (tbl : List Nnf) (live : NSere → Bool) (ma : Bool) (ctx : L) (ctxt : Bdd)
    (ψ : Nnf) (s : S) (hI : Inv s) (hx : W s ctx)
    (hh : hfexpand tbl live ma ctx s ψ =
      hsubsume (hrestrict ctx (hofIChoices s ((expand live ma ψ).map (IChoice.ofChoice tbl))).2
        (hofIChoices s ((expand live ma ψ).map (IChoice.ofChoice tbl))).1).2
        (hrestrict ctx (hofIChoices s ((expand live ma ψ).map (IChoice.ofChoice tbl))).2
        (hofIChoices s ((expand live ma ψ).map (IChoice.ofChoice tbl))).1).1)
    (hf : fexpand tbl live ma ctxt ψ =
      subsume (restrict ctxt ((expand live ma ψ).map (IChoice.ofChoice tbl)))) :
    ExpSpec tbl live ma ctx ctxt ψ s := by
  unfold ExpSpec
  rw [hh, hf]
  obtain ⟨h1, h2, h3, h4⟩ := hofIChoices_spec ((expand live ma ψ).map (IChoice.ofChoice tbl)) s hI
  obtain ⟨i1, i2, i3, i4⟩ := hrestrict_spec ctx ctxt _ ((expand live ma ψ).map
    (IChoice.ofChoice tbl)) _ h1 (W_mono h2 hx) h3
  obtain ⟨j1, j2, j3, j4⟩ := hsubsume_spec _ (restrict ctxt ((expand live ma ψ).map
    (IChoice.ofChoice tbl))) _ i1 i3
  refine ⟨j1, step_trans h2 (step_trans i2 j2), j3, fun hg hctx => ?_⟩
  exact j4 hg (i4 (good_back j2 hg) (R_mono h2 hctx) h4)

theorem hrestrict_single_spec (ctx : L) (ctxt : Bdd) (s : S) (hI : Inv s) (hx : W s ctx)
    (c : HChoice L) (ci : IChoice) (hc : W s c.label) :
    Inv (hrestrict ctx s [c]).2 ∧ Step s (hrestrict ctx s [c]).2 ∧
      AllW (hrestrict ctx s [c]).2 (hrestrict ctx s [c]).1 ∧
      (Good (hrestrict ctx s [c]).2 → R s ctx ctxt → CR s c ci →
        LR (hrestrict ctx s [c]).2 (hrestrict ctx s [c]).1 (restrict ctxt [ci])) := by
  obtain ⟨h1, h2, h3, h4⟩ := hrestrict_spec ctx ctxt [c] [ci] s hI hx (AllW.cons hc (AllW.nil s))
  exact ⟨h1, h2, h3, fun hg hctx hcr => h4 hg hctx (.cons hcr .nil)⟩

theorem hfexpand_spec (tbl : List Nnf) (live : NSere → Bool) (ma : Bool) (ctx : L) (ctxt : Bdd) :
    ∀ (ψ : Nnf) (s : S), Inv s → W s ctx → ExpSpec tbl live ma ctx ctxt ψ s := by
  intro ψ
  induction ψ with
  | tt =>
      intro s hI hx
      unfold ExpSpec
      simp only [hfexpand, fexpand]
      obtain ⟨h1, h2, h3, h4⟩ := hrestrict_single_spec ctx ctxt s hI hx
        ⟨LabelAlg.tt (S := S), Key.empty, Key.empty⟩ ⟨.tt, Key.empty, Key.empty⟩ (tt_W hI)
      exact ⟨h1, h2, h3, fun hg hctx => h4 hg hctx ⟨tt_R hI, rfl, rfl⟩⟩
  | ff =>
      intro s hI _
      unfold ExpSpec
      simp only [hfexpand, fexpand]
      exact ⟨hI, step_refl s, AllW.nil s, fun _ _ => .nil⟩
  | lit p b =>
      intro s hI hx
      unfold ExpSpec
      simp only [hfexpand, fexpand]
      obtain ⟨o1, o2, o3⟩ := ofBdd_W (b := Bdd.lit p b) hI
      obtain ⟨h1, h2, h3, h4⟩ := hrestrict_single_spec ctx ctxt _ o1 (W_mono o2 hx)
        ⟨(LabelAlg.ofBdd s (Bdd.lit p b)).1, Key.empty, Key.empty⟩
        ⟨Bdd.lit p b, Key.empty, Key.empty⟩ o3
      exact ⟨h1, step_trans o2 h2, h3, fun hg hctx =>
        h4 hg (R_mono o2 hctx) ⟨ofBdd_R hI, rfl, rfl⟩⟩
  | next f _ =>
      intro s hI hx
      unfold ExpSpec
      simp only [hfexpand, fexpand]
      obtain ⟨h1, h2, h3, h4⟩ := hrestrict_single_spec ctx ctxt s hI hx
        ⟨LabelAlg.tt (S := S), Key.empty.add tbl f, Key.empty⟩ ⟨.tt, Key.empty.add tbl f, Key.empty⟩
        (tt_W hI)
      exact ⟨h1, h2, h3, fun hg hctx => h4 hg hctx ⟨tt_R hI, rfl, rfl⟩⟩
  | and f g ihf ihg =>
      intro s hI hx
      unfold ExpSpec
      simp only [hfexpand, fexpand]
      obtain ⟨a1, a2, a3, a4⟩ := ihf s hI hx
      obtain ⟨b1, b2, b3, b4⟩ := ihg _ a1 (W_mono a2 hx)
      obtain ⟨c1, c2, c3, c4⟩ := hcproduct_spec ctx ctxt _ (fexpand tbl live ma ctxt g) _
        (fexpand tbl live ma ctxt f) _ b1 (W_mono (step_trans a2 b2) hx) b3 (a3.mono b2)
      obtain ⟨d1, d2, d3, d4⟩ := hsubsume_spec _ (cproduct ctxt (fexpand tbl live ma ctxt f)
        (fexpand tbl live ma ctxt g)) _ c1 c3
      have st := step_trans a2 (step_trans b2 c2)
      split
      · rename_i hlen
        refine ⟨c1, st, c3, fun hg hctx => ?_⟩
        have gb := good_back c2 hg
        have hla := (a4 (good_back b2 gb) hctx)
        have hlb := (b4 gb (R_mono a2 hctx))
        rw [← hla.length_eq, ← hlb.length_eq]; simp only [hlen, ↓reduceIte]
        exact c4 hg (R_mono (step_trans a2 b2) hctx) hlb (hla.mono b2)
      · rename_i hlen
        refine ⟨d1, step_trans st d2, d3, fun hg hctx => ?_⟩
        have gc := good_back d2 hg
        have gb := good_back c2 gc
        have hla := (a4 (good_back b2 gb) hctx)
        have hlb := (b4 gb (R_mono a2 hctx))
        rw [← hla.length_eq, ← hlb.length_eq]; simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        exact d4 hg (c4 gc (R_mono (step_trans a2 b2) hctx) hlb (hla.mono b2))
  | or f g ihf ihg =>
      intro s hI hx
      unfold ExpSpec
      simp only [hfexpand, fexpand]
      obtain ⟨a1, a2, a3, a4⟩ := ihf s hI hx
      obtain ⟨b1, b2, b3, b4⟩ := ihg _ a1 (W_mono a2 hx)
      obtain ⟨d1, d2, d3, d4⟩ := hsubsume_spec _ (fexpand tbl live ma ctxt f ++
        fexpand tbl live ma ctxt g) _ b1 (AllW.append (a3.mono b2) b3)
      refine ⟨d1, step_trans a2 (step_trans b2 d2), d3, fun hg hctx => ?_⟩
      have gb := good_back d2 hg
      exact d4 hg (LR.append ((a4 (good_back b2 gb) hctx).mono b2) (b4 gb (R_mono a2 hctx)))
  | U f g ihf ihg =>
      intro s hI hx
      unfold ExpSpec
      simp only [hfexpand, fexpand]
      obtain ⟨b1, b2, b3, b4⟩ := ihg s hI hx
      obtain ⟨a1, a2, a3, a4⟩ := ihf _ b1 (W_mono b2 hx)
      obtain ⟨d1, d2, d3, d4⟩ := hsubsume_spec _ (fexpand tbl live ma ctxt g ++
        (fexpand tbl live ma ctxt f).map fun c => ⟨c.label, c.next.add tbl (.U f g),
          c.pending.add tbl (.U f g)⟩) _ a1 (AllW.append (b3.mono a2) (a3.addUntil tbl (.U f g)))
      refine ⟨d1, step_trans b2 (step_trans a2 d2), d3, fun hg hctx => ?_⟩
      have ga := good_back d2 hg
      exact d4 hg (LR.append ((b4 (good_back a2 ga) hctx).mono a2)
        ((a4 ga (R_mono b2 hctx)).addUntil tbl (.U f g)))
  | R f g ihf ihg =>
      intro s hI hx
      unfold ExpSpec
      simp only [hfexpand, fexpand]
      obtain ⟨b1, b2, b3, b4⟩ := ihg s hI hx
      obtain ⟨a1, a2, a3, a4⟩ := ihf _ b1 (W_mono b2 hx)
      have st := step_trans b2 a2
      obtain ⟨r1, r2, r3, r4⟩ := hrestrict_single_spec ctx ctxt _ a1 (W_mono st hx)
        ⟨LabelAlg.tt (S := S), Key.empty.add tbl (.R f g), Key.empty⟩
        ⟨.tt, Key.empty.add tbl (.R f g), Key.empty⟩ (tt_W a1)
      obtain ⟨c1, c2, c3, c4⟩ := hcproduct_spec ctx ctxt _ (fexpand tbl live ma ctxt f ++
        restrict ctxt [⟨.tt, Key.empty.add tbl (.R f g), Key.empty⟩]) _
        (fexpand tbl live ma ctxt g) _ r1 (W_mono (step_trans st r2) hx)
        (AllW.append (a3.mono r2) r3) (b3.mono (step_trans a2 r2))
      obtain ⟨d1, d2, d3, d4⟩ := hsubsume_spec _ (cproduct ctxt (fexpand tbl live ma ctxt g)
        (fexpand tbl live ma ctxt f ++
          restrict ctxt [⟨.tt, Key.empty.add tbl (.R f g), Key.empty⟩])) _ c1 c3
      refine ⟨d1, step_trans st (step_trans r2 (step_trans c2 d2)), d3, fun hg hctx => ?_⟩
      have gc := good_back d2 hg
      have gr := good_back c2 gc
      have ga := good_back r2 gr
      have gb := good_back a2 ga
      exact d4 hg (c4 gc (R_mono (step_trans st r2) hctx)
        (LR.append ((a4 ga (R_mono b2 hctx)).mono r2) (r4 gr (R_mono st hctx) ⟨tt_R a1, rfl, rfl⟩))
        ((b4 gb hctx).mono (step_trans a2 r2)))
  | econcat m r f _ =>
      intro s hI hx
      exact hfexpand_leaf tbl live ma ctx ctxt _ s hI hx (by simp only [hfexpand])
        (by simp only [fexpand])
  | uconcat r f _ =>
      intro s hI hx
      exact hfexpand_leaf tbl live ma ctx ctxt _ s hI hx (by simp only [hfexpand])
        (by simp only [fexpand])
  | closure r =>
      intro s hI hx
      exact hfexpand_leaf tbl live ma ctx ctxt _ s hI hx (by simp only [hfexpand])
        (by simp only [fexpand])
  | nclosure m r =>
      intro s hI hx
      exact hfexpand_leaf tbl live ma ctx ctxt _ s hI hx (by simp only [hfexpand])
        (by simp only [fexpand])

/-! ## Successors -/

omit [LabelOk S L] in
theorem hanyLabel_cons (s : S) (b : L) (c : HChoice L) (cs : List (HChoice L)) :
    hanyLabel s b (c :: cs) =
      hanyLabel (LabelAlg.or s b c.label).2 (LabelAlg.or s b c.label).1 cs := by
  simp only [hanyLabel]

theorem hanyLabel_spec : ∀ (l : List (HChoice L)) (li : List IChoice) (s : S) (b : L) (bt : Bdd),
    Inv s → W s b → AllW s l →
    Inv (hanyLabel s b l).2 ∧ Step s (hanyLabel s b l).2 ∧
      W (hanyLabel s b l).2 (hanyLabel s b l).1 ∧
      (R s b bt → LR s l li →
        R (hanyLabel s b l).2 (hanyLabel s b l).1 (li.foldl (fun (b : Bdd) c => b.or c.label) bt))
  | [], li, s, b, bt, hI, hb, _ => by
      refine ⟨hI, step_refl s, hb, fun hr hl => ?_⟩
      cases hl; exact hr
  | c :: cs, li, s, b, bt, hI, hb, hw => by
      obtain ⟨h1, h2, h3⟩ := or_W hI hb hw.head
      obtain ⟨i1, i2, i3, i4⟩ :=
        hanyLabel_spec cs li.tail _ _ (bt.or (li.headD default).label) h1 h3
        (hw.tail.mono h2)
      rw [hanyLabel_cons]
      refine ⟨i1, step_trans h2 i2, i3, fun hr hl => ?_⟩
      cases hl with
      | cons hc hcs => exact i4 (or_R hI hr hc.1) (hcs.mono h2)

theorem hsuccStep_spec (tbl : List Nnf) (live : NSere → Bool) (ma : Bool) (s : S)
    (acc : List (HChoice L)) (accI : List IChoice) (ψ : Nnf) (hI : Inv s) (hw : AllW s acc) :
    Inv (hsuccStep tbl live ma s acc ψ).2 ∧ Step s (hsuccStep tbl live ma s acc ψ).2 ∧
      AllW (hsuccStep tbl live ma s acc ψ).2 (hsuccStep tbl live ma s acc ψ).1 ∧
      (Good (hsuccStep tbl live ma s acc ψ).2 → LR s acc accI →
        LR (hsuccStep tbl live ma s acc ψ).2 (hsuccStep tbl live ma s acc ψ).1
          (succStep tbl live ma accI ψ)) := by
  obtain ⟨a1, a2, a3, a4⟩ := hanyLabel_spec acc accI s (LabelAlg.ff (S := S)) .ff hI (ff_W hI) hw
  obtain ⟨e1, e2, e3, e4⟩ := hfexpand_spec tbl live ma _ (anyLabel accI) ψ _ a1 a3
  obtain ⟨p1, p2, p3, p4⟩ := hiproduct_spec _ (fexpand tbl live ma (anyLabel accI) ψ) acc accI _ e1
    e3 (hw.mono (step_trans a2 e2))
  obtain ⟨d1, d2, d3, d4⟩ := hsubsume_spec _ (iproduct accI (fexpand tbl live ma (anyLabel accI) ψ))
    _ p1 p3
  have st := step_trans a2 (step_trans e2 p2)
  simp only [hsuccStep, succStep]
  split
  · rename_i hlen
    refine ⟨p1, st, p3, fun hg hl => ?_⟩
    have he := e4 (good_back p2 hg) (a4 (ff_R hI) hl)
    rw [← he.length_eq]; simp only [hlen, ↓reduceIte]
    exact p4 hg he (hl.mono (step_trans a2 e2))
  · rename_i hlen
    refine ⟨d1, step_trans st d2, d3, fun hg hl => ?_⟩
    have gp := good_back d2 hg
    have he := e4 (good_back p2 gp) (a4 (ff_R hI) hl)
    rw [← he.length_eq]; simp only [hlen, ↓reduceIte]
    exact d4 hg (p4 gp he (hl.mono (step_trans a2 e2)))

omit [LabelOk S L] in
theorem hsuccFold_cons (tbl : List Nnf) (live : NSere → Bool) (ma : Bool) (s : S)
    (acc : List (HChoice L)) (ψ : Nnf) (ψs : List Nnf) :
    hsuccFold tbl live ma s acc (ψ :: ψs) =
      hsuccFold tbl live ma (hsuccStep tbl live ma s acc ψ).2
        (hsuccStep tbl live ma s acc ψ).1 ψs := by
  simp only [hsuccFold]

theorem hsuccFold_spec (tbl : List Nnf) (live : NSere → Bool) (ma : Bool) :
    ∀ (Y : List Nnf) (s : S) (acc : List (HChoice L)) (accI : List IChoice), Inv s → AllW s acc →
      Inv (hsuccFold tbl live ma s acc Y).2 ∧ Step s (hsuccFold tbl live ma s acc Y).2 ∧
      (Good (hsuccFold tbl live ma s acc Y).2 → LR s acc accI →
        LR (hsuccFold tbl live ma s acc Y).2 (hsuccFold tbl live ma s acc Y).1
          (Y.foldl (succStep tbl live ma) accI))
  | [], s, acc, accI, hI, _ => ⟨hI, step_refl s, fun _ hl => hl⟩
  | ψ :: ψs, s, acc, accI, hI, hw => by
      obtain ⟨h1, h2, h3, h4⟩ := hsuccStep_spec tbl live ma s acc accI ψ hI hw
      obtain ⟨i1, i2, i4⟩ := hsuccFold_spec tbl live ma ψs _ _ (succStep tbl live ma accI ψ) h1 h3
      rw [hsuccFold_cons]
      exact ⟨i1, step_trans h2 i2, fun hg hl => i4 hg (h4 (good_back i2 hg) hl)⟩

theorem LR.toBdd_map {s : S} (hI : Inv s) (hg : Good s) :
    ∀ {l : List (HChoice L)} {li : List IChoice}, LR s l li →
      l.map (fun c => (⟨LabelAlg.toBdd s c.label, c.next, c.pending⟩ : IChoice)) = li
  | _, _, .nil => rfl
  | _, _, .cons (i := i) hc hl => by
      rw [List.map_cons, LR.toBdd_map hI hg hl, toBdd_R hI hg hc.1, hc.2.1, hc.2.2]

/-- The generic successor computation computes `succsRaw` when its final
state is good. -/
theorem hsuccsRaw_eq (s0 : S) (live : NSere → Bool) (Y : List Nnf) (hI : Inv s0)
    (hg : Good (hsuccsRaw s0 live Y).2) : (hsuccsRaw s0 live Y).1 = succsRaw live Y := by
  obtain ⟨h1, _, h3⟩ := hsuccFold_spec (Y.flatMap cands) live (!hasMarked Y) Y s0
    [⟨LabelAlg.tt (S := S), Key.empty, Key.empty⟩] [⟨.tt, Key.empty, Key.empty⟩] hI
    (single_tt hI _ _).1
  simp only [hsuccsRaw] at hg ⊢
  exact LR.toBdd_map h1 hg (h3 hg (single_tt hI _ _).2)

end Generic

end Ltl2tgba
