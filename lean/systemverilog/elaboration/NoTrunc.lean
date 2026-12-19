/-
  No truncation of interim results (IEEE 1800-2023, 11.6 and 11.8.2).

  11.6.2: "During the evaluation of an expression, interim results shall
  take the size of the largest operand (in case of an assignment, this
  also includes the left-hand side)."

  `no_truncation` shows that the propagation pass never evaluates an
  integral subexpression at fewer bits than its self-determined width,
  provided the self-determined types follow Table 11-21 (`SelfRule`) and
  the context type of the root is admissible (`NoTrunc`), as it is for
  self-determined expressions and right-hand sides of assignments.
  Moreover, every non-integral subexpression (real, string, unpacked
  aggregates) is evaluated at its own type.
-/
import elaboration.Spec
import elaboration.SelfSpec

set_option linter.unusedSimpArgs false

namespace SV

-- Decidability of `Forall` (used to validate the checker's output).
mutual
def Expr.decForall {P : Expr α → Prop} [DecidablePred P] : (e : Expr α) → Decidable (e.Forall P)
  | .lit a l => inferInstanceAs (Decidable (P (.lit a l)))
  | .ident a s n => inferInstanceAs (Decidable (P (.ident a s n)))
  | .dollar a => inferInstanceAs (Decidable (P (.dollar a)))
  | .typeArg a t => inferInstanceAs (Decidable (P (.typeArg a t)))
  | .empty a => inferInstanceAs (Decidable (P (.empty a)))
  | .select a b i =>
    have := Expr.decForall (P := P) b; have := Expr.decForall (P := P) i
    inferInstanceAs (Decidable (P (.select a b i) ∧ _ ∧ _))
  | .range a b m l =>
    have := Expr.decForall (P := P) b; have := Expr.decForall (P := P) m
    have := Expr.decForall (P := P) l
    inferInstanceAs (Decidable (P (.range a b m l) ∧ _ ∧ _ ∧ _))
  | .indexed a b s u w =>
    have := Expr.decForall (P := P) b; have := Expr.decForall (P := P) s
    have := Expr.decForall (P := P) w
    inferInstanceAs (Decidable (P (.indexed a b s u w) ∧ _ ∧ _ ∧ _))
  | .member a b n =>
    have := Expr.decForall (P := P) b
    inferInstanceAs (Decidable (P (.member a b n) ∧ _))
  | .unary a o x =>
    have := Expr.decForall (P := P) x
    inferInstanceAs (Decidable (P (.unary a o x) ∧ _))
  | .binary a o l r =>
    have := Expr.decForall (P := P) l; have := Expr.decForall (P := P) r
    inferInstanceAs (Decidable (P (.binary a o l r) ∧ _ ∧ _))
  | .cond a c t e =>
    have := Expr.decForall (P := P) c; have := Expr.decForall (P := P) t
    have := Expr.decForall (P := P) e
    inferInstanceAs (Decidable (P (.cond a c t e) ∧ _ ∧ _ ∧ _))
  | .inside a x s =>
    have := Expr.decForall (P := P) x; have := Expr.decForallList (P := P) s
    inferInstanceAs (Decidable (P (.inside a x s) ∧ _ ∧ _))
  | .concat a es =>
    have := Expr.decForallList (P := P) es
    inferInstanceAs (Decidable (P (.concat a es) ∧ _))
  | .repl a n es =>
    have := Expr.decForall (P := P) n; have := Expr.decForallList (P := P) es
    inferInstanceAs (Decidable (P (.repl a n es) ∧ _ ∧ _))
  | .call a s n es =>
    have := Expr.decForallList (P := P) es
    inferInstanceAs (Decidable (P (.call a s n es) ∧ _))
  | .methodCall a o n es =>
    have := Expr.decForall (P := P) o; have := Expr.decForallList (P := P) es
    inferInstanceAs (Decidable (P (.methodCall a o n es) ∧ _ ∧ _))
  | .newObj a c es =>
    have := Expr.decForallList (P := P) es
    inferInstanceAs (Decidable (P (.newObj a c es) ∧ _))
  | .newArray a n es =>
    have := Expr.decForall (P := P) n; have := Expr.decForallList (P := P) es
    inferInstanceAs (Decidable (P (.newArray a n es) ∧ _ ∧ _))
  | .sysCall a n es =>
    have := Expr.decForallList (P := P) es
    inferInstanceAs (Decidable (P (.sysCall a n es) ∧ _))
  | .castSimple a t x =>
    have := Expr.decForall (P := P) x
    inferInstanceAs (Decidable (P (.castSimple a t x) ∧ _))
  | .castPrimary a t x =>
    have := Expr.decForall (P := P) t; have := Expr.decForall (P := P) x
    inferInstanceAs (Decidable (P (.castPrimary a t x) ∧ _ ∧ _))
  | .castSign a s x =>
    have := Expr.decForall (P := P) x
    inferInstanceAs (Decidable (P (.castSign a s x) ∧ _))
  | .castConst a x =>
    have := Expr.decForall (P := P) x
    inferInstanceAs (Decidable (P (.castConst a x) ∧ _))
  | .newCopy a x =>
    have := Expr.decForall (P := P) x
    inferInstanceAs (Decidable (P (.newCopy a x) ∧ _))
  | .pattern a es =>
    have := Expr.decForallList (P := P) es
    inferInstanceAs (Decidable (P (.pattern a es) ∧ _))
  | .keyMember a n x =>
    have := Expr.decForall (P := P) x
    inferInstanceAs (Decidable (P (.keyMember a n x) ∧ _))
  | .keyDefault a x =>
    have := Expr.decForall (P := P) x
    inferInstanceAs (Decidable (P (.keyDefault a x) ∧ _))
  | .keyIndex a k x =>
    have := Expr.decForall (P := P) k; have := Expr.decForall (P := P) x
    inferInstanceAs (Decidable (P (.keyIndex a k x) ∧ _ ∧ _))
  | .incDec a o x =>
    have := Expr.decForall (P := P) x
    inferInstanceAs (Decidable (P (.incDec a o x) ∧ _))
  | .assign a o l r =>
    have := Expr.decForall (P := P) l; have := Expr.decForall (P := P) r
    inferInstanceAs (Decidable (P (.assign a o l r) ∧ _ ∧ _))
  | .rangeItem a l h =>
    have := Expr.decForall (P := P) l; have := Expr.decForall (P := P) h
    inferInstanceAs (Decidable (P (.rangeItem a l h) ∧ _ ∧ _))
  | .uconcat a es =>
    have := Expr.decForallList (P := P) es
    inferInstanceAs (Decidable (P (.uconcat a es) ∧ _))
  | .stream a l s es =>
    have := Expr.decForall (P := P) s; have := Expr.decForallList (P := P) es
    inferInstanceAs (Decidable (P (.stream a l s es) ∧ _ ∧ _))
  | .tagged a m x =>
    have := Expr.decForall (P := P) x
    inferInstanceAs (Decidable (P (.tagged a m x) ∧ _))
  | .withCall a o n i w =>
    have := Expr.decForall (P := P) o; have := Expr.decForall (P := P) w
    inferInstanceAs (Decidable (P (.withCall a o n i w) ∧ _ ∧ _))
  | .patVar a n => inferInstanceAs (Decidable (P (.patVar a n)))
  | .patWild a => inferInstanceAs (Decidable (P (.patWild a)))
  | .matchPat a x p =>
    have := Expr.decForall (P := P) x; have := Expr.decForall (P := P) p
    inferInstanceAs (Decidable (P (.matchPat a x p) ∧ _ ∧ _))
  | .guarded a l r =>
    have := Expr.decForall (P := P) l; have := Expr.decForall (P := P) r
    inferInstanceAs (Decidable (P (.guarded a l r) ∧ _ ∧ _))

def Expr.decForallList {P : Expr α → Prop} [DecidablePred P] :
    (es : List (Expr α)) → Decidable (Expr.ForallList P es)
  | [] => inferInstanceAs (Decidable True)
  | e :: es =>
    have := Expr.decForall (P := P) e; have := Expr.decForallList (P := P) es
    inferInstanceAs (Decidable (_ ∧ _))
end

instance {P : Expr α → Prop} [DecidablePred P] (e : Expr α) : Decidable (e.Forall P) :=
  Expr.decForall e

/-! ## Admissible evaluation types -/

/-- `f` is an admissible type at which to evaluate an expression of
self-determined type `s`: an integral expression is not evaluated at
fewer bits, and a non-integral expression is evaluated at its own type. -/
def NoTrunc (f s : Ty) : Prop :=
  (s.isIntegral = true → f.isIntegral = true → s.width ≤ f.width) ∧
  (s.isIntegral = false → f = s)

/-- The type `p` of an operator result dominates the type `c` of a
context-determined operand. -/
def Dom (p c : Ty) : Prop :=
  (c.isIntegral = true → p.isIntegral = true → c.width ≤ p.width) ∧
  (c.isIntegral = false → p.isIntegral = false)

theorem NoTrunc.refl (t : Ty) : NoTrunc t t := ⟨fun _ _ => Nat.le_refl _, fun _ => rfl⟩

theorem Dom.refl (t : Ty) : Dom t t := ⟨fun _ _ => Nat.le_refl _, id⟩

theorem Dom.of_nonint {p c : Ty} (h : p.isIntegral = false) : Dom p c :=
  ⟨fun _ hp => by simp [h] at hp, fun _ => h⟩

theorem Dom.trans {p q r : Ty} (h1 : Dom p q) (h2 : Dom q r) : Dom p r := by
  refine ⟨fun hr hp => ?_, fun hr => h1.2 (h2.2 hr)⟩
  cases hq : q.isIntegral
  · have := h1.2 hq; simp [this] at hp
  · exact Nat.le_trans (h2.1 hr hq) (h1.1 hq hp)

/-! ## Facts about types -/

theorem Ty.intInfo_none {t : Ty} (h : t.isIntegral = false) : t.intInfo? = none := by
  cases hi : t.intInfo? <;> simp_all [Ty.isIntegral]

theorem Ty.isIntegral_of_intInfo {t : Ty} {i : IntInfo} (h : t.intInfo? = some i) :
    t.isIntegral = true := by simp [Ty.isIntegral, h]

theorem Ty.width_of_intInfo {t : Ty} {i : IntInfo} (h : t.intInfo? = some i) :
    t.width = i.width := by simp [Ty.width, h]

theorem Ty.isIntegral_of_isReal {t : Ty} (h : t.isReal = true) : t.isIntegral = false := by
  cases t <;> simp_all [Ty.isReal, Ty.isIntegral, Ty.intInfo?]

theorem Ty.isReal_of_isIntegral {t : Ty} (h : t.isIntegral = true) : t.isReal = false := by
  cases hr : t.isReal
  · rfl
  · simp [Ty.isIntegral_of_isReal hr] at h

theorem Ty.bv_intInfo (w : Nat) (s fs : Bool) :
    ∃ i, (Ty.bv w s fs).intInfo? = some i := by
  unfold Ty.bv; split <;> simp [Ty.intInfo?]

theorem Ty.bv_isIntegral (w : Nat) (s fs : Bool) : (Ty.bv w s fs).isIntegral = true := by
  obtain ⟨i, h⟩ := Ty.bv_intInfo w s fs
  exact Ty.isIntegral_of_intInfo h

theorem Ty.bv_width_ge (w : Nat) (s fs : Bool) : w ≤ (Ty.bv w s fs).width := by
  unfold Ty.bv
  split
  · subst_vars; simp [Ty.width, Ty.intInfo?, dimsWidth]
  · simp only [Ty.width, Ty.intInfo?, dimsWidth, Rng.width, List.foldr, Option.map,
      Option.getD]
    omega

theorem realJoin_isIntegral (l r : Ty) : (realJoin l r).isIntegral = false := by
  unfold realJoin
  split <;> (try split) <;> simp [Ty.isIntegral, Ty.intInfo?]

/-! ## Domination lemmas for the operator rules -/

theorem arithTy_dom {l r t : Ty} (h : arithTy l r = some t) : Dom t l ∧ Dom t r := by
  unfold arithTy at h
  split at h
  · split at h
    · cases h; exact ⟨Dom.of_nonint (realJoin_isIntegral l r), Dom.of_nonint (realJoin_isIntegral l r)⟩
    · contradiction
  · split at h
    · rename_i li ri hl hr
      cases h
      have hw := Ty.bv_width_ge (max li.width ri.width) (li.signed && ri.signed) (li.fs || ri.fs)
      refine ⟨⟨fun _ _ => ?_, fun hn => ?_⟩, ⟨fun _ _ => ?_, fun hn => ?_⟩⟩
      · rw [Ty.width_of_intInfo hl]; omega
      · simp [Ty.isIntegral_of_intInfo hl] at hn
      · rw [Ty.width_of_intInfo hr]; omega
      · simp [Ty.isIntegral_of_intInfo hr] at hn
    · contradiction

theorem arithTy_some {l r : Ty} (hl : l.isIntegral = true) (hr : r.isIntegral = true) :
    arithTy l r ≠ none := by
  unfold arithTy
  simp only [Ty.isReal_of_isIntegral hl, Ty.isReal_of_isIntegral hr, Bool.or_false,
    Bool.false_eq_true, ite_false]
  cases hli : l.intInfo? with
  | none => simp [Ty.isIntegral, hli] at hl
  | some li =>
    cases hri : r.intInfo? with
    | none => simp [Ty.isIntegral, hri] at hr
    | some ri => simp

theorem cmpCtx_dom (l r : Ty) : Dom (cmpCtx l r) l ∧ Dom (cmpCtx l r) r := by
  unfold cmpCtx
  split
  · rename_i t h; exact arithTy_dom h
  · rename_i h
    split
    · rename_i hl
      refine ⟨⟨fun _ hr => absurd h (arithTy_some hl hr), fun hn => by simp [hl] at hn⟩, Dom.refl r⟩
    · rename_i hl
      have hl' : l.isIntegral = false := by simpa using hl
      exact ⟨Dom.refl l, Dom.of_nonint hl'⟩

theorem unaryTy_dom {op : UnOp} {x a : Ty} (hop : op.isArith = true)
    (h : unaryTy op x = some a) : Dom a x := by
  unfold unaryTy at h
  simp only [hop, ite_true] at h
  split at h
  · split at h
    · contradiction
    · cases h; exact Dom.refl x
  · cases hx : x.intInfo? with
    | none => simp [hx] at h
    | some i =>
      simp only [hx, Option.map, Option.some.injEq] at h
      subst h
      have hw := Ty.bv_width_ge i.width i.signed i.fs
      refine ⟨fun _ _ => ?_, fun hn => ?_⟩
      · rw [Ty.width_of_intInfo hx]; exact hw
      · simp [Ty.isIntegral_of_intInfo hx] at hn

theorem binaryTy_arith_dom {op : BinOp} {l r a : Ty} (hop : op.isArith = true)
    (h : binaryTy op l r = some a) : Dom a l ∧ Dom a r := by
  unfold binaryTy at h
  simp only [hop, ite_true] at h
  split at h
  · contradiction
  · exact arithTy_dom h

theorem binaryTy_shift_dom {op : BinOp} {l r a : Ty} (h1 : ¬ op.isArith = true)
    (h2 : ¬ op.isCompare = true) (h3 : op.isShiftPow = true)
    (h : binaryTy op l r = some a) : Dom a l := by
  have h4 : op.isLogical = false := by
    cases op <;> simp_all [BinOp.isShiftPow, BinOp.isLogical, BinOp.isArith, BinOp.isCompare]
  unfold binaryTy at h
  simp only [h1, h2, h4, ite_false, Bool.false_eq_true] at h
  split at h
  · split at h
    · cases h; exact Dom.of_nonint (realJoin_isIntegral l r)
    · contradiction
  · split at h
    · rename_i li ri hl hr
      cases h
      have hw := Ty.bv_width_ge li.width li.signed (li.fs || ri.fs)
      refine ⟨fun _ _ => ?_, fun hn => ?_⟩
      · rw [Ty.width_of_intInfo hl]; exact hw
      · simp [Ty.isIntegral_of_intInfo hl] at hn
    · contradiction

theorem condTy_dom {t e a : Ty} (h : condTy t e = some a) : Dom a t ∧ Dom a e := by
  unfold condTy at h
  split at h
  · rename_i hc; cases h; obtain ⟨heq, _⟩ := hc; subst heq; exact ⟨Dom.refl _, Dom.refl _⟩
  split at h
  · exact arithTy_dom h
  · split at h
    · rename_i heq; cases h; subst heq; exact ⟨Dom.refl _, Dom.refl _⟩
    · split at h <;> first
        | contradiction
        | (cases h; exact ⟨Dom.of_nonint rfl, Dom.of_nonint rfl⟩)
        | (split at h <;> first
            | contradiction
            | (cases h; exact ⟨Dom.of_nonint rfl, Dom.of_nonint rfl⟩))

theorem condTyC_dom {c t e a : Ty} (h : condTyC c t e = some a) : Dom a t ∧ Dom a e := by
  unfold condTyC at h
  cases hb : condTy t e with
  | none => simp [hb] at h
  | some b =>
    simp only [hb, Option.map_some] at h
    cases h
    have hd := condTy_dom hb
    split
    · rename_i hc
      have hi : b.isIntegral = true := by
        revert hc; cases c.fs <;> cases b.isIntegral <;> simp
      have hw := Ty.bv_width_ge b.width b.signed true
      have hbi := Ty.bv_isIntegral b.width b.signed true
      have dom : ∀ x, Dom b x → Dom (Ty.bv b.width b.signed true) x := fun x hx =>
        ⟨fun hx' _ => Nat.le_trans (hx.1 hx' hi) hw,
         fun hx' => by have := hx.2 hx'; simp [hi] at this⟩
      exact ⟨dom t hd.1, dom e hd.2⟩
    · exact hd

theorem insideCtx_dom : ∀ (es : List (Expr Ty)) (x : Ty),
    Dom (insideCtx x es) x ∧ ∀ e ∈ es, Dom (insideCtx x es) e.ann.leafElem
  | [], x => ⟨Dom.refl x, fun _ h => nomatch h⟩
  | e :: es, x => by
    have ih := insideCtx_dom es (cmpCtx x e.ann.leafElem)
    have hc := cmpCtx_dom x e.ann.leafElem
    have hdef : insideCtx x (e :: es) = insideCtx (cmpCtx x e.ann.leafElem) es := rfl
    rw [hdef]
    refine ⟨Dom.trans ih.1 hc.1, fun y hy => ?_⟩
    cases hy with
    | head => exact Dom.trans ih.1 hc.2
    | tail _ hy => exact ih.2 y hy

/-! ## Domination lemmas for the specification -/

theorem RealResult.not_isIntegral {l r a : Ty} (h : RealResult l r a) : a.isIntegral = false := by
  unfold RealResult at h; split at h <;> subst h <;> rfl

theorem dom_of_isInt {a c : Ty} {w : Nat} {s f : Bool} (h : IsInt a w s f)
    (hc : c.isIntegral = true) (hw : c.width ≤ w) : Dom a c :=
  ⟨fun _ _ => by rw [h.width]; exact hw, fun hn => by simp [hc] at hn⟩

theorem commonSpec_dom {l r a : Ty} (h : CommonSpec l r a) : Dom a l ∧ Dom a r := by
  unfold CommonSpec at h
  split at h
  · rename_i hi
    exact ⟨dom_of_isInt h hi.1 (Nat.le_max_left _ _), dom_of_isInt h hi.2 (Nat.le_max_right _ _)⟩
  · split at h
    · exact ⟨Dom.of_nonint h.not_isIntegral, Dom.of_nonint h.not_isIntegral⟩
    · exact ⟨Dom.of_nonint h.1, Dom.of_nonint h.1⟩

theorem unarySpec_dom {op : UnOp} {x a : Ty} (hop : op.isArith = true)
    (h : UnarySpec op x a) : Dom a x := by
  cases op <;> simp [UnOp.isArith] at hop <;> simp only [UnarySpec] at h
  all_goals first
    | (split at h
       · rename_i hi; exact dom_of_isInt h hi (Nat.le_refl _)
       · obtain ⟨_, rfl⟩ := h; exact Dom.refl _)
    | exact dom_of_isInt h.2 h.1 (Nat.le_refl _)

theorem binarySpec_arith_dom {op : BinOp} {l r a : Ty} (hop : op.isArith = true)
    (h : BinarySpec op l r a) : Dom a l ∧ Dom a r := by
  cases op <;> simp [BinOp.isArith] at hop <;> simp only [BinarySpec] at h
  all_goals first
    | (split at h
       · rename_i hi
         exact ⟨dom_of_isInt h hi.1 (Nat.le_max_left _ _),
           dom_of_isInt h hi.2 (Nat.le_max_right _ _)⟩
       · exact ⟨Dom.of_nonint h.2.not_isIntegral, Dom.of_nonint h.2.not_isIntegral⟩)
    | exact ⟨dom_of_isInt h.2 h.1.1 (Nat.le_max_left _ _),
        dom_of_isInt h.2 h.1.2 (Nat.le_max_right _ _)⟩

theorem binarySpec_shift_dom {op : BinOp} {l r a : Ty} (h3 : op.isShiftPow = true)
    (h : BinarySpec op l r a) : Dom a l := by
  cases op <;> simp [BinOp.isShiftPow] at h3 <;> simp only [BinarySpec] at h
  all_goals first
    | (split at h
       · rename_i hi; exact dom_of_isInt h hi.1 (Nat.le_refl _)
       · exact Dom.of_nonint h.2.not_isIntegral)
    | exact dom_of_isInt h.2 h.1.1 (Nat.le_refl _)

theorem condSpec_dom {c t e a : Ty} (h : CondSpec c t e a) : Dom a t ∧ Dom a e := by
  unfold CondSpec at h
  obtain ⟨_, h⟩ := h
  split at h
  · rename_i hc; obtain ⟨rfl, _⟩ := hc; subst h; exact ⟨Dom.refl _, Dom.refl _⟩
  · split at h
    · rename_i _ hi
      exact ⟨dom_of_isInt h hi.1 (Nat.le_max_left _ _), dom_of_isInt h hi.2 (Nat.le_max_right _ _)⟩
    · split at h
      · exact ⟨Dom.of_nonint h.not_isIntegral, Dom.of_nonint h.not_isIntegral⟩
      · exact ⟨Dom.of_nonint h.1, Dom.of_nonint h.1⟩

/-! ## Admissible contexts -/

theorem ctxOperand_noTrunc {f p c : Ty} (hf : NoTrunc f p) (hd : Dom p c) :
    NoTrunc (ctxOperand f c) c := by
  unfold ctxOperand Ty.coerce
  by_cases h1 : (f.isReal && !c.isReal) = true
  · simp only [h1, ite_true]; exact NoTrunc.refl c
  · simp only [h1, ite_false, Bool.false_eq_true]
    by_cases h2 : f.ws? = c.ws?
    · simp only [h2, ite_true]; exact NoTrunc.refl c
    · simp only [h2, ite_false]
      constructor
      · intro hc hfi
        cases hp : p.isIntegral
        · have := hf.2 hp; subst this; simp [hp] at hfi
        · exact Nat.le_trans (hd.1 hc hp) (hf.1 hp hfi)
      · intro hc
        have hp := hd.2 hc
        have hfp := hf.2 hp
        subst hfp
        exfalso; apply h2
        simp [Ty.ws?, Ty.intInfo_none hp, Ty.intInfo_none hc]

/-- An element of an `inside` set is not truncated: an unpacked array is
evaluated at its own type, any other element at the common type. -/
theorem insideOperand_noTrunc {c t : Ty} (hd : Dom c t.leafElem) :
    NoTrunc (insideOperand c t) t := by
  unfold insideOperand
  split
  · exact NoTrunc.refl _
  · have ht : t.leafElem = t := by
      cases t <;> first | rfl | (rename_i h; simp at h)
    rw [ht] at hd
    exact ctxOperand_noTrunc (NoTrunc.refl c) hd

theorem assignCtx_noTrunc (l r : Ty) : NoTrunc (assignCtx l r) r := by
  unfold assignCtx
  cases hl : l.intInfo? with
  | none => exact NoTrunc.refl r
  | some li =>
    cases hr : r.intInfo? with
    | none => exact NoTrunc.refl r
    | some ri =>
      simp only []
      split
      · exact NoTrunc.refl r
      · rename_i hlt
        have hw := Ty.bv_width_ge li.width ri.signed ri.fs
        refine ⟨fun _ _ => ?_, fun hn => ?_⟩
        · rw [Ty.width_of_intInfo hr]; omega
        · simp [Ty.isIntegral_of_intInfo hr] at hn

theorem opAssignCtx_noTrunc (op : AssignOp) (l r : Ty) : NoTrunc (opAssignCtx op l r) r := by
  unfold opAssignCtx
  split
  · exact assignCtx_noTrunc l r
  · split
    · exact NoTrunc.refl r
    · split
      · rename_i t h
        exact ctxOperand_noTrunc (assignCtx_noTrunc l t) (arithTy_dom h).2
      · exact NoTrunc.refl r

theorem patternCtx_noTrunc (t : Ty) (i : Nat) (e : Expr Ty) :
    NoTrunc (patternCtx t i e) e.ann := by
  unfold patternCtx
  split <;> first | exact NoTrunc.refl _ | exact assignCtx_noTrunc _ _

/-! ## The theorem -/

/-- No truncation at a node of an annotated tree. -/
def NT (n : Expr Ann) : Prop := NoTrunc n.fin n.slf

mutual
/-- **No truncation of interim results.**  If the self-determined types
of `e` follow Table 11-21 and `e` is evaluated at an admissible type
`f`, then every subexpression is evaluated at an admissible type: no
integral subexpression is evaluated at fewer bits than its
self-determined size, and non-integral subexpressions are evaluated at
their own type. -/
theorem no_truncation (fm : Formals) : ∀ (f : Ty) (e : Expr Ty),
    e.Forall SelfRule → NoTrunc f e.ann → (propagate fm f e).Forall NT
  | f, .lit a l, _, hf => hf
  | f, .ident a s n, _, hf => hf
  | f, .dollar a, _, hf => hf
  | f, .typeArg a t, _, hf => hf
  | f, .empty a, _, hf => hf
  | f, .select a b i, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ b hs.2.1 (NoTrunc.refl _),
      no_truncation fm _ i hs.2.2 (NoTrunc.refl _)⟩
  | f, .range a b m l, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ b hs.2.1 (NoTrunc.refl _),
      no_truncation fm _ m hs.2.2.1 (NoTrunc.refl _),
      no_truncation fm _ l hs.2.2.2 (NoTrunc.refl _)⟩
  | f, .indexed a b s u w, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ b hs.2.1 (NoTrunc.refl _),
      no_truncation fm _ s hs.2.2.1 (NoTrunc.refl _),
      no_truncation fm _ w hs.2.2.2 (NoTrunc.refl _)⟩
  | f, .member a b n, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ b hs.2 (NoTrunc.refl _)⟩
  | f, .unary a op x, hs, hf => by
    simp only [Expr.Forall, SelfRule] at hs
    obtain ⟨hr, hx⟩ := hs
    unfold propagate
    split
    · rename_i hop
      exact ⟨hf, no_truncation fm _ x hx (ctxOperand_noTrunc hf (unarySpec_dom hop hr))⟩
    · exact ⟨hf, no_truncation fm _ x hx (NoTrunc.refl _)⟩
  | f, .binary a op l r, hs, hf => by
    simp only [Expr.Forall, SelfRule] at hs
    obtain ⟨hr, hl', hr'⟩ := hs
    unfold propagate
    split
    · rename_i hop
      have hd := binarySpec_arith_dom hop hr
      exact ⟨hf, no_truncation fm _ l hl' (ctxOperand_noTrunc hf hd.1),
        no_truncation fm _ r hr' (ctxOperand_noTrunc hf hd.2)⟩
    · split
      · have hd := cmpCtx_dom l.ann r.ann
        exact ⟨hf, no_truncation fm _ l hl' (ctxOperand_noTrunc (NoTrunc.refl _) hd.1),
          no_truncation fm _ r hr' (ctxOperand_noTrunc (NoTrunc.refl _) hd.2)⟩
      · split
        · rename_i h1 h2 h3
          have hd := binarySpec_shift_dom h3 hr
          exact ⟨hf, no_truncation fm _ l hl' (ctxOperand_noTrunc hf hd),
            no_truncation fm _ r hr' (NoTrunc.refl _)⟩
        · exact ⟨hf, no_truncation fm _ l hl' (NoTrunc.refl _),
            no_truncation fm _ r hr' (NoTrunc.refl _)⟩
  | f, .cond a c t e, hs, hf => by
    simp only [Expr.Forall, SelfRule] at hs
    obtain ⟨hr, hc, ht, he⟩ := hs
    have hd := condSpec_dom hr
    exact ⟨hf, no_truncation fm _ c hc (NoTrunc.refl _),
      no_truncation fm _ t ht (ctxOperand_noTrunc hf hd.1),
      no_truncation fm _ e he (ctxOperand_noTrunc hf hd.2)⟩
  | f, .inside a x s, hs, hf => by
    simp only [Expr.Forall] at hs
    have hd := insideCtx_dom s x.ann
    exact ⟨hf, no_truncation fm _ x hs.2.1 (ctxOperand_noTrunc (NoTrunc.refl _) hd.1),
      no_truncation_inside fm _ s hs.2.2 hd.2⟩
  | f, .concat a es, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation_self fm es hs.2⟩
  | f, .repl a n es, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ n hs.2.1 (NoTrunc.refl _), no_truncation_self fm es hs.2.2⟩
  | f, .call a s n es, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation_args fm _ es hs.2⟩
  | f, .methodCall a o n es, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ o hs.2.1 (NoTrunc.refl _), no_truncation_args fm _ es hs.2.2⟩
  | f, .newObj a c es, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation_args fm _ es hs.2⟩
  | f, .newArray a n es, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ n hs.2.1 (NoTrunc.refl _), no_truncation_args fm _ es hs.2.2⟩
  | f, .sysCall a n es, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation_self fm es hs.2⟩
  | f, .castSimple a t x, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ x hs.2 (assignCtx_noTrunc _ _)⟩
  | f, .castPrimary a t x, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ t hs.2.1 (NoTrunc.refl _),
      no_truncation fm _ x hs.2.2 (assignCtx_noTrunc _ _)⟩
  | f, .castSign a s x, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ x hs.2 (NoTrunc.refl _)⟩
  | f, .castConst a x, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ x hs.2 (NoTrunc.refl _)⟩
  | f, .newCopy a x, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ x hs.2 (NoTrunc.refl _)⟩
  | f, .pattern a es, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation_pattern fm a 0 es hs.2⟩
  | f, .keyMember a n x, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ x hs.2 (assignCtx_noTrunc _ _)⟩
  | f, .keyDefault a x, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ x hs.2 (assignCtx_noTrunc _ _)⟩
  | f, .keyIndex a k x, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ k hs.2.1 (NoTrunc.refl _),
      no_truncation fm _ x hs.2.2 (assignCtx_noTrunc _ _)⟩
  | f, .incDec a o x, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ x hs.2 (NoTrunc.refl _)⟩
  | f, .assign a o l r, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ l hs.2.1 (NoTrunc.refl _),
      no_truncation fm _ r hs.2.2 (opAssignCtx_noTrunc _ _ _)⟩
  | f, .rangeItem a lo hi, hs, hf => by
    simp only [Expr.Forall, SelfRule] at hs
    obtain ⟨hr, hlo, hhi⟩ := hs
    have hd := commonSpec_dom hr
    exact ⟨hf, no_truncation fm _ lo hlo (ctxOperand_noTrunc hf hd.1),
      no_truncation fm _ hi hhi (ctxOperand_noTrunc hf hd.2)⟩
  | f, .uconcat a es, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation_pattern fm a 0 es hs.2⟩
  | f, .stream a l s es, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ s hs.2.1 (NoTrunc.refl _), no_truncation_self fm es hs.2.2⟩
  | f, .tagged a m x, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ x hs.2 (assignCtx_noTrunc _ _)⟩
  | f, .withCall a o n i w, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ o hs.2.1 (NoTrunc.refl _),
      no_truncation fm _ w hs.2.2 (NoTrunc.refl _)⟩
  | f, .patVar a n, _, hf => hf
  | f, .patWild a, _, hf => hf
  | f, .matchPat a x p, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ x hs.2.1 (NoTrunc.refl _),
      no_truncation fm _ p hs.2.2 (ctxOperand_noTrunc (NoTrunc.refl _) (cmpCtx_dom _ _).2)⟩
  | f, .guarded a l r, hs, hf => by
    simp only [Expr.Forall] at hs
    exact ⟨hf, no_truncation fm _ l hs.2.1 (NoTrunc.refl _),
      no_truncation fm _ r hs.2.2 (NoTrunc.refl _)⟩

theorem no_truncation_self (fm : Formals) : ∀ (es : List (Expr Ty)),
    Expr.ForallList SelfRule es → Expr.ForallList NT (propSelfList fm es)
  | [], _ => trivial
  | e :: es, hs => ⟨no_truncation fm _ e hs.1 (NoTrunc.refl _), no_truncation_self fm es hs.2⟩

theorem no_truncation_args (fm : Formals) : ∀ (ts : List Ty) (es : List (Expr Ty)),
    Expr.ForallList SelfRule es → Expr.ForallList NT (propArgs fm ts es)
  | [], [], _ => trivial
  | _ :: _, [], _ => trivial
  | _ :: ts, e :: es, hs =>
    ⟨no_truncation fm _ e hs.1 (assignCtx_noTrunc _ _), no_truncation_args fm ts es hs.2⟩
  | [], e :: es, hs =>
    ⟨no_truncation fm _ e hs.1 (NoTrunc.refl _), no_truncation_args fm [] es hs.2⟩

theorem no_truncation_inside (fm : Formals) (c : Ty) : ∀ (es : List (Expr Ty)),
    Expr.ForallList SelfRule es → (∀ e ∈ es, Dom c e.ann.leafElem) →
    Expr.ForallList NT (propInside fm c es)
  | [], _, _ => trivial
  | e :: es, hs, hd =>
    ⟨no_truncation fm _ e hs.1 (insideOperand_noTrunc (hd e (.head _))),
     no_truncation_inside fm c es hs.2 (fun y hy => hd y (.tail _ hy))⟩

theorem no_truncation_pattern (fm : Formals) (t : Ty) : ∀ (i : Nat) (es : List (Expr Ty)),
    Expr.ForallList SelfRule es → Expr.ForallList NT (propPattern fm t i es)
  | _, [], _ => trivial
  | i, e :: es, hs =>
    ⟨no_truncation fm _ e hs.1 (patternCtx_noTrunc t i e),
     no_truncation_pattern fm t (i + 1) es hs.2⟩
end

/-- Corollary for a self-determined expression. -/
theorem no_truncation_self_determined (fm : Formals) (e : Expr Ty)
    (hs : e.Forall SelfRule) : (propagateSelf fm e).Forall NT :=
  no_truncation fm e.ann e hs (NoTrunc.refl _)

/-- Corollary for the right-hand side of an assignment to type `lhs`
(11.6: the size of the left-hand side is included). -/
theorem no_truncation_assignment (fm : Formals) (lhs : Ty) (e : Expr Ty)
    (hs : e.Forall SelfRule) : (propagate fm (assignCtx lhs e.ann) e).Forall NT :=
  no_truncation fm _ e hs (assignCtx_noTrunc lhs e.ann)

end SV
